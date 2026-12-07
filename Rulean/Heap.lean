import Lean
import Std.Data.HashMap

open Lean

namespace Rulean

/-- 執行期值：純量直接存放，物件以堆積位址參照。 -/
inductive Value where
  | nat (n : Nat)
  | int (i : Int)
  | float (f : Float)
  | float32 (f : Float32)
  | str (s : String)
  | bytes (b : ByteArray)
  | ptr (addr : Nat)
  | irrelevant
  deriving Inhabited

/-- 堆積物件的內容。 -/
inductive Kind where
  | ctor (tag : Nat) (name : Name) (fields : Array Value)
  | clo (fn : Name) (arity : Nat) (captured : Array Value)
  | arr (elems : Array Value)

/-- 堆積物件：引用計數加上內容。 -/
structure Obj where
  rc : Nat
  kind : Kind
  /-- 純量欄位，鍵為位元組位址（sset 為 8*n+offset，uset 為 8*i）。 -/
  sc : RBMap Nat Value compare := RBMap.empty

/-- 虛擬檔案 handle：路徑、開啟模式與目前位置。 -/
structure VHandle where
  fd : Nat
  path : String
  mode : Nat
  pos : Nat := 0

/-- 堆積：位址 → 物件，外加下一個可用位址與執行期設定。 -/
structure Heap where
  objs : Std.HashMap Nat Obj := {}
  /-- 已釋放、可重用的位址。 -/
  free : List Nat := []
  next : Nat := 1
  /-- 累計配置次數。 -/
  allocs : Nat := 0
  /-- 累計釋放次數。 -/
  frees : Nat := 0
  /-- 曾同時存在的最大物件數。 -/
  peakObjs : Nat := 0
  /-- 標準輸出的累積內容（測試時直接比對這裡）。 -/
  output : String := ""
  /-- 標準錯誤的累積內容。 -/
  errOutput : String := ""
  /-- 標準輸入的剩餘字元。 -/
  input : List Char := []
  /-- 虛擬檔案系統：路徑 → 內容。 -/
  files : RBMap String String compare := RBMap.empty
  /-- 程式可讀取的環境變數。 -/
  env : List (String × String) := []
  /-- 命令列參數。 -/
  args : List String := []
  /-- 是否把輸出即時寫到真正的 stdout/stderr（執行器使用；測試預設關閉）。 -/
  streamOutput : Bool := false
  /-- 虛擬檔案 handle。 -/
  handles : RBMap Nat VHandle compare := RBMap.empty
  nextHandle : Nat := 1
  /-- 輸出事件，`true` 表示 stdout、`false` 表示 stderr，用來保留先後順序。 -/
  events : List (Bool × String) := []
  /-- 已執行的 IR 指令數。 -/
  steps : Nat := 0
  /-- 指令數上限；0 表示不限制。 -/
  maxSteps : Nat := 0
  /-- 堆積物件數上限；0 表示不限制。 -/
  maxObjs : Nat := 0
  /-- 是否記錄執行軌跡。 -/
  trace : Bool := false
  /-- 最近的執行軌跡。 -/
  traceLog : List String := []
  /-- 目前執行的函式，用於錯誤訊息。 -/
  currentFn : Name := .anonymous

/-- 解譯器的計算單元：狀態為堆積，錯誤為字串，底層可以執行 `IO`。
    使用 `ExceptT` 包在 `StateT` 外層，讓發生錯誤時仍能取得最後的堆積狀態。 -/
abbrev M := ExceptT String (StateT Heap IO)

/-- 執行 `M` 計算，回傳結果與最終堆積；錯誤時仍保留堆積。 -/
def runM (t : M α) (h : Heap := {}) : IO (Except String (α × Heap)) := do
  let (res, h') ← (ExceptT.run t).run h
  match res with
  | Except.ok a => pure (Except.ok (a, h'))
  | Except.error e =>
    let suffix :=
      if h'.trace && !h'.traceLog.isEmpty then
        "\n[執行軌跡]\n" ++ String.intercalate "\n" h'.traceLog
      else ""
    pure (Except.error (e ++ suffix))

/-- 執行 `M` 計算，只回傳結果。 -/
def runM' (t : M α) (h : Heap := {}) : IO (Except String α) := do
  match ← runM t h with
  | Except.ok (a, _) => pure (Except.ok a)
  | Except.error e => pure (Except.error e)

/-- 保留最近 100 筆軌跡。 -/
def trimTrace (l : List String) : List String :=
  if l.length > 100 then l.drop (l.length - 100) else l

/-- 執行一步：更新步數、檢查上限、記錄軌跡。 -/
def tick (fn : Name) (cmd : String) : M Unit := do
  let h ← get
  let s := h.steps + 1
  if h.maxSteps != 0 && s > h.maxSteps then
    throw s!"[資源耗盡] 執行步數超過上限 {h.maxSteps}（於 {fn}，第 {s} 步）"
  let traceLog := if h.trace then trimTrace (h.traceLog ++ [s!"#{s} {fn} {cmd}"]) else h.traceLog
  set { h with steps := s, currentFn := fn, traceLog }

def Kind.children : Kind → Array Value
  | .ctor _ _ fs => fs
  | .clo _ _ cs  => cs
  | .arr es      => es

def getObj (a : Nat) : M Obj := do
  match (← get).objs[a]? with
  | some o => pure o
  | none   => throw s!"懸空指標 ptr({a})"

def putObj (a : Nat) (o : Obj) : M Unit :=
  modify fun h => { h with objs := h.objs.insert a o }

def delObj (a : Nat) : M Unit :=
  modify fun h => { h with objs := h.objs.erase a, free := a :: h.free, frees := h.frees + 1 }

def allocObj (k : Kind) : M Value := do
  let h ← get
  if h.maxObjs != 0 && h.objs.size >= h.maxObjs then
    throw s!"[資源耗盡] 堆積物件數超過上限 {h.maxObjs}（於 {h.currentFn}，第 {h.steps} 步）"
  let (a, h1) : Nat × Heap :=
    match h.free with
    | a :: rest => (a, { h with free := rest })
    | [] => (h.next, { h with next := h.next + 1 })
  let objs := h1.objs.insert a { rc := 1, kind := k }
  set { h1 with objs, allocs := h1.allocs + 1, peakObjs := max h1.peakObjs objs.size }
  pure (.ptr a)

/-- 增加引用計數（純量無動作）。 -/
def incVal (v : Value) (n : Nat := 1) : M Unit :=
  match v with
  | .ptr a => do
    let o ← getObj a
    putObj a { o with rc := o.rc + n }
  | _ => pure ()

/-- 減少引用計數；降到 0 時釋放物件並遞迴釋放其子值。 -/
partial def decVal (v : Value) : M Unit :=
  match v with
  | .ptr a => do
    let o ← getObj a
    if o.rc > 1 then
      putObj a { o with rc := o.rc - 1 }
    else
      delObj a
      for c in o.kind.children do
        decVal c
  | _ => pure ()

/-- 是否共享：引用計數大於 1 才算共享。非物件值保守地視為共享。 -/
def isShared (v : Value) : M Bool :=
  match v with
  | .ptr a => do return (← getObj a).rc > 1
  | _ => pure true

/-- 取得物件的內容，供 proj / case / set 等指令使用。 -/
def kindOf (v : Value) (what : String) : M Kind := do
  match v with
  | .ptr a => return (← getObj a).kind
  | _ => throw s!"{what} 作用於非物件值"


/-- 讀取物件的純量欄位（未寫入過的欄位視為 0）。 -/
def getScalarOf (v : Value) (key : Nat) : M Value := do
  match v with
  | .ptr a =>
    let o ← getObj a
    pure ((o.sc.find? key).getD (.nat 0))
  | _ => throw "純量讀取作用於非物件值"

/-- 寫入物件的純量欄位。 -/
def setScalarOf (v : Value) (key : Nat) (w : Value) : M Unit := do
  match v with
  | .ptr a =>
    let o ← getObj a
    putObj a { o with sc := o.sc.insert key w }
  | _ => throw "純量寫入作用於非物件值"

end Rulean
