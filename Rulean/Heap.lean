import Lean

open Lean

namespace Rulean

/-- 執行期值：純量直接存放，物件以堆積位址參照。 -/
inductive Value where
  | nat (n : Nat)
  | float (f : Float)
  | str (s : String)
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

/-- 堆積：位址 → 物件，外加下一個可用位址。 -/
structure Heap where
  objs : RBMap Nat Obj compare := RBMap.empty
  next : Nat := 1
  /-- 標準輸出的累積內容（測試時直接比對這裡）。 -/
  output : String := ""
  /-- 標準錯誤的累積內容。 -/
  errOutput : String := ""
  /-- 標準輸入的剩餘字元。 -/
  input : List Char := []

/-- 解譯器的計算單元：狀態為堆積，錯誤為字串。 -/
abbrev M := StateT Heap (Except String)

instance {α : Type} : Inhabited (M α) := ⟨fun _ => Except.error "inhabited"⟩

def Kind.children : Kind → Array Value
  | .ctor _ _ fs => fs
  | .clo _ _ cs  => cs
  | .arr es      => es

def getObj (a : Nat) : M Obj := do
  match (← get).objs.find? a with
  | some o => pure o
  | none   => throw s!"懸空指標 ptr({a})"

def putObj (a : Nat) (o : Obj) : M Unit :=
  modify fun h => { h with objs := h.objs.insert a o }

def delObj (a : Nat) : M Unit :=
  modify fun h => { h with objs := h.objs.erase a }

def allocObj (k : Kind) : M Value := do
  let h ← get
  set { h with next := h.next + 1, objs := h.objs.insert h.next { rc := 1, kind := k } }
  pure (.ptr h.next)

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
