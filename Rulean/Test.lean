import Lean
import Rulean.Samples
import Rulean.Interp
import Rulean.Serialize

open Lean Rulean

/-- 建立堆積上的 List Nat（nil = 純量 0，cons = tag 1 的物件）。 -/
def mkListM : List Nat → M Value
  | []      => pure (.nat 0)
  | x :: xs => do
    let t ← mkListM xs
    allocObj (.ctor 1 `List.cons #[.nat x, t])

partial def listOf (v : Value) : M (List Nat) := do
  match v with
  | .nat _ => pure []
  | _ =>
    match ← kindOf v "list" with
    | .ctor _ _ fs => do
      let hd := fs.getD 0 .irrelevant
      let tl := fs.getD 1 .irrelevant
      match hd with
      | .nat n => do
        let rest ← listOf tl
        pure (n :: rest)
      | _ => throw "list 元素不是 nat"
    | _ => throw "不是 list"

def natOf (v : Value) : M Nat :=
  match v with
  | .nat n => pure n
  | _ => throw "不是 nat"

def arrOf (v : Value) : M (Array Nat) := do
  match ← kindOf v "array" with
  | .arr es => es.mapM natOf
  | _ => throw "不是陣列"

partial def showVal (v : Value) : M String := do
  match v with
  | .nat n => pure (toString n)
  | .int i => pure (toString i)
  | .float f => pure (toString f)
  | .float32 f => pure (toString f)
  | .str s => pure s!"\"{s}\""
  | .bytes b => pure s!"<bytes {b.size}>"
  | .irrelevant => pure "◇"
  | .ptr _ =>
    match ← kindOf v "show" with
    | .ctor _ name fs => do
      let parts ← fs.mapM showVal
      pure s!"{name}({String.intercalate ", " parts.toList})"
    | .clo fn _ _ => pure s!"<closure {fn}>"
    | .arr es => do
      let parts ← es.mapM showVal
      pure s!"#[{String.intercalate ", " parts.toList}]"

def addrOf (v : Value) : Nat :=
  match v with
  | .ptr a => a
  | _ => 0

/-! ### 測試案例：每個案例都在獨立的堆積中執行 -/

def tSumList (env : Environment) : M String := do
  let l ← mkListM [1, 2, 3]
  let r ← callFn (IR.findEnvDecl env) `sumList #[l]      -- sumList 的參數是借用的，呼叫端仍持有 l
  decVal l                              -- 呼叫端釋放自己的參考
  let h ← get
  pure s!"{← showVal r} heap={h.objs.size}"

def tSumListAcc (env : Environment) : M String := do
  let l ← mkListM [1, 2, 3]
  let r ← callFn (IR.findEnvDecl env) `sumListAcc #[.nat 10, l]
  decVal l
  let h ← get
  pure s!"{← showVal r} heap={h.objs.size}"

def tHeadOrEmpty (env : Environment) : M String := do
  let l ← mkListM []
  let r ← callFn (IR.findEnvDecl env) `headOr #[l]
  pure (← showVal r)

def tHeadOrTwo (env : Environment) : M String := do
  let l ← mkListM [5, 6]
  let r ← callFn (IR.findEnvDecl env) `headOr #[l]
  decVal l
  pure (← showVal r)

/-- 獨占列表：addOne 應該原地修改，結果與輸入是同一個位址。 -/
def tAddOneInPlace (env : Environment) : M String := do
  let l ← mkListM [1, 2, 3]
  let addr := addrOf l
  let r ← callFn (IR.findEnvDecl env) `addOne #[l]       -- addOne 的參數是 owned，l 被消耗
  let xs ← listOf r
  let h ← get
  pure s!"{xs} inplace={addrOf r == addr} heap={h.objs.size}"

/-- 共享列表：rc = 2 時 addOne 必須複製，原列表不能被改動。 -/
def tAddOneShared (env : Environment) : M String := do
  let l ← mkListM [1, 2, 3]
  let addr := addrOf l
  incVal l                              -- 另一個持有者
  let r ← callFn (IR.findEnvDecl env) `addOne #[l]
  let orig ← listOf l
  let xs ← listOf r
  pure s!"{xs} orig={orig} copied={addrOf r != addr}"

/-- 閉包：useClosure 結束後堆積應該完全釋放。 -/
def tClosure (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `useClosure #[.nat 10]
  let h ← get
  pure s!"{← showVal r} heap={h.objs.size}"

def tBuildArrInPlace (env : Environment) : M String := do
  let a ← callFn (IR.findEnvDecl env) `Array.mkEmpty #[.irrelevant, .nat 0]
  let addr := addrOf a
  let r ← callFn (IR.findEnvDecl env) `buildArr #[.nat 3, a]
  let xs ← arrOf r
  let h ← get
  pure s!"{xs} inplace={addrOf r == addr} heap={h.objs.size}"

def tBuildArrShared (env : Environment) : M String := do
  let a ← callFn (IR.findEnvDecl env) `Array.mkEmpty #[.irrelevant, .nat 0]
  let addr := addrOf a
  incVal a
  let r ← callFn (IR.findEnvDecl env) `buildArr #[.nat 3, a]
  let orig ← arrOf a
  let xs ← arrOf r
  pure s!"{xs} orig={orig} copied={addrOf r != addr}"

def tArrLen (env : Environment) : M String := do
  let a ← callFn (IR.findEnvDecl env) `Array.mkEmpty #[.irrelevant, .nat 0]
  let r ← callFn (IR.findEnvDecl env) `buildArr #[.nat 3, a]
  let n ← callFn (IR.findEnvDecl env) `arrLen #[r]       -- arrLen 的參數是借用的
  decVal r
  let h ← get
  pure s!"{← showVal n} heap={h.objs.size}"

def tGreet (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `greet #[.str "world"]
  showVal r

def tStrLen (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `strLen #[.str "héllo"]
  showVal r

def tSumTo (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `sumTo #[.nat 10]
  showVal r

def tSubSat (env : Environment) : M String := do
  let a ← callFn (IR.findEnvDecl env) `subSat #[.nat 3, .nat 10]
  let b ← callFn (IR.findEnvDecl env) `subSat #[.nat 10, .nat 3]
  pure s!"{← showVal a} {← showVal b}"

def tMulTwo (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `mulTwo #[.nat 21]
  showVal r

/-- v0.3：乘積型別與借用參數的差分測試。 -/
def tDiffPair (env : Environment) : M String := do
  let p ← callFn (IR.findEnvDecl env) `mkPair #[.nat 5]
  let r ← callFn (IR.findEnvDecl env) `pairSum #[p]
  decVal p
  let direct := pairSum (mkPair 5)
  let rn ← natOf r
  pure (if rn == direct then "match" else "mismatch")

/-- v0.3：乘以結構的原地修改與複製。 -/
def tDiffSwap (env : Environment) : M String := do
  let p ← callFn (IR.findEnvDecl env) `mkPair #[.nat 5]
  let q ← callFn (IR.findEnvDecl env) `pairSwap #[p]  -- p 被消耗
  let r ← callFn (IR.findEnvDecl env) `pairSum #[q]
  decVal q
  let rn ← natOf r
  pure (if rn == pairSum (mkPair 5) then "match" else "mismatch")

/-- v0.3：Option 的建構與投影。 -/
def tDiffOption (env : Environment) : M String := do
  let o ← callFn (IR.findEnvDecl env) `maybeSome #[.nat 5]
  let r ← callFn (IR.findEnvDecl env) `maybeGet #[o]
  decVal o
  let rn ← natOf r
  pure (if rn == maybeGet (some 5) then "match" else "mismatch")

/-- v0.3：Except 的建構與投影。 -/
def tDiffEither (env : Environment) : M String := do
  let ok ← callFn (IR.findEnvDecl env) `eitherDefault #[.nat 1]
  let ng ← callFn (IR.findEnvDecl env) `eitherDefault #[.nat 0]
  let a ← callFn (IR.findEnvDecl env) `eitherGet #[ok]
  let b ← callFn (IR.findEnvDecl env) `eitherGet #[ng]
  decVal ok
  decVal ng
  let expected := s!"{eitherGet (eitherDefault true)} {eitherGet (eitherDefault false)}"
  pure (if s!"{← natOf a} {← natOf b}" == expected then "match" else "mismatch")

/-- v0.3：巢狀純量欄位結構。 -/
def tDiffSmall (env : Environment) : M String := do
  let s ← callFn (IR.findEnvDecl env) `mkSmall #[.nat 5]
  let r ← callFn (IR.findEnvDecl env) `smallSum #[s]
  decVal s
  let rn ← natOf r
  pure (if rn == smallSum (mkSmall 5) then "match" else "mismatch")

/-- v0.3：box/unbox 的 UInt32 乘積型別。 -/
def tDiffU32Pair (env : Environment) : M String := do
  let p ← callFn (IR.findEnvDecl env) `pairU32 #[.nat 3, .nat 4]
  let r ← callFn (IR.findEnvDecl env) `pairU32Sum #[p]
  decVal p
  let rn ← natOf r
  pure (if rn == (pairU32Sum (pairU32 3 4)).toNat then "match" else "mismatch")

/-- v0.4：Int 算術。 -/
def tIntCalc (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `intCalc #[.int 3, .int (-5)]
  let got ← showVal r
  pure (if got == toString (intCalc 3 (-5)) then "match" else got)

/-- v0.4：Int 比較、字串與轉換。 -/
def tIntMisc (env : Environment) : M String := do
  let lt ← callFn (IR.findEnvDecl env) `intCmp #[.int 3, .int (-5)]
  let str ← callFn (IR.findEnvDecl env) `intStr #[.int (-5)]
  let nat ← callFn (IR.findEnvDecl env) `intNat #[.int (-5)]
  let got ← showVal lt
  let strGot ← showVal str
  let natGot ← showVal nat
  let expected := s!"{if intCmp 3 (-5) then 1 else 0} \
    \"{intStr (-5)}\" {intNat (-5)}"
  pure (if s!"{got} {strGot} {natGot}" == expected then "match" else "mismatch")

/-- v0.4：Float32 算術與字串。 -/
def tFloat32 (env : Environment) : M String := do
  let a : Float32 := 3.0
  let b : Float32 := 4.0
  let r ← callFn (IR.findEnvDecl env) `f32Calc #[.float32 a, .float32 b]
  let s ← callFn (IR.findEnvDecl env) `f32Str #[.float32 2.5]
  let got ← showVal r
  let strGot ← showVal s
  let expected := s!"{f32Calc a b} \"{f32Str 2.5}\""
  pure (if s!"{got} {strGot}" == expected then "match" else "mismatch")

/-- v0.4：ByteArray 建立、讀取與 push。 -/
def tByteArray (env : Environment) : M String := do
  let b ← callFn (IR.findEnvDecl env) `baMake #[.nat 5]
  let sum ← callFn (IR.findEnvDecl env) `baSum #[b]
  let b2 ← callFn (IR.findEnvDecl env) `baPushOne #[b]
  let size ← callFn (IR.findEnvDecl env) `baSize #[b2]
  let sumGot ← showVal sum
  let sizeGot ← showVal size
  let expected := s!"{baSum (baMake 5)} {baSize (baPushOne (baMake 5))}"
  pure (if s!"{sumGot} {sizeGot}" == expected then "match" else "mismatch")

/-- v0.4：Array 的 set/get/append/extract。 -/
def tArrayOps (env : Environment) : M String := do
  let a0 ← callFn (IR.findEnvDecl env) `Array.mkEmpty #[.irrelevant, .nat 0]
  let a1 ← callFn (IR.findEnvDecl env) `buildArr #[.nat 3, a0]  -- a0 被消耗
  let a2 ← callFn (IR.findEnvDecl env) `arrSetOne #[a1]        -- a1 被消耗
  let v ← callFn (IR.findEnvDecl env) `arrGetOne #[a2]         -- a2 借用
  let b ← callFn (IR.findEnvDecl env) `Array.mkEmpty #[.irrelevant, .nat 0]
  let b1 ← callFn (IR.findEnvDecl env) `buildArr #[.nat 2, b]
  let c ← callFn (IR.findEnvDecl env) `arrAppendOne #[a2, b1]  -- a2 消耗、b1 借用
  let xs ← arrOf c
  let e ← callFn (IR.findEnvDecl env) `arrExtractOne #[c]      -- c 借用
  let ys ← arrOf e
  decVal c
  decVal b1
  let expected := s!"{arrGetOne (arrSetOne (buildArr 3 #[]))} \
    {arrAppendOne (arrSetOne (buildArr 3 #[])) #[1, 0]} {arrExtractOne (arrAppendOne (arrSetOne (buildArr 3 #[])) #[1, 0])}"
  pure (if s!"{← natOf v} {xs} {ys}" == expected then "match" else "mismatch")

/-- 取出 IO 結果中的成功值。 -/
def ioValue (v : Value) : M Value := do
  match ← kindOf v "io" with
  | .ctor tag _ fs =>
    if tag == 0 then pure (fs.getD 0 .irrelevant) else throw "IO 結果為錯誤"
  | _ => throw "IO 結果格式錯誤"

partial def stringsOf (v : Value) : M (List String) := do
  match v with
  | .nat _ => pure []
  | _ =>
    match ← kindOf v "list" with
    | .ctor _ _ fs =>
      match fs.getD 0 .irrelevant with
      | .str s => do
        let rest ← stringsOf (fs.getD 1 .irrelevant)
        pure (s :: rest)
      | _ => throw "list 元素不是字串"
    | _ => throw "不是 list"

/-- v0.5：IO.getArgs 讀取命令列參數。 -/
def tArgs (env : Environment) : M String := do
  modify fun h => { h with args := ["alpha", "beta"] }
  let r ← callFn (IR.findEnvDecl env) `IO.getArgs #[.nat 0]
  let v ← ioValue r
  let xs ← stringsOf v
  pure (String.intercalate "," xs)

/-- v0.5：IO.FS.Handle 寫入、rewind、getLine、read、flush。 -/
def tHandle (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `handleIO
  pure (out.replace "\n" "\\n")

/-- v0.5：IO.FS.Handle.truncate 與 readToEnd。 -/
def tTruncate (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `truncateIO
  pure (out.replace "\n" "\\n")

/-- v0.6：深尾遞迴不應造成宿主堆疊溢位。 -/
def tDeepTail (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `deepTail #[.nat 200000]
  pure (← showVal r)

/-- v0.6：深非尾遞迴也透過顯式續延堆疊執行，不爆宿主堆疊。 -/
def tDeepNonTail (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `sumTo #[.nat 10000]
  pure (← showVal r)

/-- v0.6：堆積統計與 free list。 -/
def tStats (env : Environment) : M String := do
  let _ ← callFn (IR.findEnvDecl env) `useClosure #[.nat 10]
  let h ← get
  let reused := h.free.length > 0
  pure (if h.allocs > 0 && h.frees > 0 && h.peakObjs > 0 && h.objs.size == 0 && reused
    then "stats-ok" else s!"allocs={h.allocs} frees={h.frees} peak={h.peakObjs} live={h.objs.size} free={h.free.length}")

/-- v0.5：stdout/stderr 的交錯順序被保留。 -/
def tInterleave (env : Environment) : M String := do
  let _ ← runIO (IR.findEnvDecl env) `interleaveIO
  let h ← get
  let ev := h.events.map fun (b, s) => (if b then "out" else "err") ++ ":" ++ s
  pure (String.intercalate " " ev)

/-- v0.5：環境變數讀取。 -/
def tEnv (env : Environment) : M String := do
  modify fun h => { h with env := [("K", "V")] }
  let a ← runIO (IR.findEnvDecl env) `envIO #[.str "K"]
  modify fun h => { h with output := "", errOutput := "", events := [] }
  let b ← runIO (IR.findEnvDecl env) `envIO #[.str "missing"]
  pure s!"{a} {b}"

/-- v0.5：虛擬檔案系統的讀寫。 -/
def tFiles (env : Environment) : M String := do
  modify fun h => { h with files := h.files.insert "x.txt" "old" }
  let a ← runIO (IR.findEnvDecl env) `readFileIO #[.str "x.txt"]
  modify fun h => { h with output := "", errOutput := "", events := [] }
  let b ← runIO (IR.findEnvDecl env) `writeReadIO
  pure s!"{a} {b}"

/-- v0.5：檔案不存在的錯誤訊息。 -/
def tMissingFile (env : Environment) : M String := do
  try
    let _ ← runIO (IR.findEnvDecl env) `missingFileIO
    pure "no-error"
  catch e =>
    pure (if e.contains "no such file" then "missing" else e)

/-- v0.5：IO.Process.exit 的離開碼。 -/
def tExitCode (env : Environment) : M String := do
  try
    let _ ← runIO (IR.findEnvDecl env) `exitIO
    pure "no-exit"
  catch e =>
    pure (if e.startsWith "[離開] 3" then "exit3" else e)

/-- v0.2：步數上限會產生資源耗盡錯誤。 -/
def tStepLimit (env : Environment) : M String := do
  modify fun h => { h with maxSteps := 5 }
  try
    let _ ← callFn (IR.findEnvDecl env) `sumTo #[.nat 100]
    pure "no-limit"
  catch e =>
    pure (if e.startsWith "[資源耗盡]" then "limited" else e)

/-- v0.2：堆積物件數上限會產生資源耗盡錯誤。 -/
def tHeapLimit : M String := do
  modify fun h => { h with maxObjs := 1 }
  try
    let _ ← allocObj (.ctor 0 `A #[])
    let _ ← allocObj (.ctor 0 `B #[])
    pure "no-limit"
  catch e =>
    pure (if e.startsWith "[資源耗盡]" then "limited" else e)

/-- v0.2：--trace 對應的軌跡記錄。 -/
def tTrace (env : Environment) : M String := do
  modify fun h => { h with trace := true }
  let _ ← callFn (IR.findEnvDecl env) `sumTo #[.nat 3]
  let h ← get
  pure s!"traced={!h.traceLog.isEmpty} steps={if h.steps > 0 then "true" else "false"}"

/-- v0.2：DeclInfo 的 maxJp/maxVar 可通過序列化往返。 -/
def tDeclInfo : M String := do
  let d : IR.Decl := .fdecl `dummy #[] .object (.ret .erased) { maxJp := 7, maxVar := 9 }
  match encodeProgram `dummy #[d] with
  | .error e => pure e
  | .ok text =>
    match decodeProgram text with
    | .error e => pure e
    | .ok (_, ds) =>
      let some d := ds[0]? | pure "missing"
      match d with
      | IR.Decl.fdecl _ _ _ _ i => pure s!"{i.maxJp} {i.maxVar}"
      | _ => pure "missing"

/-- 執行一個案例，比對結果與預期字串。 -/
def runCase (label : String) (t : M String) (expected : String) : IO Bool := do
  match ← runM' t {} with
  | .ok got =>
    if got == expected then
      IO.println s!"PASS  {label} => {got}"
      pure true
    else
      IO.println s!"FAIL  {label}: 得到 {got}，預期 {expected}"
      pure false
  | .error e =>
    IO.println s!"FAIL  {label}: 錯誤 {e}"
    pure false


/-- 把換行換成可見的 \\n，方便比對。 -/
def escOut (s : String) : String := s.replace "\n" "\\n"

def tHelloIO (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `helloIO
  pure (escOut out)

def tCountIO (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `countIO #[.nat 3]
  pure (escOut out)

def tMainIO (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `mainIO
  pure (escOut out)

def tNatRepr (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `Nat.reprFast #[.nat 12345]
  showVal r

def tStringPush (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `String.push #[.str "ab", .nat 99]
  showVal r

/-- 往返測試：收集 → 編碼 → 解碼，回傳解碼後的程式表。 -/
def decodedProg (env : Environment) (entry : Name) : M Prog := do
  let decls ← match reachable (IR.findEnvDecl env) entry with
    | .ok ds => pure ds
    | .error e => throw e
  let text ← match encodeProgram entry decls with
    | .ok t => pure t
    | .error e => throw e
  let (_, ds) ← match decodeProgram text with
    | .ok r => pure r
    | .error e => throw e
  let table : Std.HashMap Name IR.Decl := ds.foldl (fun m d => m.insert d.name d) {}
  pure (fun n => table[n]?)

/-- v0.3：乘積型別的序列化往返。 -/
def tRTPair (env : Environment) : M String := do
  let p ← decodedProg env `pairSum
  let x ← callFn (IR.findEnvDecl env) `mkPair #[.nat 5]
  let r ← callFn p `pairSum #[x]
  decVal x
  let rn ← natOf r
  pure (if rn == pairSum (mkPair 5) then "match" else "mismatch")

/-- v0.3：Option 的序列化往返。 -/
def tRTOption (env : Environment) : M String := do
  let p ← decodedProg env `maybeGet
  let o ← callFn (IR.findEnvDecl env) `maybeSome #[.nat 5]
  let r ← callFn p `maybeGet #[o]
  decVal o
  let rn ← natOf r
  pure (if rn == maybeGet (some 5) then "match" else "mismatch")

def tRTMainIO (env : Environment) : M String := do
  let p ← decodedProg env `mainIO
  let out ← runIO p `mainIO
  pure (escOut out)

def tRTHeadOr (env : Environment) : M String := do
  let p ← decodedProg env `headOr
  let l ← mkListM [5, 6]
  let r ← callFn p `headOr #[l]
  showVal r

def tRTUseClosure (env : Environment) : M String := do
  let p ← decodedProg env `useClosure
  let r ← callFn p `useClosure #[.nat 10]
  showVal r

def tRTAddOne (env : Environment) : M String := do
  let p ← decodedProg env `addOne
  let l ← mkListM [1, 2, 3]
  let r ← callFn p `addOne #[l]
  let xs ← listOf r
  pure s!"{xs}"

def tRejectBad : M String :=
  match decodeProgram "(foo bar)" with
  | .error _ => pure "rejected"
  | .ok _ => pure "accepted"


def tPtSum (env : Environment) : M String := do
  let pt ← callFn (IR.findEnvDecl env) `mkPt #[.nat 5]
  let r ← callFn (IR.findEnvDecl env) `ptSum #[pt]
  showVal r

/-- 共享的 Pt：bumpY 必須複製，原物件的 y 不變。 -/
def tBumpShared (env : Environment) : M String := do
  let pt ← callFn (IR.findEnvDecl env) `mkPt #[.nat 1]
  incVal pt
  let q ← callFn (IR.findEnvDecl env) `bumpY #[pt]
  let orig ← callFn (IR.findEnvDecl env) `ptSum #[pt]
  let new ← callFn (IR.findEnvDecl env) `ptSum #[q]
  pure s!"{← showVal orig} {← showVal new}"

/-- 獨占的 Pt：bumpY 應該原地修改 sset。 -/
def tBumpInPlace (env : Environment) : M String := do
  let pt ← callFn (IR.findEnvDecl env) `mkPt #[.nat 1]
  let addr := addrOf pt
  let q ← callFn (IR.findEnvDecl env) `bumpY #[pt]
  let r ← callFn (IR.findEnvDecl env) `ptSum #[q]
  pure s!"{← showVal r} inplace={addrOf q == addr}"

def tWrap8 (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `wrap8 #[.nat 10]
  showVal r

def tMixU64 (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `mixU64 #[.nat 12, .nat 5]
  showVal r

def tMixU64Big (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `mixU64 #[.nat (2 ^ 63), .nat 2]
  showVal r

def tRTPt (env : Environment) : M String := do
  let p ← decodedProg env `ptSum
  let pt ← callFn (IR.findEnvDecl env) `mkPt #[.nat 5]
  let r ← callFn p `ptSum #[pt]
  showVal r

def tEcho (env : Environment) : M String := do
  modify fun h => { h with input := "line1\nline2\n".toList }
  let out ← runIO (IR.findEnvDecl env) `echoIO
  pure (escOut out)

def tErr (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `errIO
  let h ← get
  pure s!"[{escOut out}] [{escOut h.errOutput}]"


def tFmath (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `fmath #[.float 3.0, .float 4.0]
  showVal r

def tFstr (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `fstr #[.float 2.5]
  showVal r

def tFcmp (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `fcmp #[.float 1.0, .float 2.0]
  let r2 ← callFn (IR.findEnvDecl env) `fcmp #[.float 3.0, .float 2.0]
  pure s!"{← showVal r} {← showVal r2}"

def tFneg (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `fneg #[.float 3.5]
  showVal r

def tFfloor (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `ffloor #[.float 2.7]
  showVal r

def tFtoU (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `ftoU #[.float 9.9]
  showVal r

def tFofNat (env : Environment) : M String := do
  let r ← callFn (IR.findEnvDecl env) `fofNat #[.nat 7]
  showVal r

def tRTFloat (env : Environment) : M String := do
  let p ← decodedProg env `fmath
  let r ← callFn p `fmath #[.float 3.0, .float 4.0]
  showVal r

def tShowF (env : Environment) : M String := do
  let out ← runIO (IR.findEnvDecl env) `showF
  pure (escOut out)

/-- 失敗的 IO 動作：錯誤訊息應該來自 IO.Error.toString。 -/
def tFailIO (env : Environment) : M String := do
  try
    let out ← runIO (IR.findEnvDecl env) `failIO
    pure out
  catch e =>
    pure e


#eval show CoreM Unit from do
  let env ← getEnv
  let cases : List (String × M String × String) := [
    ("sumList [1,2,3]",        tSumList env,        "6 heap=0"),
    ("sumListAcc 10 [1,2,3]",  tSumListAcc env,     "16 heap=0"),
    ("headOr []",              tHeadOrEmpty env,    "100"),
    ("headOr [5,6]",           tHeadOrTwo env,      "105"),
    ("addOne 獨占（原地）",      tAddOneInPlace env,  "[2, 3, 4] inplace=true heap=3"),
    ("addOne 共享（複製）",      tAddOneShared env,   "[2, 3, 4] orig=[1, 2, 3] copied=true"),
    ("useClosure 10",          tClosure env,        "21 heap=0"),
    ("buildArr 獨占（原地）",    tBuildArrInPlace env, "#[2, 1, 0] inplace=true heap=1"),
    ("buildArr 共享（複製）",    tBuildArrShared env, "#[2, 1, 0] orig=#[] copied=true"),
    ("arrLen（借用）",           tArrLen env,         "3 heap=0"),
    ("greet（字串 extern）",     tGreet env,          "\"hello, world\""),
    ("strLen（字串 extern）",    tStrLen env,         "5"),
    ("sumTo 10",               tSumTo env,          "55"),
    ("subSat（Nat.decLt/sub）", tSubSat env,         "0 7"),
    ("mulTwo（Nat.mul）",        tMulTwo env,         "42"),
    ("Nat.reprFast",           tNatRepr env,        "\"12345\""),
    ("String.push",            tStringPush env,     "\"abc\""),
    ("helloIO（IO.println）",    tHelloIO env,        "hello\\n"),
    ("countIO 3（字串拼接）",     tCountIO env,        "n = 3\\ndone\\n"),
    ("mainIO（多個 IO 串接）",    tMainIO env,         "hello\\nn = 3\\ndone\\nsum = 6\\n"),
    ("RT mainIO（序列化往返）",  tRTMainIO env,       "hello\\nn = 3\\ndone\\nsum = 6\\n"),
    ("RT headOr（join point）",  tRTHeadOr env,       "105"),
    ("RT useClosure（閉包）",    tRTUseClosure env,   "21"),
    ("RT addOne（case/reuse）",  tRTAddOne env,       "[2, 3, 4]"),
    ("拒絕損壞的 .ir 檔",        tRejectBad,          "rejected"),
    ("ptSum（純量欄位 sproj）",    tPtSum env,          "17"),
    ("bumpY 共享（sset 複製）",    tBumpShared env,     "9 10"),
    ("bumpY 獨占（sset 原地）",    tBumpInPlace env,    "10 inplace=true"),
    ("wrap8（UInt8 模運算）",      tWrap8 env,          "4"),
    ("mixU64（UInt64 位元運算）",  tMixU64 env,         "61"),
    ("mixU64 溢位截斷",            tMixU64Big env,      "1152921504606846976"),
    ("RT ptSum（往返含純量）",     tRTPt env,           "17"),
    ("echoIO（IO.getStdin）",      tEcho env,           "got: line1\\n"),
    ("errIO（IO.getStderr）",      tErr env,            "[] [oops\\n]"),
    ("fmath（Float 算術）",        tFmath env,          toString ((3.0 + 4.0) * 2.0 - Float.sqrt 3.0)),
    ("fstr（Float.toString）",     tFstr env,           "\"" ++ toString (2.5 : Float) ++ "\""),
    ("fcmp（Float 比較）",         tFcmp env,           "1 0"),
    ("fneg（Float 取負）",         tFneg env,           toString (-3.5 : Float)),
    ("ffloor（Float.floor）",      tFfloor env,         toString (Float.floor 2.7)),
    ("ftoU（Float → UInt64）",     tFtoU env,           "9"),
    ("fofNat（Nat → Float）",      tFofNat env,         toString (Float.ofNat 7)),
    ("RT fmath（Float 往返）",     tRTFloat env,        toString ((3.0 + 4.0) * 2.0 - Float.sqrt 3.0)),
    ("showF（IO 輸出 Float）",     tShowF env,          toString ((3.0 + 4.0) * 2.0 - Float.sqrt 3.0) ++ "\\n"),
    ("failIO（IO.Error 內容）",    tFailIO env,         "failIO 以錯誤結束: boom"),
    ("步數上限（v0.2）",           tStepLimit env,      "limited"),
    ("堆積上限（v0.2）",           tHeapLimit,          "limited"),
    ("執行軌跡（v0.2）",           tTrace env,          "traced=true steps=true"),
    ("DeclInfo 往返（v0.2）",      tDeclInfo,           "7 9"),
    ("差分 pairSum（v0.3）",        tDiffPair env,       "match"),
    ("差分 pairSwap（v0.3）",       tDiffSwap env,       "match"),
    ("差分 Option（v0.3）",         tDiffOption env,     "match"),
    ("差分 Except（v0.3）",         tDiffEither env,     "match"),
    ("差分 Small（v0.3）",          tDiffSmall env,      "match"),
    ("差分 UInt32 乘積（v0.3）",     tDiffU32Pair env,    "match"),
    ("RT pairSum（v0.3）",          tRTPair env,         "match"),
    ("RT Option（v0.3）",           tRTOption env,       "match"),
    ("Int 算術（v0.4）",            tIntCalc env,        "match"),
    ("Int 比較/字串/轉換（v0.4）",   tIntMisc env,        "match"),
    ("Float32（v0.4）",             tFloat32 env,        "match"),
    ("ByteArray（v0.4）",           tByteArray env,      "match"),
    ("Array 操作（v0.4）",          tArrayOps env,       "match"),
    ("輸出保序（v0.5）",            tInterleave env,     "out:a err:b out:c"),
    ("環境變數（v0.5）",            tEnv env,            "V none"),
    ("虛擬檔案讀寫（v0.5）",        tFiles env,          "old hello"),
    ("檔案不存在錯誤（v0.5）",      tMissingFile env,    "missing"),
    ("命令列參數（v0.5）",          tArgs env,           "alpha,beta"),
    ("檔案 Handle（v0.5）",         tHandle env,         "line1\\nlin"),
    ("Handle 截斷（v0.5）",         tTruncate env,       "abc"),
    ("離開碼（v0.5）",              tExitCode env,       "exit3"),
    ("深尾遞迴（v0.6）",            tDeepTail env,       "200000"),
    ("深非尾遞迴（v0.6）",          tDeepNonTail env,    "50005000"),
    ("堆積統計（v0.6）",            tStats env,          "stats-ok")
  ]
  let mut passed := 0
  for (label, t, expected) in cases do
    if ← runCase label t expected then
      passed := passed + 1
  IO.println s!"\n{passed}/{cases.length} 通過"
