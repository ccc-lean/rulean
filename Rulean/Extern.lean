import Rulean.Heap

open Lean

namespace Rulean

def boolVal (b : Bool) : Value := .nat (if b then 1 else 0)

/-- 建立 `EStateM.Result.ok v w`（tag 0）。 -/
def ioOk (v w : Value) : M Value :=
  allocObj (.ctor 0 `EStateM.Result.ok #[v, w])

/-- 建立 `EST.Out.error err`（tag 1）。 -/
private def ioErr (err w : Value) : M Value :=
  allocObj (.ctor 1 `EST.Out.error #[err, w])

/-- 建立 `IO.Error.userError msg` 的錯誤結果。 -/
private def ioUserError (msg : String) (w : Value) : M Value := do
  let e ← allocObj (.ctor 0 `IO.Error.userError #[.str msg])
  ioErr e w

/-- 建立 `IO.FS.Stream`。欄位順序：flush, read, write, getLine, putStr, isTty。 -/
private def mkStream (putStr getLine : Value) : M Value :=
  allocObj (.ctor 0 `IO.FS.Stream.mk #[.nat 0, .nat 0, .nat 0, getLine, putStr, .nat 0])

private def natPair (args : Array Value) : M (Nat × Nat) :=
  match (args[0]? : Option Value), (args[1]? : Option Value) with
  | some (.nat a), some (.nat b) => pure (a, b)
  | _, _ => throw "參數型別錯誤：需要兩個 Nat"

private def natOp (f : Nat → Nat → Value) (args : Array Value) : M Value := do
  let (a, b) ← natPair args
  pure (f a b)

private def strArg (args : Array Value) (i : Nat) (who : String) : M String :=
  match (args[i]? : Option Value) with
  | some (.str s) => pure s
  | _ => throw s!"{who}: 參數型別錯誤（需要字串）"

private def natArg (args : Array Value) (i : Nat) (who : String) : M Nat :=
  match (args[i]? : Option Value) with
  | some (.nat n) => pure n
  | _ => throw s!"{who}: 參數型別錯誤（需要 Nat）"

private def intArg (args : Array Value) (i : Nat) (who : String) : M Int :=
  match (args[i]? : Option Value) with
  | some (.int n) => pure n
  | some (.nat n) => pure (Int.ofNat n)
  | _ => throw s!"{who}: 參數型別錯誤（需要 Int）"

private def intOp (f : Int → Int → Int) (args : Array Value) : M Value := do
  let a ← intArg args 0 "Int"
  let b ← intArg args 1 "Int"
  pure (.int (f a b))

private def intCmp (f : Int → Int → Bool) (args : Array Value) : M Value := do
  let a ← intArg args 0 "Int"
  let b ← intArg args 1 "Int"
  pure (boolVal (f a b))

private def float32Arg (args : Array Value) (i : Nat) (who : String) : M Float32 :=
  match (args[i]? : Option Value) with
  | some (.float32 f) => pure f
  | _ => throw s!"{who}: 參數型別錯誤（需要 Float32）"

private def float32Bin (f : Float32 → Float32 → Float32) : Array Value → M Value := fun args => do
  let a ← float32Arg args 0 "Float32"
  let b ← float32Arg args 1 "Float32"
  pure (.float32 (f a b))

private def float32Un (f : Float32 → Float32) : Array Value → M Value := fun args => do
  let a ← float32Arg args 0 "Float32"
  pure (.float32 (f a))

private def float32Cmp (f : Float32 → Float32 → Bool) : Array Value → M Value := fun args => do
  let a ← float32Arg args 0 "Float32"
  let b ← float32Arg args 1 "Float32"
  pure (boolVal (f a b))

private def bytesArg (args : Array Value) (i : Nat) (who : String) : M ByteArray :=
  match (args[i]? : Option Value) with
  | some (.bytes b) => pure b
  | _ => throw s!"{who}: 參數型別錯誤（需要 ByteArray）"

private def arrGet (args : Array Value) : M Value := do
  let some a := (args[1]? : Option Value) | throw "Array.get!: 缺少陣列參數"
  let i ← natArg args 2 "Array.get!"
  match ← kindOf a "Array.get!" with
  | .arr es => match es[i]? with
    | some v => pure v
    | none => throw s!"Array.get!: 索引 {i} 越界"
  | _ => throw "Array.get!: 不是陣列"

private def arrSet (args : Array Value) : M Value := do
  let some a := (args[1]? : Option Value) | throw "Array.set!: 缺少陣列參數"
  let i ← natArg args 2 "Array.set!"
  let v := args.getD 3 .irrelevant
  match a with
  | .ptr addr => do
    let o ← getObj addr
    match o.kind with
    | .arr es =>
      if o.rc == 1 then
        putObj addr { o with kind := .arr (es.set! i v) }
        pure a
      else
        for e in es do incVal e
        incVal v
        decVal a
        allocObj (.arr (es.set! i v))
    | _ => throw "Array.set!: 不是陣列"
  | _ => throw "Array.set!: 參數型別錯誤"

/-- Array.append 的 `_redArg` 版本：左邊被消耗、右邊是借用。 -/
private def arrAppend (args : Array Value) : M Value := do
  let some a := (args[0]? : Option Value) | throw "Array.append: 缺少左陣列"
  let some b := (args[1]? : Option Value) | throw "Array.append: 缺少右陣列"
  let ea ← match ← kindOf a "Array.append" with
    | .arr es => pure es
    | _ => throw "Array.append: 左邊不是陣列"
  let eb ← match ← kindOf b "Array.append" with
    | .arr es => pure es
    | _ => throw "Array.append: 右邊不是陣列"
  for e in ea ++ eb do incVal e
  decVal a
  allocObj (.arr (ea ++ eb))

/-- Array.extract 的 `_redArg` 版本：來源是借用。 -/
private def arrExtract (args : Array Value) : M Value := do
  let some a := (args[0]? : Option Value) | throw "Array.extract: 缺少陣列"
  let i ← natArg args 1 "Array.extract"
  let j ← natArg args 2 "Array.extract"
  let es ← match ← kindOf a "Array.extract" with
    | .arr es => pure es
    | _ => throw "Array.extract: 不是陣列"
  let out := es.extract i j
  for e in out do incVal e
  allocObj (.arr out)

/-- ByteArray.mk：把 boxed UInt8 的 Array 轉成 ByteArray（消耗陣列）。 -/
private def bytesMk (args : Array Value) : M Value := do
  let some a := (args[0]? : Option Value) | throw "ByteArray.mk: 缺少陣列"
  let es ← match ← kindOf a "ByteArray.mk" with
    | .arr es => pure es
    | _ => throw "ByteArray.mk: 不是陣列"
  let data := es.map fun v => match v with
    | .nat n => UInt8.ofNat n
    | _ => 0
  decVal a
  pure (.bytes (ByteArray.mk data))

/-- 可擴充的外部函式登錄項目。 -/
structure Entry where
  name : String
  impl : Array Value → M Value

private def lookupEntry (entries : Array Entry) (s : String) : Option (Array Value → M Value) :=
  entries.findSome? fun e => if e.name == s then some e.impl else none

/-- 建立 `List String` 的堆積表示。 -/
private partial def listOfStrings : List String → M Value
  | [] => pure (.nat 0)
  | s :: rest => do
    let tail ← listOfStrings rest
    allocObj (.ctor 1 `List.cons #[.str s, tail])

/-- 在字串的 `pos` 位置寫入 `s`，必要時覆蓋後方的內容。 -/
private def writeAt (content : String) (pos : Nat) (s : String) : String :=
  let n := content.length
  let pos := min pos n
  let before := (content.take pos).toString
  let afterStart := pos + s.length
  let after := if afterStart >= n then "" else (content.drop afterStart).toString
  before ++ s ++ after

/-- 從字串的 `pos` 位置讀取最多 `count` 個字元。 -/
private def readAt (content : String) (pos : Nat) (count : Nat) : String :=
  if count == 0 then ""
  else
    let pos := min pos content.length
    let rest := (content.drop pos).toString
    (rest.take count).toString

/-- 從 `pos` 讀到下一行（含換行）；沒有換行時讀到結尾。 -/
private def lineAt (content : String) (pos : Nat) : String :=
  let pos := min pos content.length
  let rest := (content.drop pos).toString
  match rest.splitOn "\n" with
  | a :: _ :: _ => a ++ "\n"
  | _ => rest

/-- 把 handle 值轉成虛擬 handle 狀態。 -/
private def handleOf (v : Value) : M VHandle := do
  match ← kindOf v "IO.FS.Handle" with
  | .ctor _ _ fs =>
    match fs.getD 0 .irrelevant with
    | .nat fd =>
      match (← get).handles.find? fd with
      | some h => pure h
      | none => throw s!"無效的檔案 handle: {fd}"
    | _ => throw "IO.FS.Handle: handle 格式錯誤"
  | _ => throw "IO.FS.Handle: 不是 handle"

/-- 寫入 handle，更新檔案內容與目前位置。 -/
private def handleWrite (vh : VHandle) (s : String) : M Unit := do
  let h ← get
  let content := h.files.findD vh.path ""
  let content' := writeAt content vh.pos s
  let vh' := { vh with pos := vh.pos + s.length }
  set { h with files := h.files.insert vh.path content',
               handles := h.handles.insert vh.fd vh' }


/-- v0.4 新增的外部函式；獨立成 registry，方便之後繼續擴充。 -/
private def registry : Array Entry := #[
  ⟨"Int.add", intOp (· + ·)⟩,
  ⟨"Int.sub", intOp (· - ·)⟩,
  ⟨"Int.mul", intOp (· * ·)⟩,
  ⟨"Int.neg", fun args => do pure (.int (-(← intArg args 0 "Int.neg")))⟩,
  ⟨"Int.natAbs", fun args => do pure (.nat (← intArg args 0 "Int.natAbs").natAbs)⟩,
  ⟨"Int.toNat", fun args => do pure (.nat (← intArg args 0 "Int.toNat").toNat)⟩,
  ⟨"Int.ofNat", fun args => do pure (.int (Int.ofNat (← natArg args 0 "Int.ofNat")))⟩,
  ⟨"Int.repr", fun args => do pure (.str (toString (← intArg args 0 "Int.repr")))⟩,
  ⟨"Int.decEq", intCmp (· == ·)⟩,
  ⟨"Int.decLt", intCmp (· < ·)⟩,
  ⟨"Int.decLe", intCmp (· ≤ ·)⟩,
  ⟨"Float32.add", float32Bin (· + ·)⟩,
  ⟨"Float32.sub", float32Bin (· - ·)⟩,
  ⟨"Float32.mul", float32Bin (· * ·)⟩,
  ⟨"Float32.div", float32Bin (· / ·)⟩,
  ⟨"Float32.neg", float32Un (fun x => -x)⟩,
  ⟨"Float32.sqrt", float32Un Float32.sqrt⟩,
  ⟨"Float32.floor", float32Un Float32.floor⟩,
  ⟨"Float32.ceil", float32Un Float32.ceil⟩,
  ⟨"Float32.exp", float32Un Float32.exp⟩,
  ⟨"Float32.log", float32Un Float32.log⟩,
  ⟨"Float32.sin", float32Un Float32.sin⟩,
  ⟨"Float32.cos", float32Un Float32.cos⟩,
  ⟨"Float32.decLt", float32Cmp (fun a b => decide (a < b))⟩,
  ⟨"Float32.decLe", float32Cmp (fun a b => decide (a ≤ b))⟩,
  ⟨"Float32.beq", float32Cmp (· == ·)⟩,
  ⟨"Float32.ofNat", fun args => do pure (.float32 (Float32.ofNat (← natArg args 0 "Float32.ofNat")))⟩,
  ⟨"Float32.ofScientific", fun args => do
      let m ← natArg args 0 "Float32.ofScientific"
      let sign ← natArg args 1 "Float32.ofScientific"
      let e ← natArg args 2 "Float32.ofScientific"
      pure (.float32 (Float32.ofScientific m (sign != 0) e))⟩,
  ⟨"Float32.toString", fun args => do pure (.str (Float32.toString (← float32Arg args 0 "Float32.toString")))⟩,
  ⟨"Float32.toUInt64", fun args => do pure (.nat (← float32Arg args 0 "Float32.toUInt64").toUInt64.toNat)⟩,
  ⟨"ByteArray.mk", bytesMk⟩,
  ⟨"ByteArray.size", fun args => do pure (.nat (← bytesArg args 0 "ByteArray.size").size)⟩,
  ⟨"ByteArray.get!", fun args => do
      let b ← bytesArg args 0 "ByteArray.get!"
      let i ← natArg args 1 "ByteArray.get!"
      pure (.nat (b.get! i).toNat)⟩,
  ⟨"ByteArray.set!", fun args => do
      let b ← bytesArg args 0 "ByteArray.set!"
      let i ← natArg args 1 "ByteArray.set!"
      let v ← natArg args 2 "ByteArray.set!"
      pure (.bytes (b.set! i (UInt8.ofNat v)))⟩,
  ⟨"ByteArray.push", fun args => do
      let b ← bytesArg args 0 "ByteArray.push"
      let v ← natArg args 1 "ByteArray.push"
      pure (.bytes (b.push (UInt8.ofNat v)))⟩,
  ⟨"ByteArray.emptyWithCapacity", fun _ => pure (.bytes .empty)⟩,
  ⟨"ByteArray.append", fun args => do
      let a ← bytesArg args 0 "ByteArray.append"
      let b ← bytesArg args 1 "ByteArray.append"
      pure (.bytes (a ++ b))⟩,
  ⟨"ByteArray.copySlice", fun args => do
      let src ← bytesArg args 0 "ByteArray.copySlice"
      let srcOff ← natArg args 1 "ByteArray.copySlice"
      let dest ← bytesArg args 2 "ByteArray.copySlice"
      let destOff ← natArg args 3 "ByteArray.copySlice"
      let len ← natArg args 4 "ByteArray.copySlice"
      let s0 := min srcOff src.size
      let s1 := min (srcOff + len) src.size
      let d0 := min destOff dest.size
      let d1 := min (destOff + len) dest.size
      pure (.bytes ((dest.extract 0 d0) ++ (src.extract s0 s1) ++ (dest.extract d1 dest.size)))⟩,
  ⟨"ByteArray.validateUTF8", fun args => do
      let b ← bytesArg args 0 "ByteArray.validateUTF8"
      pure (boolVal (String.fromUTF8? b).isSome)⟩,
  ⟨"String.ofByteArray", fun args => do
      let b ← bytesArg args 0 "String.ofByteArray"
      pure (.str ((String.fromUTF8? b).getD ""))⟩,
  ⟨"IO.getEnv", fun args => do
      let key ← strArg args 0 "IO.getEnv"
      let h ← get
      match h.env.find? (fun p => p.1 == key) with
      | some (_, v) => allocObj (.ctor 1 `Option.some #[.str v])
      | none => pure (.nat 0)⟩,
  ⟨"IO.FS.readFile", fun args => do
      let path ← strArg args 0 "IO.FS.readFile"
      let w := args.getD 1 .irrelevant
      let h ← get
      match h.files.find? path with
      | some content => ioOk (.str content) w
      | none => ioUserError s!"no such file or directory: {path}" w⟩,
  ⟨"IO.FS.writeFile", fun args => do
      let path ← strArg args 0 "IO.FS.writeFile"
      let content ← strArg args 1 "IO.FS.writeFile"
      let w := args.getD 2 .irrelevant
      modify fun h => { h with files := h.files.insert path content }
      ioOk (.nat 0) w⟩,
  ⟨"IO.Process.exit", fun args => do
      let code ← natArg args 1 "IO.Process.exit"
      throw s!"[離開] {code}"⟩,
  ⟨"IO.getArgs", fun args => do
      let w := args.getD 0 .irrelevant
      let xs ← listOfStrings (← get).args
      ioOk xs w⟩,
  ⟨"IO.FS.readBinFile", fun args => do
      let path ← strArg args 0 "IO.FS.readBinFile"
      let w := args.getD 1 .irrelevant
      match (← get).files.find? path with
      | some content => ioOk (.bytes content.toUTF8) w
      | none => ioUserError s!"no such file or directory: {path}" w⟩,
  ⟨"IO.FS.writeBinFile", fun args => do
      let path ← strArg args 0 "IO.FS.writeBinFile"
      let bytes ← bytesArg args 1 "IO.FS.writeBinFile"
      let w := args.getD 2 .irrelevant
      match String.fromUTF8? bytes with
      | some content =>
        modify fun h => { h with files := h.files.insert path content }
        ioOk (.nat 0) w
      | none => ioUserError "invalid UTF-8" w⟩,
  ⟨"IO.FS.Handle.mk", fun args => do
      let path ← strArg args 0 "IO.FS.Handle.mk"
      let mode ← natArg args 1 "IO.FS.Handle.mk"
      let w := args.getD 2 .irrelevant
      let h ← get
      if mode == 0 && !h.files.contains path then
        ioUserError s!"no such file or directory: {path}" w
      else
        let files := if mode == 0 then h.files else h.files.insert path ""
        let fd := h.nextHandle
        let vh : VHandle := { fd, path, mode, pos := 0 }
        set { h with files, handles := h.handles.insert fd vh, nextHandle := fd + 1 }
        let hv ← allocObj (.ctor 0 `IO.FS.Handle.mk #[.nat fd, .str path])
        ioOk hv w⟩,
  ⟨"IO.FS.Handle.putStr", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let s ← strArg args 1 "IO.FS.Handle.putStr"
      let w := args.getD 2 .irrelevant
      handleWrite vh s
      ioOk (.nat 0) w⟩,
  ⟨"IO.FS.Handle.write", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let bytes ← bytesArg args 1 "IO.FS.Handle.write"
      let w := args.getD 2 .irrelevant
      match String.fromUTF8? bytes with
      | some s =>
        handleWrite vh s
        ioOk (.nat 0) w
      | none => ioUserError "invalid UTF-8" w⟩,
  ⟨"IO.FS.Handle.getLine", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let w := args.getD 1 .irrelevant
      let h ← get
      let content := h.files.findD vh.path ""
      let line := lineAt content vh.pos
      let vh' := { vh with pos := vh.pos + line.length }
      set { h with handles := h.handles.insert vh.fd vh' }
      ioOk (.str line) w⟩,
  ⟨"IO.FS.Handle.read", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let count ← natArg args 1 "IO.FS.Handle.read"
      let w := args.getD 2 .irrelevant
      let h ← get
      let content := h.files.findD vh.path ""
      let s := readAt content vh.pos count
      let vh' := { vh with pos := vh.pos + s.length }
      set { h with handles := h.handles.insert vh.fd vh' }
      ioOk (.bytes s.toUTF8) w⟩,
  ⟨"IO.FS.Handle.flush", fun args => do
      ioOk (.nat 0) (args.getD 1 .irrelevant)⟩,
  ⟨"IO.FS.Handle.rewind", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let w := args.getD 1 .irrelevant
      modify fun h => { h with handles := h.handles.insert vh.fd { vh with pos := 0 } }
      ioOk (.nat 0) w⟩,
  ⟨"IO.FS.Handle.truncate", fun args => do
      let vh ← handleOf (args.getD 0 .irrelevant)
      let w := args.getD 1 .irrelevant
      let h ← get
      let content := h.files.findD vh.path ""
      let content' := (content.take vh.pos).toString
      set { h with files := h.files.insert vh.path content' }
      ioOk (.nat 0) w⟩,
  ⟨"IO.FS.Handle.isTty", fun _ => pure (.nat 0)⟩,
  ⟨"Array.get!", arrGet⟩,
  ⟨"Array.getInternalBorrowed", arrGet⟩,
  ⟨"Array.getInternal", arrGet⟩,
  ⟨"Array.set!", arrSet⟩,
  ⟨"Array.append._redArg", arrAppend⟩,
  ⟨"Array.extract._redArg", arrExtract⟩
]

/-- Array.push ◾ a v：獨占時原地修改，共享時複製（與 Lean 的 lean_array_push 相同語意）。 -/
private def arrPush (args : Array Value) : M Value := do
  let some a := (args[1]? : Option Value) | throw "Array.push: 缺少陣列參數"
  let v := args.getD 2 .irrelevant
  match a with
  | .ptr addr => do
    let o ← getObj addr
    match o.kind with
    | .arr es =>
      if o.rc == 1 then
        putObj addr { o with kind := .arr (es.push v) }
        pure a
      else
        -- 複製後，新陣列也持有其中元素，所以要增加它們的引用計數
        for e in es do
          incVal e
        decVal a
        allocObj (.arr (es.push v))
    | _ => throw "Array.push: 不是陣列"
  | _ => throw "Array.push: 參數型別錯誤"

/-- 寫入標準輸出 / 標準錯誤（累積在堆積狀態中，並記錄輸出順序）。
    `streamOutput` 開啟時同步寫到真正的 stdout/stderr。 -/
private def emitOutput (s : String) : M Unit := do
  if (← get).streamOutput then liftM (IO.print s)
  modify fun h => { h with output := h.output ++ s, events := h.events ++ [(true, s)] }

private def emitErr (s : String) : M Unit := do
  if (← get).streamOutput then liftM (IO.eprint s)
  modify fun h => { h with errOutput := h.errOutput ++ s, events := h.events ++ [(false, s)] }

/-- 把字元列表切成第一行（含換行）與其餘部分。 -/
private def splitLine (cs : List Char) : String × List Char :=
  let rec go (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | c :: rest =>
      if c == '\n' then ((c :: acc).reverse, rest)
      else go (c :: acc) rest
  let (l, r) := go [] cs
  (String.ofList l, r)

/-- 從標準輸入讀一行；輸入結束時回傳空字串。
    若解譯器沒有預先緩衝輸入，就即時向真正的 stdin 讀取。 -/
private def readLine : M String := do
  let h ← get
  if h.input.isEmpty then
    liftM ((← IO.getStdin).getLine)
  else
    let (line, rest) := splitLine h.input
    set { h with input := rest }
    pure line

/-- 無號整數型別的寬度與運算名稱，例如 "UInt32.add" → (32, "add")。 -/
private def uintInfo? (s : String) : Option (Nat × String) :=
  [("UInt8.", 8), ("UInt16.", 16), ("UInt32.", 32), ("UInt64.", 64), ("USize.", 64)].findSome?
    fun (p, w) => if s.startsWith p then some (w, (s.drop p.length).toString) else none

/-- 無號整數運算。值一律以 Nat 表示，結果對 2^w 取模，與固定寬度的語意一致。 -/
private def uintOp (w : Nat) (op : String) : Option (Array Value → M Value) :=
  let m := 2 ^ w
  let bin (f : Nat → Nat → Nat) : Array Value → M Value := fun args => do
    let (a, b) ← natPair args
    pure (.nat (f a b % m))
  let cmp (f : Nat → Nat → Bool) : Array Value → M Value := fun args => do
    let (a, b) ← natPair args
    pure (boolVal (f a b))
  let conv (target : Nat) : Array Value → M Value := fun args => do
    let a ← natArg args 0 op
    pure (.nat (a % (2 ^ target)))
  match op with
  | "add" => some (bin (· + ·))
  | "sub" => some (bin fun a b => a + (m - b % m))
  | "mul" => some (bin (· * ·))
  | "div" => some (bin fun a b => if b == 0 then 0 else a / b)
  | "mod" => some (bin fun a b => if b == 0 then a else a % b)
  | "land" => some (bin (· &&& ·))
  | "lor" => some (bin (· ||| ·))
  | "xor" => some (bin (· ^^^ ·))
  | "shiftLeft" => some (bin fun a b => a <<< (b % w))
  | "shiftRight" => some (bin fun a b => a >>> (b % w))
  | "decEq" => some (cmp (· == ·))
  | "decLt" => some (cmp (· < ·))
  | "decLe" => some (cmp (· ≤ ·))
  | "ofNat" => some fun args => do
      let a ← natArg args 0 op
      pure (.nat (a % m))
  | "toNat" => some fun args => do
      let a ← natArg args 0 op
      pure (.nat a)
  | "toUInt8" => some (conv 8)
  | "toUInt16" => some (conv 16)
  | "toUInt32" => some (conv 32)
  | "toUInt64" => some (conv 64)
  | "toUSize" => some (conv 64)
  | _ => none


/-- 取得 Float 參數。 -/
private def floatArg (args : Array Value) (i : Nat) (who : String) : M Float :=
  match (args[i]? : Option Value) with
  | some (.float f) => pure f
  | _ => throw s!"{who}: 參數型別錯誤（需要 Float）"

/-- 二元 Float 運算：直接呼叫 Lean 原生的 Float 函式（即真正的 runtime 實作）。 -/
private def floatBin (f : Float → Float → Float) : Array Value → M Value := fun args => do
  let a ← floatArg args 0 "Float"
  let b ← floatArg args 1 "Float"
  pure (.float (f a b))

private def floatUn (f : Float → Float) : Array Value → M Value := fun args => do
  let a ← floatArg args 0 "Float"
  pure (.float (f a))

private def floatCmp (f : Float → Float → Bool) : Array Value → M Value := fun args => do
  let a ← floatArg args 0 "Float"
  let b ← floatArg args 1 "Float"
  pure (boolVal (f a b))

/-- 把 IO.Error 的堆積物件轉成可讀的字串。userError 顯示訊息本身，其餘顯示建構子與欄位。 -/
private def showField : Value → String
  | .str s => s
  | .nat n => toString n
  | .float f => toString f
  | _ => "_"

private def renderIOError (v : Value) : M String := do
  match ← kindOf v "IO.Error" with
  | .ctor _ name fs =>
    if name == `IO.Error.userError then
      pure (showField (fs.getD 0 .irrelevant))
    else
      let label :=
        if name == `IO.Error.unexpectedEof then "unexpected end of file"
        else if name == `IO.Error.noFileOrDirectory then "no such file or directory"
        else if name == `IO.Error.permissionDenied then "permission denied"
        else if name == `IO.Error.resourceExhausted then "resource exhausted"
        else if name == `IO.Error.invalidArgument then "invalid argument"
        else if name == `IO.Error.inappropriateType then "inappropriate type"
        else if name == `IO.Error.noSuchThing then "no such thing"
        else name.toString
      let fields := fs.toList.map showField
      if fields.isEmpty then pure label
      else pure s!"{label}({String.intercalate ", " fields})"
  | _ => pure "未知的 IO 錯誤"

/-- 其餘外部函式的實作表。參數順序與 IR 宣告一致，包含 irrelevant 與世界狀態參數。 -/
private def externTable (s : String) : Option (Array Value → M Value) :=
  match s with
  -- Nat
  | "Nat.add"       => some (natOp fun a b => .nat (a + b))
  | "Nat.sub"       => some (natOp fun a b => .nat (a - b))
  | "Nat.mul"       => some (natOp fun a b => .nat (a * b))
  | "Nat.decEq"     => some (natOp fun a b => boolVal (a == b))
  | "Nat.decLt"     => some (natOp fun a b => boolVal (decide (a < b)))
  | "Nat.reprFast"  => some fun args => do
      let n ← natArg args 0 "Nat.reprFast"
      pure (.str (toString n))
  -- String
  | "String.append" => some fun args => do
      let a ← strArg args 0 "String.append"
      let b ← strArg args 1 "String.append"
      pure (.str (a ++ b))
  | "String.length" => some fun args => do
      let str ← strArg args 0 "String.length"
      pure (.nat str.length)
  | "String.push"   => some fun args => do
      let str ← strArg args 0 "String.push"
      let c ← natArg args 1 "String.push"
      pure (.str (str.push (Char.ofNat c)))
  -- Array
  | "Array.mkEmpty" => some fun _ => allocObj (.arr #[])
  | "Array.size"    => some fun args => do
      match (args[1]? : Option Value) with
      | some v =>
        match ← kindOf v "Array.size" with
        | .arr es => pure (.nat es.size)
        | _ => throw "Array.size: 不是陣列"
      | none => throw "Array.size: 缺少參數"
  | "Array.push"    => some arrPush
  -- IO：世界狀態參數不使用；stream 直接回傳（4.36 的呼叫端會自行投影）
  | "IO.getStdin"   => some fun _ => do
      let getLine ← allocObj (.clo `Rulean.stdinGetLine 1 #[])
      mkStream (.nat 0) getLine
  | "IO.getStdout"  => some fun _ => do
      let putStr ← allocObj (.clo `Rulean.stdoutPutStr 2 #[])
      mkStream putStr (.nat 0)
  | "IO.getStderr"  => some fun _ => do
      let putStr ← allocObj (.clo `Rulean.stderrPutStr 2 #[])
      mkStream putStr (.nat 0)
  | "Rulean.stdoutPutStr" => some fun args => do
      let str ← strArg args 0 "putStr"
      emitOutput str
      ioOk (.nat 0) (args.getD 1 .irrelevant)
  | "Rulean.stderrPutStr" => some fun args => do
      let str ← strArg args 0 "putStr"
      emitErr str
      ioOk (.nat 0) (args.getD 1 .irrelevant)
  | "Rulean.stdinGetLine" => some fun args => do
      let line ← readLine
      ioOk (.str line) (args.getD 0 .irrelevant)
  | "IO.Error.toString" => some fun args => do
      let e := args.getD 0 .irrelevant
      let text ← renderIOError e
      decVal e
      pure (.str text)
  -- Float
  | "Float.add"     => some (floatBin (· + ·))
  | "Float.sub"     => some (floatBin (· - ·))
  | "Float.mul"     => some (floatBin (· * ·))
  | "Float.div"     => some (floatBin (· / ·))
  | "Float.neg"     => some (floatUn (fun x => -x))
  | "Float.sqrt"    => some (floatUn Float.sqrt)
  | "Float.floor"   => some (floatUn Float.floor)
  | "Float.ceil"    => some (floatUn Float.ceil)
  | "Float.exp"     => some (floatUn Float.exp)
  | "Float.log"     => some (floatUn Float.log)
  | "Float.sin"     => some (floatUn Float.sin)
  | "Float.cos"     => some (floatUn Float.cos)
  | "Float.decLt"   => some (floatCmp (fun a b => decide (a < b)))
  | "Float.decLe"   => some (floatCmp (fun a b => decide (a ≤ b)))
  | "Float.beq"     => some (floatCmp (· == ·))
  | "Float.ofNat"   => some fun args => do
      let n ← natArg args 0 "Float.ofNat"
      pure (.float (Float.ofNat n))
  | "Float.ofScientific" => some fun args => do
      let m ← natArg args 0 "Float.ofScientific"
      let sign ← natArg args 1 "Float.ofScientific"
      let e ← natArg args 2 "Float.ofScientific"
      pure (.float (Float.ofScientific m (sign != 0) e))
  | "Float.toString" => some fun args => do
      let f ← floatArg args 0 "Float.toString"
      pure (.str (Float.toString f))
  | "Float.toUInt64" => some fun args => do
      let f ← floatArg args 0 "Float.toUInt64"
      pure (.nat f.toUInt64.toNat)
  | _ => none

/-- 外部函式的查找：先試無號整數運算，再查 registry，最後查內建實作表。 -/
def externImplWith (extra : Array Entry) (c : Name) : Option (Array Value → M Value) :=
  let s := c.toString
  let fromUInt := (uintInfo? s).bind fun p => uintOp p.1 p.2
  fromUInt <|> lookupEntry registry s <|> lookupEntry extra s <|> externTable s

def externImpl? (c : Name) : Option (Array Value → M Value) :=
  externImplWith #[] c

end Rulean
