import Rulean.Heap

open Lean

namespace Rulean

def boolVal (b : Bool) : Value := .nat (if b then 1 else 0)

/-- 建立 `EStateM.Result.ok v w`（tag 0）。 -/
def ioOk (v w : Value) : M Value :=
  allocObj (.ctor 0 `EStateM.Result.ok #[v, w])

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

/-- 寫入標準輸出 / 標準錯誤（累積在堆積狀態中）。 -/
private def emitOutput (s : String) : M Unit :=
  modify fun h => { h with output := h.output ++ s }

private def emitErr (s : String) : M Unit :=
  modify fun h => { h with errOutput := h.errOutput ++ s }

/-- 把字元列表切成第一行（含換行）與其餘部分。 -/
private def splitLine (cs : List Char) : String × List Char :=
  let rec go (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | c :: rest =>
      if c == '\n' then ((c :: acc).reverse, rest)
      else go (c :: acc) rest
  let (l, r) := go [] cs
  (String.ofList l, r)

/-- 從標準輸入讀一行；輸入結束時回傳空字串。 -/
private def readLine : M String := do
  let h ← get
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
      pure s!"{name}({String.intercalate ", " (fs.toList.map showField)})"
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
  -- IO：世界狀態參數原樣回傳，結果以 EStateM.Result 包裝
  | "IO.getStdin"   => some fun args => do
      let getLine ← allocObj (.clo `Rulean.stdinGetLine 1 #[])
      let st ← mkStream (.nat 0) getLine
      pure st
  | "IO.getStdout"  => some fun args => do
      let putStr ← allocObj (.clo `Rulean.stdoutPutStr 2 #[])
      let st ← mkStream putStr (.nat 0)
      pure st
  | "IO.getStderr"  => some fun args => do
      let putStr ← allocObj (.clo `Rulean.stderrPutStr 2 #[])
      let st ← mkStream putStr (.nat 0)
      pure st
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

/-- 外部函式的查找：先試無號整數運算，再查其餘的實作表。 -/
def externImpl? (c : Name) : Option (Array Value → M Value) :=
  let s := c.toString
  let fromUInt := (uintInfo? s).bind fun p => uintOp p.1 p.2
  fromUInt <|> externTable s

end Rulean
