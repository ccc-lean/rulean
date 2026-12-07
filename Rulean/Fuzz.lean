import Lean
import Rulean.Samples
import Rulean.Serialize

open Lean Rulean

/-- 把字串的第 i 個字元換成 c；超出長度時原樣回傳。 -/
def corruptAt (s : String) (i : Nat) (c : Char) : String :=
  let a := s.toList.toArray
  String.ofList (if i < a.size then (a.set! i c).toList else a.toList)

/-- 對合法 `.ir` 做確定性的破壞與截斷，確認解碼器只會回傳錯誤而不會崩潰。 -/
def runFuzz : IO UInt32 := do
  let env ← Lean.importModules #[{ module := `Rulean.Samples }] {}
  let text ← match reachable (IR.findEnvDecl env) `mainIO with
    | .error e => throw (IO.userError e)
    | .ok decls =>
      match encodeProgram `mainIO decls with
      | .error e => throw (IO.userError e)
      | .ok t => pure t
  let mut roundtrip := 0
  let mut rejected := 0
  let mut accepted := 0
  for i in [0:text.length] do
    if i % 11 == 0 then
      let t := corruptAt text i '#'
      match decodeProgram t with
      | .ok _ => accepted := accepted + 1
      | .error _ => rejected := rejected + 1
  for n in [0:min text.length 200] do
    let t := String.ofList (text.toList.take n)
    match decodeProgram t with
    | .ok _ => accepted := accepted + 1
    | .error _ => rejected := rejected + 1
  match decodeProgram text with
  | .ok _ => roundtrip := roundtrip + 1
  | .error e => throw (IO.userError s!"合法檔案無法解碼: {e}")
  IO.println s!"fuzz: roundtrip={roundtrip} rejected={rejected} accepted={accepted}"
  if rejected == 0 then
    throw (IO.userError "fuzz: 損壞輸入沒有被拒絕")
  return 0


#eval show IO Unit from do
  let code ← runFuzz
  if code != 0 then
    throw (IO.userError s!"fuzz 失敗，代碼 {code}")
