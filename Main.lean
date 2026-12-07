import Rulean.Interp
import Rulean.Serialize

open Lean Rulean

/-- 程式開始前一次讀完標準輸入，交給解譯器的 stdin 緩衝區。 -/
def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    acc := acc ++ line
  return acc

/-- rulean 執行器：讀取 `.ir` 檔，執行其中的入口函式。 -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let text ← IO.FS.readFile file
    match decodeProgram text with
    | .error e =>
      IO.eprintln s!"載入失敗: {e}"
      return 1
    | .ok (entry, decls) =>
      let table : Std.HashMap Name IR.Decl :=
        decls.foldl (fun m d => m.insert d.name d) {}
      let prog : Prog := fun n => table[n]?
      let input ← readAllStdin
      match (runIO prog entry).run { input := input.toList } with
      | .ok (out, h) =>
        IO.print out
        IO.eprint h.errOutput
        return 0
      | .error e =>
        IO.eprintln s!"執行失敗: {e}"
        return 1
  | _ =>
    IO.eprintln "用法: rulean <程式.ir>"
    return 2
