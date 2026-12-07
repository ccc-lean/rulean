import Lean
import Rulean.Serialize

open Lean Rulean

/-- 載入 Lean 模組的環境，讓我們可以取得它編譯出的 IR。 -/
def loadEnv (mod : Name) : IO Environment := do
  let sysroot ← Lean.findSysroot
  let cwd ← IO.currentDir
  Lean.initSearchPath sysroot [cwd / ".lake" / "build" / "lib" / "lean"]
  importModules #[{ module := mod }] {}

/-- rulean-build：把某個模組中的入口函式（與它需要的宣告）打包成 `.ir` 檔。 -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [modStr, entryStr, "-o", out] =>
    let env ← loadEnv modStr.toName
    let entry := entryStr.toName
    match reachable (IR.findEnvDecl env) entry with
    | .error e =>
      IO.eprintln s!"收集失敗: {e}"
      return 1
    | .ok decls =>
      match encodeProgram entry decls with
      | .error e =>
        IO.eprintln s!"序列化失敗: {e}"
        return 1
      | .ok text =>
        IO.FS.writeFile out text
        IO.println s!"寫入 {out}（{decls.size} 個宣告）"
        return 0
  | _ =>
    IO.eprintln "用法: rulean-build <模組名> <入口函式> -o <輸出檔>"
    return 2
