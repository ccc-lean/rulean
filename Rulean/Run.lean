import Lean
import Rulean.Samples
import Rulean.Interp

open Lean Rulean

-- 在編譯期執行 mainIO，並把它的標準輸出印到建置紀錄中。
#eval show CoreM Unit from do
  let env ← getEnv
  match ← runM' (runIO (IR.findEnvDecl env) `mainIO) {} with
  | .ok out => IO.print out
  | .error e => IO.println s!"錯誤: {e}"
