import Lean
import Rulean.Samples

open Lean IR

def describe (d : Decl) : IO Unit := do
  IO.println s!"── {d.name}  arity={d.params.size}  extern={d.isExtern}"
  IO.println (toString (formatDecl d))

#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`fmath, `fstr, `fcmp, `fneg, `ffloor, `ftoU, `fofNat, `failIO,
            `IO.Error.toString, `Float.ofScientific, `Float.ofNat, `Float.toString,
            `Float.sqrt, `Float.decLt, `Float.floor, `Float.toUInt64] do
    match findEnvDecl env n with
    | some d => describe d
    | none   => IO.println s!"找不到 IR 宣告: {n}"
