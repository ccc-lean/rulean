import Rulean.Interp
import Rulean.Serialize

open Lean Rulean

def ruleanVersion : String := "0.6.0"

/-- 程式開始前一次讀完標準輸入，交給解譯器的 stdin 緩衝區。 -/
def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    acc := acc ++ line
  return acc

structure CliOptions where
  file : Option String := none
  entry : Option Name := none
  trace : Bool := false
  maxSteps : Nat := 0
  maxObjs : Nat := 0
  envKeys : List String := []
  stats : Bool := false

def usage : String :=
  "用法: rulean [選項] <程式.ir>\n\n" ++
  "選項:\n" ++
  "  -h, --help            顯示說明\n" ++
  "  --version             顯示版本\n" ++
  "  --trace               輸出執行軌跡到標準錯誤\n" ++
  "  --max-steps <N>       指令數上限（0 表示不限制）\n" ++
  "  --max-heap <N>        堆積物件數上限（0 表示不限制）\n" ++
  "  --entry <名稱>        覆蓋 .ir 檔內的入口函式\n" ++
  "  --env <KEY>           提供程式可讀取的環境變數（可重複）\n" ++
  "  --stats               輸出配置／釋放／峰值統計到標準錯誤\n"

partial def parseArgs (args : List String) : Except String CliOptions :=
  let rec go (args : List String) (o : CliOptions) : Except String CliOptions :=
    match args with
    | [] => pure o
    | "--trace" :: rest => go rest { o with trace := true }
    | "--max-steps" :: n :: rest =>
      match n.toNat? with
      | some v => go rest { o with maxSteps := v }
      | none => throw s!"--max-steps 需要非負整數，得到 {n}"
    | "--max-heap" :: n :: rest =>
      match n.toNat? with
      | some v => go rest { o with maxObjs := v }
      | none => throw s!"--max-heap 需要非負整數，得到 {n}"
    | "--entry" :: name :: rest => go rest { o with entry := some name.toName }
    | "--env" :: key :: rest => go rest { o with envKeys := key :: o.envKeys }
    | "--stats" :: rest => go rest { o with stats := true }
    | arg :: rest =>
      if arg.startsWith "-" then
        throw s!"未知選項: {arg}"
      else
        match o.file with
        | none => go rest { o with file := some arg }
        | some _ => throw "只能指定一個 .ir 檔"
  go args {}

/-- rulean 執行器：讀取 `.ir` 檔，執行其中的入口函式。 -/
def main (args : List String) : IO UInt32 := do
  if args.any (fun a => a == "--help" || a == "-h") then
    IO.println usage
    return 0
  if args.any (fun a => a == "--version") then
    IO.println s!"rulean {ruleanVersion}"
    return 0
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"參數錯誤: {e}"
      IO.eprintln usage
      return 2
  let some file := opts.file
    | IO.eprintln "缺少 .ir 檔"; IO.eprintln usage; return 2
  let text ← IO.FS.readFile file
  match decodeProgram text with
  | .error e =>
    IO.eprintln s!"載入失敗: {e}"
    return 1
  | .ok (entry0, decls) =>
    let entry := opts.entry.getD entry0
    let table : Std.HashMap Name IR.Decl :=
      decls.foldl (fun m d => m.insert d.name d) {}
    let prog : Prog := fun n => table[n]?
    let input ← readAllStdin
    let mut envList : List (String × String) := []
    for key in opts.envKeys do
      match ← IO.getEnv key with
      | some value => envList := (key, value) :: envList
      | none => pure ()
    let h0 : Heap := {
      input := input.toList
      trace := opts.trace
      maxSteps := opts.maxSteps
      maxObjs := opts.maxObjs
      env := envList
    }
    match runM (runIO prog entry) h0 with
    | .ok (out, h) =>
      if h.events.isEmpty then
        IO.print out
        IO.eprint h.errOutput
      else
        for (isOut, s) in h.events do
          if isOut then IO.print s else IO.eprint s
      if opts.trace then
        IO.eprintln s!"[執行完成] 共 {h.steps} 步，目前堆積 {h.objs.size} 個物件"
        for line in h.traceLog do
          IO.eprintln line
      if opts.stats then
        IO.eprintln s!"[統計] 指令 {h.steps}，配置 {h.allocs}，釋放 {h.frees}，峰值 {h.peakObjs}，目前 {h.objs.size}"
      return 0
    | .error e =>
      let firstLine := (e.splitOn "\n").headD e
      if firstLine.startsWith "[離開] " then
        match (firstLine.drop 5).toString.toNat? with
        | some code => return UInt32.ofNat code
        | none => pure ()
      IO.eprintln s!"執行失敗: {e}"
      return 1
