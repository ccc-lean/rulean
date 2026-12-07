import Lean
import Rulean.Heap
import Rulean.Extern

open Lean

namespace Rulean

/-- 變數環境：VarId 的編號 → 值。 -/
abbrev Frame := RBMap Nat Value compare

/-- 程式表：函式名稱 → IR 宣告。 -/
abbrev Prog := Name → Option IR.Decl

/-- join point 環境：JoinPointId 的編號 → (參數, 本體)。 -/
abbrev JPs := RBMap Nat (Array IR.Param × IR.FnBody) compare

def lookupVar (fr : Frame) (x : IR.VarId) : M Value :=
  match fr.find? x.idx with
  | some v => pure v
  | none   => throw s!"未綁定的變數 x_{x.idx}"

def evalArg (fr : Frame) : IR.Arg → M Value
  | .var x      => lookupVar fr x
  | .erased => pure .irrelevant

def evalArgs (fr : Frame) (ys : Array IR.Arg) : M (Array Value) :=
  ys.mapM (evalArg fr)

def arityOf (prog : Prog) (c : Name) : M Nat :=
  match prog c with
  | some d => pure d.params.size
  | none   => throw s!"找不到 IR 宣告: {c}"

def fieldAt (fs : Array Value) (i : Nat) : M Value :=
  match fs[i]? with
  | some w => pure w
  | none   => throw s!"欄位 {i} 越界"

/-- case 的分派依據：純量取值本身，物件取建構子的 tag。 -/
def caseTag (v : Value) : M Nat := do
  match v with
  | .nat n => pure n
  | _ =>
    match ← kindOf v "case" with
    | .ctor tag _ _ => pure tag
    | _ => throw "case 作用於非 ctor 物件"

def setFieldOf (v : Value) (i : Nat) (w : Value) : M Unit := do
  let a ← match v with
    | .ptr a => pure a
    | _ => throw "set 作用於非物件值"
  let o ← getObj a
  match o.kind with
  | .ctor tag name fs => putObj a { o with kind := .ctor tag name (fs.set! i w) }
  | _ => throw "set 作用於非 ctor 物件"

def setTagOf (v : Value) (cidx : Nat) : M Unit := do
  let a ← match v with
    | .ptr a => pure a
    | _ => throw "setTag 作用於非物件值"
  let o ← getObj a
  match o.kind with
  | .ctor _ name fs => putObj a { o with kind := .ctor cidx name fs }
  | _ => throw "setTag 作用於非 ctor 物件"

def delVal (v : Value) : M Unit :=
  match v with
  | .ptr a => delObj a      -- 只釋放物件本身，不遞迴釋放子值（對應 lean_free_object）
  | _ => pure ()

/-- reset n x：獨占時釋放前 n 個欄位並保留物件供 reuse；共享時減少計數並回傳空值。 -/
def resetVal (n : Nat) (v : Value) : M Value := do
  match v with
  | .ptr a =>
    let o ← getObj a
    if o.rc == 1 then
      match o.kind with
      | .ctor _ _ fs =>
        for i in [0:n] do
          decVal (fs.getD i .irrelevant)
      | _ => pure ()
      pure v
    else
      decVal v
      pure (.nat 0)
  | _ => pure (.nat 0)

/-- reuse x in ctor：x 是保留下來的物件就原地覆寫，否則配置新物件。 -/
def reuseVal (v : Value) (k : Kind) : M Value := do
  match v with
  | .ptr a =>
    let o ← getObj a
    putObj a { o with kind := k }
    pure v
  | _ => allocObj k

/-- 非尾呼叫的返回位置：呼叫結束後要綁定的變數、呼叫端的環境與剩餘指令。 -/
structure Cont where
  x : IR.VarId
  fr : Frame
  jps : JPs
  c : Name
  b : IR.FnBody

mutual

/-- 呼叫一個函式：先查外部實作，再查環境中的 IR 宣告。 -/
partial def callFn (prog : Prog) (c : Name) (args : Array Value) : M Value := do
  match externImpl? c with
  | some impl => impl args
  | none =>
    if c == `IO.FS.Stream.putStrLn then
      streamPutStrLn prog args
    else
    match prog c with
    | some (.fdecl _ xs _ body _) =>
      if xs.size != args.size then
        throw s!"{c}: 參數數量不符（需要 {xs.size}，收到 {args.size}）"
      else
        let fr : Frame := (xs.zip args).foldl
          (fun m pv => m.insert pv.1.x.idx pv.2) RBMap.empty
        execBody prog c fr RBMap.empty body
    | some (.extern ..) => throw s!"extern 函式尚未實作: {c}"
    | none => throw s!"找不到 IR 宣告: {c}"

/-- `IO.FS.Stream.putStrLn strm s w`：等同於 `strm.putStr (s.push '\n') w`，需要套用 stream 內的閉包。 -/
partial def streamPutStrLn (prog : Prog) (args : Array Value) : M Value := do
  let st := args.getD 0 .irrelevant
  let s ← match (args[1]? : Option Value) with
    | some (.str s) => pure s
    | _ => throw "IO.FS.Stream.putStrLn: 參數型別錯誤"
  let w := args.getD 2 .irrelevant
  match ← kindOf st "IO.FS.Stream.putStrLn" with
  | .ctor _ _ fs =>
    let putStr := fs.getD 4 .irrelevant
    incVal putStr
    decVal st
    applyVal prog putStr #[.str (s ++ "\n"), w]
  | _ => throw "IO.FS.Stream.putStrLn: stream 格式錯誤"

/-- 套用閉包（會消耗閉包本身）：先增加捕獲參數的計數，再釋放閉包。 -/
partial def applyClo (prog : Prog) (f : Value) (c : Name) (arity : Nat)
    (captured : Array Value) (more : Array Value) : M Value := do
  for v in captured do
    incVal v
  decVal f
  let all := captured ++ more
  if all.size == arity then
    callFn prog c all
  else if all.size < arity then
    allocObj (.clo c arity all)
  else do
    let r ← callFn prog c (all.extract 0 arity)
    applyVal prog r (all.extract arity all.size)

partial def applyVal (prog : Prog) (f : Value) (more : Array Value) : M Value := do
  match ← kindOf f "ap" with
  | .clo c arity captured => applyClo prog f c arity captured more
  | _ => throw "ap 作用於非 closure"

partial def evalExpr (prog : Prog) (fr : Frame) : IR.Expr → M Value
  | .ctor i ys => do
    if !i.isRef then
      -- 完全沒有欄位的建構子以純量表示（對應 Lean 的 box）
      pure (.nat i.cidx)
    else
      let fields ← evalArgs fr ys
      allocObj (.ctor i.cidx i.name fields)
  | .reset n x => do
    let v ← lookupVar fr x
    resetVal n v
  | .reuse x i _ ys => do
    let v ← lookupVar fr x
    let fields ← evalArgs fr ys
    reuseVal v (.ctor i.cidx i.name fields)
  | .proj i x => do
    let v ← lookupVar fr x
    match ← kindOf v "proj" with
    | .ctor _ _ fs => fieldAt fs i
    | _ => throw "proj 作用於非 ctor 物件"
  | .fap c ys => do
    let args ← evalArgs fr ys
    callFn prog c args
  | .pap c ys => do
    let args ← evalArgs fr ys
    let arity ← arityOf prog c
    allocObj (.clo c arity args)
  | .ap x ys => do
    let f ← lookupVar fr x
    let args ← evalArgs fr ys
    applyVal prog f args
  | .isShared x => do
    let v ← lookupVar fr x
    let s ← isShared v
    pure (.nat (if s then 1 else 0))
  | .box _ x => lookupVar fr x
  | .unbox x => lookupVar fr x
  | .lit (.num n) => pure (.nat n)
  | .lit (.str s) => pure (.str s)
  | .sproj n off x => do
    let v ← lookupVar fr x
    getScalarOf v (8 * n + off)
  | .uproj i x => do
    let v ← lookupVar fr x
    getScalarOf v (8 * i)

/-- 指令的簡短描述，用於執行軌跡。 -/
partial def cmdName : IR.FnBody → String
  | .vdecl x _ _ _ => s!"let x_{x.idx}"
  | .jdecl j _ _ _ => s!"jdecl j_{j.idx}"
  | .jmp j _ => s!"jmp j_{j.idx}"
  | .inc x _ _ _ _ => s!"inc x_{x.idx}"
  | .dec x _ _ _ _ => s!"dec x_{x.idx}"
  | .del x _ => s!"del x_{x.idx}"
  | .set x i _ _ => s!"set x_{x.idx}[{i}]"
  | .setTag x _ _ => s!"setTag x_{x.idx}"
  | .case _ x _ _ => s!"case x_{x.idx}"
  | .ret _ => "ret"
  | .unreachable => "unreachable"
  | .sset x n off _ _ _ => s!"sset x_{x.idx}[{n},{off}]"
  | .uset x i _ _ => s!"uset x_{x.idx}[{i}]"

partial def execBody (prog : Prog) (c0 : Name) (fr0 : Frame) (jps0 : JPs)
    (b0 : IR.FnBody) : M Value := do
  let mut c := c0
  let mut fr := fr0
  let mut jps := jps0
  let mut b := b0
  let mut stack : List Cont := []
  let mut result : Option Value := none
  while result.isNone do
    tick c (cmdName b)
    match b with
    -- 尾呼叫：`let x := f ...; ret x` 直接換掉目前的函式與環境，避免堆疊成長。
    | .vdecl x _ (.fap callee ys) (.ret (.var r)) =>
      if r.idx == x.idx then
        if (externImpl? callee).isSome || callee == `IO.FS.Stream.putStrLn then
          let v ← evalExpr prog fr (.fap callee ys)
          match stack with
          | k :: rest =>
            stack := rest
            fr := k.fr.insert k.x.idx v
            jps := k.jps
            c := k.c
            b := k.b
          | [] => result := some v
        else
          match prog callee with
          | some (.fdecl _ xs _ body _) =>
            let args ← evalArgs fr ys
            if xs.size != args.size then
              throw s!"{callee}: 參數數量不符（需要 {xs.size}，收到 {args.size}）"
            fr := (xs.zip args).foldl
              (fun m pv => m.insert pv.1.x.idx pv.2) RBMap.empty
            jps := RBMap.empty
            c := callee
            b := body
          | _ =>
            let v ← evalExpr prog fr (.fap callee ys)
            match stack with
            | k :: rest =>
              stack := rest
              fr := k.fr.insert k.x.idx v
              jps := k.jps
              c := k.c
              b := k.b
            | [] => result := some v
      else
        let v ← evalExpr prog fr (.fap callee ys)
        fr := fr.insert x.idx v
        b := .ret (.var r)
    | .vdecl x _ (.fap callee ys) body =>
      if (externImpl? callee).isSome || callee == `IO.FS.Stream.putStrLn then
        let v ← evalExpr prog fr (.fap callee ys)
        fr := fr.insert x.idx v
        b := body
      else
        match prog callee with
        | some (.fdecl _ xs _ cbody _) =>
          let args ← evalArgs fr ys
          if xs.size != args.size then
            throw s!"{callee}: 參數數量不符（需要 {xs.size}，收到 {args.size}）"
          stack := { x, fr, jps, c, b := body } :: stack
          fr := (xs.zip args).foldl
            (fun m pv => m.insert pv.1.x.idx pv.2) RBMap.empty
          jps := RBMap.empty
          c := callee
          b := cbody
        | _ =>
          let v ← evalExpr prog fr (.fap callee ys)
          fr := fr.insert x.idx v
          b := body
    | .vdecl x _ e body =>
      let v ← evalExpr prog fr e
      fr := fr.insert x.idx v
      b := body
    | .jdecl j xs v body =>
      jps := jps.insert j.idx (xs, v)
      b := body
    | .jmp j ys =>
      match jps.find? j.idx with
      | some (xs, v) =>
        let args ← evalArgs fr ys
        fr := (xs.zip args).foldl (fun m pv => m.insert pv.1.x.idx pv.2) fr
        b := v
      | none => throw s!"{c}: jmp 到未宣告的 join point block_{j.idx}"
    | .inc x n _ _ body =>
      incVal (← lookupVar fr x) n
      b := body
    | .dec x _ _ _ body =>
      decVal (← lookupVar fr x)
      b := body
    | .del x body =>
      delVal (← lookupVar fr x)
      b := body
    | .set x i y body =>
      let v ← lookupVar fr x
      let w ← evalArg fr y
      setFieldOf v i w
      b := body
    | .setTag x cidx body =>
      setTagOf (← lookupVar fr x) cidx
      b := body
    | .case _ x _ alts =>
      let tag ← caseTag (← lookupVar fr x)
      match alts.find? (fun a => match a with
          | .ctor i _ => i.cidx == tag
          | .default _ => true) with
      | some alt => b := alt.body
      | none => throw s!"{c}: case 沒有符合的分支（tag={tag}）"
    | .ret x =>
      let v ← evalArg fr x
      match stack with
      | k :: rest =>
        stack := rest
        fr := k.fr.insert k.x.idx v
        jps := k.jps
        c := k.c
        b := k.b
      | [] => result := some v
    | .unreachable => throw s!"{c}: 執行到 unreachable"
    | .sset x n off y _ body =>
      let v ← lookupVar fr x
      let w ← lookupVar fr y
      setScalarOf v (8 * n + off) w
      b := body
    | .uset x i y body =>
      let v ← lookupVar fr x
      let w ← lookupVar fr y
      setScalarOf v (8 * i) w
      b := body
  match result with
  | some v => pure v
  | none => throw s!"{c0}: 執行未產生結果"
end

end Rulean

namespace Rulean

/-- 執行一個 IO 動作：傳入世界狀態 box(0)，檢查結果是 ok（tag 0）還是 error，回傳標準輸出。 -/
def runIO (prog : Prog) (name : Name) (args : Array Value := #[]) : M String := do
  let r ← callFn prog name (args.push (.nat 0))
  match ← kindOf r "runIO" with
  | .ctor tag _ fs =>
    if tag == 0 then pure (← get).output
    else
      let err := fs.getD 0 .irrelevant
      incVal err
      let msg ← callFn prog `IO.Error.toString #[err]
      let text : String := match msg with
        | .str t => t
        | _ => "（無法顯示）"
      throw s!"{name} 以錯誤結束: {text}"
  | _ => throw "IO 結果格式錯誤"

end Rulean
