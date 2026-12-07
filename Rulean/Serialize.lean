import Lean
import Rulean.Interp

open Lean

namespace Rulean

/-! ## S-expression 文字格式 -/

inductive SExp where
  | atom (s : String)
  | str (s : String)
  | list (xs : Array SExp)
  deriving Inhabited

private def escapeStr (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c) ""

partial def SExp.render : SExp → String
  | .atom s => s
  | .str s => "\"" ++ escapeStr s ++ "\""
  | .list xs => "(" ++ " ".intercalate (xs.toList.map SExp.render) ++ ")"

structure PState where
  cs : Array Char
  pos : Nat := 0

abbrev P := StateT PState (Except String)

private def peekC : P (Option Char) := do
  let s ← get
  pure s.cs[s.pos]?

private def bump : P Unit :=
  modify fun s => { s with pos := s.pos + 1 }

private partial def skipWs : P Unit := do
  match ← peekC with
  | some c =>
    if c.isWhitespace then
      bump
      skipWs
    else
      pure ()
  | none => pure ()

private partial def parseAtomChars (acc : String) : P String := do
  match ← peekC with
  | some c =>
    if c.isWhitespace || c == '(' || c == ')' || c == '"' then
      pure acc
    else
      bump
      parseAtomChars (acc.push c)
  | none => pure acc

private partial def parseStrChars (acc : String) : P String := do
  match ← peekC with
  | none => throw "字串未結束"
  | some '"' =>
    bump
    pure acc
  | some '\\' =>
    bump
    let e ← peekC
    bump
    let ch := match e with
      | some 'n' => '\n'
      | some c => c
      | none => '\\'
    parseStrChars (acc.push ch)
  | some c =>
    bump
    parseStrChars (acc.push c)

mutual

private partial def parseExp : P SExp := do
  skipWs
  match ← peekC with
  | none => throw "輸入提早結束"
  | some '(' =>
    bump
    let items ← parseItems #[]
    pure (.list items)
  | some '"' =>
    bump
    let s ← parseStrChars ""
    pure (.str s)
  | some ')' => throw "多餘的 )"
  | some _ =>
    let a ← parseAtomChars ""
    pure (.atom a)

private partial def parseItems (acc : Array SExp) : P (Array SExp) := do
  skipWs
  match ← peekC with
  | some ')' =>
    bump
    pure acc
  | none => throw "列表未結束"
  | _ =>
    let x ← parseExp
    parseItems (acc.push x)

end

def parseSExp (s : String) : Except String SExp := do
  let act : P SExp := do
    let e ← parseExp
    skipWs
    match ← peekC with
    | none => pure e
    | some _ => throw "檔案結尾有多餘的輸入"
  act.run' { cs := s.toList.toArray }

/-! ## 編碼：IR → SExp -/

private def natA (n : Nat) : SExp := .atom (toString n)
private def boolA (b : Bool) : SExp := .atom (if b then "true" else "false")
private def varA (x : IR.VarId) : SExp := .atom s!"x{x.idx}"
private def jpA (j : IR.JoinPointId) : SExp := .atom s!"j{j.idx}"

private def encName (n : Name) : SExp :=
  let rec go : Name → List SExp
    | .anonymous => []
    | .str p s => go p ++ [SExp.str s]
    | .num p k => go p ++ [SExp.atom s!"#{k}"]
  .list (#[SExp.atom "name"] ++ (go n).toArray)

private def encType : IR.IRType → Except String SExp
  | .float => pure (.atom "float")
  | .float32 => pure (.atom "float32")
  | .uint8 => pure (.atom "u8")
  | .uint16 => pure (.atom "u16")
  | .uint32 => pure (.atom "u32")
  | .uint64 => pure (.atom "u64")
  | .usize => pure (.atom "usize")
  | .erased => pure (.atom "erased")
  | .object => pure (.atom "object")
  | .tobject => pure (.atom "tobject")
  | .tagged => pure (.atom "tagged")
  | .void => pure (.atom "void")
  | .struct name tys => do
    let nm := match name with
      | some n => encName n
      | none => .atom "_"
    return .list #[.atom "struct", nm, .list (← tys.mapM encType)]
  | .union name tys => do
    return .list #[.atom "union", encName name, .list (← tys.mapM encType)]

private def encArg : IR.Arg → SExp
  | .var x => varA x
  | .erased => .atom "_"

private def encArgs (ys : Array IR.Arg) : SExp :=
  .list (ys.map encArg)

private def encCtor (i : IR.CtorInfo) : SExp :=
  .list #[.atom "info", encName i.name, natA i.cidx, natA i.size, natA i.usize, natA i.ssize]

private def encLit : IR.LitVal → SExp
  | .num n => .list #[.atom "num", natA n]
  | .str s => .list #[.atom "str", .str s]

private def encExpr : IR.Expr → Except String SExp
  | .ctor i ys => pure (.list #[.atom "ctor", encCtor i, encArgs ys])
  | .reset n x => pure (.list #[.atom "reset", natA n, varA x])
  | .reuse x i u ys => pure (.list #[.atom "reuse", varA x, encCtor i, boolA u, encArgs ys])
  | .proj i x => pure (.list #[.atom "proj", natA i, varA x])
  | .fap c ys => pure (.list #[.atom "fap", encName c, encArgs ys])
  | .pap c ys => pure (.list #[.atom "pap", encName c, encArgs ys])
  | .ap x ys => pure (.list #[.atom "ap", varA x, encArgs ys])
  | .box t x => do return .list #[.atom "box", ← encType t, varA x]
  | .unbox x => pure (.list #[.atom "unbox", varA x])
  | .lit v => pure (.list #[.atom "lit", encLit v])
  | .isShared x => pure (.list #[.atom "isShared", varA x])
  | .sproj n off x => pure (.list #[.atom "sproj", natA n, natA off, varA x])
  | .uproj i x => pure (.list #[.atom "uproj", natA i, varA x])

mutual

partial def encBody : IR.FnBody → Except String SExp
  | .vdecl x t e b => do
    return .list #[.atom "let", varA x, ← encType t, ← encExpr e, ← encBody b]
  | .jdecl j xs v b => do
    return .list #[.atom "jdecl", jpA j, .list (← xs.mapM encParam), ← encBody v, ← encBody b]
  | .set x i y b => do
    return .list #[.atom "set", varA x, natA i, encArg y, ← encBody b]
  | .setTag x cidx b => do
    return .list #[.atom "setTag", varA x, natA cidx, ← encBody b]
  | .inc x n c p b => do
    return .list #[.atom "inc", varA x, natA n, boolA c, boolA p, ← encBody b]
  | .dec x n c p b => do
    return .list #[.atom "dec", varA x, natA n, boolA c, boolA p, ← encBody b]
  | .del x b => do
    return .list #[.atom "del", varA x, ← encBody b]
  | .case tid x t alts => do
    return .list #[.atom "case", encName tid, varA x, ← encType t, .list (← alts.mapM encAltFull)]
  | .ret a => pure (.list #[.atom "ret", encArg a])
  | .jmp j ys => pure (.list #[.atom "jmp", jpA j, encArgs ys])
  | .unreachable => pure (.atom "unreachable")
  | .uset x i y b => do
    return .list #[.atom "uset", varA x, natA i, varA y, ← encBody b]
  | .sset x i off y ty b => do
    return .list #[.atom "sset", varA x, natA i, natA off, varA y, ← encType ty, ← encBody b]

partial def encAltFull (a : IR.Alt) : Except String SExp :=
  match a with
  | .ctor i b => do return .list #[.atom "alt-ctor", encCtor i, ← encBody b]
  | .default b => do return .list #[.atom "alt-default", ← encBody b]

partial def encParam (p : IR.Param) : Except String SExp := do
  return .list #[.atom "param", varA p.x, boolA p.borrow, ← encType p.ty]

end

/-! ## 解碼：SExp → IR -/

private def asList (e : SExp) : Except String (Array SExp) :=
  match e with
  | .list xs => pure xs
  | _ => throw "預期列表"

private def asAtom (e : SExp) : Except String String :=
  match e with
  | .atom s => pure s
  | _ => throw "預期原子"

private def asStr (e : SExp) : Except String String :=
  match e with
  | .str s => pure s
  | _ => throw "預期字串"

private def nth (xs : Array SExp) (i : Nat) : Except String SExp :=
  match xs[i]? with
  | some e => pure e
  | none => throw s!"格式錯誤：缺少第 {i} 個欄位"

private def asNat (e : SExp) : Except String Nat := do
  let s ← asAtom e
  match s.toNat? with
  | some n => pure n
  | none => throw s!"預期數字，得到 {s}"

private def asBool (e : SExp) : Except String Bool := do
  let s ← asAtom e
  if s == "true" then pure true
  else if s == "false" then pure false
  else throw s!"預期 true/false，得到 {s}"

private def parseIdx (s : String) (tag : Char) : Except String Nat :=
  if s.startsWith tag.toString then
    (s.drop 1).toNat?.elim (throw s!"格式錯誤: {s}") (fun n => pure n)
  else throw s!"預期 {tag} 開頭的編號，得到 {s}"

private def asVar (e : SExp) : Except String IR.VarId := do
  let s ← asAtom e
  let n ← parseIdx s 'x'
  return ⟨n⟩

private def asJP (e : SExp) : Except String IR.JoinPointId := do
  let s ← asAtom e
  let n ← parseIdx s 'j'
  return ⟨n⟩

private def decArg (e : SExp) : Except String IR.Arg := do
  let s ← asAtom e
  if s == "_" then return .erased
  let n ← parseIdx s 'x'
  return .var ⟨n⟩

private def decArgs (e : SExp) : Except String (Array IR.Arg) := do
  let xs ← asList e
  xs.mapM decArg

private def nameStep (acc : Name) : SExp → Except String Name
  | .str s => pure (Name.str acc s)
  | .atom a =>
    let kOpt := if a.startsWith "#" then (a.drop 1).toNat? else none
    kOpt.elim (throw s!"名稱片段格式錯誤: {a}") (fun k => pure (Name.num acc k))
  | .list _ => throw "名稱片段格式錯誤"

private def asName (e : SExp) : Except String Name := do
  let xs ← asList e
  let hd ← asAtom (← nth xs 0)
  if hd != "name" then throw "預期名稱"
  (xs.toList.drop 1).foldlM nameStep Name.anonymous

mutual

partial def decType (e : SExp) : Except String IR.IRType := do
  match e with
  | .atom s =>
    match s with
    | "float" => pure .float
    | "float32" => pure .float32
    | "u8" => pure .uint8
    | "u16" => pure .uint16
    | "u32" => pure .uint32
    | "u64" => pure .uint64
    | "usize" => pure .usize
    | "erased" => pure .erased
    | "object" => pure .object
    | "tobject" => pure .tobject
    | "tagged" => pure .tagged
    | "void" => pure .void
    | _ => throw s!"未知型別 {s}"
  | .list xs => do
    let hd ← asAtom (← nth xs 0)
    if hd == "struct" then
      let nmS ← nth xs 1
      let nm ← match nmS with
        | .atom "_" => pure none
        | other => some <$> asName other
      let tys ← decTypes (← nth xs 2)
      return .struct nm tys
    else if hd == "union" then
      let nm ← asName (← nth xs 1)
      let tys ← decTypes (← nth xs 2)
      return .union nm tys
    else throw s!"未知型別 {hd}"
  | _ => throw "預期型別"

partial def decTypes (e : SExp) : Except String (Array IR.IRType) := do
  let xs ← asList e
  xs.mapM decType

end

private def decCtor (e : SExp) : Except String IR.CtorInfo := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  if tag != "info" then throw "預期 ctor 資訊"
  let name ← asName (← nth xs 1)
  let cidx ← asNat (← nth xs 2)
  let size ← asNat (← nth xs 3)
  let usize ← asNat (← nth xs 4)
  let ssize ← asNat (← nth xs 5)
  return { name, cidx, size, usize, ssize }

private def decLit (e : SExp) : Except String IR.LitVal := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  if tag == "num" then
    let n ← asNat (← nth xs 1)
    return .num n
  else
    let s ← asStr (← nth xs 1)
    return .str s

private def decExpr (e : SExp) : Except String IR.Expr := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  match tag with
  | "ctor" => return .ctor (← decCtor (← nth xs 1)) (← decArgs (← nth xs 2))
  | "reset" => return .reset (← asNat (← nth xs 1)) (← asVar (← nth xs 2))
  | "reuse" =>
    let x ← asVar (← nth xs 1)
    let i ← decCtor (← nth xs 2)
    let u ← asBool (← nth xs 3)
    let ys ← decArgs (← nth xs 4)
    return .reuse x i u ys
  | "proj" => return .proj (← asNat (← nth xs 1)) (← asVar (← nth xs 2))
  | "fap" => return .fap (← asName (← nth xs 1)) (← decArgs (← nth xs 2))
  | "pap" => return .pap (← asName (← nth xs 1)) (← decArgs (← nth xs 2))
  | "ap" => return .ap (← asVar (← nth xs 1)) (← decArgs (← nth xs 2))
  | "box" => return .box (← decType (← nth xs 1)) (← asVar (← nth xs 2))
  | "unbox" => return .unbox (← asVar (← nth xs 1))
  | "lit" => return .lit (← decLit (← nth xs 1))
  | "isShared" => return .isShared (← asVar (← nth xs 1))
  | "sproj" => return .sproj (← asNat (← nth xs 1)) (← asNat (← nth xs 2)) (← asVar (← nth xs 3))
  | "uproj" => return .uproj (← asNat (← nth xs 1)) (← asVar (← nth xs 2))
  | s => throw s!"未知的 Expr: {s}"

mutual

partial def decBody (e : SExp) : Except String IR.FnBody := do
  match e with
  | .atom "unreachable" => return .unreachable
  | .list xs => decBodyList xs
  | _ => throw "預期 FnBody"

partial def decBodyList (xs : Array SExp) : Except String IR.FnBody := do
  let tag ← asAtom (← nth xs 0)
  match tag with
  | "let" =>
    return .vdecl (← asVar (← nth xs 1)) (← decType (← nth xs 2))
      (← decExpr (← nth xs 3)) (← decBody (← nth xs 4))
  | "jdecl" =>
    return .jdecl (← asJP (← nth xs 1)) (← decParams (← nth xs 2))
      (← decBody (← nth xs 3)) (← decBody (← nth xs 4))
  | "set" =>
    return .set (← asVar (← nth xs 1)) (← asNat (← nth xs 2))
      (← decArg (← nth xs 3)) (← decBody (← nth xs 4))
  | "setTag" =>
    return .setTag (← asVar (← nth xs 1)) (← asNat (← nth xs 2)) (← decBody (← nth xs 3))
  | "inc" =>
    return .inc (← asVar (← nth xs 1)) (← asNat (← nth xs 2)) (← asBool (← nth xs 3))
      (← asBool (← nth xs 4)) (← decBody (← nth xs 5))
  | "dec" =>
    return .dec (← asVar (← nth xs 1)) (← asNat (← nth xs 2)) (← asBool (← nth xs 3))
      (← asBool (← nth xs 4)) (← decBody (← nth xs 5))
  | "del" => return .del (← asVar (← nth xs 1)) (← decBody (← nth xs 2))
  | "case" =>
    let alts ← (← asList (← nth xs 4)).mapM decAlt
    return .case (← asName (← nth xs 1)) (← asVar (← nth xs 2))
      (← decType (← nth xs 3)) alts
  | "ret" => return .ret (← decArg (← nth xs 1))
  | "jmp" => return .jmp (← asJP (← nth xs 1)) (← decArgs (← nth xs 2))
  | "uset" =>
    return .uset (← asVar (← nth xs 1)) (← asNat (← nth xs 2))
      (← asVar (← nth xs 3)) (← decBody (← nth xs 4))
  | "sset" =>
    return .sset (← asVar (← nth xs 1)) (← asNat (← nth xs 2)) (← asNat (← nth xs 3))
      (← asVar (← nth xs 4)) (← decType (← nth xs 5)) (← decBody (← nth xs 6))
  | s => throw s!"未知的 FnBody: {s}"

partial def decAlt (e : SExp) : Except String IR.Alt := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  if tag == "alt-ctor" then
    return .ctor (← decCtor (← nth xs 1)) (← decBody (← nth xs 2))
  else if tag == "alt-default" then
    return .default (← decBody (← nth xs 1))
  else
    throw s!"未知的 alt: {tag}"

partial def decParams (e : SExp) : Except String (Array IR.Param) := do
  let xs ← asList e
  xs.mapM decParam

partial def decParam (e : SExp) : Except String IR.Param := do
  let xs ← asList e
  let x ← asVar (← nth xs 1)
  let borrow ← asBool (← nth xs 2)
  let ty ← decType (← nth xs 3)
  return { x, borrow, ty }

end

private def encDeclInfo (i : IR.DeclInfo) : SExp :=
  .list #[.atom "info", natA i.maxJp, natA i.maxVar]

private def encDecl : IR.Decl → Except String SExp
  | .fdecl f xs t b info => do
    return .list #[.atom "fdecl", encName f, .list (← xs.mapM encParam), ← encType t, ← encBody b, encDeclInfo info]
  | .extern f xs t _ => do
    return .list #[.atom "extern", encName f, .list (← xs.mapM encParam), ← encType t]

private def decDeclInfo (e : SExp) : Except String IR.DeclInfo := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  if tag != "info" then throw "預期 info"
  let maxJp ← asNat (← nth xs 1)
  let maxVar ← asNat (← nth xs 2)
  return { maxJp, maxVar }

private def decDecl (e : SExp) : Except String IR.Decl := do
  let xs ← asList e
  let tag ← asAtom (← nth xs 0)
  if tag == "fdecl" then
    let f ← asName (← nth xs 1)
    let ps ← decParams (← nth xs 2)
    let t ← decType (← nth xs 3)
    let b ← decBody (← nth xs 4)
    let info ← match xs[5]? with
      | some info => decDeclInfo info
      | none => pure { maxJp := 0, maxVar := 0 }
    return .fdecl f ps t b info
  else if tag == "extern" then
    let f ← asName (← nth xs 1)
    let ps ← decParams (← nth xs 2)
    let t ← decType (← nth xs 3)
    return .extern f ps t default
  else
    throw s!"未知的宣告: {tag}"

/-! ## 程式檔案：整體的編碼與解碼 -/

/-- 把入口函式與它需要的宣告編碼成 `.ir` 檔的文字。 -/
def encodeProgram (entry : Name) (decls : Array IR.Decl) : Except String String := do
  let es ← decls.mapM encDecl
  let top := SExp.list (#[SExp.atom "rulean-ir", SExp.atom "2", encName entry] ++ es ++ #[SExp.atom "end"])
  return top.render ++ "\n"

/-- 解碼 `.ir` 檔，回傳入口函式名稱與所有宣告。 -/
def decodeProgram (text : String) : Except String (Name × Array IR.Decl) := do
  let top ← parseSExp text
  let xs ← asList top
  let hd ← asAtom (← nth xs 0)
  if hd != "rulean-ir" then throw "不是 rulean-ir 檔案"
  let ver ← asAtom (← nth xs 1)
  if ver != "1" && ver != "2" then throw s!"不支援的格式版本 {ver}"
  let entry ← asName (← nth xs 2)
  if ver == "2" then
    if xs.size < 4 then throw "格式錯誤：缺少結尾標記"
    let last ← asAtom (← nth xs (xs.size - 1))
    if last != "end" then throw "格式錯誤：缺少結尾標記"
    let decls ← (xs.extract 3 (xs.size - 1)).mapM decDecl
    return (entry, decls)
  else
    let decls ← (xs.extract 3 xs.size).mapM decDecl
    return (entry, decls)

/-! ## 收集傳遞閉包 -/

private partial def exprCallees : IR.Expr → List Name
  | .fap c _ => [c]
  | .pap c _ => [c]
  | _ => []

private partial def bodyCallees : IR.FnBody → List Name
  | .vdecl _ _ e b => exprCallees e ++ bodyCallees b
  | .jdecl _ _ v b => bodyCallees v ++ bodyCallees b
  | .set _ _ _ b => bodyCallees b
  | .setTag _ _ b => bodyCallees b
  | .inc _ _ _ _ b => bodyCallees b
  | .dec _ _ _ _ b => bodyCallees b
  | .del _ b => bodyCallees b
  | .uset _ _ _ b => bodyCallees b
  | .sset _ _ _ _ _ b => bodyCallees b
  | .case _ _ _ alts => alts.toList.flatMap fun a => bodyCallees a.body
  | _ => []

private def declCallees : IR.Decl → List Name
  | .fdecl _ _ _ b _ => bodyCallees b
  | .extern .. => []

/-- 從入口函式出發，收集所有會被呼叫到的 IR 宣告（含外部函式的宣告）。 -/
partial def reachable (prog : Prog) (root : Name) : Except String (Array IR.Decl) := do
  let mut todo : List Name := [root]
  let mut seen : NameSet := {}
  let mut out : Array IR.Decl := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then
      continue
    seen := seen.insert n
    match prog n with
    | some d =>
      out := out.push d
      todo := todo ++ declCallees d
    | none => throw s!"找不到 IR 宣告: {n}"
  return out

end Rulean
