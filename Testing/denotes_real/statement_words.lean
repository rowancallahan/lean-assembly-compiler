/- What the statement of `Joint.nano_theorem` is made of: every definition it reaches (values of definitions, types of theorems), with file and lines;
MEAN: con-leche's meaning, PROG: the program as con-leche definitions, EMIT: `emitXs`, PREL: the check of the prelude, MACH: the machine side.  Lean's own library is left out. -/
import Joint
import Lean
open Lean
/-- everything the statement of `r` is made of: types and values of definitions, types only of theorems -/
partial def go (e : Environment) (todo : List Name) (s : NameSet) : NameSet := match todo with
  | [] => s
  | n :: t => if s.contains n then go e t s else match e.find? n with
    | none => go e t s
    | some c =>
      let m := (e.getModuleIdxFor? n).map (e.header.moduleNames[·.toNat]!)
      let top := (m.map (·.getRoot)).getD .anonymous
      if top == `Init || top == `Std || top == `Lean then go e t s else
      let v := match c with | .defnInfo d => d.value.getUsedConstants.toList | .inductInfo i => i.ctors | .opaqueInfo o => o.value.getUsedConstants.toList | _ => []
      go e (c.type.getUsedConstants.toList ++ v ++ t) (s.insert n)
def report (tag : String) (roots : List Name) (less : NameSet) : CoreM NameSet := do
  let e ← getEnv
  let s := go e roots less
  for n in s.toList do
    if less.contains n then continue
    let some m := (e.getModuleIdxFor? n).map (e.header.moduleNames[·.toNat]!) | continue
    let some r ← findDeclarationRanges? n | continue
    IO.println s!"{tag}|{m}|{r.range.pos.line}|{r.range.endPos.line}|{n}"
  return s
#eval show CoreM Unit from do
  let e ← getEnv
  let a ← report "MEAN" [`ConLeche.IsModel, `ConLeche.Expr.eval, `ConLeche.constantsOf, `ConLeche.σ₀, `ConLeche.ρ₀] {}
  let b ← report "PROG" [`Bridge.Close.progDecls, `Bridge.Real.NanoDen.encL, `Joint.MainIs, `Joint.Consts] a
  let c ← report "EMIT" [`ExprSpec.emitXs] b
  let d ← report "PREL" [`Bridge.Close.preludeOkB, `Joint.PreludeOk] c
  let _ ← report "MACH" ((e.find? `Joint.nano_theorem).get!.type.getUsedConstants.toList) d
