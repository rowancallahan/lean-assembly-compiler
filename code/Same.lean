-- SPDX-License-Identifier: GPL-2.0-only
import Lean
/-! `same A B m`: two copies of a program, in the namespaces A and B, have the same function `m`: theorems `A.f.same : A.f = B.f`, a function after those that it calls. If there is already a theorem `A.f.same`, its right side is taken. What is not in B, pieces of a library, is looked for in `Fat`, `Path`, `Wanted` and outside of all namespaces. Only the kernel's word counts: a wrong proof is refused. -/
namespace Same
open Lean Meta
/-- the functions of the source, without what Lean adds to them -/
def user (a : Name) (env : Environment) (n : Name) : Bool := a.isPrefixOf n && (n.replacePrefix a .anonymous).isAtomic && !n.isInternalDetail && (env.find? n).any (·.isDefinition)
partial def used (env : Environment) (a : Name) (n : Name) : NameSet := Id.run do      -- the functions of `a` in the value of `n`, also behind Lean's own additions
  let mut r : NameSet := {}
  for c in (env.find? n).get!.value!.getUsedConstants do
    if user a env c then r := r.insert c else if n.isPrefixOf c && c != n && ((env.find? c).any (·.isDefinition)) then for d in used env a c do r := r.insert d
  return r
partial def open' (env : Environment) (a : Name) (n : Name) (e : Expr) : Expr :=      -- Lean's additions written out, if a function of `a` is in them
  e.replace fun | .const c ls => if n.isPrefixOf c && c != n && ((env.find? c).any (·.isDefinition)) && !(used env a c).isEmpty then some (open' env a n (((env.find? c).get!).instantiateValueLevelParams! ls)) else none | _ => none
partial def same (a b : Name) (n : Name) : MetaM Unit := do
  let env ← getEnv; let thm := n ++ `same
  if env.contains thm then return
  let fs := (used env a n).toList.filter (· != n); for f in fs do same a b f
  let env ← getEnv; let other := fun f : Name => (env.find? (f ++ `same)).get!.type.appArg!; let mine := mkConst (([b, `Fat, `Path, `Wanted, .anonymous].map (n.replacePrefix a)).find? env.contains).get!; let ty := (← getConstInfo n).type; let v := open' env a n ((← getConstInfo n).value!)
  -- in the value, one function after the other is changed for the other copy's
  let mut e := v; let mut p ← mkEqRefl (mkConst n)
  for f in fs do
    let t := (← getConstInfo f).type; let e0 := e; let body (x : Expr) := e0.replace fun y => if y.isConstOf f then some x else none
    let g ← withLocalDeclD `x t fun x => mkLambdaFVars #[x] (body x)
    p := mkApp6 (mkConst ``Eq.trans [1]) ty (mkConst n) e0 (body (other f)) p (mkAppN (mkConst ``congrArg [1, 1]) #[t, ty, mkConst f, other f, g, mkConst (f ++ `same)]); e := body (other f)
  addDecl (.thmDecl { name := thm, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) ty (mkConst n) mine, value := p })
elab "same" a:ident b:ident f:ident : command => Elab.Command.liftTermElabM (same a.getId b.getId (a.getId ++ f.getId))
/-- `text_is t "FILE"`: the list of bytes `t` is what stands in the file, compared by the kernel -/
elab "text_is" t:ident f:str : command => Elab.Command.liftTermElabM do
  let b := toExpr (← IO.FS.readBinFile f.getString).toList; let l := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  addDecl (.thmDecl { name := t.getId ++ `file, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) l (mkConst t.getId) b, value := mkApp2 (mkConst ``Eq.refl [1]) l b })
end Same
