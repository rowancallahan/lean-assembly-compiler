/- Text: `rfl_text N "file" table` adds `N.read : ExprSpec.emitXs N.src = .ok table`, checked by the kernel
(Testing/trialexport/TextCheck.lean; seconds to minutes, by the length of the text). -/
import Lean
import TextCheck
import Typed
open Lean Meta Elab Command Term

/-- `rfl_abstract f g [a, b]` defines `g a b` as `f`'s body with the `Nat` numerals `a`, `b` replaced by the variables.
Untrusted: the theorem that uses `g` is about `f`. -/
elab "rfl_abstract " f:ident g:ident "[" ks:num,* "]" : command => liftTermElabM do
  let info ← getConstInfoDefn (← realizeGlobalConstNoOverload f)
  let ks := ks.getElems.toList.map (·.getNat)
  let decls : Array (Name × (Array Expr → TermElabM Expr)) :=
    (List.range ks.length).toArray.map fun i => ((`k).appendIndexAfter i, fun _ => pure (mkConst ``Nat))
  Meta.withLocalDeclsD decls fun vars => do
    let body ← Meta.transform info.value (pre := fun e => do
      match e.nat? with
      | some n => if e.getAppArgs[0]!.isConstOf ``Nat then
          if let some i := ks.idxOf? n then return .done vars[i]!
          return .continue
        else return .continue
      | none => return .continue)
    let value ← mkLambdaFVars vars body
    let name := (← getCurrNamespace) ++ g.getId
    addDecl (.defnDecl (← mkDefinitionValInferringUnsafe name info.levelParams (← inferType value) value .abbrev))

elab "rfl_text " n:ident f:str t:term : command => liftTermElabM do
  let bytes ← IO.FS.readBinFile f.getString
  let table ← instantiateMVars (← elabTermEnsuringType t (← elabType (← `(List (String × ExprSpec.X × ExprSpec.X)))))
  let nn := n.getId
  TextCheck.addSrc nn bytes.toList
  let add (name : Name) (ty v : Expr) : MetaM Unit :=
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := v })
  let proof ← TextCheck.check nn bytes.toList table add
  add (nn ++ `read) (← mkEq (← mkAppM ``ExprSpec.emitXs #[mkConst (nn ++ `src)]) (← mkAppOptM ``Except.ok #[some (mkConst ``String), none, some table])) proof
