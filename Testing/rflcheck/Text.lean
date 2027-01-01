/- Text: `rfl_text N "file" table` adds `N.read : ExprSpec.emitXs N.src = .ok table`, checked by the kernel
(Testing/trialexport/TextCheck.lean; seconds to minutes, by the length of the text). -/
import Lean
import TextCheck
import Typed
open Lean Meta Elab Command Term

elab "rfl_text " n:ident f:str t:term : command => liftTermElabM do
  let bytes ← IO.FS.readBinFile f.getString
  let table ← instantiateMVars (← elabTermEnsuringType t (← elabType (← `(List (String × ExprSpec.X × ExprSpec.X)))))
  let nn := n.getId
  TextCheck.addSrc nn bytes.toList
  let add (name : Name) (ty v : Expr) : MetaM Unit :=
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := v })
  let proof ← TextCheck.check nn bytes.toList table add
  add (nn ++ `read) (← mkEq (← mkAppM ``ExprSpec.emitXs #[mkConst (nn ++ `src)]) (← mkAppOptM ``Except.ok #[some (mkConst ``String), none, some table])) proof
