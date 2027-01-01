-- SPDX-License-Identifier: GPL-2.0-only
import P
import Nano.Expr.Chk
/-! The tree of the text in `$TEXT`, as a constant, `Made.bodies`, and that it is the one nano's reference reader gives: `Made.tree : pOf Made.src = some Made.bodies`. The reader's stages are run by the kernel, by the proof tool's own `TextCheck`. -/
set_option autoImplicit false
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let some f ← (IO.getEnv "TEXT" : IO _) | throwError "TEXT is not set"
  let bytes := (← IO.FS.readBinFile f).toList
  let thm (n : Name) (t p : Expr) : MetaM Unit := addDecl (.thmDecl { name := n, levelParams := [], type := t, value := p })
  TextCheck.addSrc `Made bytes
  let r ← TextCheck.check `Made bytes (mkConst `Txt.nano.table) thm
  -- the arguments of `reads_of`: .. 7 the lexer's words, 13 the emitter
  let a := r.getAppArgs
  thm `Made.lexed (← inferType a[7]!) a[7]!
  thm `Made.reads (← inferType r) r
namespace Made
open NanoMain ParSpec ExprSpec
/-- the reader's stages give `pOf` (as in nano's `chk_sound`) -/
theorem pOf_of {src : List UInt8} {ws ts : List UInt64} {k : List Tok} {ds : List DefI} {as : List DefA} {dl : DefI}
    (h1 : lexN src = some ws) (h2 : DsSpec.ds ws = some ts) (h3 : ParSpec.tokens ts = some k)
    (h4 : pDefs (8 * k.length + 8) (k.length + 1) [] k = some (ds, as)) (h5 : ds.getLast? = some dl) (h6 : isMain dl = true)
    (h7 : NumSpec.numOkP as = true) : pOf src = some as := by
  have hpar : ParsesProgram ts as := by
    show refParse ts = some as
    unfold refParse; rw [h3]; simp only [Option.bind_some, h4, h5, h6, ite_true]
  exact pOf_eq ⟨ws, lexN_sound h1, h2⟩ hpar h7
theorem tree : pOf src = some bodies := by
  refine pOf_of lexed Made.desugars Made.tokenizes Made.parses (dl := heads.getLast (by decide +kernel)) ?_ (by decide +kernel) Made.numerals
  exact List.getLast?_eq_some_getLast _
end Made
