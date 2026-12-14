/- Nano/Main/NoCapCore: a self-contained form `NoCap'` of the run premise `ExprSpec.NoCap` (consolidation, the
Testing/notes/archive/SIMPLIFY_AUDIT.md §1.2(a)).  It names the program by the front-end SPEC relations (LexesD,
ParsesProgram, numOkP) instead of `pOf` (a `Classical.choose`); its `Sem` is Nano/Main/SemCore.lean (no compiler stage).
`ExprSpec.noCap_iff` (Nano/Expr/NoCapIff.lean) proves `NoCap t inp ↔ NoCap' t inp`.  No headline statement uses `NoCap'`. -/
import Nano.Main.SemCore
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec

namespace NanoMain

/-- every program the text denotes (lexed, desugared, parsed, numerals as in Lean) runs without stopping at Gen's buffer
capacity on `inp` -/
def NoCap' (t inp : List UInt8) : Prop :=
  ∀ ts p, DsSpec.LexesD t ts → ParSpec.ParsesProgram ts p → NumSpec.numOkP p = true → Sem κC p inp ≠ .error .cap

end NanoMain
