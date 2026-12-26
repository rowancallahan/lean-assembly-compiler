/- Nano/Expr/SrcFacts: the kernel-checked facts about C's own source text `SrcGen.X0` (its words `SrcGen.W0`, tokens
`SrcGen.T0`, AST `Cert.PC.all`) that the desugar and numeral steps need: no `match`, no `let x := []`, no step clause
first, no `_`, no `with`, fewer than 2^24 words, only plain conditions, a `;` for every `let`, NumSpec-valid numerals.  One module
for both users (SelfSrc: machine-independent; SelfC: RISC-V), so each `decide +kernel` runs once and outside the two
modules whose own elaboration needs ~13 GB (Testing/notes/BUILD_SPEED.md). -/
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.DsTok
import Nano.Parser.NumSpec
namespace SrcFacts
open ParSpec

set_option maxRecDepth 200000 in
/-- C's own text has no `match`, `with` (checked by the kernel on its token words) -/
theorem noMatch : DsSpec.noMatch (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has no `let x := []` (checked by the kernel on its token words) -/
theorem noNil : DsSpec.noNilLet (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own loops have their zero clause first -/
theorem noSwap : DsSpec.noSwap (SrcGen.W0.length + 1) SrcGen.W0 false = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has no `_` -/
theorem noWild : DsSpec.noWild (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem len : SrcGen.W0.length < 2 ^ 24 := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has only plain conditions (`<`, `==`) and no condition token -/
theorem noRw : DsSpec.noRw (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
/-! C's numerals mean what Lean's mean (NumSpec, checked by the kernel on its AST).  In four parts: one kernel check of
`numOkP` over the whole AST needs more than 14 GB (426 defs); a part needs ~6.7 GB.  The last part is the rest. -/
abbrev nf : DefA → Bool := NumSpec.numOkD (Cert.PC.all.map (·.kind)) (Cert.PC.all.map (·.nres))
set_option maxRecDepth 200000 in
theorem num1 : (Cert.PC.all.take 107).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num2 : ((Cert.PC.all.drop 107).take 107).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num3 : (((Cert.PC.all.drop 107).drop 107).take 107).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num4 : (((Cert.PC.all.drop 107).drop 107).drop 107).all nf = true := by decide +kernel

theorem all_split {α : Type} (l : List α) (f : α → Bool) (n : Nat) : l.all f = ((l.take n).all f && (l.drop n).all f) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [List.all_append]

theorem num : NumSpec.numOkP Cert.PC.all = true := by
  show Cert.PC.all.all nf = true
  rw [all_split Cert.PC.all nf 107, all_split (Cert.PC.all.drop 107) nf 107,
    all_split ((Cert.PC.all.drop 107).drop 107) nf 107, num1, num2, num3, num4]; rfl
set_option maxRecDepth 200000 in
/-- C's own text has a `;` for every `let` -/
theorem bal : LexSpec.bal SrcGen.W0 = true := by decide +kernel

end SrcFacts
