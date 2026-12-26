/- Nano/Expr/SrcFacts: the kernel-checked facts about C's own source text `SrcGen.X0` (its words `SrcGen.W0`, tokens
`SrcGen.T0`, AST `Cert.PC.all`) that the desugar and numeral steps need: no `match`, no `let x := []`, no step clause
first, no `_`, fewer than 2^24 words, only plain conditions, a `;` for every `let`, NumSpec-valid numerals, no def named like a root name of Lean.  One module
for both users (SelfSrc: machine-independent; SelfC: RISC-V), so each `decide +kernel` runs once and outside the two
modules whose own elaboration needs ~13 GB (Testing/notes/BUILD_SPEED.md). -/
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.DsTok
import Nano.Parser.NumSpec
namespace SrcFacts
open ParSpec

set_option maxRecDepth 200000 in
/-- C's own text has no `match` (checked by the kernel on its token list) -/
theorem noMatch : DsSpec.matchTok ∉ SrcGen.T0 := by decide +kernel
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
/-! C's numerals mean what Lean's mean (NumSpec, checked by the kernel on its AST).  In parts of 64 defs (the last
part is the rest): one kernel check of `numOkP` over the whole AST needs more than 14 GB. -/
abbrev nf : DefA → Bool := NumSpec.numOkD (Cert.PC.all.map (·.kind)) (Cert.PC.all.map (·.nres))
set_option maxRecDepth 200000 in
theorem num0 : ((Cert.PC.all).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num1 : ((List.drop 64 (Cert.PC.all)).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num2 : ((List.drop 64 (List.drop 64 (Cert.PC.all))).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num3 : ((List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num4 : ((List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all))))).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num5 : ((List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))))).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num6 : ((List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all))))))).take 64).all nf = true := by decide +kernel
set_option maxRecDepth 200000 in
theorem num7 : (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))))))).all nf = true := by decide +kernel

theorem all_split {α : Type} (l : List α) (f : α → Bool) (n : Nat) : l.all f = ((l.take n).all f && (l.drop n).all f) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [List.all_append]

theorem num : NumSpec.numOkP Cert.PC.all = true := by
  show Cert.PC.all.all nf = true
  have h : ∀ (l : List DefA), (l.take 64).all nf = true → (l.drop 64).all nf = true → l.all nf = true :=
    fun l h1 h2 => by rw [all_split l nf 64, h1, h2]; rfl
  exact h _ num0 (h _ num1 (h _ num2 (h _ num3 (h _ num4 (h _ num5 (h _ num6 (num7)))))))
set_option maxRecDepth 200000 in
/-- no def of C is named like a root name of Lean (NameSpec; the kernel checks on its token words that every def name
is one character or has a digit or `_` second, `NameSpec.short`, which no root name is) -/
theorem names : NameSpec.namesOk SrcGen.W0 = true := NameSpec.namesOk_short (by decide +kernel)
set_option maxRecDepth 200000 in
/-- C's own text has a `;` for every `let` -/
theorem bal : LexSpec.bal SrcGen.W0 = true := by decide +kernel

end SrcFacts
