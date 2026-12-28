/- Nano/Expr/SrcFacts: the kernel-checked facts about C's own source text `SrcGen.X0` (its words `SrcGen.W0`, tokens
`SrcGen.T0`, AST `Cert.PC.all`) that the desugar and numeral steps need: no `match`, no `let x := []`, no step clause
first, no `_`, no `with`, no `fun`, fewer than 2^24 words, only plain conditions, no operator form, no structure, a `;` for every `let`, NumSpec-valid numerals, no def named like a root name of Lean.  One module
for both users (SelfSrc: machine-independent; SelfC: RISC-V), so each `decide +kernel` runs once and outside the two
modules (Testing/notes/BUILD_SPEED.md).  Each check is one kernel run over all of C's words, so its memory grows with C
(up to 7.9 GB at 426 defs: `noRw`, `noNil`, `noSwap`, `noWild`); when one passes about 11 GB, split it over parts of
`SrcGen.W0` as Cert/Num*.lean does for the numerals. -/
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.DsTop
import Nano.Parser.NumSpec
import Nano.SelfHost.Cert.Num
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
set_option maxRecDepth 200000 in
/-- C's own text has no prefix operator -/
theorem noOp : OpSpec.noOp (SrcGen.W0.length + 1) SrcGen.W0 [] = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own defs are plain: no `fun`, no equations on names, no constructor name or repeated name in a pattern -/
theorem noFun : FunSpec.chk (SrcGen.W0.length + 1) SrcGen.W0 0 1 = 1 := by decide +kernel
/-- C's numerals mean what Lean's mean (NumSpec on its AST): checked in generated parts of 64 defs (Cert/Num*.lean,
gen_cert.py), which grow with C by themselves -/
theorem num : NumSpec.numOkP Cert.PC.all = true := Cert.num_ok

set_option maxRecDepth 200000 in
/-- C's own text has no `let x : UInt64 :=` -/
theorem noAsc3 : AscSpec.noAsc 3 (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has no `let x : Nat :=` -/
theorem noAsc35 : AscSpec.noAsc 35 (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
theorem noAsc : AscSpec.noAsc 3 (SrcGen.W0.length + 1) SrcGen.W0 = true ∧ AscSpec.noAsc 35 (SrcGen.W0.length + 1) SrcGen.W0 = true := ⟨noAsc3, noAsc35⟩

set_option maxRecDepth 200000 in
/-- C's own text has a `;` for every `let` -/
theorem bal : LexSpec.bal SrcGen.W0 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- no def of C is named like a root name of Lean (NameSpec; the kernel checks on its token words that every def name
is one character or has a digit or `_` second, `NameSpec.short`, which no root name is) -/
theorem names : NameSpec.namesOk SrcGen.W0 = true := NameSpec.namesOk_short (by decide +kernel)

set_option maxRecDepth 200000 in
/-- C's own text has no structure, no brace or `⟨ ⟩` and no `x.f` -/
theorem noTy : TypSpec.noTy (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's own text does not use `Option` -/
theorem noOpt : DotSpec.hasOpt (SrcGen.W0.length + 1) SrcGen.W0 = false := by decide +kernel

end SrcFacts
