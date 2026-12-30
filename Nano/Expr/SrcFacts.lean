/- Nano/Expr/SrcFacts: the kernel-checked facts about C's own source text `SrcGen.X0` (its words `SrcGen.W0`, tokens
`SrcGen.T0`, AST `Cert.PC.all`) that the desugar and numeral steps need: no `match`, no `let x := []`, no step clause
first, no `_`, no `with`, no `fun`, fewer than 2^24 words, only plain conditions, no operator form, no structure, a `;` for every `let`, NumSpec-valid numerals, no def named like a root name of Lean.  One module
for both users (SelfSrc: machine-independent; SelfC: RISC-V), so each `decide +kernel` runs once and outside the two
modules (Testing/notes/BUILD_SPEED.md).  Each check is one kernel run over all of C's words, so its memory grows with C
(at 672 defs, 286,411 words: about 10 GB each, `noOp` 11.2, `noFun` 12.4); a 15 GB machine ends at about 13.7 GB, so the next step
is to split them over parts of `SrcGen.W0` as Cert/Num*.lean does for the numerals. -/
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.DsTop
import Nano.Parser.NumSpec
import Nano.SelfHost.Cert.Num
/-! `FunSpec.chk` carries its answer to the end without a look at it, which costs the kernel 13.7 GB on C's text; `plain` looks at each word (12.4 GB). -/
namespace FunSpec
open DsSpec
def plain : Nat → List UInt64 → Nat → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | f + 1, ts, z => match splitTok ts with
    | none => false
    | some (a, r) =>
      if z = 2 ∧ a.head? = some 14 ∧ a ≠ WILD ∧ (a ∈ ctors ∨ dup f r a = true) then false
      else if (70 < a.headD 0 ∧ a.headD 0 < 74) ∨ (a = [8] ∧ hdK r = true) then false
      else match (if a = [18] then 2 else if a = [2] then 1 else if a = [6] ∧ z = 1 then 2 else if a = [19] ∨ a = [9] then 0 else if z = 2 then 2 else 0) with
        | 0 => plain f r 0
        | 1 => plain f r 1
        | z + 2 => plain f r (z + 2)
theorem chk_plain : ∀ (f : Nat) (ts : List UInt64) (z : Nat), plain f ts z = true → chk f ts z 1 = 1
  | 0, _, _, h => by simp [plain] at h
  | _ + 1, [], _, _ => by simp [chk]
  | f + 1, t :: ts, z, h => by
    unfold plain at h; unfold chk
    rcases hs : splitTok (t :: ts) with _ | ⟨a, r⟩ <;> rw [hs] at h <;> simp only at h ⊢
    · cases h
    split at h
    · cases h
    rename_i h1; rw [ite_eq_right h1]
    split at h
    · cases h
    rename_i h2; rw [ite_eq_right h2]
    generalize (if a = [18] then 2 else if a = [2] then 1 else if a = [6] ∧ z = 1 then 2 else if a = [19] ∨ a = [9] then 0 else if z = 2 then 2 else 0) = z' at h ⊢
    rcases z' with _ | _ | z' <;> exact chk_plain f r _ h
end FunSpec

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
/-- C's own text does not use `Bytes` -/
theorem noByt : BytSpec.has (SrcGen.W0.length + 1) SrcGen.W0 = false := by decide +kernel
theorem start : StrSpec.start SrcGen.W0 = true := by decide +kernel
theorem noTxt : StrSpec.has (SrcGen.W0.length + 1) SrcGen.W0 = false := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has only plain conditions (`<`, `==`) and no condition token -/
theorem noRw : DsSpec.noRw (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has no prefix operator -/
theorem noOp : OpSpec.noOp (SrcGen.W0.length + 1) SrcGen.W0 [] = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own defs are plain: no `fun`, no equations on names, no constructor name or repeated name in a pattern -/
theorem noFun : FunSpec.chk (SrcGen.W0.length + 1) SrcGen.W0 0 1 = 1 := FunSpec.chk_plain _ _ _ (by decide +kernel)
/-- C's numerals mean what Lean's mean (NumSpec on its AST): checked in generated parts of 64 defs (Cert/Num*.lean,
gen_cert.py), which grow with C by themselves -/
theorem num : NumSpec.numOkP Cert.PC.all = true := Cert.num_ok

set_option maxRecDepth 200000 in
/-- C's own text has no `let x : UInt64 :=` -/
theorem noAsc3 : AscSpec.noAsc AscSpec.IDN (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
set_option maxRecDepth 200000 in
/-- C's own text has no `let x : Nat :=` -/
theorem noAsc35 : AscSpec.noAsc AscSpec.IDK (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel
theorem noAsc : AscSpec.noAsc AscSpec.IDN (SrcGen.W0.length + 1) SrcGen.W0 = true ∧ AscSpec.noAsc AscSpec.IDK (SrcGen.W0.length + 1) SrcGen.W0 = true := ⟨noAsc3, noAsc35⟩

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

set_option maxRecDepth 200000 in
/-- C's own text builds no list (`BldSpec`) -/
theorem noBld : BldSpec.has 0 (SrcGen.W0.length + 1) SrcGen.W0 = false ∧ BldSpec.anyBare (SrcGen.W0.length + 1) SrcGen.W0 = false := by decide +kernel

end SrcFacts
