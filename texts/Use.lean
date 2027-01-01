-- SPDX-License-Identifier: GPL-2.0-only
import End_sys
import End_show
import End_words
import End_fat
import End_boxtables
import End_boxgates
import SandCalls
/-! # The six theorems in the place where they are needed: `Programs.sem`
The number of a program is its place in the table of the image. -/
namespace Texts
open Sand Sand.Bytes Proven.Top Proven.Top.Alloc X86K NanoMain ExprSpec
noncomputable def src : Nat → List UInt8
  | 0 => Txt.sys.nano.src
  | 1 => Txt.show.nano.src
  | 2 => Txt.words.nano.src
  | 3 => Txt.fat.nano.src
  | 4 => Txt.boxtables.nano.src
  | 5 => Txt.boxgates.nano.src
  | _ => []
theorem sem [P : Progs] (comp : Nat → Proven.Top.Alloc.CompiledA) :
    ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = P.sem k x := fun k hk x l h => by
  match k, hk with
  | 0, _ => rw [P.sys]; exact Texts.sys _ x l h
  | 1, _ => rw [P.shows]; exact Texts.«show» _ x l h
  | 2, _ => rw [P.words]; exact Texts.words _ x l h
  | 3, _ => rw [P.fat]; exact Texts.fat _ x l h
  | 4, _ => rw [P.tables]; exact Texts.boxtables _ x l h
  | 5, _ => rw [P.gates]; exact Texts.boxgates _ x l h
/-- the functions of the six texts, with the places of the programs left open -/
@[reducible] def ours (at' : Nat → UInt64) : Progs := ⟨at', sixGive, fun x => (six_give x).1, fun x => (six_give x).2.1, fun x => (six_give x).2.2.2.2.1, fun x => (six_give x).2.2.2.2.2, fun x => (six_give x).2.2.1, fun x => (six_give x).2.2.2.1⟩
/-- `Programs` with `sem` no longer assumed. What is left: nano's compiler gives these programs, and they lie where `P` says -/
theorem programs (at' : Nat → UInt64) (comp : Nat → Proven.Top.Alloc.CompiledA) (code : UInt64 → Option UInt8)
    (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k))
    (low : ∀ k < 6, Sand.Code.PROGRAMS ≤ (at' k).toNat ∧ (at' k).toNat % 4 = 0)
    (high : ∀ k < 6, (at' k).toNat + (comp k).code.length ≤ Sand.Code.REC)
    (bytes : ∀ k < 6, ∀ i (h : i < (comp k).code.length), code (at' k + i.toUInt64) = some (comp k).code[i]) :
    Programs (ours at') src comp code :=
  ⟨made, @sem (ours at') comp, low, high, bytes⟩
end Texts
#print axioms Texts.sem
#print axioms Texts.programs
