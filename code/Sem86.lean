-- SPDX-License-Identifier: GPL-2.0-only
import X86K.XRelease
import Nano.Expr.EvSem
import ProofLemmas
/-! # What a compiled program gives, on x86-64 with the base's work memory -/
namespace Bytes
open Proven.Top Proven.Top.Alloc X86K NanoMain ExprSpec ParSpec
/-- the work memory of the base, start/base.lean: `TOP - WORK` -/
def workRoom : Nat := 0xA0000000 - 0x88000000
/-- **what a compiled program gives for an input**, by the meaning that nano's theorem gives to its text: an output, or nothing if the input is over nano's limit, or the memory or a list is too small for it -/
noncomputable def semOf (src : List UInt8) (comp : CompiledA) (x : List UInt8) : Option (List UInt8) :=
  if 2 ^ 20 < x.length ∨ workRoom < memoryNeeded comp x then none else match pOf src with
    | none => none
    | some p => match Sem κC p x with | .ok l => some l | .error _ => none
theorem semOf_some {src comp x l} (h : semOf src comp x = some l) : x.length ≤ 2 ^ 20 ∧ memoryNeeded comp x ≤ workRoom ∧ ∃ p, pOf src = some p ∧ Sem κC p x = .ok l := by
  unfold semOf at h; split at h
  · cases h
  · rename_i q; split at h
    · cases h
    · rename_i p hp; split at h
      · rename_i l' e; cases h; exact ⟨by omega, by omega, p, hp, e⟩
      · cases h
/-- no output is longer than nano's lists can be -/
theorem semOf_short {src comp x l} (c : compileNanoX86 (SrcC.mk src) = some comp) (h : semOf src comp x = some l) : l.length ≤ 2097152 := by
  obtain ⟨hx, hm, p, hp, hS⟩ := semOf_some h
  unfold compileNanoX86 compileGen at c; split at c
  · rename_i hc; cases c
    obtain ⟨p', hG, hsp, hpo⟩ := src_prog (genOKG_x86 (M := x86K) (X := X86Executable) (W := X86Writable) src hc.1).1 hc.2
    obtain rfl : p' = p := Option.some.inj (hpo.symm.trans hp)
    have hMN : memoryNeeded ⟨genNanoX86 src, 1, fun inp => [.alloc (spaceC src inp)]⟩ x = max 16 (Msp p' x) := by simp [memoryNeeded, peak, inUse, hsp]
    rw [hMN] at hm
    obtain ⟨-, ts, -, hP, -, hL, -⟩ := hG
    exact out_le hP hL hx hS (wb := 2 ^ 31) (by decide) (by decide) (by decide) hm
  · cases c
/-- **a program with nano's proof for the function `f` gives what `f` says**, if it gives anything -/
theorem gives_of {src o comp x l} {f : List UInt8 → List UInt8} (hev : ∀ input, Ev (progOf o) [.l input] mainX (.l (f input))) (he : emitXs src = .ok o) (h : semOf src comp x = some l) : l = f x := by
  obtain ⟨hx, -, p, hp, hS⟩ := semOf_some h
  obtain ⟨p', ds, st, dm, hp', hemit, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  cases hp.symm.trans hp'
  have hin : x.length < 2 ^ 64 := Nat.lt_of_le_of_lt hx (by decide)
  rcases ev_sem (κ := κC) hp hemit hnd hn hm hmn hmp hmr hin (by decide) (hev x) with q | q <;> rw [hS] at q <;> cases q
  rfl
/-- **and it gives something**, if no list on the way gets over nano's limit and the memory is enough -/
theorem gives_all {src o comp x} {f : List UInt8 → List UInt8} (hev : ∀ input, Ev (progOf o) [.l input] mainX (.l (f input))) (he : emitXs src = .ok o) (hx : x.length ≤ 2 ^ 20) (cap : NoCap src x) (room : memoryNeeded comp x ≤ workRoom) : semOf src comp x = some (f x) := by
  obtain ⟨p, ds, st, dm, hp, hemit, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  have hin : x.length < 2 ^ 64 := Nat.lt_of_le_of_lt hx (by decide)
  rcases ev_sem (κ := κC) hp hemit hnd hn hm hmn hmp hmr hin (by decide) (hev x) with q | q
  · unfold semOf; rw [if_neg (by omega), hp]; dsimp only; rw [q]
  · exact absurd q (cap p hp)
/-- a program with the function `f` gives up only if its output is over nano's limit -/
def Answers (src : List UInt8) (comp : CompiledA) (f : List UInt8 → List UInt8) : Prop :=
  compileNanoX86 (SrcC.mk src) = some comp → ∀ x, x.length ≤ 2 ^ 20 → (f x).length ≤ 2 ^ 21 → semOf src comp x ≠ none
/-- a program never gives up, for inputs with `C` -/
def AnswersIf (src : List UInt8) (comp : CompiledA) (C : List UInt8 → Prop) : Prop :=
  compileNanoX86 (SrcC.mk src) = some comp → ∀ x, x.length ≤ 2 ^ 20 → C x → semOf src comp x ≠ none
/-- as `Answers`, for `sort`: or if it got more than 100000 lines -/
def AnswersFew (src : List UInt8) (comp : CompiledA) (f : List UInt8 → List UInt8) : Prop :=
  compileNanoX86 (SrcC.mk src) = some comp → ∀ x, x.length ≤ 2 ^ 20 → (f x).length ≤ 2 ^ 21 → (x.drop 1).count 10 ≤ 100000 → semOf src comp x ≠ none
end Bytes
