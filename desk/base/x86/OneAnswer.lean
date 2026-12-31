-- SPDX-License-Identifier: GPL-2.0-only
import Sem86
/-! # `on_x86` can fail: it cannot be true of a code with two different answers, nor before the first instruction -/
namespace Bytes
open Proven.Top Proven.Top.Alloc X86K NanoMain ExprSpec
set_option autoImplicit false
/-- what `on_x86` (../../x86.sh) says of a code, for the function `f` -/
def CodeClaim (code : List UInt8) (f : List UInt8 → List UInt8) : Prop := ∀ (input : List UInt8) (start : x86K.State) (call : Call), StartCorrect x86K start call code input → LoaderMaps X86Executable X86Writable start call code → input.length ≤ 2 ^ 20 → (f input).length ≤ 2 ^ 21 → 33555255 ≤ call.workLength → (f input).length ≤ call.outputLength →
  ∃ finish, Finishes x86K start call (f input) finish
theorem runs_same {s a b : x86K.State} (h : Runs x86K s a) (ha : Halted x86K a) : Runs x86K s b → Halted x86K b → a = b := by
  induction h with
  | stop => intro k _; cases k with | stop => rfl | step e _ => rw [show x86K.step _ = none from ha] at e; cases e
  | step e _ ih => intro k hb; cases k with
    | stop => rw [show x86K.step _ = none from hb] at e; cases e
    | step e' k => cases e.symm.trans e'; exact ih ha k hb
/-- one start has one answer -/
theorem one_answer {s : x86K.State} {call : Call} {l l' : List UInt8} {a b : x86K.State} (h : Finishes x86K s call l a) (k : Finishes x86K s call l' b) (hl : l.length < 2 ^ 64) (hl' : l'.length < 2 ^ 64) : l = l' := by
  obtain ⟨r, _, _, m, n, _, _, _, x⟩ := h; obtain ⟨r', _, _, m', n', _, _, _, x'⟩ := k
  cases runs_same r x r' x'
  have e := congrArg UInt64.toNat (n.symm.trans n'); simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at e; rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at e
  rw [e] at m; exact Option.some.inj (m.symm.trans m')
/-- **a code that does what `g` says is not one that does what `f` says**, if there is one start with an input for which they differ -/
theorem claim_wrong {code : List UInt8} {f g : List UInt8 → List UInt8} (h : CodeClaim code g) {input : List UInt8} {start : x86K.State} {call : Call} (sc : StartCorrect x86K start call code input) (lm : LoaderMaps X86Executable X86Writable start call code) (small : input.length ≤ 2 ^ 20) (work : 33555255 ≤ call.workLength)
    (sf : (f input).length ≤ 2 ^ 21 ∧ (f input).length ≤ call.outputLength) (sg : (g input).length ≤ 2 ^ 21 ∧ (g input).length ≤ call.outputLength) (ne : f input ≠ g input) : ¬ CodeClaim code f := fun k => by
  obtain ⟨a, x⟩ := k input start call sc lm small sf.1 work sf.2; obtain ⟨b, y⟩ := h input start call sc lm small sg.1 work sg.2
  exact ne (one_answer x y (Nat.lt_of_le_of_lt sf.1 (by decide)) (Nat.lt_of_le_of_lt sg.1 (by decide)))
/-- the end is not there at the start already: there the machine is at the first byte of the code, and at the end behind the call -/
theorem not_at_start {code input l : List UInt8} {start : x86K.State} {call : Call} (sc : StartCorrect x86K start call code input) (some' : 0 < code.length) : ¬ Finishes x86K start call l start := fun h => by
  have e := h.2.1; have := sc.returnOutsideCode; rw [e] at this; unfold Apart at this; dsimp only at this; omega
end Bytes
