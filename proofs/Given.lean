-- SPDX-License-Identifier: GPL-2.0-only
import Reread
import Loading
/-! # Three rounds behind Enter: the state in which the typed rights are given
Behind Worded.lean and Reread.lean state 17 is there (`given_met`), where `machine_typed` and `kraken_typed` begin. What `sys` answers in the last round is computed word by word (`word_r`, `word_w`): in one go the kernel would need too much memory. -/
set_option autoImplicit false
namespace Sys
/-- one word `r:..` of the line, at `p`: it ends at `e`, means `z` blocks from `a` on -/
theorem word_r {n : Nat} {x : List UInt8} {p r w e z a : UInt64} {o : List UInt8} (h0 : rd x p = 114) (h1 : rd x (p + 1) = 58) (he : wend 256 x p = e) (hz : many x (p + 2) e = z) (ha : begins x (p + 2) e = a) (z0 : (z == 0) = false) (r8 : (r == 8) = false) :
    rights (n + 1) x p r w o = rights n x (e + 1) (r + 1) w (pk x (nEW x + 16 + 0 + 16 * r + 8) z (pk x (nEW x + 16 + 0 + 16 * r) a o)) := by
  rw [rights]; simp [h0, h1, he, hz, ha, z0, r8]
/-- and one word `w:..` -/
theorem word_w {n : Nat} {x : List UInt8} {p r w e z a : UInt64} {o : List UInt8} (h0 : rd x p = 119) (h1 : rd x (p + 1) = 58) (he : wend 256 x p = e) (hz : many x (p + 2) e = z) (ha : begins x (p + 2) e = a) (z0 : (z == 0) = false) (w8 : (w == 8) = false) :
    rights (n + 1) x p r w o = rights n x (e + 1) r (w + 1) (pk x (nEW x + 16 + 128 + 16 * w + 8) z (pk x (nEW x + 16 + 128 + 16 * w) a o)) := by
  rw [rights]; simp [h0, h1, he, hz, ha, z0, w8]
/-- the first word that is no right: the name of the program -/
theorem word_name {n : Nat} {x : List UInt8} {p r w : UInt64} {o : List UInt8} (h1 : (rd x (p + 1) == 58) = false) : rights (n + 1) x p r w o = name x p (pk x (nEW x + 8) w (pk x (nEW x) r o)) := by
  rw [rights]; simp [h1]
def r27 : List Rec := recs% m x27
def x28 : List UInt8 := bytes% (acts 0 D0 r27 (M27, x27)).2
def M28 : Mem := (acts 0 D0 r27 (M27, x27)).1
/-- the other direction of `alike_ok` -/
theorem alike_yes (x : List UInt8) (n : Nat) : ∀ (a b : UInt64), (∀ (i : Nat), i < n → l8 x (a + 8 * UInt64.ofNat i) = l8 x (b + 8 * UInt64.ofNat i)) → alike n x a b = 1 := by
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    intro a b h; unfold alike; rw [if_pos (by have := h 0 (by omega); simpa using this)]
    refine ih _ _ fun i hi => ?_
    have e : ∀ (a : UInt64), a + 8 + 8 * UInt64.ofNat i = a + 8 * UInt64.ofNat (i + 1) := fun a => by rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc]; congr 1; exact UInt64.add_comm _ _
    rw [e, e]; exact h (i + 1) (by omega)
theorem same_bytes : (x27.drop 1296).take 272 = (x27.drop 1792).take 272 := by decide +kernel
/-- the limits in block 1 are the ones that were read at the start -/
theorem same_limits (i : Nat) (h : i < 34) : l8 x27 (1296 + 8 * UInt64.ofNat i) = l8 x27 (1792 + 8 * UInt64.ofNat i) := by
  have t : ∀ (a : UInt64), a.toNat ≤ 1792 → (a + 8 * UInt64.ofNat i).toNat = a.toNat + 8 * i := fun a ha => by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  have t1 := t 1296 (by decide); have t2 := t 1792 (by decide); simp only [UInt64.reduceToNat] at t1 t2
  refine UInt64.toNat_inj.1 ?_; rw [l8_look _ _ (by omega), l8_look _ _ (by omega), t1, t2]
  refine n8_congr fun k hk => ?_
  have e := congrArg (fun l => l.getD (8 * i + k) 0) same_bytes
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, ite_eq_left (show 8 * i + k < 272 by omega)] at e
  unfold look; simp only [List.getD_eq_getElem?_getD]; rw [Nat.add_assoc, Nat.add_assoc]; exact e
theorem out_27 : m x27 = List.flatMap enc r27 := by
  rw [m_6' (by decide +kernel), again, alike_yes x27 34 1296 1792 same_limits, ite_eq_left (by decide +kernel), front]
  rw [show says x27 512 0x7379656B 2 0x3A7379 = 0 by decide +kernel, show says x27 (512 + 6 * 0) 0x72616873 3 0x3A6572 = 0 by decide +kernel, show (512 + 6 * 0 + 7 * 0 : UInt64) = 512 from rfl, show (0 + 2 * 0 : UInt64) = 0 from rfl]
  rw [word_r (n := 16) (p := 512) (e := 515) (z := 8) (a := 2568) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl]
  rw [word_w (n := 15) (p := 515 + 1) (e := 519) (z := 8) (a := 2568) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl]
  rw [word_name (n := 14) (by decide +kernel)]
  decide +kernel
theorem in_27 : (acts 0 D0 r27 (M27, x27)).2 = x28 := by decide +kernel
section
variable {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q)
include same
theorem round_26 : Round ⟨M26, d, x26⟩ ⟨M27, d, x27⟩ := step out_26 in_26 rfl (cans_easy same (by decide +kernel))
theorem round_27 : Round ⟨M27, d, x27⟩ ⟨M28, d, x28⟩ := step out_27 in_27 rfl (cans_easy same (by decide +kernel))
/-- **the state in which the rights are given that the line `r:2 w:2 S a x` means** -/
theorem given_met (full : ∀ (q : Nat), (d 0 q).length = 512) : (Start ⟨M0, d, x0⟩) ∧ (Rounds ⟨M0, d, x0⟩ ⟨M28, d, x28⟩) ∧ (phase ⟨M28, d, x28⟩ = 17) ∧ (typed x28 = ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩) := by
  have T := entered_met same full
  obtain ⟨p, k, _⟩ := typed_named T.start T.rounds T.waits T.key T.some T.most T.whole T.last (round_25 same) (round_26 same) (round_27 same) T.means
  exact ⟨start0, .more (.more (.more (reached same) (round_25 same)) (round_26 same)) (round_27 same), p, k⟩
end
end Sys
