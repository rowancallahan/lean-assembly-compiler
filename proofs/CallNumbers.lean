-- SPDX-License-Identifier: GPL-2.0-only
import CallTen
/-! # nano/next/call.lean: `wc`: the numbers that it reads, and the lines that it writes -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-! ## The options stand alone in front -/
theorem options_own (F W cs : Text) (as : List Text) : ∀ l ops, options F W cs as = some (l, ops) → ∀ p, as = p ++ ops → options F W cs p = some (l, []) := by
  have ad : ∀ {o : UInt8 × Text} {s : Option (List (UInt8 × Text) × List Text)} {l ops}, _root_.add o s = some (l, ops) → ∃ l', s = some (l', ops) ∧ l = o :: l' := fun {o s l ops} h => by
    cases s with | none => simp [_root_.add] at h | some p => obtain ⟨p1, p2⟩ := p; simp [_root_.add] at h; exact ⟨p1, by rw [h.2], h.1.symm⟩
  have nil : ∀ {ops p : List Text}, ops = p ++ ops → p = [] := fun h => List.eq_nil_of_length_eq_zero (by have := congrArg List.length h; simp at this; simp [this])
  have pre : ∀ {a : Text} {as ops p : List Text}, ops <:+ as → a :: as = p ++ ops → ∃ q, p = a :: q ∧ as = q ++ ops := fun {a as ops p} s h => by
    cases p with
    | nil => have := s.length_le; have := congrArg List.length h; simp at this; omega
    | cons b q => simp at h; exact ⟨q, by rw [h.1], h.2⟩
  induction cs, as using options.induct F W with
  | case1 c cs as hc ih => intro l ops h p e; rw [options_cons, if_pos hc] at h; obtain ⟨l', h1, rfl⟩ := ad h; rw [options_cons, if_pos hc, ih _ _ h1 p e]; rfl
  | case2 c cs as hc hw hne ih => intro l ops h p e; rw [options_cons, if_neg hc, if_pos hw, if_pos hne] at h; obtain ⟨l', h1, rfl⟩ := ad h; rw [options_cons, if_neg hc, if_pos hw, if_pos hne, ih _ _ h1 p e]; rfl
  | case3 c cs hc hw hne => intro l ops h; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; simp at h
  | case4 c cs hc hw hne a as ih =>
    intro l ops h p e; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; obtain ⟨l', h1, rfl⟩ := ad h
    obtain ⟨q, rfl, e'⟩ := pre (options_suffix _ _ _ _ _ _ h1) e
    rw [options_cons, if_neg hc, if_pos hw, if_neg hne]; dsimp only; rw [ih _ _ h1 q e']; rfl
  | case5 c cs as hc hw => intro l ops h; rw [options_cons, if_neg hc, if_neg hw] at h; simp at h
  | case6 =>
    intro l ops h p e; rw [options.eq_def] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
    simp at e; rw [e, options.eq_def]
  | case7 as =>
    intro l ops h p e; rw [options.eq_def] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨q, rfl, e'⟩ := pre (List.suffix_refl _) e; rw [nil e', options.eq_def]; rfl
  | case8 c cs as hne ih =>
    intro l ops h p e; rw [options] at h
    · obtain ⟨q, rfl, e'⟩ := pre (options_suffix _ _ _ _ _ _ h) e
      rw [options]
      · exact ih _ _ h q e'
      · exact hne
    · exact hne
  | case9 a as h1 h2 =>
    have k : options F W [] (a :: as) = some ([], a :: as) := by clear pre nil ad; rw [options.eq_def]; split <;> simp_all
    intro l ops h p e
    rw [k] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; rw [nil e, options.eq_def]
/-! ## Numbers in what the program gave -/
def isDigit (b : UInt8) : Prop := 48 ≤ b ∧ b ≤ 57
def val (d : Text) (v : Nat) : Nat := d.foldl (fun a b => a * 10 + (b.toNat - 48)) v
theorem val_ge (d : Text) : ∀ v, v ≤ val d v := by induction d with | nil => intro v; exact Nat.le_refl _ | cons b d ih => intro v; have := ih (v * 10 + (b.toNat - 48)); show v ≤ val d (v * 10 + (b.toNat - 48)); omega
theorem val_app (a b : Text) (v : Nat) : val (a ++ b) v = val b (val a v) := by simp [val]
theorem digits_all (n : Nat) : (∀ b ∈ digits n, isDigit b) ∧ val (digits n) 0 = n := by
  have one : ∀ k, k < 10 → ((48 + k).toUInt8).toNat = 48 + k := fun k h => by simp; omega
  have d1 : ∀ k, k < 10 → isDigit (48 + k).toUInt8 := fun k h => by unfold isDigit; rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, one k h]; exact ⟨by show 48 ≤ _; omega, by show _ ≤ 57; omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]; split
    · rename_i h; exact ⟨fun b hb => by rw [List.mem_singleton.1 hb]; exact d1 n h, by show 0 * 10 + (_ - 48) = n; rw [one n h]; omega⟩
    · obtain ⟨a, b⟩ := ih (n / 10) (by omega)
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_append.1 hc with h | h
        · exact a c h
        · rw [List.mem_singleton.1 h]; exact d1 _ (Nat.mod_lt _ (by decide))
      · rw [val_app, b]; show n / 10 * 10 + (_ - 48) = n; rw [one _ (Nat.mod_lt _ (by decide))]; omega
theorem num_eq (d : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text} (v : UInt64), Seg x i e (d ++ r) → (∀ b ∈ d, isDigit b) → (∃ c q, r = c :: q ∧ ¬ isDigit c) → d.length < n → val d v.toNat < 2 ^ 64 → (num n x i v).v.toNat = val d v.toNat ∧ Seg x (num n x i v).i e r := by
  induction d with
  | nil =>
    intro n x i e r v h _ hr hn _; obtain ⟨c, q, rfl, hc⟩ := hr
    cases n with | zero => simp at hn | succ n =>
      have s := Seg.cons h
      have : (decide (48 ≤ rd x i) && decide (rd x i ≤ 57)) = false := by
        rw [s.2.1, Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
        unfold isDigit at hc; rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at hc; by_cases z : 48 ≤ c.toNat
        · exact .inr fun q => hc ⟨z, q⟩
        · exact .inl z
      unfold num; rw [this, if_neg (by decide)]; exact ⟨rfl, h⟩
  | cons b d ih =>
    intro n x i e r v h hd hr hn hv
    cases n with | zero => simp at hn | succ n =>
      have s := Seg.cons h
      obtain ⟨b1, b2⟩ := hd b (by simp); rw [UInt8.le_iff_toNat_le] at b1 b2
      have b1 : 48 ≤ b.toNat := b1; have b2 : b.toNat ≤ 57 := b2
      have : (decide (48 ≤ rd x i) && decide (rd x i ≤ 57)) = true := by rw [s.2.1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]; exact ⟨b1, b2⟩
      have hv' : val d (v.toNat * 10 + (b.toNat - 48)) < 2 ^ 64 := hv
      have ge := val_ge d (v.toNat * 10 + (b.toNat - 48))
      have w : (v * 10 + (rd x i - 48)).toNat = v.toNat * 10 + (b.toNat - 48) := by
        rw [s.2.1, UInt64.toNat_add, UInt64.toNat_mul, sub_nat (by rw [UInt8.toNat_toUInt64]; exact b1), UInt8.toNat_toUInt64]
        show (v.toNat * 10 % _ + (b.toNat - 48)) % _ = _; omega
      unfold num; rw [this, if_pos rfl]
      have := ih n (v * 10 + (rd x i - 48)) s.2.2.1 (fun c hc => hd c (by simp [hc])) hr (by simp at hn; omega) (by rw [w]; exact hv')
      rw [w] at this; exact this
theorem blank_eq (k : Nat) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text}, Seg x i e (List.replicate k 32 ++ r) → (∃ c q, r = c :: q ∧ c ≠ 32) → k < n → Seg x (blank n x i) e r := by
  induction k with
  | zero =>
    intro n x i e r h hr hn; obtain ⟨c, q, rfl, hc⟩ := hr
    cases n with | zero => simp at hn | succ n =>
      have s := Seg.cons h
      unfold blank; rw [s.2.1, if_neg (by rw [beq_iff_eq]; intro z; exact hc ((eqn c 32 (by decide)).mp z))]; exact h
  | succ k ih =>
    intro n x i e r h hr hn
    cases n with | zero => simp at hn | succ n =>
      rw [List.replicate_succ, List.cons_append] at h
      have s := Seg.cons h
      unfold blank; rw [s.2.1, if_pos (by rfl)]; exact ih n s.2.2.1 hr (by omega)
end Call
