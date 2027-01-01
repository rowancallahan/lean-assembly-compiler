-- SPDX-License-Identifier: GPL-2.0-only
import Typing
import Settled
/-! # sys.lean reads a typed line as spec/Typing.lean says
Also at the ends: numbers are at most 12 digits long, so nothing wraps around. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Space Rights Layout digit blocks ofRight letter)
/-- at `p` in the input stands `l`, and then the input ends -/
def Here (x : List UInt8) (p : UInt64) (l : List UInt8) : Prop := (x.drop p.toNat = l) ∧ (p.toNat ≤ x.length) ∧ (x.length < 4294967296)
section
variable {x : List UInt8} {p : UInt64} {l : List UInt8} {c : UInt8}
theorem Here.len (h : Here x p l) : p.toNat + l.length = x.length := by obtain ⟨rfl, h, _⟩ := h; rw [List.length_drop]; omega
theorem step_nat (h : Here x p l) {n : Nat} (hn : n ≤ l.length) : (p + UInt64.ofNat n).toNat = p.toNat + n := by
  have a := h.len; have b := h.2.2; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
theorem Here.skip {u v : List UInt8} (h : Here x p (u ++ v)) : Here x (p + UInt64.ofNat u.length) v := by
  have e := step_nat h (n := u.length) (by simp)
  refine ⟨?_, ?_, h.2.2⟩
  · rw [e, ← List.drop_drop, h.1, List.drop_left]
  · rw [e]; have := h.len; rw [List.length_append] at this; omega
theorem Here.next (h : Here x p (c :: l)) : Here x (p + 1) l := h.skip (u := [c])
theorem Here.head (h : Here x p (c :: l)) : rd x p = c.toUInt64 := by
  have e := congrArg (fun q => q.getD 0 0) h.1; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at e
  unfold rd; rw [List.getD_eq_getElem?_getD, e]; rfl
theorem Here.end' (h : Here x p []) : rd x p = 0 := by
  have a := h.len; unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at a; omega)]; rfl
theorem next_place (k : Nat) : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
  apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
theorem place_zero : p + UInt64.ofNat 0 = p := by apply UInt64.toNat_inj.1; simp
theorem digit_iff (c : UInt8) : ((48 ≤ c.toUInt64 && c.toUInt64 ≤ 57) = true) ↔ digit c := by
  unfold digit; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64]; exact Iff.rfl
theorem byte_is (c : UInt8) (n : Nat) (hn : n < 256) : ((c.toUInt64 == UInt64.ofNat n) = true) ↔ c = UInt8.ofNat n := by
  rw [beq_iff_eq]; constructor
  · intro h; have := congrArg UInt64.toNat h; apply UInt8.toNat_inj.1; simp at this ⊢; omega
  · intro h; subst h; apply UInt64.toNat_inj.1; simp; omega
/-- where the digits end, at most `n` of them -/
theorem digits_at (n : Nat) : ∀ (p : UInt64) (l : List UInt8), Here x p l → ∃ (u v : List UInt8), (l = u ++ v) ∧ (∀ c ∈ u, digit c) ∧ (u.length ≤ n) ∧ (digits n x p = p + UInt64.ofNat u.length) ∧ ((u.length = n) ∨ (∀ (c : UInt8) (r : List UInt8), v = c :: r → ¬ digit c)) := by
  induction n with
  | zero => intro p l h; exact ⟨[], l, rfl, by simp, by simp, by rw [digits]; exact place_zero.symm, .inl rfl⟩
  | succ n ih =>
    intro p l h; cases l with
    | nil => exact ⟨[], [], rfl, by simp, by simp, by rw [digits, h.end']; exact place_zero.symm, .inr (by simp)⟩
    | cons c r =>
      rw [digits, h.head]
      by_cases d : digit c
      · rw [if_pos ((digit_iff c).2 d)]; obtain ⟨u, v, e, hu, hn, hd, hv⟩ := ih _ _ h.next
        exact ⟨c :: u, v, by rw [e]; rfl, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨d, hu⟩, by simp; omega, by rw [hd, next_place]; rfl, hv.imp (by simp) id⟩
      · rw [if_neg (mt (digit_iff c).1 d)]; exact ⟨[], c :: r, rfl, by simp, by simp, place_zero.symm, .inr (by intro c' r' e; cases e; exact d)⟩
/-- the number that these digits write, behind `a` -/
theorem num_at (n : Nat) : ∀ (p a : UInt64) (u v : List UInt8), Here x p (u ++ v) → (∀ c ∈ u, digit c) → u.length ≤ n → (a.toNat + 1) * 10 ^ u.length < 18446744073709551616 →
    (num n x p (p + UInt64.ofNat u.length) a).toNat = u.foldl (fun a c => a * 10 + (c.toNat - 48)) a.toNat := by
  induction n with
  | zero => intro p a u v _ _ hn _; have : u = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro p a u v h hu hn big; cases u with
    | nil => rw [num, List.length_nil, place_zero, if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega)]; rfl
    | cons c u =>
      have lt : p < p + UInt64.ofNat (c :: u).length := by rw [UInt64.lt_iff_toNat_lt, step_nat h (by simp)]; simp
      have d := hu c (by simp); unfold digit at d; rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at d; simp only [UInt8.reduceToNat] at d
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (10 ^ u.length), ← Nat.mul_assoc] at big
      have p1 : 0 < 10 ^ u.length := Nat.pow_pos (by decide)
      have b2 : (a.toNat + 1) * 10 < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ p1) big
      have e : (a * 10 + (rd x p - 48)).toNat = a.toNat * 10 + (c.toNat - 48) := by
        rw [Here.head h, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
      rw [num, if_pos lt, List.length_cons, ← next_place, ih (p + 1) _ u v (Here.next h) (fun c hc => hu c (by simp [hc])) (by simpa using hn) ?_, e]; · rfl
      rw [e]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) big
/-- where the word ends -/
theorem wend_at (n : Nat) : ∀ (p : UInt64) (w r : List UInt8), Here x p (w ++ 0 :: r) → 0 ∉ w → w.length < n → wend n x p = p + UInt64.ofNat w.length := by
  induction n with
  | zero => intro p w r _ _ h; omega
  | succ n ih =>
    intro p w r h z hn; cases w with
    | nil => rw [wend, Here.head h, if_pos (by decide)]; exact place_zero.symm
    | cons c w =>
      have c0 : c ≠ 0 := fun e => z (by simp [e])
      have n0 : ¬ (c.toUInt64 == 0) = true := mt (byte_is c 0 (by decide)).1 c0
      rw [wend, Here.head h, if_neg n0, ih _ w r (Here.next h) (fun m => z (by simp [m])) (by simpa using hn), next_place]; rfl
/-! ## Numbers -/
theorem number_of {u v : List UInt8} (hu : ∀ c ∈ u, digit c) (hn : u.length ≤ 12) (hv : (u.length = 12) ∨ (∀ (c : UInt8) (r : List UInt8), v = c :: r → ¬ digit c)) : Sandbox.number (u ++ v) = if (u ≠ []) ∧ (v = []) then some (Sandbox.value u) else none := by
  unfold Sandbox.number; cases v with
  | nil => rw [List.append_nil]; by_cases e : u = []
           · simp [e]
           · rw [if_pos ⟨e, hn, hu⟩, if_pos ⟨e, rfl⟩]
  | cons c r =>
    rw [if_neg (show ¬ ((u ≠ []) ∧ (c :: r = [])) from fun h => by simp at h), if_neg]
    rintro ⟨_, l, d⟩; rcases hv with e | e
    · rw [List.length_append, List.length_cons] at l; omega
    · exact e c r rfl (d c (by simp))
theorem value_small {u : List UInt8} (hu : ∀ c ∈ u, digit c) (hn : u.length ≤ 12) : (1 : Nat) * 10 ^ u.length < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)) (by decide)
theorem digit_not {c : UInt8} (h : digit c) : (c ≠ 45) ∧ (c ≠ 0) := by unfold digit at h; constructor <;> (rintro rfl; revert h; decide)
/-- a word ends at its 0: digits that begin in it stay in it -/
theorem in_word {u v t r : List UInt8} (e : t ++ 0 :: r = u ++ v) (h : ∀ c ∈ u, digit c) : ∃ (v' : List UInt8), (t = u ++ v') ∧ (v = v' ++ 0 :: r) := by
  rcases List.append_eq_append_iff.1 e with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
  · cases a with
    | nil => exact ⟨[], by simpa using e1.symm, by simpa using e2.symm⟩
    | cons c a => simp only [List.cons_append, List.cons.injEq] at e2; obtain ⟨rfl, _⟩ := e2; exact absurd rfl (digit_not (h 0 (by rw [e1]; simp))).2
  · exact ⟨a, e1, e2⟩
theorem take_digits {u : List UInt8} (h : ∀ c ∈ u, digit c) (v : List UInt8) : (u ++ v).takeWhile (· ≠ 45) = u ++ v.takeWhile (· ≠ 45) := List.takeWhile_append_of_pos (fun c hc => by simpa using (digit_not (h c hc)).1)
theorem drop_digits {u : List UInt8} (h : ∀ c ∈ u, digit c) (v : List UInt8) : (u ++ v).dropWhile (· ≠ 45) = v.dropWhile (· ≠ 45) := List.dropWhile_append_of_pos (fun c hc => by simpa using (digit_not (h c hc)).1)
/-! ## The blocks of a word -/
/-- what the input says about our disk -/
def layIn (x : List UInt8) : Layout := ⟨fun k => if rd x (pt x (UInt64.ofNat k) + 4) = 0 then ⟨0, 0⟩ else ⟨(l4 x (pt x (UInt64.ofNat k) + 8)).toNat, (l4 x (pt x (UInt64.ofNat k) + 12)).toNat⟩, (g x 10).toNat⟩
theorem l4_lt (x : List UInt8) (p : UInt64) : (l4 x p).toNat < 4294967296 := by
  have r : ∀ (q : UInt64), (rd x q).toNat < 256 := fun q => by unfold rd; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  unfold l4; have := r p; have := r (p + 1); have := r (p + 2); have := r (p + 3); simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
theorem same_if {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a b : α} (h : c ↔ d) : (if c then a else b) = (if d then a else b) := by
  by_cases q : c
  · rw [if_pos q, if_pos (h.1 q)]
  · rw [if_neg q, if_neg (mt h.2 q)]
/-- what `many` and `begins` say of a word is what `blocks` says -/
def Same (x : List UInt8) (p e : UInt64) : Option Space → Prop
  | none => many x p e = 0
  | some s => (many x p e ≠ 0) ∧ ((begins x p e).toNat = s.first) ∧ ((many x p e).toNat = s.count)
theorem same_none {e : UInt64} (h : many x p e = 0) : Same x p e none := h
theorem same_some {e : UInt64} {s : Space} (h : many x p e ≠ 0) (b : (begins x p e).toNat = s.first) (c : (many x p e).toNat = s.count) : Same x p e (some s) := ⟨h, b, c⟩
/-- only digits: a partition -/
theorem blocks_part (big : (g x 10).toNat + 1 < 18446744073709551616) {r u : List UInt8} {c0 : UInt8} (h : Here x p (((c0 :: u) ++ []) ++ 0 :: r)) (hu : ∀ c ∈ c0 :: u, digit c) (hn : (c0 :: u).length ≤ 12) (hd : digits 12 x p = p + UInt64.ofNat (c0 :: u).length) :
    Same x p (p + UInt64.ofNat ((c0 :: u) ++ []).length) (blocks (layIn x) ((c0 :: u) ++ [])) := by
  have hv : ((c0 :: u).length = 12) ∨ (∀ (c : UInt8) (r : List UInt8), [] = c :: r → ¬ digit c) := .inr (by simp)
  have eq : ∀ (a b : UInt64), ((a == b) = true) ↔ (a.toNat = b.toNat) := fun a b => by rw [beq_iff_eq]; exact ⟨congrArg _, UInt64.toNat_inj.1⟩
  have h1 : Here x p ((c0 :: u) ++ ([] ++ 0 :: r)) := by rw [← List.append_assoc]; exact h
  have du : (p + UInt64.ofNat (c0 :: u).length).toNat = p.toNat + (c0 :: u).length := step_nat h1 (by simp)
  have de : (p + UInt64.ofNat ((c0 :: u) ++ []).length).toNat = p.toNat + ((c0 :: u) ++ []).length := step_nat h (by simp)
  have num0 : (num 12 x p (p + UInt64.ofNat (c0 :: u).length) 0).toNat = Sandbox.value (c0 :: u) := num_at 12 p 0 _ _ h1 hu hn (value_small hu hn)
  have nu := number_of hu hn hv
  have ndp : ¬ ((p + UInt64.ofNat (c0 :: u).length == p) = true) := fun h => by have := (eq _ _).1 h; rw [du] at this; simp at this
  have first : rd x p = c0.toUInt64 := Here.head h1
  have dc := hu c0 (by simp); have dc' := dc; unfold digit at dc'; rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at dc'; simp only [UInt8.reduceToNat] at dc'
  have dw : ((c0 :: u) ++ []).dropWhile (· ≠ 45) = [] := by rw [drop_digits hu]; rfl
  rw [if_pos ⟨by simp, rfl⟩] at nu
  have m1 : many x p (p + UInt64.ofNat ((c0 :: u) ++ []).length) = if (c0 :: u).length = 1 ∧ 49 ≤ c0.toNat ∧ c0.toNat ≤ 52 ∧ rd x (pt x (UInt64.ofNat (c0.toNat - 48)) + 4) ≠ 0 ∧ (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8)).toNat + (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12)).toNat ≤ (layIn x).last + 1 then l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12) else 0 := by
    have sub : rd x p - 48 = UInt64.ofNat (c0.toNat - 48) := by
      apply UInt64.toNat_inj.1; rw [first, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    have lp := l4_lt x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8); have lq := l4_lt x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12)
    have h1' : (p + 1).toNat = p.toNat + 1 := step_nat (n := 1) h1 (by simp)
    unfold many begins; dsimp only; rw [hd, if_neg ndp]; simp only [List.append_nil]
    rw [if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _), sub, first]
    refine same_if ?_
    generalize rd x (pt x (UInt64.ofNat (c0.toNat - 48)) + 4) = kd
    simp only [Bool.and_eq_true, decide_eq_true_eq, eq, bne_iff_ne, UInt64.le_iff_toNat_le, UInt64.toNat_add (l4 x _), UInt64.toNat_add (g x 10), du, h1', UInt8.toNat_toUInt64, UInt64.reduceToNat, layIn]
    by_cases k0 : kd = 0
    · simp [k0]
    simp only [ne_eq, k0, not_false_eq_true, and_true, true_and]
    generalize (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8)).toNat = q1 at *; generalize (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12)).toNat = q2 at *; omega
  have b1 : blocks (layIn x) ((c0 :: u) ++ []) = if ((c0 :: u).length = 1) ∧ (1 ≤ Sandbox.value (c0 :: u)) ∧ (Sandbox.value (c0 :: u) ≤ 4) ∧ (0 < ((layIn x).part (Sandbox.value (c0 :: u))).count) ∧ (((layIn x).part (Sandbox.value (c0 :: u))).first + ((layIn x).part (Sandbox.value (c0 :: u))).count ≤ (layIn x).last + 1) then some ((layIn x).part (Sandbox.value (c0 :: u))) else none := by
    unfold blocks; rw [dw]; dsimp only; rw [nu, List.append_nil]; rfl
  have ly : (layIn x).part (c0.toNat - 48) = if rd x (pt x (UInt64.ofNat (c0.toNat - 48)) + 4) = 0 then ⟨0, 0⟩ else ⟨(l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8)).toNat, (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12)).toNat⟩ := rfl
  have bg : 49 ≤ c0.toNat → (begins x p (p + UInt64.ofNat ((c0 :: u) ++ []).length)).toNat = (l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8)).toNat := fun h49 => by
    have sub : rd x p - 48 = UInt64.ofNat (c0.toNat - 48) := by
      apply UInt64.toNat_inj.1; rw [first, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    unfold begins; rw [hd]; simp only [List.append_nil]; rw [if_pos (beq_self_eq_true _), sub]
  have v1 : u = [] → Sandbox.value (c0 :: u) = c0.toNat - 48 := by rintro rfl; unfold Sandbox.value; simp
  have u1 : (c0 :: u).length = 1 → u = [] := fun h => List.eq_nil_of_length_eq_zero (by simpa using h)
  rw [b1]; generalize l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 12) = q at m1 ly; generalize l4 x (pt x (UInt64.ofNat (c0.toNat - 48)) + 8) = f at m1 ly bg; generalize rd x (pt x (UInt64.ofNat (c0.toNat - 48)) + 4) = kd at m1 ly; generalize p + UInt64.ofNat ((c0 :: u) ++ []).length = e at m1 bg ⊢
  generalize (layIn x).part = P at *; generalize (layIn x).last = z at *; generalize (c0 :: u).length = n at m1 u1 ⊢; generalize Sandbox.value (c0 :: u) = y at v1 ⊢
  by_cases c : (n = 1) ∧ (1 ≤ y) ∧ (y ≤ 4) ∧ (0 < (P y).count) ∧ ((P y).first + (P y).count ≤ z + 1)
  · obtain ⟨n1, y1, y4, cp, le⟩ := c; have ye := v1 (u1 n1); subst ye
    rw [if_pos ⟨n1, y1, y4, cp, le⟩]
    have k0 : kd ≠ 0 := fun k => by rw [ly, if_pos k] at cp; exact absurd cp (by decide)
    rw [if_neg k0] at ly; rw [ly] at cp le ⊢; rw [if_pos ⟨n1, by omega, by omega, k0, le⟩] at m1
    exact same_some (by rw [m1]; intro h; rw [h] at cp; exact absurd cp (Nat.lt_irrefl _)) (bg (by omega)) (by rw [m1])
  · rw [if_neg c]; apply same_none; rw [m1]; split
    · rename_i k; obtain ⟨n1, k1, k2, k0, le⟩ := k; have ye := v1 (u1 n1); subst ye
      rw [if_neg k0] at ly; rw [ly] at c; apply UInt64.toNat_inj.1; rw [UInt64.toNat_zero]
      exact Nat.eq_zero_of_not_pos fun h => c ⟨n1, by omega, by omega, h, le⟩
    · rfl
/-- digits, and something behind them: a range, or refused -/
theorem blocks_range (big : (g x 10).toNat + 1 < 18446744073709551616) {r u : List UInt8} {c0 : UInt8} {c : UInt8} {w : List UInt8} (h : Here x p (((c0 :: u) ++ c :: w) ++ 0 :: r)) (hu : ∀ c ∈ c0 :: u, digit c) (hn : (c0 :: u).length ≤ 12) (hd : digits 12 x p = p + UInt64.ofNat (c0 :: u).length)
    (hv : ((c0 :: u).length = 12) ∨ (∀ (c' : UInt8) (r : List UInt8), c :: w = c' :: r → ¬ digit c')) : Same x p (p + UInt64.ofNat ((c0 :: u) ++ c :: w).length) (blocks (layIn x) ((c0 :: u) ++ c :: w)) := by
  have eq : ∀ (a b : UInt64), ((a == b) = true) ↔ (a.toNat = b.toNat) := fun a b => by rw [beq_iff_eq]; exact ⟨congrArg _, UInt64.toNat_inj.1⟩
  have h1 : Here x p ((c0 :: u) ++ (c :: w ++ 0 :: r)) := by rw [← List.append_assoc]; exact h
  have du : (p + UInt64.ofNat (c0 :: u).length).toNat = p.toNat + (c0 :: u).length := step_nat h1 (by simp)
  have de : (p + UInt64.ofNat ((c0 :: u) ++ c :: w).length).toNat = p.toNat + ((c0 :: u) ++ c :: w).length := step_nat h (by simp)
  have num0 : (num 12 x p (p + UInt64.ofNat (c0 :: u).length) 0).toNat = Sandbox.value (c0 :: u) := num_at 12 p 0 _ _ h1 hu hn (value_small hu hn)
  have nu := number_of hu hn hv
  have ndp : ¬ ((p + UInt64.ofNat (c0 :: u).length == p) = true) := fun h => by have := (eq _ _).1 h; rw [du] at this; simp at this
  have h2 : Here x (p + UInt64.ofNat (c0 :: u).length) (c :: (w ++ 0 :: r)) := h1.skip
  have nde : ¬ ((p + UInt64.ofNat (c0 :: u).length == p + UInt64.ofNat ((c0 :: u) ++ c :: w).length) = true) := fun h => by have := (eq _ _).1 h; rw [du, de] at this; simp at this
  rw [if_neg (show ¬ ((c0 :: u ≠ []) ∧ (c :: w = [])) from fun h => by simp at h)] at nu
  by_cases c5 : c = 45
  · subst c5
    have dw : ((c0 :: u) ++ 45 :: w).dropWhile (· ≠ 45) = 45 :: w := by rw [drop_digits hu]; rfl
    have tw : ((c0 :: u) ++ 45 :: w).takeWhile (· ≠ 45) = c0 :: u := by rw [take_digits hu]; simp
    have n1 : Sandbox.number (c0 :: u) = some (Sandbox.value (c0 :: u)) := by
      have := number_of (u := c0 :: u) (v := []) hu hn (.inr (by simp)); rw [List.append_nil, if_pos ⟨by simp, rfl⟩] at this; exact this
    -- the second number
    obtain ⟨a, b, e', ha, hna, hda, hb⟩ := digits_at 12 _ _ h2.next
    obtain ⟨b, rfl, rfl⟩ := in_word e' ha
    replace hb : (a.length = 12) ∨ (∀ (c : UInt8) (r : List UInt8), b = c :: r → ¬ digit c) := hb.imp id fun hb c r' e => hb c (r' ++ 0 :: r) (by rw [e]; rfl)
    have h3 : Here x (p + UInt64.ofNat (c0 :: u).length + 1) (a ++ (b ++ 0 :: r)) := by rw [← List.append_assoc]; exact h2.next
    have n2 := number_of ha hna hb
    have e1 : (p + UInt64.ofNat (c0 :: u).length + 1).toNat = p.toNat + (c0 :: u).length + 1 := (step_nat (n := 1) h2 (by simp)).trans (by rw [du])
    have e2 : (p + UInt64.ofNat (c0 :: u).length + 1 + UInt64.ofNat a.length).toNat = p.toNat + (c0 :: u).length + 1 + a.length := (step_nat h3 (by simp)).trans (by rw [e1])
    have num2 : (num 12 x (p + UInt64.ofNat (c0 :: u).length + 1) (p + UInt64.ofNat (c0 :: u).length + 1 + UInt64.ofNat a.length) 0).toNat = Sandbox.value a := num_at 12 _ 0 a _ h3 ha hna (value_small ha hna)
    have b1 : blocks (layIn x) ((c0 :: u) ++ 45 :: (a ++ b)) = if (a ≠ []) ∧ (b = []) ∧ (Sandbox.value (c0 :: u) ≤ Sandbox.value a) ∧ (Sandbox.value a ≤ (layIn x).last) then some ⟨Sandbox.value (c0 :: u), Sandbox.value a - Sandbox.value (c0 :: u) + 1⟩ else none := by
      unfold blocks; rw [dw]; dsimp only; rw [tw, n1, n2]; by_cases q : (a ≠ []) ∧ (b = [])
      · rw [if_pos q]; simp only [Option.bind_eq_bind, Option.bind_some, q, ne_eq, not_false_eq_true, true_and]
      · rw [if_neg q, if_neg (fun h => q ⟨h.1, h.2.1⟩)]; rfl
    have ends' : ends x p = num 12 x (p + UInt64.ofNat (c0 :: u).length + 1) (p + UInt64.ofNat (c0 :: u).length + 1 + UInt64.ofNat a.length) 0 := by unfold ends; dsimp only; rw [hd, hda]
    have begins' : begins x p (p + UInt64.ofNat ((c0 :: u) ++ 45 :: (a ++ b)).length) = num 12 x p (p + UInt64.ofNat (c0 :: u).length) 0 := by unfold begins; dsimp only; rw [hd, if_neg nde]
    rw [← ends'] at num2; rw [← begins'] at num0
    have m1 : many x p (p + UInt64.ofNat ((c0 :: u) ++ 45 :: (a ++ b)).length) = if (a ≠ []) ∧ (b = []) ∧ (Sandbox.value (c0 :: u) ≤ Sandbox.value a) ∧ (Sandbox.value a ≤ (layIn x).last) then ends x p - begins x p (p + UInt64.ofNat ((c0 :: u) ++ 45 :: (a ++ b)).length) + 1 else 0 := by
      unfold many; dsimp only; rw [hd, if_neg ndp, if_neg nde]
      refine same_if ?_
      rw [h2.head, hda]; simp only [Bool.and_eq_true, decide_eq_true_eq, eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, num0, num2, e1, e2, de]
      have la : a ≠ [] ↔ 0 < a.length := List.length_pos_iff.symm
      have lb : b = [] ↔ b.length = 0 := List.length_eq_zero_iff.symm
      rw [la, lb]; simp only [List.length_append, List.length_cons, layIn]
      constructor
      · rintro ⟨⟨⟨⟨_, q1⟩, q2⟩, q3⟩, q4⟩; exact ⟨by omega, by omega, q3, q4⟩
      · rintro ⟨q1, q2, q3, q4⟩; exact ⟨⟨⟨⟨by decide, by omega⟩, by omega⟩, q3⟩, q4⟩
    rw [b1]; split
    · rename_i q; rw [if_pos q] at m1; obtain ⟨_, _, q3, q4⟩ := q
      have n : (ends x p - begins x p (p + UInt64.ofNat ((c0 :: u) ++ 45 :: (a ++ b)).length) + 1).toNat = Sandbox.value a - Sandbox.value (c0 :: u) + 1 := by
        have g : Sandbox.value a ≤ (g x 10).toNat := q4
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, num0, num2]; exact q3), num0, num2]; simp only [UInt64.reduceToNat]; omega
      exact ⟨fun h => by rw [m1] at h; rw [h] at n; simp at n, num0, by rw [m1]; exact n⟩
    · rename_i q; show many x p _ = 0; rw [m1, if_neg q]
  · have m0 : many x p (p + UInt64.ofNat ((c0 :: u) ++ c :: w).length) = 0 := by
      unfold many; dsimp only; rw [hd, if_neg ndp, if_neg nde, h2.head]
      rw [if_neg]; simp only [Bool.and_eq_true]; rintro ⟨⟨⟨⟨q, _⟩, _⟩, _⟩, _⟩; exact c5 ((byte_is c 45 (by decide)).1 q)
    have b0 : blocks (layIn x) ((c0 :: u) ++ c :: w) = none := by
      have tk : ((c0 :: u) ++ c :: w).takeWhile (· ≠ 45) = (c0 :: u) ++ c :: w.takeWhile (· ≠ 45) := by rw [take_digits hu, List.takeWhile_cons, if_pos (by simpa using c5)]
      have n3 := number_of hu hn (v := c :: w.takeWhile (· ≠ 45)) (hv.imp id fun hv c' r' e => by cases e; exact hv _ _ rfl)
      rw [if_neg (fun h => by simp at h)] at n3
      unfold blocks; split
      · rw [nu]; rfl
      · rw [tk, n3]; rfl
    rw [b0]; exact m0
theorem blocks_ok (big : (g x 10).toNat + 1 < 18446744073709551616) {t r : List UInt8} (h : Here x p (t ++ 0 :: r)) (z : 0 ∉ t) : Same x p (p + UInt64.ofNat t.length) (blocks (layIn x) t) := by
  obtain ⟨u, v, e, hu, hn, hd, hv⟩ := digits_at 12 p _ h
  obtain ⟨v, rfl, rfl⟩ := in_word e hu
  replace hv : (u.length = 12) ∨ (∀ (c : UInt8) (r : List UInt8), v = c :: r → ¬ digit c) := hv.imp id fun hv c r' e => hv c (r' ++ 0 :: r) (by rw [e]; rfl)
  have h1 : Here x p (u ++ (v ++ 0 :: r)) := by rw [← List.append_assoc]; exact h
  have du : (p + UInt64.ofNat u.length).toNat = p.toNat + u.length := step_nat h1 (by simp)
  have de : (p + UInt64.ofNat (u ++ v).length).toNat = p.toNat + (u ++ v).length := step_nat h (by simp)
  have num0 : (num 12 x p (p + UInt64.ofNat u.length) 0).toNat = Sandbox.value u := num_at 12 p 0 u _ h1 hu hn (value_small hu hn)
  have eq : ∀ (a b : UInt64), ((a == b) = true) ↔ (a.toNat = b.toNat) := fun a b => by rw [beq_iff_eq]; exact ⟨congrArg _, UInt64.toNat_inj.1⟩
  have nu := number_of hu hn hv
  cases u with
  | nil =>      -- no digit at the beginning: refused
    have m0 : many x p (p + UInt64.ofNat ([] ++ v).length) = 0 := by unfold many; dsimp only; rw [hd, if_pos ((eq _ _).2 (by rw [du]; rfl))]
    have nn : ∀ (w : List UInt8), (∀ (c : UInt8) (r : List UInt8), w = c :: r → ¬ digit c) → Sandbox.number w = none := fun w hw => by
      have := number_of (u := []) (v := w) (by simp) (by simp) (.inr hw); simpa using this
    have hv' := hv.resolve_left (by simp)
    have b0 : blocks (layIn x) ([] ++ v) = none := by
      unfold blocks; split
      · rw [List.nil_append, nn v hv']; rfl
      · rw [List.nil_append, nn (v.takeWhile (· ≠ 45)) (fun c r e => ?_)]; · rfl
        cases v with
        | nil => simp at e
        | cons c' v => simp only [List.takeWhile_cons] at e; split at e
                       · cases e; exact hv' _ _ rfl
                       · simp at e
    rw [b0]; exact m0
  | cons c0 u =>
    cases v with
    | nil => exact blocks_part big h hu hn hd
    | cons c w => exact blocks_range big h hu hn hd hv
/-! ## The rights of a line -/
/-- the words as nano's `words` gives them: a 0 behind each -/
def joined (ws : List (List UInt8)) : List UInt8 := ws.flatMap fun w => w ++ [0]
theorem joined_cons (w : List UInt8) (ws : List (List UInt8)) (r : List UInt8) : joined (w :: ws) ++ r = w ++ 0 :: (joined ws ++ r) := by simp [joined]
/-- a word: not empty, no 0 in it, not too long -/
def Plain (w : List UInt8) : Prop := (w ≠ []) ∧ (0 ∉ w) ∧ (w.length < 256)
/-- in the memory, from `a` on, stand these spaces: first block and count, 8 bytes each -/
def Row (m : Mem) (a : Nat) (l : List Space) : Prop := ∀ (i : Nat) (h : i < l.length), (n8 m (a + 16 * i) = l[i].first) ∧ (n8 m (a + 16 * i + 8) = l[i].count)
/-- the table of what was typed, but for its two numbers at the beginning -/
def Rows (k : Rights) (m : Mem) : Prop := (Row m (NEW + 16) k.read) ∧ (Row m (NEW + 144) k.write)
theorem pk_st {o : List UInt8} {s : State} {Q R : Mem → Prop} {a v : UInt64} (h : After o s (fun t => Q t.mem)) (g : ∀ (m m' : Mem), Q m → (∀ (i : Nat), (i < a.toNat % 4294967296 ∨ a.toNat % 4294967296 + 8 ≤ i) → m' i = m i) → n8 m' (a.toNat % 4294967296) = v.toNat → R m') :
    After (pk x a v o) s (fun t => R t.mem) := by
  unfold pk; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  refine g _ _ q h1 ?_
  have e : v.toNat % 4294967296 + 4294967296 * ((v >>> 32).toNat % 4294967296) = v.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := v.toNat_lt; omega
  rw [e] at h2; exact n8_poke h2 v.toNat_lt
theorem Row.other {m m' : Mem} {a b n : Nat} {l : List Space} (h : Row m a l) (e : ∀ (i : Nat), (i < b ∨ b + n ≤ i) → m' i = m i) (d : a + 16 * l.length ≤ b ∨ b + n ≤ a) : Row m' a l := fun i hi => by
  obtain ⟨h1, h2⟩ := h i hi; exact ⟨(n8_congr fun j hj => e _ (by omega)).trans h1, (n8_congr fun j hj => e _ (by omega)).trans h2⟩
theorem Row.more {m : Mem} {a : Nat} {l : List Space} {s : Space} (h : Row m a l) (h1 : n8 m (a + 16 * l.length) = s.first) (h2 : n8 m (a + 16 * l.length + 8) = s.count) : Row m a (l ++ [s]) := fun i hi => by
  rcases Nat.lt_or_ge i l.length with g | g
  · rw [List.getElem_append_left g]; exact h i g
  · have : i = l.length := by simp at hi; omega
    subst this; rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_cons_zero]; exact ⟨h1, h2⟩
/-- the whole table -/
def Full (k : Rights) (m : Mem) : Prop := (Rows k m) ∧ (n8 m NEW = k.read.length) ∧ (n8 m (NEW + 8) = k.write.length)
/-- the memory `m`, and cell 28 has the small number `n` -/
def marked (n : Nat) (m : Mem) : Mem := fun i => if (CEL + 224 ≤ i) ∧ (i < CEL + 232) then (if i = CEL + 224 then n.toUInt8 else 0) else m i
theorem marked_cell (n : Nat) (h : n < 256) (m : Mem) : n8 (marked n m) (CEL + 224) = n := by
  simp [n8, marked, CEL]; omega
/-- a small number of 8 bytes, byte by byte -/
theorem n8_one {m : Mem} {a n : Nat} (hn : n < 256) (h : n8 m a = n) (j : Nat) (hj : j < 8) : m (a + j) = if j = 0 then n.toUInt8 else 0 := by
  have b : ∀ (i : Nat), (m i).toNat < 256 := fun i => (m i).toNat_lt
  have b0 := b a; have b1 := b (a + 1); have b2 := b (a + 2); have b3 := b (a + 3); have b4 := b (a + 4); have b5 := b (a + 5); have b6 := b (a + 6); have b7 := b (a + 7)
  unfold n8 at h; apply UInt8.toNat_inj.1
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
/-- outside of the table all is as in `M` -/
def Around (M m : Mem) : Prop := ∀ (i : Nat), (i < NEW ∨ NEW + 272 ≤ i) → m i = M i
theorem pk_around {x o : List UInt8} {s : State} {M : Mem} {a v : UInt64} (h : After o s (fun t => Around M t.mem)) (r : (NEW ≤ a.toNat % 4294967296) ∧ (a.toNat % 4294967296 + 8 ≤ NEW + 272)) : After (pk x a v o) s (fun t => Around M t.mem) :=
  pk_st (Q := Around M) (R := Around M) h fun _ _ q e _ => fun i hi => (e i (by omega)).trans (q i hi)
/-- what `rights` in sys.lean does, for what the spec says -/
def Reads (x : List UInt8) (s : State) (r out : List UInt8) : Option (Rights × List (List UInt8)) → Prop
  | none => ∃ (o : List UInt8), out = bad x 3 o
  | some (k, ws) => ∃ (o : List UInt8) (p : UInt64), (out = name x p o) ∧ (Here x p (joined ws ++ 0 :: r)) ∧ (∀ w ∈ ws, Plain w) ∧ (k.read.length ≤ 8) ∧ (k.write.length ≤ 8) ∧ (After o s (fun t => Full k t.mem)) ∧ (After o s (fun t => Around (marked (wordOf k) s.mem) t.mem))
theorem rights_ok (big : (g x 10).toNat + 1 < 18446744073709551616) {s : State} {r : List UInt8} (n : Nat) : ∀ (ws : List (List UInt8)) (k : Rights) (p : UInt64) (o : List UInt8), Here x p (joined ws ++ 0 :: r) → (∀ w ∈ ws, Plain w) → k.read.length ≤ 8 → k.write.length ≤ 8 → n + k.read.length + k.write.length = 17 →
    After o s (fun t => Rows k t.mem) → After o s (fun t => Around (marked (wordOf k) s.mem) t.mem) → Reads x s r (rights n x p (UInt64.ofNat k.read.length) (UInt64.ofNat k.write.length) o) (Sandbox.rights (layIn x) ws k) := by
  induction n with
  | zero => intro ws k p o _ _ _ _ _ _ _; omega
  | succ n ih =>
    intro ws k p o h hw kr kw f ao ar
    have num : ∀ (j : Nat), j ≤ 8 → (UInt64.ofNat j).toNat = j := fun j hj => by rw [UInt64.toNat_ofNat']; omega
    -- the end of the rights
    have fin : ¬ ((rd x p != 0 && rd x (p + 1) == 58) = true) → Reads x s r (rights (n + 1) x p (UInt64.ofNat k.read.length) (UInt64.ofNat k.write.length) o) (some (k, ws)) := fun c => by
      unfold rights; dsimp only; rw [if_neg c]
      refine ⟨_, p, rfl, h, hw, kr, kw, pk_st (Q := fun m => (Rows k m) ∧ (n8 m NEW = k.read.length)) (R := Full k) (pk_st (Q := Rows k) (R := fun m => (Rows k m) ∧ (n8 m NEW = k.read.length)) ao fun m m' q e v => ?_) fun m m' q e v => ?_, pk_around (pk_around ar (by simp only [nEW]; decide)) (by simp only [nEW]; decide)⟩
      · rw [show (nEW x).toNat % 4294967296 = NEW from rfl] at e v; rw [num _ kr] at v
        exact ⟨⟨q.1.other e (by omega), q.2.other e (by omega)⟩, v⟩
      · rw [show (nEW x + 8).toNat % 4294967296 = NEW + 8 from rfl] at e v; rw [num _ kw] at v
        exact ⟨⟨q.1.1.other e (by omega), q.1.2.other e (by omega)⟩, (n8_congr fun j hj => e _ (by omega)).trans q.2, v⟩
    cases ws with
    | nil => rw [Sandbox.rights]; apply fin; rw [Here.head (c := 0) h]; exact fun h => by simp at h
    | cons w ws =>
      obtain ⟨w0, z, wl⟩ := hw w (by simp); rw [joined_cons] at h
      cases w with
      | nil => exact absurd rfl w0
      | cons c w =>
        have c0 : c ≠ 0 := fun e => z (by simp [e])
        have cz : (rd x p != 0) = true := by rw [Here.head h]; have := mt (byte_is c 0 (by decide)).1 c0; simpa using this
        have fin' : ¬ ((rd x (p + 1) == 58) = true) → Reads x s r (rights (n + 1) x p (UInt64.ofNat k.read.length) (UInt64.ofNat k.write.length) o) (some (k, (c :: w) :: ws)) := fun q => fin (by rw [cz, Bool.true_and]; exact q)
        cases w with
        | nil =>
          rw [Sandbox.rights, if_neg (by simp [ofRight])]; apply fin'; rw [Here.head (Here.next h)]; exact fun h => by simp at h
        | cons d t =>
          have h1 := Here.next h; have h2 : Here x (p + 2) (t ++ 0 :: (joined ws ++ 0 :: r)) := by
            have := Here.skip (u := [c, d]) h; exact this
          have od : ofRight (c :: d :: t) = (d == 58) := rfl
          by_cases d5 : d = 58
          · subst d5
            have cond : (rd x p != 0 && rd x (p + 1) == 58) = true := by rw [cz, Here.head h1]; rfl
            have we : wend 256 x p = p + 2 + UInt64.ofNat t.length := by
              rw [wend_at 256 p (c :: 58 :: t) _ h z (by omega)]; apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', List.length_cons, UInt64.reduceToNat]; omega
            have b := blocks_ok big h2 (fun m => z (by simp [m]))
            have h3 : Here x (p + 2 + UInt64.ofNat t.length + 1) (joined ws ++ 0 :: r) := h2.skip.next
            rw [Sandbox.rights, if_pos (by rw [od]; decide), show (c :: 58 :: t).drop 2 = t from rfl]
            unfold rights; dsimp only; rw [if_pos cond, we, Here.head h]
            cases hb : blocks (layIn x) t with
            | none => rw [hb] at b; rw [if_pos (by rw [show many x (p + 2) _ = 0 from b]; simp)]; exact ⟨o, rfl⟩
            | some sp =>
              rw [hb] at b; obtain ⟨b0, b1, b2⟩ := b; dsimp only
              generalize many x (p + 2) (p + 2 + UInt64.ofNat t.length) = z' at *; generalize begins x (p + 2) (p + 2 + UInt64.ofNat t.length) = f' at *
              have zz : (z' == 0) = false := by simpa using b0
              have hw' : ∀ w ∈ ws, Plain w := fun w m => hw w (by simp [m])
              have full : ∀ (j : Nat), j ≤ 8 → ((UInt64.ofNat j == 8) = true ↔ j = 8) := fun j hj => by
                rw [beq_iff_eq]; exact ⟨fun h => by have := congrArg UInt64.toNat h; rw [num j hj] at this; exact this, fun h => by rw [h]; rfl⟩
              have one : ∀ (j : Nat), UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := fun j => by apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
              have hh : ((c :: 58 :: t).head? = some 114 ↔ c = 114) ∧ ((c :: 58 :: t).head? = some 119 ↔ c = 119) := by simp
              by_cases c1 : c = 114
              · subst c1
                have e1 : ((114 : UInt8).toUInt64 == 114) = true := by decide
                have e2 : ((114 : UInt8).toUInt64 != 114 && (114 : UInt8).toUInt64 != 119) = false := by decide
                simp only [e1, e2, zz, if_true, Bool.false_or]
                by_cases l8 : k.read.length = 8
                · rw [if_pos ((full _ kr).2 l8), if_neg (by omega), if_neg (by simp)]; exact ⟨o, rfl⟩
                · rw [if_neg (mt (full _ kr).1 l8), if_pos ⟨hh.1.2 rfl, by omega⟩, one]
                  have a0 : (nEW x + 16 + 0 + 16 * UInt64.ofNat k.read.length).toNat % 4294967296 = NEW + 16 + 16 * k.read.length := by
                    simp only [nEW, UInt64.toNat_add, UInt64.toNat_mul, num _ kr, UInt64.reduceToNat]; unfold NEW; omega
                  have a8 : (nEW x + 16 + 0 + 16 * UInt64.ofNat k.read.length + 8).toNat % 4294967296 = NEW + 16 + 16 * k.read.length + 8 := by
                    simp only [nEW, UInt64.toNat_add, UInt64.toNat_mul, num _ kr, UInt64.reduceToNat]; unfold NEW; omega
                  have := ih ws { k with read := k.read ++ [sp] } _ _ h3 hw' (by simp; omega) kw (by simp; omega) (pk_st (x := x) (a := nEW x + 16 + 0 + 16 * UInt64.ofNat k.read.length + 8) (v := z') (Q := fun m => (Rows k m) ∧ (n8 m (NEW + 16 + 16 * k.read.length) = sp.first)) (R := Rows { k with read := k.read ++ [sp] }) (pk_st (x := x) (a := nEW x + 16 + 0 + 16 * UInt64.ofNat k.read.length) (v := f') (Q := Rows k) (R := fun m => (Rows k m) ∧ (n8 m (NEW + 16 + 16 * k.read.length) = sp.first)) ao fun m m' q e v => ?_) fun m m' q e v => ?_) (pk_around (pk_around ar (by rw [a0]; omega)) (by rw [a8]; omega))
                  · simpa using this
                  · rw [a0] at e v; exact ⟨⟨q.1.other e (by omega), q.2.other e (by omega)⟩, v.trans b1⟩
                  · rw [a8] at e v; exact ⟨(q.1.1.other e (by omega)).more ((n8_congr fun j hj => e _ (by omega)).trans q.2) (v.trans b2), q.1.2.other e (by omega)⟩
              · by_cases c2 : c = 119
                · subst c2
                  have e1 : ((119 : UInt8).toUInt64 == 114) = false := by decide
                  have e2 : ((119 : UInt8).toUInt64 != 114 && (119 : UInt8).toUInt64 != 119) = false := by decide
                  simp only [e1, e2, zz, Bool.false_or, Bool.false_eq_true, if_false]
                  by_cases l8 : k.write.length = 8
                  · rw [if_pos ((full _ kw).2 l8), if_neg (by simp), if_neg (by omega)]; exact ⟨o, rfl⟩
                  · rw [if_neg (mt (full _ kw).1 l8), if_neg (by simp), if_pos ⟨hh.2.2 rfl, by omega⟩, one]
                    have a0 : (nEW x + 16 + 128 + 16 * UInt64.ofNat k.write.length).toNat % 4294967296 = NEW + 144 + 16 * k.write.length := by
                      simp only [nEW, UInt64.toNat_add, UInt64.toNat_mul, num _ kw, UInt64.reduceToNat]; unfold NEW; omega
                    have a8 : (nEW x + 16 + 128 + 16 * UInt64.ofNat k.write.length + 8).toNat % 4294967296 = NEW + 144 + 16 * k.write.length + 8 := by
                      simp only [nEW, UInt64.toNat_add, UInt64.toNat_mul, num _ kw, UInt64.reduceToNat]; unfold NEW; omega
                    have := ih ws { k with write := k.write ++ [sp] } _ _ h3 hw' kr (by simp; omega) (by simp; omega) (pk_st (x := x) (a := nEW x + 16 + 128 + 16 * UInt64.ofNat k.write.length + 8) (v := z') (Q := fun m => (Rows k m) ∧ (n8 m (NEW + 144 + 16 * k.write.length) = sp.first)) (R := Rows { k with write := k.write ++ [sp] }) (pk_st (x := x) (a := nEW x + 16 + 128 + 16 * UInt64.ofNat k.write.length) (v := f') (Q := Rows k) (R := fun m => (Rows k m) ∧ (n8 m (NEW + 144 + 16 * k.write.length) = sp.first)) ao fun m m' q e v => ?_) fun m m' q e v => ?_) (pk_around (pk_around ar (by rw [a0]; omega)) (by rw [a8]; omega))
                    · simpa using this
                    · rw [a0] at e v; exact ⟨⟨q.1.other e (by omega), q.2.other e (by omega)⟩, v.trans b1⟩
                    · rw [a8] at e v; exact ⟨q.1.1.other e (by omega), (q.1.2.other e (by omega)).more ((n8_congr fun j hj => e _ (by omega)).trans q.2) (v.trans b2)⟩
                · have e2 : (c.toUInt64 != 114 && c.toUInt64 != 119) = true := by
                    have a := mt (byte_is c 114 (by decide)).1 c1; have b := mt (byte_is c 119 (by decide)).1 c2
                    simp only [bne, Bool.and_eq_true, Bool.not_eq_true']; exact ⟨by simpa using a, by simpa using b⟩
                  simp only [e2, Bool.true_or, if_true]; rw [if_neg (fun h => c1 (hh.1.1 h.1)), if_neg (fun h => c2 (hh.2.1 h.1))]; exact ⟨o, rfl⟩
          · rw [Sandbox.rights, if_neg (by rw [od]; simpa using d5)]; apply fin'; rw [Here.head h1]; exact fun q => d5 ((byte_is d 58 (by decide)).1 q)
/-! ## The name -/
theorem letter_iff (x : List UInt8) (c : UInt8) : ((_root_.Sys.letter x c.toUInt64 == 0) = true) ↔ ¬ Sandbox.letter c := by
  have e : ∀ (c : UInt8), ((_root_.Sys.letter [] c.toUInt64 == 0) = true) ↔ ¬ Sandbox.letter c := by
    intro c; have : ∀ (n : Fin 256), ((_root_.Sys.letter [] (UInt8.ofNat n.val).toUInt64 == 0) = true) ↔ ¬ Sandbox.letter (UInt8.ofNat n.val) := by decide +kernel
    have := this ⟨c.toNat, c.toNat_lt⟩; simpa using this
  exact e c
theorem lt_place {u v : List UInt8} (h : Here x p (u ++ v)) : p < p + UInt64.ofNat u.length ↔ 0 < u.length := by rw [UInt64.lt_iff_toNat_lt, step_nat h (by simp)]; omega
theorem dot_at (n : Nat) : ∀ (p : UInt64) (w v : List UInt8), Here x p (w ++ v) → w.length ≤ n → dot n x p (p + UInt64.ofNat w.length) = p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length := by
  induction n with
  | zero => intro p w v _ h; have : w = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro p w v h hn; cases w with
    | nil => rw [dot, if_neg (by rw [lt_place h]; simp)]; rfl
    | cons c w =>
      rw [dot, if_pos ((lt_place h).2 (by simp)), Here.head h]
      by_cases d : c = 46
      · subst d; rw [if_pos (by decide)]; simp
      · have d' : ¬ (c.toUInt64 == 46) = true := mt (byte_is c 46 (by decide)).1 d
        rw [if_neg d', List.length_cons, ← next_place, ih _ w v (Here.next h) (by simpa using hn), next_place, List.takeWhile_cons, if_pos (by simpa using d)]; rfl
theorem fine_at (n : Nat) : ∀ (p : UInt64) (w v : List UInt8), Here x p (w ++ v) → w.length ≤ n → ((fine n x p (p + UInt64.ofNat w.length) == 0) = true ↔ ¬ (∀ c ∈ w, Sandbox.letter c)) := by
  induction n with
  | zero => intro p w v _ h; have : w = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [fine]
  | succ n ih =>
    intro p w v h hn; cases w with
    | nil => rw [fine, if_neg (by rw [lt_place h]; simp)]; simp
    | cons c w =>
      rw [fine, if_pos ((lt_place h).2 (by simp)), Here.head h]
      by_cases d : Sandbox.letter c
      · rw [if_neg (mt (letter_iff x c).1 (fun h => h d)), List.length_cons, ← next_place, ih _ w v (Here.next h) (by simpa using hn)]; simp [d]
      · rw [if_pos ((letter_iff x c).2 d)]; simp [d]
/-- what `name` in sys.lean puts into the cells 17, 18 and 19, and into the question for `fat` -/
def Cells (x : List UInt8) (p : UInt64) (w : List UInt8) (a b c d f : UInt64) : Prop :=
  let e := p + UInt64.ofNat w.length
  let q := p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length
  let t := if q < e then q + 1 else e
  (a = l4 x (pt x 1 + 8)) ∧ (b = e + 1 - 512) ∧ (c = 512 + g x 13 - (e + 1)) ∧ (d = 1 + four x p q 0 * 256 + at' x p q 4 * 1099511627776 + at' x p q 5 * 281474976710656 + at' x p q 6 * 72057594037927936) ∧ (f = at' x p q 7 + at' x t e 0 * 256 + at' x t e 1 * 65536 + at' x t e 2 * 16777216)
/-- is the name refused? -/
theorem name_ok {w v : List UInt8} (h : Here x p (w ++ v)) (e : wend 256 x p = p + UInt64.ofNat w.length) (hn : w.length < 256) (o : List UInt8) :
    (¬ Sandbox.name w ∧ name x p o = bad x 6 o) ∨ (Sandbox.name w ∧ ∃ (a b c d e : UInt64), (Cells x p w a b c d e) ∧ name x p o = nxt x 17 (nEW x) 544 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o))))))) := by
  have key : ∀ {B : Bool} {yes no : List UInt8}, (B = true ↔ ¬ Sandbox.name w) → (Sandbox.name w → ∃ (a b c d e : UInt64), (Cells x p w a b c d e) ∧ no = nxt x 17 (nEW x) 544 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o))))))) → yes = bad x 6 o →
      (¬ Sandbox.name w ∧ (if B = true then yes else no) = bad x 6 o) ∨ (Sandbox.name w ∧ ∃ (a b c d e : UInt64), (Cells x p w a b c d e) ∧ (if B = true then yes else no) = nxt x 17 (nEW x) 544 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o))))))) := by
    intro B yes no h1 h2 h3; by_cases b : B = true
    · rw [if_pos b]; exact .inl ⟨h1.1 b, h3⟩
    · rw [if_neg b]; have n : Sandbox.name w := Classical.byContradiction fun q => b (h1.2 q)
      exact .inr ⟨n, h2 n⟩
  have eq : ∀ (a b : UInt64), ((a == b) = true) ↔ (a.toNat = b.toNat) := fun a b => by rw [beq_iff_eq]; exact ⟨congrArg _, UInt64.toNat_inj.1⟩
  have hs : w.takeWhile (· ≠ 46) ++ w.dropWhile (· ≠ 46) = w := List.takeWhile_append_dropWhile
  have hd := dot_at 256 p w v h (by omega)
  have small := h.len; have lim := h.2.2
  unfold name; dsimp only; rw [e, hd]
  refine key ?_ (fun _ => ⟨_, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) rfl
  unfold Sandbox.name; dsimp only
  generalize w.takeWhile (· ≠ 46) = a at *; generalize hr : w.dropWhile (· ≠ 46) = q at *
  have ha : Here x p (a ++ (q ++ v)) := by rw [← List.append_assoc, hs]; exact h
  have fa := fine_at 256 p a _ ha (by rw [← hs, List.length_append] at hn; omega)
  have da := step_nat ha (n := a.length) (by simp); have de := step_nat h (n := w.length) (by simp)
  have l0 : a ≠ [] ↔ 0 < a.length := List.length_pos_iff.symm
  have p8 : (p + 8).toNat = p.toNat + 8 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have big3 : ∀ (t : UInt64), t.toNat ≤ x.length → (t + 3).toNat = t.toNat + 3 := fun t ht => by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  rw [List.length_append] at small
  cases q with
  | nil =>
    rw [List.append_nil] at hs; subst hs
    have nlt : ¬ (p + UInt64.ofNat a.length < p + UInt64.ofNat a.length) := by rw [UInt64.lt_iff_toNat_lt]; omega
    have fe : (fine 256 x (p + UInt64.ofNat a.length) (p + UInt64.ofNat a.length) == 0) = false := by rw [fine, if_neg nlt]; decide
    simp only [if_neg nlt, fe]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false, fa, eq, UInt64.lt_iff_toNat_lt, da, p8, big3 _ (by omega : (p + UInt64.ofNat a.length).toNat ≤ x.length), l0]
    constructor
    · intro k g; rcases k with ((((k | k) | k) | k) | k) | k
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact k g.2.2.1
    · intro g; by_cases c : ∀ c ∈ a, Sandbox.letter c
      · by_cases c8 : 0 < a.length ∧ a.length ≤ 8
        · exact absurd ⟨c8.1, c8.2, c, trivial⟩ g
        · by_cases z : a.length = 0
          · exact .inl (.inl (.inl (.inl (.inl (by omega)))))
          · exact .inl (.inl (.inl (.inr (by omega))))
      · exact .inr c
  | cons c b =>
    have c46 : c = 46 := by
      have := List.head_dropWhile_not (p := fun c : UInt8 => decide (c ≠ 46)) (l := w) (by rw [hr]; simp); simp only [hr, List.head_cons] at this; simpa using this
    subst c46; subst hs
    have hb : Here x (p + UInt64.ofNat a.length + 1) (b ++ v) := (Here.skip ha).next
    have t1 : (p + UInt64.ofNat a.length + 1).toNat = p.toNat + a.length + 1 := (step_nat (n := 1) (Here.skip ha) (by simp)).trans (by rw [da])
    have e' : p + UInt64.ofNat (a ++ 46 :: b).length = p + UInt64.ofNat a.length + 1 + UInt64.ofNat b.length := by
      apply UInt64.toNat_inj.1; rw [de, step_nat hb (by simp), t1, List.length_append, List.length_cons]; omega
    have fb := fine_at 256 _ b _ hb (by rw [List.length_append, List.length_cons] at hn; omega)
    have ll : (a ++ 46 :: b).length = a.length + (b.length + 1) := by simp
    rw [ll] at small; replace de := de.trans (by rw [ll] : _ = p.toNat + (a.length + (b.length + 1)))
    have lt : p + UInt64.ofNat a.length < p + UInt64.ofNat (a ++ 46 :: b).length := by rw [UInt64.lt_iff_toNat_lt, da, de]; omega
    have lb : b ≠ [] ↔ 0 < b.length := List.length_pos_iff.symm
    rw [← e'] at fb
    simp only [if_pos lt]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, fa, fb, eq, UInt64.lt_iff_toNat_lt, da, de, t1, p8, big3 _ (by omega : (p + UInt64.ofNat a.length + 1).toNat ≤ x.length), l0, lb]
    constructor
    · intro k g; rcases k with (((((k | k) | k) | k) | k) | k) | k
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact k g.2.2.1
      · exact k g.2.2.2.2.2
    · intro g; by_cases c : ∀ c ∈ a, Sandbox.letter c
      · by_cases c' : ∀ c ∈ b, Sandbox.letter c
        · by_cases z : a.length = 0
          · exact .inl (.inl (.inl (.inl (.inl (.inr (by omega))))))
          · by_cases y : 8 < a.length
            · exact .inl (.inl (.inl (.inl (.inr (by omega)))))
            · by_cases b3 : 3 < b.length
              · exact .inl (.inl (.inl (.inr (by omega))))
              · by_cases b0 : b.length = 0
                · exact .inl (.inl (.inr ⟨by omega, by omega⟩))
                · exact absurd ⟨by omega, by omega, c, by omega, by omega, c'⟩ g
        · exact .inr c'
      · exact .inl (.inr c)
/-! ## The round in which the rights are given -/
theorem cp_st {o : List UInt8} {s : State} {Q R : Mem → Prop} {a b n : UInt64} (h : After o s (fun t => Q t.mem)) (g : ∀ (m m' : Mem), Q m → (∀ (i : Nat), (i < b.toNat % 4294967296 ∨ b.toNat % 4294967296 + n.toNat % 4294967296 ≤ i) → m' i = m i) → (∀ (i : Nat), i < n.toNat % 4294967296 → m' (b.toNat % 4294967296 + i) = m (a.toNat % 4294967296 + i)) → R m') :
    After (cp x a b n o) s (fun t => R t.mem) := by
  unfold cp; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨_, _, _, h1, h2⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  exact g _ _ q h1 h2
theorem run_st {o : List UInt8} {s : State} {Q : Mem → Prop} {n : UInt64} (h : After o s (fun t => Q t.mem)) : After (run x 0 n o) s (fun t => (Q t.mem) ∧ (t.next = slice t.mem 0 (n.toNat % 4294967296))) := by
  unfold run; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  rw [h1]; exact ⟨q, h2⟩
theorem sp_row : ∀ (l : List Space) (m : Mem) (a : Nat), Row m a l → sp l.length m a = l := by
  intro l; induction l with
  | nil => intro m a _; rfl
  | cons s l ih =>
    intro m a h; obtain ⟨h1, h2⟩ := h 0 (by simp); simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h1 h2
    rw [List.length_cons, sp, h1, h2, ih m (a + 16) fun i hi => ?_]
    obtain ⟨g1, g2⟩ := h (i + 1) (by simpa using hi); rw [show a + 16 * (i + 1) = a + 16 + 16 * i by omega] at g1 g2; exact ⟨g1, g2⟩
theorem Full.table {k : Rights} {m : Mem} (h : Full k m) : table m NEW = flat k := by
  obtain ⟨⟨r, w⟩, n1, n2⟩ := h; unfold _root_.Sys.table; rw [n1, n2, sp_row _ _ _ r, sp_row _ _ _ w]; rfl
theorem Full.other {k : Rights} {m m' : Mem} (h : Full k m) (kr : k.read.length ≤ 8) (kw : k.write.length ≤ 8) {b n : Nat} (e : ∀ (i : Nat), (i < b ∨ b + n ≤ i) → m' i = m i) (d : NEW + 272 ≤ b ∨ b + n ≤ NEW) : Full k m' :=
  ⟨⟨h.1.1.other e (by omega), h.1.2.other e (by omega)⟩, (n8_congr fun j hj => e _ (by omega)).trans h.2.1, (n8_congr fun j hj => e _ (by omega)).trans h.2.2⟩
local macro "pl_" : term => `(by simp only [cEL, aSK, NEW]; decide)
/-- the name is good: the next round is the one in which the rights are given, and they are `k` -/
theorem gives {s : State} {k : Rights} {o : List UInt8} (kr : k.read.length ≤ 8) (kw : k.write.length ≤ 8) (h : After o s (fun t => Full k t.mem)) (a b c d e : UInt64) :
    After (nxt x 17 (nEW x) 544 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o))))))) s (fun t => (phase t = 17) ∧ (typed t.next = flat k)) := by
  have keep : ∀ {o : List UInt8} {a v : UInt64}, (NEW + 272 ≤ a.toNat % 4294967296 ∨ a.toNat % 4294967296 + 8 ≤ NEW) → After o s (fun t => Full k t.mem) → After (pk x a v o) s (fun t => Full k t.mem) := fun q h => pk_st (Q := Full k) (R := Full k) h fun m m' f e _ => f.other kr kw e q
  have h1 : After (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o)))))) s (fun t => Full k t.mem) := keep (a := cEL x + 8 * 22) (v := l4 x (pt x 1 + 12)) pl_ (keep (a := cEL x + 8 * 17) (v := a) pl_ (keep (a := cEL x + 8 * 18) (v := b) pl_ (keep (a := cEL x + 8 * 19) (v := c) pl_ (keep (a := aSK x) (v := d) pl_ (keep (a := aSK x + 8) (v := e) pl_ h)))))
  have h2 : After (ce x 4 17 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) e o))))))) s (fun t => (Full k t.mem) ∧ (n8 t.mem (CEL + 32) = 17)) := pk_st (Q := Full k) (R := fun m => (Full k m) ∧ (n8 m (CEL + 32) = 17)) h1 fun m m' f e v => ⟨f.other kr kw e pl_, v⟩
  have h3 := cp_st (x := x) (a := cEL x) (b := 0) (n := 512) (Q := fun m => (Full k m) ∧ (n8 m (CEL + 32) = 17)) (R := fun m => (Full k m) ∧ (n8 m (CEL + 32) = 17)) h2 fun m m' f e _ => ⟨f.1.other kr kw e (by decide), (n8_congr fun j hj => e _ (by simp [CEL]; omega)).trans f.2⟩
  have h4 := cp_st (x := x) (a := nEW x) (b := 512) (n := 544) (Q := fun m => (Full k m) ∧ (n8 m (CEL + 32) = 17)) (R := fun m => (n8 m (CEL + 32) = 17) ∧ (table m 512 = flat k) ∧ (Few m 512)) h3 fun m m' f e g => by
    refine ⟨(n8_congr fun j hj => e _ (by simp [CEL]; omega)).trans f.2, ?_⟩
    have fw : Few m NEW := by unfold Few; rw [f.1.2.1, f.1.2.2]; exact ⟨kr, kw⟩
    obtain ⟨t1, t2⟩ := table_congr (m := m) (m' := m') (a := NEW) (a' := 512) (fun i hi => (g i (by simp; omega)).symm) fw
    exact ⟨t1.symm.trans f.1.table, t2⟩
  unfold nxt; refine after_mono (run_st (n := 512 + 544) (Q := fun m => (n8 m (CEL + 32) = 17) ∧ (table m 512 = flat k) ∧ (Few m 512)) h4) ?_
  rintro t ⟨⟨p, tb, fw⟩, nx⟩; refine ⟨p, ?_⟩
  have lk : ∀ (i : Nat), i < 1056 → look t.next i = t.mem i := fun i hi => by rw [nx]; exact slice_look _ _ _ hi
  obtain ⟨t1, t2⟩ := table_congr (m := t.mem) (m' := look t.next) (a := 512) (a' := 512) (fun i hi => (lk _ (by omega)).symm) fw
  have n1 : (l8 t.next 512).toNat ≤ 8 := by rw [l8_look t.next 512 (by decide)]; exact t2.1
  have n2 : (l8 t.next 520).toNat ≤ 8 := by rw [l8_look t.next 520 (by decide)]; exact t2.2
  exact (table_look t.next 512 520 528 656 rfl rfl rfl (by decide) n1 n2).1.trans (t1.symm.trans tb)
theorem ite_h {c : Prop} [Decidable c] {a b z : List UInt8} {R : List UInt8 → Prop} (h : c → R a → a = z) (k : ¬ c → R b → b = z) : R (if c then a else b) → (if c then a else b) = z := by
  split
  · rename_i e; exact h e
  · rename_i e; exact k e
theorem m_6 {s t : State} (h : (g s.next 4).toNat = 6) (r : Round s t) : m s.next = front s.next [] := by
  have e : g s.next 4 = 6 := UInt64.toNat_inj.1 h
  have w : m s.next = again s.next [] := by unfold m; dsimp only; rw [e, if_neg (show ¬ ((6 : UInt64) == 8) = true by decide), if_neg (show ¬ ((6 : UInt64) == 11) = true by decide), if_neg (show ¬ ((6 : UInt64) == 12) = true by decide), if_neg (show ¬ ((6 : UInt64) == 10) = true by decide), if_neg (show ¬ ((6 : UInt64) == 3) = true by decide), if_neg (show ¬ ((6 : UInt64) == 4) = true by decide), if_pos (show ((6 : UInt64) == 6) = true by decide)]
  unfold Round at r; rw [w] at r ⊢; revert r; delta again
  refine ite_h (R := fun l => Exec l s t) (fun _ _ => rfl) fun _ r => (halt_a (R := fun _ => False) (after_nil (s := s) (Q := fun _ => True) trivial) t r).elim
theorem alike_ok (x : List UInt8) (n : Nat) : ∀ (a b : UInt64), alike n x a b = 1 → ∀ (i : Nat), i < n → l8 x (a + 8 * UInt64.ofNat i) = l8 x (b + 8 * UInt64.ofNat i) := by
  induction n with
  | zero => intro a b _ i hi; omega
  | succ n ih =>
    intro a b h i hi; unfold alike at h; split at h
    · rename_i e; cases i with
      | zero => simpa using e
      | succ i =>
        have w := ih _ _ h i (by omega)
        have r : ∀ (c : UInt64), c + 8 + 8 * UInt64.ofNat i = c + 8 * UInt64.ofNat (i + 1) := fun c => by rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm 8]; rfl
        rwa [r, r] at w
    · exact absurd h (by decide)
/-- **the second look**: no command begins (state 6 goes on) unless the block 0 that has just been read (at 768) has our mark, partition 1 ends where it ended at the start, and in block 1 (at 1280) stand the same limits, 272 bytes, as at the start (at 1792) -/
theorem looked_again {s t : State} (h : (g s.next 4).toNat = 6) (r : Round s t) : (l8 s.next 768 = 0x20584F42444E4153) ∧ (l4 s.next 776 = 0x4B534944) ∧ (l4 s.next 1222 + l4 s.next 1226 = g s.next 23) ∧ (l8 s.next 1280 = 0x20584F42444E4153) ∧ (l8 s.next 1288 = 0x5354494D494C) ∧
    (∀ (i : Nat), i < 34 → l8 s.next (1296 + 8 * UInt64.ofNat i) = l8 s.next (1792 + 8 * UInt64.ofNat i)) := by
  unfold Round at r
  have e : g s.next 4 = 6 := UInt64.toNat_inj.1 h
  have w' : m s.next = again s.next [] := by unfold m; dsimp only; rw [e, if_neg (show ¬ ((6 : UInt64) == 8) = true by decide), if_neg (show ¬ ((6 : UInt64) == 11) = true by decide), if_neg (show ¬ ((6 : UInt64) == 12) = true by decide), if_neg (show ¬ ((6 : UInt64) == 10) = true by decide), if_neg (show ¬ ((6 : UInt64) == 3) = true by decide), if_neg (show ¬ ((6 : UInt64) == 4) = true by decide), if_pos (show ((6 : UInt64) == 6) = true by decide)]
  rw [w'] at r; unfold again at r; split at r
  · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
    exact ⟨c1, c2, c3, c4, c5, alike_ok _ _ _ _ c6⟩
  · exact (halt_a (R := fun _ => False) (after_nil (s := s) (Q := fun _ => True) trivial) t r).elim
/-- four letters, one by one -/
theorem l4_is (x : List UInt8) (p : UInt64) (a b c d : UInt8) : (l4 x p = UInt64.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)) ↔ (rd x p = a.toUInt64) ∧ (rd x (p + 1) = b.toUInt64) ∧ (rd x (p + 2) = c.toUInt64) ∧ (rd x (p + 3) = d.toUInt64) := by
  have q : ∀ (p : UInt64), (rd x p).toNat < 256 := fun p => by unfold rd; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  have b0 := q p; have b1 := q (p + 1); have b2 := q (p + 2); have b3 := q (p + 3); have c0 := a.toNat_lt; have c1 := b.toNat_lt; have c2 := c.toNat_lt; have c3 := d.toNat_lt
  have e : (l4 x p).toNat = (rd x p).toNat + 256 * (rd x (p + 1)).toNat + 65536 * (rd x (p + 2)).toNat + 16777216 * (rd x (p + 3)).toNat := by
    show (rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216).toNat = _
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  simp only [← UInt64.toNat_inj, e, UInt64.toNat_ofNat', UInt8.toNat_toUInt64]; omega
/-- the bytes of `w` and a 0 stand at `p`, one by one -/
def Spelled (x : List UInt8) : UInt64 → List UInt8 → Prop
  | p, [] => rd x p = 0
  | p, c :: w => (rd x p = c.toUInt64) ∧ (Spelled x (p + 1) w)
theorem byte_eq {c d : UInt8} (e : c.toUInt64 = d.toUInt64) : c = d := UInt8.toNat_inj.1 (by have := congrArg UInt64.toNat e; simpa using this)
theorem spelled {r : List UInt8} (u : List UInt8) : ∀ (p : UInt64) (w : List UInt8), (0 ∉ u) → (0 ∉ w) → Here x p (w ++ 0 :: r) → ((Spelled x p u) ↔ (w = u)) := by
  induction u with
  | nil => intro p w _ z h; cases w with
    | nil => exact ⟨fun _ => rfl, fun _ => Here.head (c := 0) h⟩
    | cons c w => exact ⟨fun e => absurd (byte_eq (d := 0) ((Here.head h).symm.trans e)) fun q => z (by rw [q]; simp), fun e => by cases e⟩
  | cons a u ih => intro p w zu z h; cases w with
    | nil => exact ⟨fun e => absurd (byte_eq (c := 0) ((Here.head (c := 0) h).symm.trans e.1)) fun q => zu (by rw [← q]; simp), fun e => by cases e⟩
    | cons c w =>
      have i := ih (p + 1) w (fun m => zu (by simp [m])) (fun m => z (by simp [m])) (Here.next h)
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [byte_eq ((Here.head h).symm.trans e.1), i.1 e.2]
      · injection e with e1 e2; subst e1; exact ⟨Here.head h, i.2 e2⟩
/-- the word `u` stands in front exactly if its bytes stand at `p` -/
theorem front_is {u : List UInt8} (nu : u ≠ []) (zu : 0 ∉ u) {p : UInt64} {ws : List (List UInt8)} {r : List UInt8} (h : Here x p (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) : (Spelled x p u) ↔ (ws.head? = some u) := by
  cases ws with
  | nil => exact ⟨fun e => absurd ((spelled u p [] zu (by simp) h).1 e).symm nu, fun e => by simp at e⟩
  | cons w ws => rw [joined_cons] at h; rw [spelled u p w zu (hw w (by simp)).2.1 h]; simp
/-- what `front` in sys.lean sees -/
theorem says_keys {p : UInt64} {ws : List (List UInt8)} {r : List UInt8} (h : Here x p (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) : says x p 0x7379656B 2 0x3A7379 = if ws.head? = some Sandbox.keysWord then 1 else 0 := by
  have f := front_is (u := Sandbox.keysWord) (by decide) (by decide) h hw
  have a1 := l4_is x p 107 101 121 115; have a2 := l4_is x (p + 2) 121 115 58 0
  have t : (Spelled x p Sandbox.keysWord) ↔ ((l4 x p == 0x7379656B && l4 x (p + 2) == 0x3A7379) = true) := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, show (0x7379656B : UInt64) = UInt64.ofNat ((107 : UInt8).toNat + 256 * (101 : UInt8).toNat + 65536 * (121 : UInt8).toNat + 16777216 * (115 : UInt8).toNat) by decide, a1,
      show (0x3A7379 : UInt64) = UInt64.ofNat ((121 : UInt8).toNat + 256 * (115 : UInt8).toNat + 65536 * (58 : UInt8).toNat + 16777216 * (0 : UInt8).toNat) by decide, a2]
    unfold Sandbox.keysWord Spelled Spelled Spelled Spelled Spelled Spelled
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c, d⟩, c, d, e, f⟩, fun ⟨⟨a, b, c, d⟩, _, _, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  unfold says; exact ite_congr (propext (t.symm.trans f)) (fun _ => rfl) (fun _ => rfl)
theorem says_share {p : UInt64} {ws : List (List UInt8)} {r : List UInt8} (h : Here x p (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) : says x p 0x72616873 3 0x3A6572 = if ws.head? = some Sandbox.shareWord then 1 else 0 := by
  have f := front_is (u := Sandbox.shareWord) (by decide) (by decide) h hw
  have a1 := l4_is x p 115 104 97 114; have a2 := l4_is x (p + 3) 114 101 58 0
  have t : (Spelled x p Sandbox.shareWord) ↔ ((l4 x p == 0x72616873 && l4 x (p + 3) == 0x3A6572) = true) := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, show (0x72616873 : UInt64) = UInt64.ofNat ((115 : UInt8).toNat + 256 * (104 : UInt8).toNat + 65536 * (97 : UInt8).toNat + 16777216 * (114 : UInt8).toNat) by decide, a1,
      show (0x3A6572 : UInt64) = UInt64.ofNat ((114 : UInt8).toNat + 256 * (101 : UInt8).toNat + 65536 * (58 : UInt8).toNat + 16777216 * (0 : UInt8).toNat) by decide, a2]
    unfold Sandbox.shareWord Spelled Spelled Spelled Spelled Spelled Spelled Spelled
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, b, c, d⟩, d, e, f, g⟩, fun ⟨⟨a, b, c, d⟩, _, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  unfold says; exact ite_congr (propext (t.symm.trans f)) (fun _ => rfl) (fun _ => rfl)
/-- what is behind the word in front -/
theorem front_skip {u : List UInt8} {p : UInt64} {ws : List (List UInt8)} {r : List UInt8} (h : Here x p (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) :
    (Here x (p + UInt64.ofNat (u.length + 1) * (if ws.head? = some u then 1 else 0)) (joined (Sandbox.front u ws).2 ++ 0 :: r)) ∧ (∀ w ∈ (Sandbox.front u ws).2, Plain w) ∧ ((Sandbox.front u ws).1 = decide (ws.head? = some u)) := by
  unfold Sandbox.front; by_cases c : ws.head? = some u
  · rw [if_pos c, if_pos c]; cases ws with
    | nil => simp at c
    | cons w ws =>
      obtain rfl : w = u := by simpa using c
      refine ⟨?_, fun y m => hw y (by simp at m; simp [m]), by simp⟩
      rw [joined_cons, show w ++ 0 :: (joined ws ++ 0 :: r) = (w ++ [0]) ++ (joined ws ++ 0 :: r) by simp] at h
      have := Here.skip h; rw [UInt64.mul_one]; simpa using this
  · rw [if_neg c, if_neg c]; exact ⟨by rw [UInt64.mul_zero, UInt64.add_zero]; exact h, hw, by simp [c]⟩
/-- **all rights of the line are read as the spec says**, `keys:` and `share:` too: cell 28 says which of these two -/
theorem front_ok (big : (g x 10).toNat + 1 < 18446744073709551616) {s : State} {ws : List (List UInt8)} {r : List UInt8} (h : Here x 512 (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) : Reads x s r (front x []) (Sandbox.allRights (layIn x) ws) := by
  unfold front Sandbox.allRights; dsimp only
  obtain ⟨h1, w1, b1⟩ := front_skip (u := Sandbox.keysWord) h hw
  rw [show UInt64.ofNat (Sandbox.keysWord.length + 1) = 6 from rfl, ← says_keys h hw] at h1
  have s1 := says_share h1 w1
  obtain ⟨h2, w2, b2⟩ := front_skip (u := Sandbox.shareWord) h1 w1
  rw [show UInt64.ofNat (Sandbox.shareWord.length + 1) = 7 from rfl, ← s1] at h2
  have e1 := says_keys h hw
  generalize says x 512 0x7379656B 2 0x3A7379 = k at *
  generalize says x (512 + 6 * k) 0x72616873 3 0x3A6572 = s' at *
  generalize Sandbox.front Sandbox.keysWord ws = q1 at *; obtain ⟨a1, v1⟩ := q1; dsimp only at *
  generalize Sandbox.front Sandbox.shareWord v1 = q2 at *; obtain ⟨a2, v2⟩ := q2; dsimp only at *
  have small : (k + 2 * s').toNat = wordOf ⟨[], [], a1, false, a2⟩ := by
    subst b1 b2; rw [e1, s1]; unfold wordOf; simp only [decide_eq_true_eq]; split <;> split <;> rfl
  have le : wordOf ⟨[], [], a1, false, a2⟩ < 256 := by unfold wordOf; split <;> split <;> decide
  have one : After (ce x 28 (k + 2 * s') []) s (fun t => t.mem = marked (wordOf ⟨[], [], a1, false, a2⟩) s.mem) := pk_st (Q := fun m => m = s.mem) (R := fun m => m = marked (wordOf ⟨[], [], a1, false, a2⟩) s.mem) (after_nil rfl) fun m m' q e v => by
    have a : (cEL x + 8 * 28).toNat % 4294967296 = CEL + 224 := by simp only [cEL]; decide
    rw [a] at e v; subst q; funext i; unfold marked; split
    · rename_i c; obtain ⟨c1, c2⟩ := c
      have b := n8_one le (v.trans small) (i - (CEL + 224)) (by omega)
      rw [show CEL + 224 + (i - (CEL + 224)) = i by omega] at b; rw [b, ite_congr (propext (by omega : i - (CEL + 224) = 0 ↔ i = CEL + 224)) (fun _ => rfl) (fun _ => rfl)]
    · rename_i c; exact e i (by omega)
  exact rights_ok big (s := s) 17 v2 ⟨[], [], a1, false, a2⟩ _ _ h2 w2 (by simp) (by simp) rfl (after_mono one fun _ _ => ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩) (after_mono one fun t e i _ => by rw [e])
/-- **The letters.** In the round in which `sys` reads the typed line (state 6), the words `ws` lie in its input from 512 on, and the partition table of the disk from 768 on (`layIn`). What comes out is what spec/Typing.lean says that these words mean: the sentence about `r:` and `w:`; or the sentence about names; or the next round is the one in which the rights are given (state 17, where `machine_typed` begins), and they are exactly `k`: no block more, and none less. `big`: the disk has fewer than 2^64 blocks -/
theorem line_means {s : State} {ws : List (List UInt8)} {r : List UInt8} (big : (g x 10).toNat + 1 < 18446744073709551616) (f : m x = front x []) (h : Here x 512 (joined ws ++ 0 :: r)) (hw : ∀ w ∈ ws, Plain w) :
    match Sandbox.meaning (layIn x) ws with
    | .badRight => ∃ (o : List UInt8), m x = bad x 3 o
    | .badName => ∃ (o : List UInt8), m x = bad x 6 o
    | .runs k _ _ => After (m x) s (fun t => (phase t = 17) ∧ (typed t.next = flat k)) := by
  have R := front_ok big (s := s) h hw; rw [← f] at R
  unfold Sandbox.meaning; cases e : Sandbox.allRights (layIn x) ws with
  | none => rw [e] at R; exact R
  | some q =>
    obtain ⟨k, ws'⟩ := q; rw [e] at R; obtain ⟨o, p, e1, hp, hw', kr, kw, ao, _⟩ := R
    cases ws' with
    | nil =>
      have hp0 : Here x p ([] ++ 0 :: r) := hp
      rcases name_ok hp0 (wend_at 256 p [] _ hp0 (by simp) (by decide)) (by decide) o with ⟨_, e2⟩ | ⟨n, _⟩
      · exact ⟨o, e1.trans e2⟩
      · exact absurd rfl n.1
    | cons w ws' =>
      obtain ⟨w0, z, wl⟩ := hw' w (by simp); rw [joined_cons] at hp
      dsimp only; rcases name_ok hp (wend_at 256 p w _ hp z wl) wl o with ⟨n, e2⟩ | ⟨n, a, b, c, d, e', _, e2⟩
      · rw [if_neg n]; exact ⟨o, e1.trans e2⟩
      · rw [if_pos n]; dsimp only; rw [e1, e2]; exact gives kr kw ao a b c d e'
end
end Sys
