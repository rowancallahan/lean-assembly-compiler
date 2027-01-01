-- SPDX-License-Identifier: GPL-2.0-only
import Reached
/-! # Every run to the typed line ends the same
Reached.lean has one run of 25 rounds from `⟨M0, d, x0⟩` to the typed line. Here: every run in which the keys are the same ends in the same memory, but for `Junk`, whatever the screen program gives.
How: for each record the bytes that may differ from Reached.lean's run are worked out from the record alone (`sim`), and Lean's kernel computes them for the 25 rounds. -/
set_option autoImplicit false
namespace Sys
/-! ## Where two runs may differ: a list of ranges -/
abbrev Rs := List (Nat × Nat)
def inJ (J : Rs) (i : Nat) : Prop := ∃ p ∈ J, p.1 ≤ i ∧ i < p.2
/-- without `lo` to `hi` -/
def sub (J : Rs) (lo hi : Nat) : Rs := J.flatMap fun p => [(p.1, min p.2 lo), (max p.1 hi, p.2)].filter fun q => q.1 < q.2
/-- what of `J` lies in `lo` to `hi`, moved to `to` -/
def cut (J : Rs) (lo hi to : Nat) : Rs := J.flatMap fun p => if max p.1 lo < min p.2 hi then [(max p.1 lo - lo + to, min p.2 hi - lo + to)] else []
theorem sub_in {J : Rs} {i lo hi : Nat} (h : inJ J i) (o : i < lo ∨ hi ≤ i) : inJ (sub J lo hi) i := by
  obtain ⟨p, m, a, b⟩ := h
  rcases o with o | o
  · refine ⟨(p.1, min p.2 lo), List.mem_flatMap.2 ⟨p, m, List.mem_filter.2 ⟨List.mem_cons_self, by simp; omega⟩⟩, a, by dsimp only; omega⟩
  · refine ⟨(max p.1 hi, p.2), List.mem_flatMap.2 ⟨p, m, List.mem_filter.2 ⟨List.mem_cons_of_mem _ List.mem_cons_self, by simp; omega⟩⟩, by dsimp only; omega, b⟩
theorem cut_in {J : Rs} {j lo hi to : Nat} (h : inJ J j) (a : lo ≤ j) (b : j < hi) : inJ (cut J lo hi to) (j - lo + to) := by
  obtain ⟨p, m, c, e⟩ := h
  refine ⟨(max p.1 lo - lo + to, min p.2 hi - lo + to), List.mem_flatMap.2 ⟨p, m, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
  rw [if_pos (by omega)]; exact List.mem_singleton.2 rfl
/-- the memories are the same outside `J`, below 1 TiB: no record gets farther -/
def Agree (J : Rs) (m M : Mem) : Prop := ∀ (i : Nat), i < 2 ^ 40 → ¬ inJ J i → m i = M i
/-- the inputs of `sys` are the same outside `J` -/
def XAg (J : Rs) (y x : List UInt8) : Prop := (y.length = x.length) ∧ (∀ (i : Nat), ¬ inJ J i → y.getD i 0 = x.getD i 0)
/-! ## Record by record -/
def kd (r : Rec) : Nat := r.1.toNat % 4294967296
def ra (r : Rec) : Nat := r.2.1.toNat % 4294967296
def rb (r : Rec) : Nat := r.2.2.1.toNat % 4294967296
def rc (r : Rec) : Nat := r.2.2.2.toNat % 4294967296
/-- where memory and input may differ after record `r` -/
def sim (r : Rec) (s : Rs × Rs) : Rs × Rs :=
  if kd r = 1 then (sub s.1 (rb r) (rb r + rc r) ++ cut s.1 (ra r) (ra r + rc r) (rb r), s.2)
  else if kd r = 2 then (sub s.1 (ra r) (ra r + 8), s.2)
  else if kd r = 3 then (if ra r = 0 then (s.1, cut s.1 0 (rb r) 0) else if ra r = 1 then ((0x200000, 0x1200000) :: (CEL + 8, CEL + 16) :: s.1, s.2) else (sub (sub s.1 0x200000 (0x200000 + size' (ra r))) (CEL + 8) (CEL + 16), s.2))
  else if kd r = 4 then (sub s.1 BLK (BLK + 512), s.2)
  else if kd r = 5 then (sub s.1 (CEL + 16) (CEL + 24), s.2)
  else if kd r = 11 then (sub s.1 (ra r) (ra r + rc r), s.2)
  else if kd r = 13 then (sub s.1 (BOS + rb r) (BOS + rb r + rc r) ++ cut s.1 (ra r) (ra r + rc r) (BOS + rb r), s.2)
  else s
/-- a record that this file can follow -/
def okr (r : Rec) (J : Rs) : Bool :=
  (kd r == 1) || (kd r == 2) || (kd r == 3 && (ra r == 0 || ra r == 1 || ((ra r == 4 || ra r == 5) && cut J 0 (rb r) 0 == []))) || (kd r == 4 && ra r == 0 && decide (rb r + 4294967296 * rc r ≤ 1)) ||
  (kd r == 5) || (kd r == 8) || (kd r == 10) || (kd r == 11 && rc r % 8 == 0) || (kd r == 13) || (kd r == 16)
/-- a record that leaves the cell of the key as it is -/
def quiet2 (r : Rec) : Bool :=
  let out := fun (a n : Nat) => decide (a + n ≤ CEL + 16) || decide (CEL + 24 ≤ a)
  (kd r == 1 && out (rb r) (rc r)) || (kd r == 2 && out (ra r) 8) || (kd r == 3) || (kd r == 4) || (kd r == 8) || (kd r == 10) || (kd r == 11 && rc r % 8 == 0 && out (ra r) (rc r)) || (kd r == 13 && out (BOS + rb r) (rc r)) || (kd r == 16)
def sims (l : List Rec) (s : Rs × Rs) : Rs × Rs := l.foldl (fun s r => sim r s) s
def okl : List Rec → Rs × Rs → Bool
  | [], _ => true
  | r :: l, s => okr r s.1 && (kd r != 5 || l.all quiet2) && okl l (sim r s)
def Ob (r : Rec) (t u : State) : Prop := Obey (kd r) (ra r) (rb r) (rc r) t u
def Steps : List Rec → State → State → Prop
  | [], s, u => u = s
  | r :: l, s, u => ∃ (t : State), Ob r s t ∧ Steps l t u
theorem steps_snoc {r : Rec} : ∀ {l : List Rec} {s t u : State}, Steps l s t → Ob r t u → Steps (l ++ [r]) s u := by
  intro l; induction l with
  | nil => intro s t u h o; exact ⟨u, by rw [show t = s from h] at o; exact o, rfl⟩
  | cons q l ih => intro s t u h o; obtain ⟨v, a, b⟩ := h; exact ⟨v, a, ih b o⟩
theorem exec_steps (l : List Rec) : ∀ {s u : State}, Exec (l.flatMap enc) s u → Steps l s u := by
  suffices h : ∀ (k : List Rec) {s u : State}, Exec (k.reverse.flatMap enc) s u → Steps k.reverse s u by
    intro s u e; have := h l.reverse (s := s) (u := u); rw [List.reverse_reverse] at this; exact this e
  intro k; induction k with
  | nil =>
    intro s u e
    exact after_nil (Q := fun v => v = s) rfl u e
  | cons r k ih =>
    intro s u e; rw [List.reverse_cons] at e ⊢; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e
    obtain ⟨t, a, b⟩ := exec_snoc e; obtain ⟨q, w, y, z⟩ := r; obtain ⟨f1, f2, f3, f4⟩ := field_enc q w y z; rw [f1, f2, f3, f4] at b
    exact steps_snoc (ih a) b
/-- the cell of the key stays -/
theorem quiet_keeps {r : Rec} {s t : State} (q : quiet2 r = true) (h : Ob r s t) (i : Nat) (hi : i < 8) : t.mem (CEL + 16 + i) = s.mem (CEL + 16 + i) := by
  have c : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have S : BOS = 0x20000000 := rfl
  unfold Ob Obey at h; unfold quiet2 at q
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
  rcases q with (((((((( ⟨k, o⟩ | ⟨k, o⟩) | k) | k) | k) | k) | ⟨⟨k, e⟩, o⟩) | ⟨k, o⟩) | k)
  all_goals simp only [k, Nat.reduceEqDiff, false_and, true_and, false_or, or_false, or_self] at h
  · exact h.2.2.1 _ (by omega)
  · exact h.2.2.1 _ (by omega)
  · rcases h with ⟨_, _, m, _⟩ | ⟨_, _, _, _, m⟩
    · rw [m]
    · exact m _ (.inr (by omega)) (.inr (by omega))
  · exact h.2.2.1 _ (by omega)
  · rw [h]
  · rw [h]
  · exact (h.2.2 e).1 _ (by omega)
  · exact h.2.2.1 _ (by omega)
  · rw [h]
theorem steps_keeps : ∀ {l : List Rec} {s u : State}, l.all quiet2 = true → Steps l s u → ∀ (i : Nat), i < 8 → u.mem (CEL + 16 + i) = s.mem (CEL + 16 + i) := by
  intro l; induction l with
  | nil => intro s u _ h i _; rw [show u = s from h]
  | cons r l ih =>
    intro s u q h i hi; rw [List.all_cons, Bool.and_eq_true] at q; obtain ⟨t, a, b⟩ := h
    exact (ih q.2 b i hi).trans (quiet_keeps q.1 a i hi)
theorem slice_agree {J : Rs} {m M : Mem} {b : Nat} (h : Agree J m M) (lt : b < 4294967296) (e : cut J 0 b 0 = []) : slice m 0 b = slice M 0 b := by
  unfold slice; refine List.map_congr_left fun i hi => h _ (by have := List.mem_range.1 hi; omega) fun c => ?_
  have := cut_in (lo := 0) (hi := b) (to := 0) c (by omega) (by simpa using List.mem_range.1 hi)
  rw [e] at this; obtain ⟨p, m, _⟩ := this; cases m
section
variable {key : Nat} {d : Nat → Nat → List UInt8}
theorem one_record {r : Rec} {J Jx : Rs} {t u : State} {M : Mem} {x : List UInt8} (o : Ob r t u) (c : Can D0 d r (M, x)) (td : t.disk = d) (am : Agree J t.mem M) (ax : XAg Jx t.next x) (ok : okr r J = true)
    (k5 : kd r = 5 → ∀ (i : Nat), i < 8 → u.mem (CEL + 16 + i) = digit8 key i) : (u.disk = d) ∧ (Agree (sim r (J, Jx)).1 u.mem (act key D0 r (M, x)).1) ∧ (XAg (sim r (J, Jx)).2 u.next (act key D0 r (M, x)).2) := by
  have C : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  unfold Ob Obey at o; unfold Can at c; unfold okr at ok
  have e1 : r.1.toNat % 4294967296 = kd r := rfl
  have e2 : r.2.1.toNat % 4294967296 = ra r := rfl
  have e3 : r.2.2.1.toNat % 4294967296 = rb r := rfl
  have e4 : r.2.2.2.toNat % 4294967296 = rc r := rfl
  unfold sim act; simp only [e1, e2, e3, e4] at c ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have b1 : ra r < 4294967296 := Nat.mod_lt _ (by decide)
  have b2 : rb r < 4294967296 := Nat.mod_lt _ (by decide)
  have b3 : rc r < 4294967296 := Nat.mod_lt _ (by decide)
  generalize kd r = k at *; generalize ra r = a at *; generalize rb r = b at *; generalize rc r = n at *
  rcases ok with ((((((((( k1 | k2 ) | ⟨k3, a3⟩) | ⟨⟨k4, a0⟩, bl⟩) | k5') | k8) | k10) | ⟨k11, n8'⟩) | k13) | k16)
  -- copy
  · subst k1; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true] at o ⊢
    obtain ⟨d1, nx, only, cp⟩ := o
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : b ≤ i ∧ i < b + n
    · have e : i = b + (i - b) := by omega
      rw [e, cp _ (by omega), patch_in _ (by omega)]
      refine am _ (by omega) fun z => hi ?_
      have := cut_in (lo := a) (hi := a + n) (to := b) z (by omega) (by omega)
      rw [show a + (i - b) - a + b = i by omega] at this
      obtain ⟨p, m, h⟩ := this; exact ⟨p, List.mem_append_right _ m, h⟩
    · rw [only i (by omega), patch_out i (by omega)]
      refine am _ (by omega) fun z => hi ?_
      obtain ⟨p, m, h⟩ := sub_in (lo := b) (hi := b + n) z (by omega); exact ⟨p, List.mem_append_left _ m, h⟩
  -- write 8 bytes
  · subst k2; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true, if_false] at o ⊢
    obtain ⟨d1, nx, only, w⟩ := o
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : a ≤ i ∧ i < a + 8
    · have e : i = a + (i - a) := by omega
      rw [e, w _ (by omega), patch_in _ (by omega), digit8]
    · rw [only i (by omega), patch_out i (by omega)]
      exact am _ (by omega) fun z => hi (sub_in z (by omega))
  -- a program, or the end of the round
  · subst k3; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true, if_false] at o ⊢
    by_cases z : a = 0
    · rcases o with ⟨_, d1, m, nx⟩ | ⟨h, _⟩
      rotate_left
      · exact absurd z h
      simp only [if_pos z]
      refine ⟨d1.trans td, by rw [m]; exact am, by rw [nx]; simp [slice], fun i hi => ?_⟩
      (try dsimp only at hi); rw [nx]
      by_cases q : i < b
      · have : t.mem (0 + i) = M (0 + i) := am _ (by omega) fun y => hi (by
          have := cut_in (lo := 0) (hi := b) (to := 0) y (by omega) (by omega); rw [show 0 + i - 0 + 0 = i by omega] at this; exact this)
        simp [slice, List.getD_eq_getElem?_getD, q] at this ⊢; exact this
      · simp [slice, List.getD_eq_getElem?_getD, q]
    · rcases o with ⟨h, _⟩ | ⟨_, d1, nx, ⟨out, len, a4, a5, _, _, put, cell, rest⟩, far⟩
      · exact absurd h z
      simp only [if_neg z]
      by_cases one : a = 1
      · subst one; simp only [if_true]
        have s1 : size' 1 = 0 := rfl
        refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
        try dsimp only at hi ⊢
        have i1 : ¬ (0x200000 ≤ i ∧ i < 0x1200000) := fun h => hi ⟨_, List.mem_cons_self, h⟩
        have i2 : ¬ (CEL + 8 ≤ i ∧ i < CEL + 16) := fun h => hi ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
        rw [far i (by omega) (by omega), patch_out i (by omega), patch_out i (by omega)]
        exact am _ (by omega) fun ⟨p, m, h⟩ => hi ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m), h⟩
      · simp only [if_neg one]
        have a45 : (a = 4 ∨ a = 5) ∧ cut J 0 b 0 = [] := by
          rcases a3 with (h | h) | ⟨h, h'⟩
          · exact absurd h z
          · exact absurd h one
          · exact ⟨h, by simpa using h'⟩
        obtain ⟨a45, empty⟩ := a45
        have sl := slice_agree am (by omega) empty
        have len' : (gives' a (slice M 0 b)).length = size' a := by
          rcases c with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | h | h | h | h | h
          all_goals first | exact h | omega
        have eo : out = gives' a (slice M 0 b) := by
          unfold gives'; rcases a45 with h | h
          · rw [if_pos h, a4 h, sl]
          · rw [if_neg (by omega), if_pos h, a5 h, sl]
        have small : size' a ≤ 16384 := by rcases a45 with rfl | rfl <;> decide
        have ol : out.length = size' a := by rw [eo, len']
        refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
        try dsimp only at hi ⊢
        by_cases q1 : CEL + 8 ≤ i ∧ i < CEL + 16
        · have e : i = CEL + 8 + (i - (CEL + 8)) := by omega
          rw [e, cell _ (by omega), patch_in _ (by omega), digit8, ol]
        rw [patch_out i (by omega)]
        by_cases q2 : 0x200000 ≤ i ∧ i < 0x200000 + size' a
        · have e : i = 0x200000 + (i - 0x200000) := by omega
          rw [e, put _ (by omega), patch_in _ (by omega), eo]
        rw [patch_out i (by omega)]
        have same : u.mem i = t.mem i := by
          by_cases q3 : 0x200000 ≤ i ∧ i < 0x1200000
          · have e : i = 0x200000 + (i - 0x200000) := by omega
            rw [e]; exact rest _ (by omega) (by omega)
          · exact far i (by omega) (by omega)
        rw [same]; exact am _ (by omega) fun y => hi (sub_in (sub_in y (by omega)) (by omega))
  -- a block of the disk
  · subst k4; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true, if_false] at o c ⊢
    obtain ⟨d1, nx, only, rd⟩ := o
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : BLK ≤ i ∧ i < BLK + 512
    · have e : i = BLK + (i - BLK) := by omega
      rw [a0] at c; rw [e, rd _ (by omega), patch_in _ (by omega), td, a0, c]
    · rw [only i (by omega), patch_out i (by omega)]
      exact am _ (by omega) fun z => hi (sub_in z (by omega))
  -- a key
  · subst k5'; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, true_or, if_true, if_false] at o ⊢
    obtain ⟨d1, nx, only⟩ := o
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : CEL + 16 ≤ i ∧ i < CEL + 24
    · have e : i = CEL + 16 + (i - (CEL + 16)) := by omega
      rw [e, k5 rfl _ (by omega), patch_in _ (by omega)]
    · rw [only i (by omega), patch_out i (by omega)]
      exact am _ (by omega) fun z => hi (sub_in z (by omega))
  · subst k8; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, true_or, if_false] at o ⊢
    subst o; exact ⟨td, am, ax⟩
  · subst k10; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, true_or, or_true, if_false] at o ⊢
    subst o; exact ⟨td, am, ax⟩
  -- zero
  · subst k11; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true, if_false] at o ⊢
    obtain ⟨d1, nx, w⟩ := o; obtain ⟨only, z⟩ := w n8'
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : a ≤ i ∧ i < a + n
    · have e : i = a + (i - a) := by omega
      rw [e, z _ (by omega), patch_in _ (by omega)]
    · rw [only i (by omega), patch_out i (by omega)]
      exact am _ (by omega) fun z => hi (sub_in z (by omega))
  -- copy to BOSS
  · subst k13; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, if_true, if_false] at o ⊢
    obtain ⟨d1, nx, only, cp⟩ := o
    refine ⟨d1.trans td, fun i lt hi => ?_, by rw [nx]; exact ax⟩
    try dsimp only at hi ⊢
    by_cases q : BOS + b ≤ i ∧ i < BOS + b + n
    · have e : i = BOS + b + (i - (BOS + b)) := by omega
      rw [e, cp _ (by omega), patch_in _ (by omega)]
      refine am _ (by omega) fun z => hi ?_
      have := cut_in (lo := a) (hi := a + n) (to := BOS + b) z (by omega) (by omega)
      rw [show a + (i - (BOS + b)) - a + (BOS + b) = i by omega] at this
      obtain ⟨p, m, h⟩ := this; exact ⟨p, List.mem_append_right _ m, h⟩
    · rw [only i (by omega), patch_out i (by omega)]
      refine am _ (by omega) fun z => hi ?_
      obtain ⟨p, m, h⟩ := sub_in (lo := BOS + b) (hi := BOS + b + n) z (by omega); exact ⟨p, List.mem_append_left _ m, h⟩
  · subst k16; simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false, true_or, or_true, if_false] at o ⊢
    subst o; exact ⟨td, am, ax⟩
theorem records : ∀ (l : List Rec) {J Jx : Rs} {t w : State} {M : Mem} {x : List UInt8}, Steps l t w → Cans key D0 d l (M, x) → t.disk = d → Agree J t.mem M → XAg Jx t.next x → okl l (J, Jx) = true →
    (l.any (fun r => kd r == 5) = true → ∀ (i : Nat), i < 8 → w.mem (CEL + 16 + i) = digit8 key i) → (w.disk = d) ∧ (Agree (sims l (J, Jx)).1 w.mem (acts key D0 l (M, x)).1) ∧ (XAg (sims l (J, Jx)).2 w.next (acts key D0 l (M, x)).2) := by
  intro l; induction l with
  | nil => intro J Jx t w M x h _ td am ax _ _; rw [show w = t from h]; exact ⟨td, am, ax⟩
  | cons r l ih =>
    intro J Jx t w M x h c td am ax ok k5
    obtain ⟨u, o, h⟩ := h
    unfold okl at ok; simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at ok; obtain ⟨⟨ok1, q⟩, ok2⟩ := ok
    have k5r : kd r = 5 → ∀ (i : Nat), i < 8 → u.mem (CEL + 16 + i) = digit8 key i := fun e i hi => by
      have q' : l.all quiet2 = true := q.resolve_left fun n => n e
      rw [← steps_keeps q' h i hi]; exact k5 (by rw [List.any_cons, e]; rfl) i hi
    obtain ⟨d1, am1, ax1⟩ := one_record o c.1 td am ax ok1 k5r
    exact ih h c.2 d1 am1 ax1 ok2 fun any => k5 (by rw [List.any_cons, any, Bool.or_true])
/-- **one round** of any run: what `sys` has got is the same but for bytes that `m` does not look at -/
theorem one_round {r : List Rec} {s : Rs × Rs} {t w : State} {M M' : Mem} {x x' : List UInt8} (R : Round t w) (same : m t.next = r.flatMap enc) (c : Cans key D0 d r (M, x)) (a : (acts key D0 r (M, x)).1 = M') (b : (acts key D0 r (M, x)).2 = x')
    (h : (t.disk = d) ∧ (Agree s.1 t.mem M) ∧ (XAg s.2 t.next x)) (ok : okl r s = true) (k5 : r.any (fun r => kd r == 5) = true → ∀ (i : Nat), i < 8 → w.mem (CEL + 16 + i) = digit8 key i) :
    (w.disk = d) ∧ (Agree (sims r s).1 w.mem M') ∧ (XAg (sims r s).2 w.next x') := by
  unfold Round at R; rw [same] at R; rw [← a, ← b]
  exact records r (exec_steps r R) c h.1 h.2.1 h.2.2 ok k5
end
/-! ## The 25 rounds -/
/-- `m` gives the records `r` whatever the 8 bytes from 8 on are: cell 1, how long the last program's output was -/
def Blind (x : List UInt8) (r : List Rec) : Prop := ∀ (y : List UInt8), XAg [(8, 16)] y x → m y = r.flatMap enc
theorem split8 {y x : List UInt8} (h : XAg [(8, 16)] y x) (l : 16 ≤ x.length) : ∃ (a b c e f g i j : UInt8), y = x.take 8 ++ [a, b, c, e, f, g, i, j] ++ x.drop 16 := by
  obtain ⟨len, h⟩ := h
  have out : ∀ (i : Nat) (hy : i < y.length) (hx : i < x.length), (i < 8 ∨ 16 ≤ i) → y[i] = x[i] := fun i hy hx o => by
    have := h i fun ⟨p, m, a, b⟩ => by rw [List.mem_singleton.1 m] at a b; dsimp only at a b; omega
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hx] using this
  refine ⟨y[8]'(by omega), y[9]'(by omega), y[10]'(by omega), y[11]'(by omega), y[12]'(by omega), y[13]'(by omega), y[14]'(by omega), y[15]'(by omega), ?_⟩
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  by_cases a : i < 8
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]; exact out i h1 (by omega) (.inl a)
  by_cases b : i < 16
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    have t8 : (x.take 8).length = 8 := by simp; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [t8]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
    have t8 : (x.take 8 ++ [y[8]'(by omega), y[9]'(by omega), y[10]'(by omega), y[11]'(by omega), y[12]'(by omega), y[13]'(by omega), y[14]'(by omega), y[15]'(by omega)]).length = 16 := by simp; omega
    simp only [t8, show 16 + (i - 16) = i by omega]; exact out i h1 (by omega) (.inr (by omega))
open Lean Elab Tactic Meta in
/-- `Eq.refl`, which only the kernel checks: it computes faster -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation: {← g.getType}"
  g.assign (← mkEqRefl l)
set_option hygiene false in
/-- `m` does not look at the 8 bytes of cell 1 in round `i` -/
macro "blind% " n:ident x:ident r:ident : command => `(
  theorem $n : Blind $x $r := fun y h => by
    have l : 16 ≤ ($x).length := by decide +kernel
    obtain ⟨a, b, c, e, f, g, i, j, rfl⟩ := split8 h l
    kernel_rfl)
blind% b12 x12 r12
blind% b13 x13 r13
blind% b14 x14 r14
blind% b15 x15 r15
blind% b16 x16 r16
blind% b17 x17 r17
blind% b18 x18 r18
blind% b19 x19 r19
blind% b20 x20 r20
blind% b21 x21 r21
blind% b22 x22 r22
blind% b23 x23 r23
blind% b24 x24 r24
def S0 : Rs × Rs := ([], [])
set_option hygiene false in
macro "after% " n:ident s:ident r:ident : command => `(def $n : Rs × Rs := sims $r $s)
after% S1 S0 r0
after% S2 S1 r1
after% S3 S2 r2
after% S4 S3 r3
after% S5 S4 r4
after% S6 S5 r5
after% S7 S6 r6
after% S8 S7 r7
after% S9 S8 r8
after% S10 S9 r9
after% S11 S10 r10
after% S12 S11 r11
after% S13 S12 r12
after% S14 S13 r13
after% S15 S14 r14
after% S16 S15 r15
after% S17 S16 r16
after% S18 S17 r17
after% S19 S18 r18
after% S20 S19 r19
after% S21 S20 r20
after% S22 S21 r21
after% S23 S22 r22
after% S24 S23 r23
after% S25 S24 r24
/-- nothing differs in the input yet -/
theorem exact_x {J : Rs} {y x : List UInt8} (h : XAg J y x) (e : J = []) : y = x := by
  obtain ⟨len, h⟩ := h
  refine List.ext_getElem len fun i h1 h2 => ?_
  have := h i fun ⟨p, m, _⟩ => by rw [e] at m; cases m
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
theorem at_most {J : Rs} {y x : List UInt8} (h : XAg J y x) (e : J.all (fun p => decide (8 ≤ p.1) && decide (p.2 ≤ 16)) = true) : XAg [(8, 16)] y x := by
  refine ⟨h.1, fun i hi => h.2 i fun ⟨p, m, a, b⟩ => hi ⟨_, List.mem_singleton.2 rfl, ?_⟩⟩
  have := List.all_eq_true.1 e p m; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; dsimp only; omega
/-- the bytes that may differ at the end: cell 1, the 8 bytes of the input that show it, and the output of the screen program -/
def Junk (i : Nat) : Prop := (8 ≤ i ∧ i < 16) ∨ (0x200000 ≤ i ∧ i < 0x1200000) ∨ (CEL + 8 ≤ i ∧ i < CEL + 16)
/-- the keys that the rounds 11 to 24 give: `r:2 w:2 S a x` and Enter -/
def keyAt (i : Nat) : Nat := [114, 58, 50, 32, 119, 58, 50, 32, 83, 32, 97, 32, 120, 13].getD (i - 11) 0
theorem n8_digits {m : Mem} {a v : Nat} (h : n8 m a = v) (i : Nat) (hi : i < 8) : m (a + i) = digit8 v i := by
  have b : ∀ k, (m k).toNat < 256 := fun k => UInt8.toNat_lt _
  have b0 := b a; have b1 := b (a + 1); have b2 := b (a + 2); have b3 := b (a + 3); have b4 := b (a + 4); have b5 := b (a + 5); have b6 := b (a + 6); have b7 := b (a + 7)
  unfold n8 at h; unfold digit8; apply UInt8.toNat_inj.1; simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.add_zero, Nat.div_one, Nat.reduceDvd] <;> omega
/-- **every run to the typed line ends the same** -/
theorem boots {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q) (t : Nat → State) (t0 : t 0 = ⟨M0, d, x0⟩) (run : ∀ (i : Nat), i < 25 → Round (t i) (t (i + 1)))
    (keys : ∀ (i : Nat), 11 ≤ i → i < 25 → n8 (t (i + 1)).mem (CEL + 16) = keyAt i) : ((t 25).disk = d) ∧ (∀ (i : Nat), i < 2 ^ 40 → ¬ Junk i → (t 25).mem i = M25 i) ∧ (XAg [(8, 16)] (t 25).next x25) := by
  have e : ∀ {key : Nat} {l : List Rec} {s : Mem × List UInt8}, l.all easy = true → Cans key D0 d l s := cans_easy same
  have h : ((t 0).disk = d) ∧ (Agree S0.1 (t 0).mem M0) ∧ (XAg S0.2 (t 0).next x0) := by rw [t0]; exact ⟨rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩
  replace h := one_round (key := 0) (d := d) (s := S0) (M' := M1) (x' := x1) (run 0 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_0) (e (by decide +kernel)) rfl in_0 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S1) (M' := M2) (x' := x2) (run 1 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_1) (tables_1 same) rfl in_1 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S2) (M' := M3) (x' := x3) (run 2 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_2) (tables_2 same) rfl in_2 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S3) (M' := M4) (x' := x4) (run 3 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_3) (tables_3 same) rfl in_3 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S4) (M' := M5) (x' := x5) (run 4 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_4) (tables_4 same) rfl in_4 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S5) (M' := M6) (x' := x6) (run 5 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_5) (gates_5 same) rfl in_5 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S6) (M' := M7) (x' := x7) (run 6 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_6) (e (by decide +kernel)) rfl in_6 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S7) (M' := M8) (x' := x8) (run 7 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_7) (e (by decide +kernel)) rfl in_7 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S8) (M' := M9) (x' := x9) (run 8 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_8) (e (by decide +kernel)) rfl in_8 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S9) (M' := M10) (x' := x10) (run 9 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_9) (e (by decide +kernel)) rfl in_9 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 0) (d := d) (s := S10) (M' := M11) (x' := x11) (run 10 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_10) (e (by decide +kernel)) rfl in_10 h (by decide +kernel) (fun a => absurd a (by decide +kernel))
  replace h := one_round (key := 114) (d := d) (s := S11) (M' := M12) (x' := x12) (run 11 (by decide)) (by rw [exact_x h.2.2 (by decide +kernel)]; exact out_11) (cans_easy same (by decide +kernel)) rfl in_11 h (by decide +kernel) (fun _ => n8_digits (keys 11 (by decide) (by decide)))
  replace h := one_round (key := 58) (d := d) (s := S12) (M' := M13) (x' := x13) (run 12 (by decide)) (b12 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_12 h (by decide +kernel) (fun _ => n8_digits (keys 12 (by decide) (by decide)))
  replace h := one_round (key := 50) (d := d) (s := S13) (M' := M14) (x' := x14) (run 13 (by decide)) (b13 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_13 h (by decide +kernel) (fun _ => n8_digits (keys 13 (by decide) (by decide)))
  replace h := one_round (key := 32) (d := d) (s := S14) (M' := M15) (x' := x15) (run 14 (by decide)) (b14 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_14 h (by decide +kernel) (fun _ => n8_digits (keys 14 (by decide) (by decide)))
  replace h := one_round (key := 119) (d := d) (s := S15) (M' := M16) (x' := x16) (run 15 (by decide)) (b15 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_15 h (by decide +kernel) (fun _ => n8_digits (keys 15 (by decide) (by decide)))
  replace h := one_round (key := 58) (d := d) (s := S16) (M' := M17) (x' := x17) (run 16 (by decide)) (b16 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_16 h (by decide +kernel) (fun _ => n8_digits (keys 16 (by decide) (by decide)))
  replace h := one_round (key := 50) (d := d) (s := S17) (M' := M18) (x' := x18) (run 17 (by decide)) (b17 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_17 h (by decide +kernel) (fun _ => n8_digits (keys 17 (by decide) (by decide)))
  replace h := one_round (key := 32) (d := d) (s := S18) (M' := M19) (x' := x19) (run 18 (by decide)) (b18 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_18 h (by decide +kernel) (fun _ => n8_digits (keys 18 (by decide) (by decide)))
  replace h := one_round (key := 83) (d := d) (s := S19) (M' := M20) (x' := x20) (run 19 (by decide)) (b19 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_19 h (by decide +kernel) (fun _ => n8_digits (keys 19 (by decide) (by decide)))
  replace h := one_round (key := 32) (d := d) (s := S20) (M' := M21) (x' := x21) (run 20 (by decide)) (b20 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_20 h (by decide +kernel) (fun _ => n8_digits (keys 20 (by decide) (by decide)))
  replace h := one_round (key := 97) (d := d) (s := S21) (M' := M22) (x' := x22) (run 21 (by decide)) (b21 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_21 h (by decide +kernel) (fun _ => n8_digits (keys 21 (by decide) (by decide)))
  replace h := one_round (key := 32) (d := d) (s := S22) (M' := M23) (x' := x23) (run 22 (by decide)) (b22 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_22 h (by decide +kernel) (fun _ => n8_digits (keys 22 (by decide) (by decide)))
  replace h := one_round (key := 120) (d := d) (s := S23) (M' := M24) (x' := x24) (run 23 (by decide)) (b23 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_23 h (by decide +kernel) (fun _ => n8_digits (keys 23 (by decide) (by decide)))
  replace h := one_round (key := 13) (d := d) (s := S24) (M' := M25) (x' := x25) (run 24 (by decide)) (b24 _ (at_most h.2.2 (by decide +kernel))) (cans_easy same (by decide +kernel)) rfl in_24 h (by decide +kernel) (fun _ => n8_digits (keys 24 (by decide) (by decide)))
  have J : (sims r24 S24).1.all (fun p => (decide (8 ≤ p.1) && decide (p.2 ≤ 16)) || (decide (0x200000 ≤ p.1) && decide (p.2 ≤ 0x1200000)) || (decide (CEL + 8 ≤ p.1) && decide (p.2 ≤ CEL + 16))) = true := by decide +kernel
  refine ⟨h.1, fun i lt hi => h.2.1 i lt fun ⟨p, m, a, b⟩ => hi ?_, at_most h.2.2 (by decide +kernel)⟩
  have := List.all_eq_true.1 J p m; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; unfold Junk; omega
/-- the same cells but for cell 1, and the same line -/
theorem boots_line {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q) (t : Nat → State) (t0 : t 0 = ⟨M0, d, x0⟩) (run : ∀ (i : Nat), i < 25 → Round (t i) (t (i + 1)))
    (keys : ∀ (i : Nat), 11 ≤ i → i < 25 → n8 (t (i + 1)).mem (CEL + 16) = keyAt i) : (∀ (k : Nat), k < 64 → k ≠ 1 → n8 (t 25).mem (CEL + 8 * k) = n8 M25 (CEL + 8 * k)) ∧ (lineOf (t 25) = "r:2 w:2 S a x".toUTF8.toList) := by
  obtain ⟨_, mem, _⟩ := boots same t t0 run keys
  have C : CEL = 0x1200000 := rfl
  have cells : ∀ (k : Nat), k < 64 → k ≠ 1 → n8 (t 25).mem (CEL + 8 * k) = n8 M25 (CEL + 8 * k) := fun k a b => n8_congr fun i hi => mem _ (by omega) (by unfold Junk; omega)
  refine ⟨cells, ?_⟩
  have long : n8 (t 25).mem (CEL + 96) = 13 := (cells 12 (by decide) (by decide)).trans at_long
  have l : slice (t 25).mem LIN 13 = slice M25 LIN 13 := by
    unfold slice; refine List.map_congr_left fun i hi => mem _ (by have := List.mem_range.1 hi; have e : LIN = 0x1321000 := rfl; omega) ?_
    have := List.mem_range.1 hi; have e : LIN = 0x1321000 := rfl; unfold Junk; omega
  have w : slice M25 LIN 13 = "r:2 w:2 S a x".toUTF8.toList := by decide +kernel
  unfold lineOf; rw [long, l, w]
/-- there are such runs: Reached.lean's -/
theorem boots_there {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q) : ∃ (t : Nat → State), (t 0 = ⟨M0, d, x0⟩) ∧ (∀ (i : Nat), i < 25 → Round (t i) (t (i + 1))) ∧ (∀ (i : Nat), 11 ≤ i → i < 25 → n8 (t (i + 1)).mem (CEL + 16) = keyAt i) := by
  have e : ∀ {key : Nat} {l : List Rec} {s : Mem × List UInt8}, l.all easy = true → Cans key D0 d l s := cans_easy same
  refine ⟨fun i => [⟨M0, d, x0⟩, ⟨M1, d, x1⟩, ⟨M2, d, x2⟩, ⟨M3, d, x3⟩, ⟨M4, d, x4⟩, ⟨M5, d, x5⟩, ⟨M6, d, x6⟩, ⟨M7, d, x7⟩, ⟨M8, d, x8⟩, ⟨M9, d, x9⟩, ⟨M10, d, x10⟩, ⟨M11, d, x11⟩, ⟨M12, d, x12⟩, ⟨M13, d, x13⟩, ⟨M14, d, x14⟩, ⟨M15, d, x15⟩, ⟨M16, d, x16⟩, ⟨M17, d, x17⟩, ⟨M18, d, x18⟩, ⟨M19, d, x19⟩, ⟨M20, d, x20⟩, ⟨M21, d, x21⟩, ⟨M22, d, x22⟩, ⟨M23, d, x23⟩, ⟨M24, d, x24⟩, ⟨M25, d, x25⟩].getD i ⟨M25, d, x25⟩, rfl, fun i hi => ?_, fun i a b => ?_⟩
  · have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step out_0 in_0 rfl (e (by decide +kernel))
    · exact step out_1 in_1 rfl (tables_1 same)
    · exact step out_2 in_2 rfl (tables_2 same)
    · exact step out_3 in_3 rfl (tables_3 same)
    · exact step out_4 in_4 rfl (tables_4 same)
    · exact step out_5 in_5 rfl (gates_5 same)
    · exact step out_6 in_6 rfl (e (by decide +kernel))
    · exact step out_7 in_7 rfl (e (by decide +kernel))
    · exact step out_8 in_8 rfl (e (by decide +kernel))
    · exact step out_9 in_9 rfl (e (by decide +kernel))
    · exact step out_10 in_10 rfl (e (by decide +kernel))
    · exact step out_11 in_11 rfl (e (by decide +kernel))
    · exact step out_12 in_12 rfl (e (by decide +kernel))
    · exact step out_13 in_13 rfl (e (by decide +kernel))
    · exact step out_14 in_14 rfl (e (by decide +kernel))
    · exact step out_15 in_15 rfl (e (by decide +kernel))
    · exact step out_16 in_16 rfl (e (by decide +kernel))
    · exact step out_17 in_17 rfl (e (by decide +kernel))
    · exact step out_18 in_18 rfl (e (by decide +kernel))
    · exact step out_19 in_19 rfl (e (by decide +kernel))
    · exact step out_20 in_20 rfl (e (by decide +kernel))
    · exact step out_21 in_21 rfl (e (by decide +kernel))
    · exact step out_22 in_22 rfl (e (by decide +kernel))
    · exact step out_23 in_23 rfl (e (by decide +kernel))
    · exact step out_24 in_24 rfl (e (by decide +kernel))
  · have c : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show n8 M12 (CEL + 16) = keyAt 11; decide +kernel
    · show n8 M13 (CEL + 16) = keyAt 12; decide +kernel
    · show n8 M14 (CEL + 16) = keyAt 13; decide +kernel
    · show n8 M15 (CEL + 16) = keyAt 14; decide +kernel
    · show n8 M16 (CEL + 16) = keyAt 15; decide +kernel
    · show n8 M17 (CEL + 16) = keyAt 16; decide +kernel
    · show n8 M18 (CEL + 16) = keyAt 17; decide +kernel
    · show n8 M19 (CEL + 16) = keyAt 18; decide +kernel
    · show n8 M20 (CEL + 16) = keyAt 19; decide +kernel
    · show n8 M21 (CEL + 16) = keyAt 20; decide +kernel
    · show n8 M22 (CEL + 16) = keyAt 21; decide +kernel
    · show n8 M23 (CEL + 16) = keyAt 22; decide +kernel
    · show n8 M24 (CEL + 16) = keyAt 23; decide +kernel
    · show n8 M25 (CEL + 16) = keyAt 24; decide +kernel
end Sys
