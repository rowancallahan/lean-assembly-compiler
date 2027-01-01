-- SPDX-License-Identifier: GPL-2.0-only
import Lap
/-! # After a process has been let run, the machine comes back to `sys`
`returns`: from the jump into around.S on, the base does the rest of the round, and the next one begins in phase 8, with the process that has come back and what it has left; or the machine has stopped, and why (`Why`). -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-! ## Which records there are -/
theorem flat_cut : ∀ (l : List Sys.Rec) (o r : List UInt8), l.flatMap Sys.enc = o ++ r → o.length % 16 = 0 → ∃ (l1 l2 : List Sys.Rec), (l = l1 ++ l2) ∧ (o = l1.flatMap Sys.enc) ∧ (r = l2.flatMap Sys.enc)
  | [], o, r, e, _ => by obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact ⟨[], [], rfl, rfl, rfl⟩
  | x :: l, o, r, e, h => by
    have lx : (Sys.enc x).length = 16 := Sys.enc_length x
    rcases Nat.eq_zero_or_pos o.length with z | z
    · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at e; exact ⟨[], x :: l, rfl, List.eq_nil_of_length_eq_zero z, e.symm⟩
    · rw [List.flatMap_cons] at e
      have e1 : Sys.enc x = o.take 16 := by have := congrArg (List.take 16) e; rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)] at this
      have e2 : l.flatMap Sys.enc = o.drop 16 ++ r := by
        have := congrArg (List.drop 16) e; rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, List.drop_append_of_le_length (by omega)] at this
      obtain ⟨l1, l2, a, c, d⟩ := flat_cut l _ r e2 (by rw [List.length_drop]; omega)
      exact ⟨x :: l1, l2, by rw [a]; rfl, by rw [List.flatMap_cons, ← c, e1, List.take_append_drop], d⟩
/-- the kind of the first record -/
theorem kind_of {l : List Sys.Rec} {r : List UInt8} (e : r = l.flatMap Sys.enc) (k : nat4 r 12 = 9) (small : ∀ x ∈ l, x.1.toNat ≤ 16) : ∃ (x : Sys.Rec) (l' : List Sys.Rec), (l = x :: l') ∧ (x.1 = 9) := by
  cases l with
  | nil => rw [e] at k; exact absurd k (by decide)
  | cons x l' =>
    refine ⟨x, l', rfl, UInt64.toNat_inj.1 ?_⟩
    have h : r.take 16 = Sys.enc x := by rw [e, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
    obtain ⟨_, _, _, a3⟩ := nat4_enc h; have := small x (by simp); rw [k] at a3; show x.1.toNat = 9; omega
/-- at most one record 9: so there is one place for it -/
theorem one_nine {L : Prop} {x : List UInt8} {o1 r1 o2 r2 : List UInt8} (sz : Sys.Takes.Sized L x 1 (o1 ++ r1)) (e : o1 ++ r1 = o2 ++ r2) (h1 : o1.length % 16 = 0) (h2 : o2.length % 16 = 0) (k1 : nat4 r1 12 = 9) (k2 : nat4 r2 12 = 9) : o1 = o2 ∧ r1 = r2 := by
  obtain ⟨l, e1, fit, ct⟩ := sz
  have small : ∀ x ∈ l, x.1.toNat ≤ 16 := fun x h => (fit x h).1.2.1
  obtain ⟨a1, c1, q1, q2, q3⟩ := flat_cut l o1 r1 e1.symm h1
  obtain ⟨a2, c2, w1, w2, w3⟩ := flat_cut l o2 r2 (e1.symm.trans e) h2
  obtain ⟨x1, t1, z1, n1⟩ := kind_of q3 k1 fun x h => small x (by rw [q1]; simp [h])
  obtain ⟨x2, t2, z2, n2⟩ := kind_of w3 k2 fun x h => small x (by rw [w1]; simp [h])
  subst z1; subst z2
  have same : a1 = a2 := by
    rcases List.append_eq_append_iff.1 (q1.symm.trans w1) with ⟨y, y1, y2⟩ | ⟨y, y1, y2⟩
    · cases y with
      | nil => simpa using y1.symm
      | cons u y => rw [q1, y2] at ct; rw [List.cons_append, List.cons.injEq] at y2; rw [← y2.1, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons] at ct; simp [n1, n2] at ct; omega
    · cases y with
      | nil => simpa using y1
      | cons u y => rw [w1, y2] at ct; rw [List.cons_append, List.cons.injEq] at y2; rw [← y2.1, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons] at ct; simp [n1, n2] at ct; omega
  have oo : o1 = o2 := by rw [q2, w2, same]
  subst oo; exact ⟨rfl, List.append_cancel_left e⟩
/-- records that were done without a process have no record 9 -/
theorem heeds_none {bad : Prop} {D : Nat} {o : List UInt8} {s t : Sys.State} {l : List Files.Order} (h : Sys.Heeds bad D o s t l) : ∀ (a r : List UInt8), o = a ++ r → a.length % 16 = 0 → nat4 r 12 ≠ 9 := by
  induction h with
  | nil => intro a r e _; obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.1 e.symm; decide
  | @snoc o c s t u l h1 lc n _ _ _ ih =>
    intro a r e ha k
    rcases List.append_eq_append_iff.1 e with ⟨y, y1, y2⟩ | ⟨y, y1, y2⟩
    · -- the record is in the last piece
      have : y.length % 16 = 0 := by have q := congrArg List.length y1; rw [List.length_append] at q; have w := Sys.log_whole h1.log; omega
      have ly := congrArg List.length y2; rw [List.length_append, lc] at ly
      rcases Nat.eq_zero_or_pos y.length with z | z
      · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at y2; rw [y2] at n lc
        have := field_nat r 3 (by decide); rw [List.take_of_length_le (by omega)] at this; exact n (this.trans k)
      · have : r = [] := List.eq_nil_of_length_eq_zero (by omega); rw [this] at k; exact absurd k (by decide)
    · have yl : y.length % 16 = 0 := by have q := congrArg List.length y1; rw [List.length_append] at q; have w := Sys.log_whole h1.log; omega
      rcases Nat.eq_zero_or_pos y.length with z | z
      · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at y2; rw [y2] at k
        have := field_nat c 3 (by decide); rw [List.take_of_length_le (by omega)] at this; exact n (this.trans k)
      · refine ih a y y1 ha ?_
        have : y.take 16 = r.take 16 := by rw [y2, List.take_append_of_le_length (by omega)]
        have f1 := field_nat y 3 (by decide); have f2 := field_nat r 3 (by decide); rw [this] at f1; exact f1.symm.trans (f2.trans k)
theorem enc_nine (i : Nat) (hi : i < 4) (c : List UInt8) : (nat4 (Sys.enc (9, UInt64.ofNat (Sys.PRC i), UInt64.ofNat (Sys.TAB i), 0) ++ c) 12 = 9) ∧ (nat4 (Sys.enc (9, UInt64.ofNat (Sys.PRC i), UInt64.ofNat (Sys.TAB i), 0) ++ c) 0 = Sys.PRC i) := by
  have h : (Sys.enc (9, UInt64.ofNat (Sys.PRC i), UInt64.ofNat (Sys.TAB i), 0) ++ c).take 16 = Sys.enc (9, UInt64.ofNat (Sys.PRC i), UInt64.ofNat (Sys.TAB i), 0) := by rw [List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
  obtain ⟨a0, _, _, a3⟩ := nat4_enc h
  refine ⟨a3, a0.trans ?_⟩; dsimp only; rw [UInt64.toNat_ofNat']; unfold Sys.PRC; omega
theorem enc_word {a a' f f' : UInt64} (e : Sys.enc (2, a, f, f >>> 32) = Sys.enc (2, a', f', f' >>> 32)) : f = f' := by
  have h : ∀ (r : Sys.Rec), (Sys.enc r).take 16 = Sys.enc r := fun r => List.take_of_length_le (by rw [Sys.enc_length]; omega)
  obtain ⟨_, a1, a2, _⟩ := nat4_enc (h (2, a, f, f >>> 32)); obtain ⟨_, b1, b2, _⟩ := nat4_enc (h (2, a', f', f' >>> 32))
  rw [e] at a1 a2; have c1 := a1.symm.trans b1; have c2 := a2.symm.trans b2; dsimp only at c1 c2
  refine UInt64.toNat_inj.1 ?_; have t := Sys.two_words f; have t' := Sys.two_words f'; rw [c1, c2] at t; exact t.symm.trans t'
/-- two outputs that end with `nxt` and are the same lead to the same phase -/
theorem nxt_same {x x' : List UInt8} {f f' a a' n n' : UInt64} {o o' : List UInt8} (e : Sys.nxt x f a n o = Sys.nxt x' f' a' n' o') : f = f' := by
  have L : ∀ (r r' : Sys.Rec), (Sys.enc r).length = (Sys.enc r').length := fun r r' => by rw [Sys.enc_length, Sys.enc_length]
  unfold Sys.nxt Sys.run Sys.cp Sys.ce Sys.pk at e; simp only [Sys.rcd_eq] at e
  have e1 := (List.append_inj' e (L _ _)).1; have e2 := (List.append_inj' e1 (L _ _)).1; have e3 := (List.append_inj' e2 (L _ _)).1
  exact enc_word (List.append_inj' e3 (L _ _)).2
omit [P : Progs] [F : Firm] in
theorem four (r1 r2 r3 r4 : Sys.Rec) (x o : List UInt8) (f : Sys.Rec → List UInt8 → List UInt8) (h : ∀ (r : Sys.Rec) (o : List UInt8), f r o = o ++ Sys.enc r) : f r4 (f r3 (f r2 (f r1 o))) = o ++ f r4 (f r3 (f r2 (f r1 []))) := by
  rw [h, h, h, h, h r4, h r3, h r2, h r1, List.nil_append, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
omit [P : Progs] [F : Firm] in
theorem nxt_behind (x : List UInt8) (f a n : UInt64) (o : List UInt8) : Sys.nxt x f a n o = o ++ Sys.nxt x f a n [] :=
  four (2, Sys.cEL x + 8 * 4, f, f >>> 32) (1, Sys.cEL x, 0, 512) (1, a, 512, n) (3, 0, 512 + n, 0) x o (fun r o => Sys.rcd x r.1 r.2.1 r.2.2.1 r.2.2.2 o) fun r o => Sys.rcd_eq x r.1 r.2.1 r.2.2.1 r.2.2.2 o
omit [P : Progs] [F : Firm] in
theorem nxt_len (x : List UInt8) (f a n : UInt64) : (Sys.nxt x f a n []).length = 64 := by
  unfold Sys.nxt Sys.run Sys.cp Sys.ce Sys.pk; rw [Sys.rcd_eq, List.length_append, Sys.rcd_eq, List.length_append, Sys.rcd_eq, List.length_append, Sys.rcd_eq, List.length_append, Sys.enc_length, Sys.enc_length, Sys.enc_length, Sys.enc_length, List.length_nil]
/-! ## Back to `sys` -/
/-- process `j` has come back to `sys`: a round begins in phase 8; the memory of all processes, their contexts and rights are as `ring` has left them, which began with the memory `m`; no disk has changed; and when the command began, and when `sys` last looked for a key, it still knows (`Mark`) -/
def Home9 (j : Nat) (m : Sys.Mem) (d : Disks) (t' : Sys.State) : Prop := (Sys.phase t' = 8) ∧ (Sys.n8 t'.mem (Sys.CEL + 112) = j) ∧ (t'.disk = d) ∧ (∃ (m9 : Sys.Mem), (F.ring (Sys.PRC j) (Sys.TAB j) m m9) ∧ (∀ (i : Nat), Sys.Fixed i → t'.mem i = m9 i)) ∧ (∀ (i : Nat), Sys.Mark i → t'.mem i = m i)
/-- .. or the machine has stopped -/
def Returned [Z : Hist] (L : Prop) (D : Nat) (s : Sys.State) (j : Nat) (m : Sys.Mem) (d d' : Disks) (l' : List Ins) (c' : Cpu) : Prop :=
  ((l' = behind Code.loop) ∧ (∃ (t' : Sys.State), (Turn s t' d' c') ∧ (Home9 j m d t'))) ∨ ((Over l' c') ∧ (Why L D c'.mem))
theorem returns {L : Prop} {s t : Sys.State} {D j : Nat} {d : Disks} {c0 c : Cpu} {o r : List UInt8} {p : Nat} {l : List Ins} (b : Sys.Start s) (box : Boxed F) (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (go : Sys.Takes.Goes9 L t.next (Sys.m t.next))
    (our : (Sys.g t.next 9).toNat = D) (few : D < F.disks) (wh : F.whole D) (H : Head s d c0 t o r p) (hj : j < 4) (k9 : nat4 r 12 = 9) (ea : nat4 r 0 = Sys.PRC j) (eb : nat4 r 4 = Sys.TAB j) (q : Poised r p c0.mem l c) [Z : Hist] :
    Flow (Returned False D s j (view c0.mem) d) d l c := by
  have l16 : 16 ≤ r.length := by
    rcases Nat.lt_or_ge r.length 16 with lt | ge
    · have := H.even'; have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact absurd k9 (by decide)
    · exact ge
  have ow : Code.OWN = 33554432 := rfl
  have R : Sys.Right (view c0.mem) j := by
    obtain ⟨j', h1, h2, _, h4⟩ := (H.orders b l16).2.2.2 k9
    obtain rfl : j = j' := by rw [ea] at h2; unfold Sys.PRC at h2; omega
    exact h4
  -- record 9 itself
  refine (ringed_ok q (by rw [ea, ow]; unfold Sys.PRC; omega) (by rw [eb, ow]; unfold Sys.TAB; omega) ?_ trivial).bind ?_
  · intro m9 q i hi; rw [ea, eb] at q; have g := box j 0 hj _ _ q d []; rw [eb, ring_tables hj R g i hi]; exact right_clean hj R i hi
  rintro Z' le d' l1 c1 (e | ⟨rfl, A1, H1, rfl, q9⟩)
  · omega
  have q9' := q9; rw [ea, eb] at q9'
  have cell := ring_cell hj R (box j 0 hj _ _ q9' d' [])
  have g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c0.mem, d', t.next⟩ ⟨view c1.mem, d', t.next⟩ := by rw [k9, ea, eb]; exact box j _ hj _ _ q9' _ _
  have N := H.next l16 A1 H1 g ⟨fun _ => ⟨j, hj, ea, R, q9', cell⟩, fun e => by omega⟩
  -- what is still to come are the four records of `nxt`
  have whole : Sys.m t.next = o ++ r := H.whole
  obtain ⟨_, _, _, _, G⟩ := (Sys.always H.rounds b).good
  have cut : ∃ (x : UInt64) (o2 : List UInt8), (x.toNat ≤ 3) ∧ (Sys.m t.next = Sys.go t.next x o2) ∧ (Sys.After o2 t fun v => Sys.who x v.mem) := by
    rcases Sys.Sprung.forms G with ⟨f, a, n, o1, f8, _, e⟩ | ⟨o1, e⟩ | h
    · exfalso; rcases go with ⟨l, e1, fit, ct⟩ | ⟨x, o2, e2⟩
      · obtain ⟨l1, l2, w1, _, w3⟩ := flat_cut l o r (e1.symm.trans whole) H.even
        obtain ⟨y, l3, z1, z2⟩ := kind_of w3 k9 fun y h => (fit y (by rw [w1]; exact List.mem_append_right _ h)).1.2.1
        rw [w1, z1, List.countP_append, List.countP_cons] at ct; simp [z2] at ct
      · exact f8 (nxt_same (e.symm.trans e2))
    · exfalso; obtain ⟨l, e1, fit, _⟩ := sz
      have e7 : Sys.m t.next = o1 ++ Sys.enc (7, 0, 0, 0) := by rw [e]; unfold Sys.halt; rw [Sys.rcd_eq]
      have even1 : o1.length % 16 = 0 := by
        have h := congrArg List.length (e7.symm.trans whole); rw [List.length_append, List.length_append, Sys.enc_length] at h
        have a1 := H.even; have a2 := H.even'; generalize o1.length = n1 at h ⊢; generalize o.length = n2 at h a1; generalize r.length = n3 at h a2; omega
      obtain ⟨y, my, ey⟩ := record_at l o1 _ (e1.symm.trans e7) even1 (fun z => by have := congrArg List.length z; rw [Sys.enc_length] at this; cases this)
      obtain ⟨_, _, _, a3⟩ := nat4_enc ey
      obtain ⟨_, _, _, b3⟩ := nat4_enc (show (Sys.enc (7, 0, 0, 0)).take 16 = Sys.enc (7, 0, 0, 0) from List.take_of_length_le (by rw [Sys.enc_length]; omega))
      obtain ⟨⟨_, k2, k3, _, _⟩, _⟩ := fit y my
      have a4 := a3.symm.trans b3; exact k3 (UInt64.toNat_inj.1 (by simp only [UInt64.reduceToNat, Nat.reduceMod] at a4 ⊢; omega))
    · exact h
  obtain ⟨x, o2, x3, e2, w⟩ := cut
  have e3 : Sys.go t.next x o2 = o2 ++ (Sys.enc (9, UInt64.ofNat (Sys.PRC x.toNat), UInt64.ofNat (Sys.TAB x.toNat), 0) ++ Sys.nxt t.next 8 (Sys.pRC t.next x + 832) 472 []) := by
    have a1 : Sys.pRC t.next x = UInt64.ofNat (Sys.PRC x.toNat) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.pRC Sys.PRC; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega)
    have a2 : Sys.tAB t.next x = UInt64.ofNat (Sys.TAB x.toNat) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.tAB Sys.TAB; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega)
    unfold Sys.go; rw [nxt_behind, Sys.rcd_eq, a1, a2, List.append_assoc]
  obtain ⟨n1, n2⟩ := enc_nine x.toNat (by omega) (Sys.nxt t.next 8 (Sys.pRC t.next x + 832) 472 [])
  have ev2 : o2.length % 16 = 0 := by
    have h := congrArg List.length (whole.symm.trans (e2.trans e3)); rw [List.length_append, List.length_append, List.length_append, Sys.enc_length] at h
    rw [nxt_len] at h; have a1 := H.even; have a2 := H.even'
    generalize o.length = n1 at h a1; generalize r.length = n2 at h a2; generalize o2.length = n3 at h ⊢; omega
  obtain ⟨rfl, er⟩ := one_nine (show Sys.Takes.Sized L t.next 1 (o ++ r) by rw [← whole]; exact sz) (whole.symm.trans (e2.trans e3)) H.even ev2 k9 n1
  have jx : x.toNat = j := by rw [er, n2] at ea; unfold Sys.PRC at ea; omega
  have rest : r.drop 16 = Sys.nxt t.next 8 (Sys.pRC t.next x + 832) 472 [] := by rw [er, List.drop_append_of_le_length (by rw [Sys.enc_length]; omega), List.drop_of_length_le (by rw [Sys.enc_length]; omega), List.nil_append]
  have c14 : Sys.n8 (view c0.mem) (Sys.CEL + 112) = j := (w _ H.done).trans jx
  have ne : r.drop 16 ≠ [] := by rw [rest]; intro z; have h := nxt_len t.next 8 (Sys.pRC t.next x + 832) 472; rw [z] at h; cases h
  have tail : Sys.Takes.Sized False t.next 1 (r.drop 16) := by rw [rest]; exact (Sys.Takes.nxt_z _ (by num_) (by decide) Sys.Takes.nil_z).more
  refine (lap (L := False) (o0 := o ++ r.take 16) (u := ⟨view c1.mem, d', t.next⟩) (D := D) b box our few wh (r.drop 16).length (by omega) ne tail (o := []) (by rw [List.append_nil]; exact N) (.nil _) (.nil _)).bind ?_
  rintro Z2 le2 d2 l2 c2 (⟨i, o1, r1, _, _, _, _, _, h3, h4, ⟨h5, _⟩, _⟩ | ⟨y, o1, lo, rfl, h4, h5, h6, _, h7⟩ | ⟨_, _, h4, h5, _⟩)
  · have := (one_nine (show Sys.Takes.Sized L t.next 1 (((o ++ r.take 16) ++ o1) ++ r1) by rw [← h3]; exact sz) (h3.symm.trans whole) h4 H.even h5 k9).1
    have := congrArg List.length this; rw [List.length_append, List.length_append, List.length_take] at this; omega
  · have eo : o1 = Sys.nxt t.next 8 (Sys.pRC t.next x + 832) 472 [] := by
      rw [← rest]; refine List.append_cancel_left (as := o ++ r.take 16) ?_; rw [← h5, whole, List.append_assoc, List.take_append_drop]
    rw [eo] at h6; have mk := Sys.nxt_marks (by decide) h6.log; obtain ⟨u, g1, F1⟩ := Sys.nxt_far (by decide) h6.log; obtain ⟨rfl, _⟩ := Sys.log_nil g1
    have Q := F1.quiet
    refine .now (.inl ⟨rfl, _, h7, ?_, ?_, Q.disk, ⟨view c1.mem, q9', Q.mem⟩, fun i hi => (mk i hi).trans (ring_marks hj R (box j 0 hj _ _ q9' d' []) i hi)⟩)
    · have h := h4; unfold Sys.Round at h; rw [e2] at h; unfold Sys.go at h; exact Sys.nxt_f (by decide) _ h
    · exact (Sys.n8_same fun i a b => Q.mem i (.inr (.inl ⟨a, b⟩))).trans (cell.trans c14)
  · exact .now (.inr ⟨h4, h5⟩)
end Sand
