-- SPDX-License-Identifier: GPL-2.0-only
import ClockNotes
/-! # The time of a command is counted from its first request or interrupt
In each round in which a process has come back, and until one goes on, `sys` writes the cell 15 at one place only: there it notes the clock, if the cell is still 0. So "the time is over" is never said before 200 units have gone since then. And the unit itself (cell 6) stays as it was. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce go reg g rg cell kept spot asks answer told no fetch store raw run nxt say leave quit over child begin' zer BLK Mem m)
/-- the clock at the start of the command; 0: not noted yet -/
def since (m : Mem) : Nat := n8 m (CEL + 120)
/-- how long a unit of time is, in ticks of the clock -/
def unit (m : Mem) : Nat := n8 m (CEL + 48)
/-- **what a round leaves of `keys:`**: the right (cell 28) stays as it is; and each key that is kept then (cells 32 to 39; 0: none) was kept already, or it is the one that the look before this round has found (cell 2), and it is not Ctrl+C -/
def Stays (s : State) (m : Mem) : Prop := (n8 m (CEL + 224) = n8 s.mem (CEL + 224)) ∧ (∀ (k : Nat), (k ≠ 0) → Lay m k → (Lay s.mem k) ∨ ((phase s = 11 ∨ phase s = 12) ∧ (n8 s.mem (CEL + 16) = k) ∧ (k / 65536 ≠ 3)))
/-- the `n` bytes from `a` on have nothing of these cells -/
def Off (a n : Nat) : Prop := (a + n ≤ CEL + 48) ∨ (CEL + 56 ≤ a ∧ a + n ≤ CEL + 120) ∨ (CEL + 128 ≤ a ∧ a + n ≤ CEL + 224) ∨ (CEL + 232 ≤ a ∧ a + n ≤ CEL + 256) ∨ (CEL + 320 ≤ a)
theorem up {a n : Nat} (h : CEL + 320 ≤ a) : Off a n := by unfold Off; omega
/-- a record that does not write there, and does not let a process go on -/
def Miss (k a b c : Nat) : Prop := (k = 1 ∧ Off b c) ∨ (k = 2 ∧ Off a 8) ∨ (k = 3) ∨ (k = 6) ∨ (k = 8) ∨ (k = 10) ∨ (k = 12) ∨ (k = 14) ∨ (k = 15) ∨ (k = 11 ∧ c % 8 = 0 ∧ Off a c)
theorem miss_keeps {k a b c : Nat} {t u : State} (h : Miss k a b c) (o : Sys.Obey k a b c t u) : (since u.mem = since t.mem) ∧ (unit u.mem = unit t.mem) ∧ (∀ (i : Nat), (CEL + 224 ≤ i ∧ i < CEL + 232) ∨ (CEL + 256 ≤ i ∧ i < CEL + 320) → u.mem i = t.mem i) := by
  have C : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have K : ∀ (i : Nat), (CEL + 48 ≤ i ∧ i < CEL + 56) ∨ (CEL + 120 ≤ i ∧ i < CEL + 128) ∨ (CEL + 224 ≤ i ∧ i < CEL + 232) ∨ (CEL + 256 ≤ i ∧ i < CEL + 320) → u.mem i = t.mem i := fun i hi => ?_
  · exact ⟨Sys.n8_congr fun i hi => K _ (by omega), Sys.n8_congr fun i hi => K _ (by omega), fun i h => K i (by omega)⟩
  unfold Miss Off at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, e, h⟩ <;> simp [Sys.Obey] at o
  · exact o.2.2.1 _ (by omega)
  · exact o.2.2.1 _ (by omega)
  · rcases o with ⟨_, _, o, _⟩ | ⟨_, _, _, _, o⟩
    · rw [o]
    · exact o _ (by omega) (by omega)
  · exact o.1 _ (by omega)
  · rw [o]
  · rw [o]
  · exact o.2.2 _ (by omega)
  · exact o.2.2 _ (by omega)
  · exact o.2.2.1 _ (by omega) (by omega)
  · exact (o.2.2 e).1 _ (by omega)
section
variable {s : State} {x o : List UInt8} {v : Nat}
theorem Stays.refl (s : State) : Stays s s.mem := ⟨rfl, fun _ _ h => .inl h⟩
theorem Stays.same {m m' : Mem} (h : Stays s m) (e : ∀ (i : Nat), (CEL + 224 ≤ i ∧ i < CEL + 232) ∨ (CEL + 256 ≤ i ∧ i < CEL + 320) → m' i = m i) : Stays s m' :=
  ⟨(Sys.n8_congr fun i hi => e _ (by omega)).trans h.1, fun k n ⟨i, hi, l⟩ => h.2 k n ⟨i, hi, (Sys.n8_congr fun a ha => (e _ (by omega)).symm).trans l⟩⟩
/-- up to here no process has gone on, the clock that is noted is `v`, and `Stays` -/
def Fit (s : State) (v : Nat) (o : List UInt8) : Prop := (Quiets o) ∧ (After o s fun t => (since t.mem = v) ∧ (unit t.mem = unit s.mem) ∧ (Stays s t.mem))
theorem rcd_f {k a b c : UInt64} (h : Fit s v o) (w : Miss (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296)) : Fit s v (rcd x k a b c o) :=
  ⟨rcd_q h.1 (by unfold Miss at w; omega), Sys.after_rcd h.2 fun _ _ q g => ⟨(miss_keeps w g).1.trans q.1, (miss_keeps w g).2.1.trans q.2.1, q.2.2.same (miss_keeps w g).2.2⟩⟩
theorem cp_f {a b n : UInt64} (h : Fit s v o) (w : Off (b.toNat % 4294967296) (n.toNat % 4294967296)) : Fit s v (cp x a b n o) := rcd_f h (.inl ⟨rfl, w⟩)
theorem pk_f {a z : UInt64} (h : Fit s v o) (w : Off (a.toNat % 4294967296) 8) : Fit s v (pk x a z o) := rcd_f h (.inr (.inl ⟨rfl, w⟩))
theorem zer_f {a n : UInt64} (h : Fit s v o) (e : n.toNat % 4294967296 % 8 = 0) (w : Off (a.toNat % 4294967296) (n.toNat % 4294967296)) : Fit s v (zer x a n o) := rcd_f h (by unfold Miss; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, e, w⟩)))))))))
theorem run_f {k n : UInt64} (h : Fit s v o) : Fit s v (run x k n o) := rcd_f h (by unfold Miss; exact .inr (.inr (.inl rfl)))
theorem r8_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 8 a b c o) := rcd_f h (by unfold Miss; simp)
theorem r10_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 10 a b c o) := rcd_f h (by unfold Miss; simp)
theorem r12_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 12 a b c o) := rcd_f h (by unfold Miss; simp)
theorem r14_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 14 a b c o) := rcd_f h (by unfold Miss; simp)
theorem r15_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 15 a b c o) := rcd_f h (by unfold Miss; simp)
theorem r6_f {a b c : UInt64} (h : Fit s v o) : Fit s v (rcd x 6 a b c o) := rcd_f h (by unfold Miss; simp)
theorem nxt_f' {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : Fit s v o) : Fit s v (nxt x f a n o) := by
  have C : CEL = 0x1200000 := rfl
  have c4 : (Sys.cEL x + 8 * 4).toNat % 4294967296 = CEL + 32 := by simp only [Sys.cEL]; decide
  refine run_f (cp_f (cp_f (pk_f h (by rw [c4]; unfold Off; omega)) ?_) ?_) <;> (simp only [UInt64.reduceToNat]; unfold Off; omega)
theorem say_f {k a c : UInt64} (h : Fit s v o) : Fit s v (say x k a c o) := by
  have C : CEL = 0x1200000 := rfl
  refine r8_f (run_f (pk_f (pk_f h ?_) ?_)) <;> (simp only [UInt64.reduceToNat]; unfold Off; omega)
theorem raw_f {a n c : UInt64} (hn : n.toNat ≤ 4096) (h : Fit s v o) : Fit s v (raw x a n c o) := by
  have C : CEL = 0x1200000 := rfl
  refine r8_f (run_f (cp_f (pk_f h ?_) ?_)) <;> (simp only [UInt64.reduceToNat]; unfold Off; omega)
theorem leave_f (h : Fit s v o) : Fit s v (leave x o) := nxt_f' (by decide) (r14_f h)
theorem quit_f {k : UInt64} (h : Fit s v o) : Fit s v (quit x k o) := leave_f (say_f h)
theorem reg_f {i r z : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat < 24) (h : Fit s v o) : Fit s v (reg x i r z o) := pk_f h (by
  have C : CEL = 0x1200000 := rfl
  refine .inr (.inr (.inr (.inr ?_))); unfold Sys.pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega)
/-- **what such a round gives**: a process goes on, and what is noted is then `v`; or none does, and it is `v'` -/
def Says15 (s : State) (v v' : Nat) : Prop := (∃ (w : UInt64) (o : List UInt8), (w.toNat ≤ 3) ∧ (m s.next = go s.next w o) ∧ (Fit s v o)) ∨ (Fit s v' (m s.next))
theorem answer_f {y : List UInt8} {z : UInt64} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = answer s.next z y) (h : Fit s v y) : Says15 s v v := .inl ⟨_, _, hw, e, reg_f hw (by decide) h⟩
theorem told_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = told s.next y) (h : Fit s v y) : Says15 s v v := .inl ⟨_, _, hw, e, cp_f h (by
  have C : CEL = 0x1200000 := rfl
  rw [rax_at hw rfl]; exact .inr (.inr (.inr (.inr (by unfold PRC; omega)))))⟩
theorem over_f {y : List UInt8} {z : UInt64} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = over s.next z y) (h : Fit s v y) : Says15 s v v := by
  have C : CEL = 0x1200000 := rfl
  unfold over at e; dsimp only at e; split at e
  · refine .inr ?_; rw [e]; split
    · exact leave_f h
    · exact leave_f (say_f h)
  · rename_i n
    have n0 : (g s.next 14).toNat ≠ 0 := fun q => n (beq_iff_eq.2 (UInt64.toNat_inj.1 q))
    have w : (g s.next 14 - 1).toNat ≤ 3 := by rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
    refine .inl ⟨_, _, w, e, pk_f (reg_f w (by decide) (reg_f w (by decide) h)) ?_⟩
    have a : (Sys.cEL s.next + 8 * 14).toNat % 4294967296 = CEL + 112 := by simp only [Sys.cEL]; decide
    rw [a]; unfold Off; omega
theorem asks_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = asks s.next y) (h : Fit s v y) : Says15 s v v := by
  have C : CEL = 0x1200000 := rfl
  have bl : (Sys.bLK s.next).toNat % 4294967296 = 0x1320000 := by simp only [Sys.bLK]; decide
  have pr : (Sys.pRC s.next (g s.next 14) + 1304).toNat % 4294967296 = PRC (g s.next 14).toNat + 1304 := by
    unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  unfold asks at e; dsimp only at e
  split at e
  · exact over_f hw e h
  split at e
  · split at e
    · rename_i c
      refine .inl ⟨_, _, hw, e, cp_f (cp_f (r15_f h) (.inr (.inr ?_))) (by rw [rax_at hw rfl]; exact .inr (.inr (.inr (.inr (by unfold PRC; omega)))))⟩
      have p0 := bne_iff_ne.1 (Bool.and_eq_true_iff.1 c).1
      obtain ⟨s1, s2⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 1) (j := (g s.next 14).toNat) rfl hw
      obtain ⟨p2, p3⟩ := lay_in (g s.next 14).toNat (s1.1 p0) (by decide)
      rw [s2 p0 (by decide)]; unfold MEM at p2 p3; simp only [UInt64.reduceToNat] at p3; omega
    · exact answer_f hw e h
  split at e
  · split at e
    · exact told_f hw e (r6_f (cp_f h (by rw [bl]; unfold Off; omega)))
    · exact answer_f hw e h
  split at e
  · split at e
    · rename_i c; exact answer_f hw e (raw_f (by have := UInt64.le_iff_toNat_le.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 c).2); simpa using this) h)
    · exact answer_f hw e h
  split at e
  · split at e
    · refine .inr ?_; rw [e]; exact nxt_f' (by decide) (cp_f h (by rw [pr]; exact .inr (.inr (.inr (.inr (by unfold PRC; omega))))))
    · exact answer_f hw e h
  split at e
  · split at e
    · exact answer_f hw e h
    · exact told_f hw e (r14_f h)
  · exact answer_f hw e h
/-- a place for a kept key gets a 0, or the key that was found -/
theorem slot_f {y : List UInt8} {n z : UInt64} (h : Fit s v y) (w : z = 0 ∨ ((phase s = 11 ∨ phase s = 12) ∧ (n8 s.mem (CEL + 16) = z.toNat) ∧ (z.toNat / 65536 ≠ 3))) : Fit s v (ce x (32 + n % 8) z y) := by
  have C : CEL = 0x1200000 := rfl
  refine ⟨rcd_q h.1, Sys.pk_st (x := x) (a := Sys.cEL x + 8 * (32 + n % 8)) (v := z) (Q := fun m => (since m = v) ∧ (unit m = unit s.mem) ∧ (Stays s m)) (R := fun m => (since m = v) ∧ (unit m = unit s.mem) ∧ (Stays s m)) h.2 fun m m' ⟨q1, q2, q3⟩ g e => ?_⟩
  rw [slot_at] at g e
  refine ⟨(Sys.n8_congr fun i hi => g _ (by omega)).trans q1, (Sys.n8_congr fun i hi => g _ (by omega)).trans q2, (Sys.n8_congr fun i hi => g _ (by omega)).trans q3.1, fun k n0 ⟨i, hi, l⟩ => ?_⟩
  by_cases f : i = n.toNat % 8
  · subst f; rw [e] at l; rcases w with w | w
    · rw [w] at l; exact absurd l.symm n0
    · rw [l] at w; exact .inr w
  · exact q3.2 k n0 ⟨i, hi, (Sys.n8_congr fun a ha => (g _ (by omega)).symm).trans l⟩
theorem take_f {y : List UInt8} (h : Fit s v y) (e2 : (g s.next 2).toNat = n8 s.mem (CEL + 16)) (f : phase s = 11 ∨ phase s = 12) (n3 : ¬ (g s.next 2 / 65536 == 3) = true) : Fit s v (Sys.take s.next y) := by
  have C : CEL = 0x1200000 := rfl
  have a : (Sys.cEL s.next + 8 * 29).toNat % 4294967296 = CEL + 232 := by simp only [Sys.cEL]; decide
  have n3' : (g s.next 2).toNat / 65536 ≠ 3 := fun q => n3 (beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [UInt64.toNat_div]; exact q)))
  unfold Sys.take; dsimp only; split
  · exact h
  · exact slot_f (pk_f h (by rw [a]; unfold Off; omega)) (.inr ⟨f, e2.symm, n3'⟩)
/-- `onward`: where a process goes on behind a wait for a key, the time begins anew -/
theorem waits_f (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = Sys.waits s.next []) (e2 : (g s.next 2).toNat = n8 s.mem (CEL + 16)) (f : phase s = 11 ∨ phase s = 12) (n3 : ¬ (g s.next 2 / 65536 == 3) = true) :
    Says15 s (if ((Sys.l8 s.next 976).toNat % 2 = 1) ∧ ((rg s.next 7).toNat ≤ 10000) then 0 else since s.mem) (since s.mem) := by
  have C : CEL = 0x1200000 := rfl
  have c31 : (Sys.cEL s.next + 8 * 31).toNat % 4294967296 = CEL + 248 := by simp only [Sys.cEL]; decide
  have c40 : (Sys.cEL s.next + 8 * 40).toNat % 4294967296 = CEL + 320 := by simp only [Sys.cEL]; decide
  have nil : Fit s (since s.mem) [] := ⟨nil_q, Sys.after_nil ⟨rfl, rfl, .refl s⟩⟩
  have new : ∀ {y : List UInt8}, Fit s (since s.mem) y → Fit s 0 (ce s.next 15 0 y) := fun {y} h => by
    have a : (Sys.cEL s.next + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
    refine ⟨rcd_q h.1, Sys.pk_st (x := s.next) (a := Sys.cEL s.next + 8 * 15) (v := 0) (Q := fun m => (unit m = unit s.mem) ∧ (Stays s m)) (R := fun m => (since m = 0) ∧ (unit m = unit s.mem) ∧ (Stays s m)) (fun t ht => (h.2 t ht).2) fun m m' q w z => ?_⟩
    rw [a] at w z; exact ⟨z, (Sys.n8_congr fun i hi => w _ (by omega)).trans q.1, q.2.same fun i hi => w _ (by omega)⟩
  have zero : ∀ (x : UInt64), (x = 0) ↔ (x.toNat = 0) := fun x => ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
  have hand : ∀ {k : UInt64} {y : List UInt8}, m s.next = Sys.hand s.next k y → Fit s (since s.mem) y → Says15 s 0 (since s.mem) := fun {k y} e h => .inl ⟨_, _, hw, e, reg_f hw (by decide) (reg_f hw (by decide) (new h))⟩
  have w0 : (Sys.l8 s.next 976 % 2 == 0) = true ↔ ¬ ((Sys.l8 s.next 976).toNat % 2 = 1) := by rw [beq_iff_eq, zero, UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
  have w1 : 10000 < rg s.next 7 ↔ 10000 < (rg s.next 7).toNat := UInt64.lt_iff_toNat_lt
  unfold Sys.waits at e; dsimp only at e
  by_cases h0 : (Sys.l8 s.next 976).toNat % 2 = 1
  rotate_left
  · rw [if_pos (w0.2 h0)] at e; rw [if_neg fun h => h0 h.1]; exact answer_f hw e nil
  rw [if_neg fun h => w0.1 h h0] at e
  by_cases h1 : 10000 < (rg s.next 7).toNat
  · rw [if_pos (w1.2 h1)] at e; rw [if_neg fun h => absurd h.2 (by omega)]; exact answer_f hw e nil
  rw [if_neg fun h => h1 (w1.1 h)] at e; rw [if_pos ⟨h0, by omega⟩]
  split at e
  · exact hand e (slot_f (pk_f (take_f nil e2 f n3) (by rw [c31]; unfold Off; omega)) (.inl rfl))
  split at e
  · exact hand e nil
  split at e
  · exact .inl ⟨_, _, hw, e, reg_f hw (by decide) (new nil)⟩
  · exact .inr (by rw [e]; exact nxt_f' (by decide) (r12_f (pk_f nil (by rw [c40]; unfold Off; omega))))
/-- a new program -/
theorem child_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = child s.next y) (h : Fit s v y) : Says15 s v v := by
  have C : CEL = 0x1200000 := rfl
  unfold child at e; dsimp only at e; split at e
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have lt : (g s.next 14).toNat < 3 := by have := UInt64.lt_iff_toNat_lt.1 c.1.1.1.1.1.1.1.1.1; exact this
    have cz : (Sys.l8 s.next 992).toNat ≤ 0x1FF000 := by have := UInt64.le_iff_toNat_le.1 c.1.1.1.1.1.1.2; exact this
    have w : (g s.next 14 + 1).toNat ≤ 3 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have me : ∀ (c : UInt64), c.toNat ≤ 0x4000000 → CEL + 320 ≤ (Sys.mEM s.next (g s.next 14 + 1) + c).toNat % 4294967296 := fun c hc => by rw [mem_at s.next rfl w c hc]; unfold MEM; omega
    have pe : ∀ (c : UInt64), c.toNat ≤ 2048 → CEL + 320 ≤ (Sys.pRC s.next (g s.next 14 + 1) + c).toNat % 4294967296 := fun c hc => by rw [prc_at s.next rfl w c hc]; unfold PRC; omega
    have m0 : CEL + 320 ≤ (Sys.mEM s.next (g s.next 14 + 1)).toNat % 4294967296 := by have := me 0 (by decide); rw [UInt64.add_zero] at this; exact this
    have p0 : CEL + 320 ≤ (Sys.pRC s.next (g s.next 14 + 1)).toNat % 4294967296 := by have := pe 0 (by decide); rw [UInt64.add_zero] at this; exact this
    have a : (Sys.cEL s.next + 8 * 14).toNat % 4294967296 = CEL + 112 := by simp only [Sys.cEL]; decide
    have h1 := cp_f (x := s.next) (a := Sys.pRC s.next (g s.next 14) + 1336) (n := 272) (cp_f (x := s.next) (a := spot s.next (g s.next 14) (Sys.l8 s.next 1000) (Sys.l8 s.next 1008) 0) (n := Sys.l8 s.next 1008) (cp_f (x := s.next) (a := spot s.next (g s.next 14) (Sys.l8 s.next 984) (Sys.l8 s.next 992) 0) (n := Sys.l8 s.next 992) (zer_f (x := s.next) (n := 0x4000000) h (by decide) (up (id m0))) (up (id m0))) (up (id (me 0x200000 (by decide))))) (up (id (pe 1024 (by decide))))
    have h1 : Fit s v (pk s.next (Sys.pRC s.next (g s.next 14 + 1) + 1296) (Sys.l8 s.next 1288) _) := pk_f h1 (up (id (pe 1296 (by decide))))
    unfold begin' at e
    refine .inl ⟨_, _, w, e, pk_f (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (pk_f (zer_f (cp_f (cp_f h1 (up (id (me _ (by decide))))) (up (id (me _ (by decide))))) (by decide) (up (id p0))) (up (id (pe _ (by decide))))))))))))) (by rw [a]; unfold Off; omega)⟩
  · exact answer_f hw e h
/-- the clock that is noted from this round on: at a request or an interrupt it is noted if it was not yet -/
def counted (s : State) (j : Nat) : Nat := if phase s = 8 ∧ 32 ≤ kept s.mem j 18 ∧ since s.mem = 0 then kept s.mem j 22 else since s.mem
theorem noted_unit {y : List UInt8} {c : Nat} (k : (rg y 22).toNat = c) (z : g y 15 = 0) : After (noted y) s fun t => (since t.mem = c) ∧ (unit t.mem = unit s.mem) ∧ (Stays s t.mem) := by
  have C : CEL = 0x1200000 := rfl
  have a : (Sys.cEL y + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have b : (Sys.cEL y + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
  unfold noted; rw [if_pos (by rw [z]; rfl)]
  refine Sys.pk_st (x := y) (a := Sys.cEL y + 8 * 15) (v := rg y 22) (Q := fun m => (unit m = unit s.mem) ∧ (Stays s m)) (R := fun m => (since m = c) ∧ (unit m = unit s.mem) ∧ (Stays s m)) (Sys.pk_st (x := y) (a := Sys.cEL y + 8 * 16) (v := rg y 22) (Q := fun m => (unit m = unit s.mem) ∧ (Stays s m)) (R := fun m => (unit m = unit s.mem) ∧ (Stays s m)) (Sys.after_nil ⟨rfl, .refl s⟩) fun m m' q w _ => ?_) fun m m' q w z => ?_
  · rw [b] at w; exact ⟨(Sys.n8_congr fun i hi => w _ (by omega)).trans q.1, q.2.same fun i hi => w _ (by omega)⟩
  · rw [a] at w z; exact ⟨z.trans k, (Sys.n8_congr fun i hi => w _ (by omega)).trans q.1, q.2.same fun i hi => w _ (by omega)⟩
theorem fit_nil : Fit s (since s.mem) [] := ⟨nil_q, Sys.after_nil ⟨rfl, rfl, .refl s⟩⟩
/-- .. and that when a process goes on: behind a wait for a key the time begins anew -/
def onward (s : State) (j : Nat) : Nat := if phase s = 12 ∧ kept s.mem j 0 = 6 ∧ MayWait s.mem j then 0 else counted s j
/-- **each round of a command** -/
theorem counts {b : State} {j : Nat} (B : Sys.Start b) (r : Sys.Rounds b s) (e' : n8 s.mem (CEL + 112) = j) (f : phase s = 8 ∨ phase s = 10 ∨ phase s = 11 ∨ phase s = 12) (c : phase s = 8 → (kept s.mem j 21 % 4 = 3) ∧ (kept s.mem j 18 ≠ 2) ∧ (kept s.mem j 18 ≠ 8) ∧ (kept s.mem j 18 ≠ 18)) : Says15 s (onward s j) (counted s j) := by
  obtain ⟨c14, j3, c4, cg⟩ := who_at B r e'
  have hw : (g s.next 14).toNat ≤ 3 := by rw [c14]; exact j3
  by_cases f8 : phase s = 8
  · have on : onward s j = counted s j := if_neg fun h => by omega
    rw [on]
    obtain ⟨ring, n2, n8', n18⟩ := c f8
    have L := left_at B r f8 e' ring
    have k22 := rg_at B r e' (.inl f8) 22 (by decide)
    have N : 32 ≤ kept s.mem j 18 → Fit s (counted s j) (noted s.next) := fun h32 => by
      refine ⟨noted_q _, ?_⟩; unfold counted
      have c15 : g s.next 15 = UInt64.ofNat (since s.mem) := cg 15 (by decide)
      by_cases z : since s.mem = 0
      · rw [if_pos ⟨f8, h32, z⟩]; exact noted_unit k22 (by rw [c15, z]; rfl)
      · rw [if_neg fun q => z q.2.2]; unfold noted; rw [if_neg]
        · exact Sys.after_nil ⟨rfl, rfl, .refl s⟩
        · intro q; have q := congrArg UInt64.toNat (beq_iff_eq.1 q); rw [c15, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show since s.mem < 2 ^ 64 from Sys.n8_lt _ _)] at q; exact z q
    have E : kept s.mem j 18 < 32 → counted s j = since s.mem := fun h => by unfold counted; rw [if_neg (by omega)]
    by_cases c15 : kept s.mem j 18 = 15
    · rw [E (by omega)]; exact .inl ⟨_, _, hw, L.on c15, fit_nil⟩
    by_cases c32 : kept s.mem j 18 < 32
    · rw [E c32]; exact over_f hw (L.fault ⟨c32, c15, n2, n8', n18⟩) (say_f fit_nil)
    have N := N (by omega)
    by_cases la : Late s.mem j
    · obtain ⟨q, e1, e2⟩ := L.late (by omega) la
      have Q : Fit s (counted s j) q := by
        rcases e2 with e2 | e2
        · rw [e2]; exact N
        · rw [e2]; exact r10_f N
      exact .inr (by rw [e1]; exact quit_f Q)
    by_cases c128 : kept s.mem j 18 = 128
    · by_cases du : Due s.mem j
      · refine .inr ?_; rw [L.due c128 la du]
        have a : (Sys.cEL s.next + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
        have a' : (Sys.cEL s.next + 8 * 40).toNat % 4294967296 = CEL + 320 := by simp only [Sys.cEL]; decide
        exact nxt_f' (by decide) (r12_f (pk_f (pk_f N (by rw [a]; unfold Off; omega)) (by rw [a']; unfold Off; omega)))
      · exact asks_f hw (L.asks c128 la du) N
    · refine .inr ?_; rw [L.look (by omega) c128 la]; exact nxt_f' (by decide) (r12_f (r10_f N))
  have E : counted s j = since s.mem := by unfold counted; rw [if_neg fun q => f8 q.1]
  have e2 : (g s.next 2).toNat = n8 s.mem (CEL + 16) := by rw [cg 2 (by decide), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Sys.n8_lt _ _)]; rfl
  have on : phase s ≠ 12 → onward s j = since s.mem := fun h => (if_neg fun q => h q.1).trans E
  rw [E]; rcases f with f | f | f | f
  · exact absurd f f8
  · rw [on (by omega)]; exact child_f hw (Sys.m_10 (c4.trans f)) fit_nil
  · rw [on (by omega)]; have e := Sys.m_11 (c4.trans f); unfold Sys.resume at e; split at e
    · refine .inr ?_; rw [e]; exact quit_f fit_nil
    · rename_i n3; exact .inl ⟨_, _, hw, e, take_f fit_nil e2 (.inl f) n3⟩
  · have e := Sys.m_12 (c4.trans f); split at e
    · refine .inr ?_; rw [e]; exact quit_f fit_nil
    rename_i n3
    have cn : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i h => by rw [cg i h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Sys.n8_lt _ _)]
    have k0 := rg_at B r e' (.inr f) 0 (by decide); have k7 := rg_at B r e' (.inr f) 7 (by decide)
    have k58 : (Sys.l8 s.next 976).toNat = n8 s.mem (Sys.WORD j) := rg_at B r e' (.inr f) 58 (by decide)
    split at e
    · rename_i k6; have k6 : kept s.mem j 0 = 6 := k0.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 k6))
      have w := waits_f hw e e2 (.inr f) n3; rw [k7, k58] at w
      unfold onward MayWait Sys.rightsOf Sys.rightsIn; rw [E]; simp only [f, k6, true_and, decide_eq_true_eq]; exact w
    · rename_i k6; have k6 : kept s.mem j 0 ≠ 6 := fun h => k6 (beq_iff_eq.2 (UInt64.toNat_inj.1 (k0.trans h)))
      have on : onward s j = since s.mem := (if_neg fun q => k6 q.2.1).trans E
      rw [on]; exact asks_f hw e (take_f fit_nil e2 (.inr f) n3)
/-- no process goes on in the round: so behind it stands `v` -/
theorem Says15.next [Sand.Progs] [Sand.Firm] {v' : Nat} (h : Says15 s v' v) (n : NoRing s) {t : State} (r : Sys.Round s t) : (since t.mem = v) ∧ (unit t.mem = unit s.mem) ∧ (Stays s t.mem) := by
  rcases h with ⟨w, o, hw, e, _⟩ | h
  · exfalso
    obtain ⟨o', c, e', ev, _⟩ := go_goes (post := fun _ => True) hw rfl e (by assumption : Fit s v' o).1 fun _ _ => trivial
    obtain ⟨l, el, n9⟩ := n
    obtain ⟨l1, l2, q1, _, q3⟩ := Sand.flat_cut l o' _ (el.symm.trans (e'.trans (List.append_assoc _ _ _))) ev
    obtain ⟨k1, _⟩ := Sand.enc_nine w.toNat (by omega) c
    cases l2 with
    | nil => rw [q3] at k1; exact absurd k1 (by decide)
    | cons r l2 =>
      have h : (Sys.enc (9, UInt64.ofNat (PRC w.toNat), UInt64.ofNat (TAB w.toNat), 0) ++ c).take 16 = Sys.enc r := by rw [q3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
      exact n9 r (by rw [q1]; simp) ((Sand.nat4_enc h).2.2.2.symm.trans k1)
  · exact h.2 t r
/-- a process goes on: so `v` stands there then -/
theorem Says15.goes [Sand.Progs] [Sand.Firm] {L : Prop} {i : Nat} {post : Prop → State → Prop} {v' : Nat} (h : Says15 s v v') (hi : i < 4) (sz : Sys.Takes.Sized L s.next 1 (m s.next)) (G : GoesOn s i post) : GoesOn s i fun f u => (post f u) ∧ (since u.mem = v) ∧ (unit u.mem = unit s.mem) ∧ (Stays s u.mem) := by
  obtain ⟨o, c, g1, g2, g3⟩ := G
  have g1' := g1; rw [List.append_assoc] at g1
  rcases h with ⟨w, o1, hw, e, F⟩ | F
  · obtain ⟨o', c', e', ev, g4⟩ := go_goes (post := fun t => (since t.mem = v) ∧ (unit t.mem = unit s.mem) ∧ (Stays s t.mem)) hw rfl e F.1 F.2
    rw [List.append_assoc] at e'
    obtain ⟨rfl, _⟩ := Sand.one_nine (g1 ▸ sz) (g1.symm.trans e') g2 ev (Sand.enc_nine i hi c).1 (Sand.enc_nine w.toNat (by omega) c').1
    exact ⟨o, c, g1', g2, fun f u l q => ⟨g3 f u l q, g4 f u l q⟩⟩
  · exfalso
    obtain ⟨⟨l, el, n9⟩, _⟩ := F
    obtain ⟨l1, l2, q1, _, q3⟩ := Sand.flat_cut l o _ (el.symm.trans g1) g2
    obtain ⟨k1, _⟩ := Sand.enc_nine i hi c
    cases l2 with
    | nil => rw [q3] at k1; exact absurd k1 (by decide)
    | cons r l2 =>
      have h : (Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) ++ c).take 16 = Sys.enc r := by rw [q3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
      exact n9 r (by rw [q1]; simp) ((Sand.nat4_enc h).2.2.2.symm.trans k1)
end
end Deal
