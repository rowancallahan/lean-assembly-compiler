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
/-- the `n` bytes from `a` on have nothing of these two cells -/
def Off (a n : Nat) : Prop := (a + n ≤ CEL + 48) ∨ (CEL + 56 ≤ a ∧ a + n ≤ CEL + 120) ∨ (CEL + 128 ≤ a)
/-- a record that does not write there, and does not let a process go on -/
def Miss (k a b c : Nat) : Prop := (k = 1 ∧ Off b c) ∨ (k = 2 ∧ Off a 8) ∨ (k = 3) ∨ (k = 6) ∨ (k = 8) ∨ (k = 10) ∨ (k = 12) ∨ (k = 14) ∨ (k = 15) ∨ (k = 11 ∧ c % 8 = 0 ∧ Off a c)
theorem miss_keeps {k a b c : Nat} {t u : State} (h : Miss k a b c) (o : Sys.Obey k a b c t u) : (since u.mem = since t.mem) ∧ (unit u.mem = unit t.mem) := by
  have C : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have K : ∀ (i : Nat), (CEL + 48 ≤ i ∧ i < CEL + 56) ∨ (CEL + 120 ≤ i ∧ i < CEL + 128) → u.mem i = t.mem i := fun i hi => ?_
  · exact ⟨Sys.n8_congr fun i hi => K _ (by omega), Sys.n8_congr fun i hi => K _ (by omega)⟩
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
/-- up to here no process has gone on, and the clock that is noted is `v` -/
def Fit (s : State) (v : Nat) (o : List UInt8) : Prop := (Quiets o) ∧ (After o s fun t => (since t.mem = v) ∧ (unit t.mem = unit s.mem))
theorem rcd_f {k a b c : UInt64} (h : Fit s v o) (w : Miss (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296)) : Fit s v (rcd x k a b c o) :=
  ⟨rcd_q h.1 (by unfold Miss at w; omega), Sys.after_rcd h.2 fun _ _ q g => ⟨(miss_keeps w g).1.trans q.1, (miss_keeps w g).2.trans q.2⟩⟩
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
  refine .inr (.inr ?_); unfold Sys.pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega)
/-- **what such a round gives**: a process goes on, or none does; and what is noted is then `v` -/
def Says15 (s : State) (v : Nat) : Prop := (∃ (w : UInt64) (o : List UInt8), (w.toNat ≤ 3) ∧ (m s.next = go s.next w o) ∧ (Fit s v o)) ∨ (Fit s v (m s.next))
theorem answer_f {y : List UInt8} {z : UInt64} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = answer s.next z y) (h : Fit s v y) : Says15 s v := .inl ⟨_, _, hw, e, reg_f hw (by decide) h⟩
theorem told_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = told s.next y) (h : Fit s v y) : Says15 s v := .inl ⟨_, _, hw, e, cp_f h (by
  have C : CEL = 0x1200000 := rfl
  rw [rax_at hw rfl]; exact .inr (.inr (by unfold PRC; omega)))⟩
theorem over_f {y : List UInt8} {z : UInt64} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = over s.next z y) (h : Fit s v y) : Says15 s v := by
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
theorem asks_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = asks s.next y) (h : Fit s v y) : Says15 s v := by
  have C : CEL = 0x1200000 := rfl
  have bl : (Sys.bLK s.next).toNat % 4294967296 = 0x1320000 := by simp only [Sys.bLK]; decide
  have pr : (Sys.pRC s.next (g s.next 14) + 1296).toNat % 4294967296 = PRC (g s.next 14).toNat + 1296 := by
    unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  unfold asks at e; dsimp only at e
  split at e
  · exact over_f hw e h
  split at e
  · split at e
    · rename_i c
      refine .inl ⟨_, _, hw, e, cp_f (cp_f (r15_f h) (.inr (.inr ?_))) (by rw [rax_at hw rfl]; exact .inr (.inr (by unfold PRC; omega)))⟩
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
    · refine .inr ?_; rw [e]; exact nxt_f' (by decide) (cp_f h (by rw [pr]; exact .inr (.inr (by unfold PRC; omega))))
    · exact answer_f hw e h
  split at e
  · split at e
    · exact answer_f hw e h
    · exact told_f hw e (r14_f h)
  · exact answer_f hw e h
/-- a new program -/
theorem child_f {y : List UInt8} (hw : (g s.next 14).toNat ≤ 3) (e : m s.next = child s.next y) (h : Fit s v y) : Says15 s v := by
  have C : CEL = 0x1200000 := rfl
  unfold child at e; dsimp only at e; split at e
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have lt : (g s.next 14).toNat < 3 := by have := UInt64.lt_iff_toNat_lt.1 c.1.1.1.1.1.1.1.1; exact this
    have cz : (Sys.l8 s.next 984).toNat ≤ 0x1FF000 := by have := UInt64.le_iff_toNat_le.1 c.1.1.1.1.1.2; exact this
    have w : (g s.next 14 + 1).toNat ≤ 3 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have me : ∀ (c : UInt64), c.toNat ≤ 0x4000000 → CEL + 128 ≤ (Sys.mEM s.next (g s.next 14 + 1) + c).toNat % 4294967296 := fun c hc => by rw [mem_at s.next rfl w c hc]; unfold MEM; omega
    have pe : ∀ (c : UInt64), c.toNat ≤ 2048 → CEL + 128 ≤ (Sys.pRC s.next (g s.next 14 + 1) + c).toNat % 4294967296 := fun c hc => by rw [prc_at s.next rfl w c hc]; unfold PRC; omega
    have m0 : CEL + 128 ≤ (Sys.mEM s.next (g s.next 14 + 1)).toNat % 4294967296 := by have := me 0 (by decide); rw [UInt64.add_zero] at this; exact this
    have p0 : CEL + 128 ≤ (Sys.pRC s.next (g s.next 14 + 1)).toNat % 4294967296 := by have := pe 0 (by decide); rw [UInt64.add_zero] at this; exact this
    have a : (Sys.cEL s.next + 8 * 14).toNat % 4294967296 = CEL + 112 := by simp only [Sys.cEL]; decide
    have h1 := cp_f (x := s.next) (a := Sys.pRC s.next (g s.next 14) + 1328) (n := 272) (cp_f (x := s.next) (a := spot s.next (g s.next 14) (Sys.l8 s.next 992) (Sys.l8 s.next 1000) 0) (n := Sys.l8 s.next 1000) (cp_f (x := s.next) (a := spot s.next (g s.next 14) (Sys.l8 s.next 976) (Sys.l8 s.next 984) 0) (n := Sys.l8 s.next 984) (zer_f (x := s.next) (n := 0x4000000) h (by decide) (.inr (.inr m0))) (.inr (.inr m0))) (.inr (.inr (me 0x200000 (by decide))))) (.inr (.inr (pe 1024 (by decide))))
    unfold begin' at e
    refine .inl ⟨_, _, w, e, pk_f (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (reg_f w (by decide) (pk_f (zer_f (cp_f (cp_f h1 (.inr (.inr (me _ (by decide))))) (.inr (.inr (me _ (by decide))))) (by decide) (.inr (.inr p0))) (.inr (.inr (pe _ (by decide))))))))))))) (by rw [a]; unfold Off; omega)⟩
  · exact answer_f hw e h
/-- the clock that is noted from this round on: at a request or an interrupt it is noted if it was not yet -/
def counted (s : State) (j : Nat) : Nat := if phase s = 8 ∧ 32 ≤ kept s.mem j 18 ∧ since s.mem = 0 then kept s.mem j 22 else since s.mem
theorem noted_unit {y : List UInt8} {c : Nat} (k : (rg y 22).toNat = c) (z : g y 15 = 0) : After (noted y) s fun t => (since t.mem = c) ∧ (unit t.mem = unit s.mem) := by
  have C : CEL = 0x1200000 := rfl
  have a : (Sys.cEL y + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have b : (Sys.cEL y + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
  unfold noted; rw [if_pos (by rw [z]; rfl)]
  refine Sys.pk_st (x := y) (a := Sys.cEL y + 8 * 15) (v := rg y 22) (Q := fun m => unit m = unit s.mem) (R := fun m => (since m = c) ∧ (unit m = unit s.mem)) (Sys.pk_st (x := y) (a := Sys.cEL y + 8 * 16) (v := rg y 22) (Q := fun m => unit m = unit s.mem) (R := fun m => unit m = unit s.mem) (Sys.after_nil rfl) fun m m' q w _ => ?_) fun m m' q w z => ?_
  · rw [b] at w; exact (Sys.n8_congr fun i hi => w _ (by omega)).trans q
  · rw [a] at w z; exact ⟨z.trans k, (Sys.n8_congr fun i hi => w _ (by omega)).trans q⟩
theorem fit_nil : Fit s (since s.mem) [] := ⟨nil_q, Sys.after_nil ⟨rfl, rfl⟩⟩
/-- **each round of a command** -/
theorem counts {b : State} {j : Nat} (B : Sys.Start b) (r : Sys.Rounds b s) (e : n8 s.mem (CEL + 112) = j) (f : phase s = 8 ∨ phase s = 10 ∨ phase s = 11 ∨ phase s = 12) (c : phase s = 8 → (kept s.mem j 21 % 4 = 3) ∧ (kept s.mem j 18 ≠ 2) ∧ (kept s.mem j 18 ≠ 8) ∧ (kept s.mem j 18 ≠ 18)) : Says15 s (counted s j) := by
  obtain ⟨c14, j3, c4, cg⟩ := who_at B r e
  have hw : (g s.next 14).toNat ≤ 3 := by rw [c14]; exact j3
  by_cases f8 : phase s = 8
  · obtain ⟨ring, n2, n8', n18⟩ := c f8
    have L := left_at B r f8 e ring
    have k22 := rg_at B r e (.inl f8) 22 (by decide)
    have N : 32 ≤ kept s.mem j 18 → Fit s (counted s j) (noted s.next) := fun h32 => by
      refine ⟨noted_q _, ?_⟩; unfold counted
      have c15 : g s.next 15 = UInt64.ofNat (since s.mem) := cg 15 (by decide)
      by_cases z : since s.mem = 0
      · rw [if_pos ⟨f8, h32, z⟩]; exact noted_unit k22 (by rw [c15, z]; rfl)
      · rw [if_neg fun q => z q.2.2]; unfold noted; rw [if_neg]
        · exact Sys.after_nil ⟨rfl, rfl⟩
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
        exact nxt_f' (by decide) (r12_f (pk_f N (.inr (.inr (by rw [a]; exact Nat.le_refl _)))))
      · exact asks_f hw (L.asks c128 la du) N
    · refine .inr ?_; rw [L.look (by omega) c128 la]; exact nxt_f' (by decide) (r12_f (r10_f N))
  have E : counted s j = since s.mem := by unfold counted; rw [if_neg fun q => f8 q.1]
  rw [E]; rcases f with f | f | f | f
  · exact absurd f f8
  · exact child_f hw (Sys.m_10 (c4.trans f)) fit_nil
  · have e := Sys.m_11 (c4.trans f); unfold Sys.resume at e; split at e
    · refine .inr ?_; rw [e]; exact quit_f fit_nil
    · exact .inl ⟨_, _, hw, e, fit_nil⟩
  · have e := Sys.m_12 (c4.trans f); split at e
    · refine .inr ?_; rw [e]; exact quit_f fit_nil
    · exact asks_f hw e fit_nil
/-- no process goes on in the round: so behind it stands `v` -/
theorem Says15.next [Sand.Progs] [Sand.Firm] (h : Says15 s v) (n : NoRing s) {t : State} (r : Sys.Round s t) : (since t.mem = v) ∧ (unit t.mem = unit s.mem) := by
  rcases h with ⟨w, o, hw, e, _⟩ | h
  · exfalso
    obtain ⟨o', c, e', ev, _⟩ := go_goes (post := fun _ => True) hw rfl e (by assumption : Fit s v o).1 fun _ _ => trivial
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
theorem Says15.goes [Sand.Progs] [Sand.Firm] {L : Prop} {i : Nat} {post : Prop → State → Prop} (h : Says15 s v) (hi : i < 4) (sz : Sys.Takes.Sized L s.next 1 (m s.next)) (G : GoesOn s i post) : GoesOn s i fun f u => (post f u) ∧ (since u.mem = v) ∧ (unit u.mem = unit s.mem) := by
  obtain ⟨o, c, g1, g2, g3⟩ := G
  have g1' := g1; rw [List.append_assoc] at g1
  rcases h with ⟨w, o1, hw, e, F⟩ | F
  · obtain ⟨o', c', e', ev, g4⟩ := go_goes (post := fun t => (since t.mem = v) ∧ (unit t.mem = unit s.mem)) hw rfl e F.1 F.2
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
