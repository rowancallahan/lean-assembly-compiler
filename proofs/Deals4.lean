-- SPDX-License-Identifier: GPL-2.0-only
import Deals3
import Blind
/-! # START
The last two statements of proofs/Deal.lean from the back: a process starts another one in two rounds, or it gets an error and nothing has changed. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce run zer nxt say leave quit go reg g rg cell spot lies l8 look answer part spaces Few begin' child)
open Sandbox (Rights)
/-! ## The first round -/
/-- what `asks` is given: the records before it -/
theorem asks_at {b s : State} {j : Nat} (a : Asks b s j) : ∃ (o : List UInt8), (Sys.m s.next = Sys.asks s.next o) ∧ (Quiets o) ∧ (After o s (Keeps Wide s)) := by
  rcases a.now with ⟨f8, l, d⟩ | ⟨f12, n3⟩
  · exact ⟨_, (left_at a.start a.rounds f8 a.who a.ring).asks a.why l d, noted_q _, noted_k _ fun i h => by unfold Wide Sys.Fixed at h; have e : CEL = 0x1200000 := rfl; omega⟩
  · obtain ⟨_, _, c4, _⟩ := who_at a.start a.rounds a.who
    have g2 : ¬ (g s.next 2 == 3) = true := fun h => n3 (by
      have := congrArg UInt64.toNat (beq_iff_eq.1 h); obtain ⟨_, _, _, _, G⟩ := (Sys.always a.rounds a.start).good; rw [cell G 2 (by decide)] at this; exact this)
    exact ⟨[], by rw [Sys.m_12 (c4.trans f12), if_neg g2], nil_q, nil_k⟩
theorem asks_4 {x o : List UInt8} (h : rg x 0 = 4) : Sys.asks x o = if (spot x (g x 14) (rg x 7) 304 0 != 0 && decide (g x 14 < 3)) = true then nxt x 10 (Sys.pRC x (g x 14) + 832) 768 (cp x (spot x (g x 14) (rg x 7) 304 0) (Sys.pRC x (g x 14) + 1296) 304 o) else answer x (Sys.no (spot x (g x 14) (rg x 7) 304 0) 11) o := by
  unfold Sys.asks; dsimp only; rw [h, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
theorem lay_in {w : Bool} {a n : Nat} (j : Nat) (h : Its w a n) (p : 0 < n) : (MEM j ≤ lay j a) ∧ (lay j a + n ≤ MEM j + 0x4000000) := by
  unfold Its at h; unfold lay; split
  · omega
  · split
    · omega
    · split <;> omega
/-- **an answer**: the process goes on with `v` in rax; of all else nothing has changed -/
theorem answer_goes {s : State} {f : Sys.Mem} {j : Nat} {v : UInt64} {o : List UInt8} (hj : j ≤ 3) (hw : (g s.next 14).toNat = j) (m : Sys.m s.next = answer s.next v o) (q : Quiets o) (H : After o s (Has Wide f s)) :
    GoesOn s j fun _ u => (u.disk = s.disk) ∧ (Sys.kept u.mem j 0 = v.toNat) ∧ (∀ (i : Nat), Wide i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → u.mem i = f i) := by
  have ea : (Sys.pRC s.next (g s.next 14) + 832 + 8 * 0).toNat % 4294967296 = PRC j + 832 := by
    unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
  have y := Sys.pk_st (x := s.next) (a := Sys.pRC s.next (g s.next 14) + 832 + 8 * 0) (v := v) (Q := fun m => ∀ (i : Nat), Wide i → m i = f i) (R := fun m => (Sys.kept m j 0 = v.toNat) ∧ (∀ (i : Nat), Wide i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → m i = f i)) (fun t ht => (H t ht).1) fun m m' p k hv => by
    rw [ea] at k hv; exact ⟨hv, fun i h h' => (k i (by omega)).trans (p i h)⟩
  have d := Sys.disk_st (x := s.next) (k := 2) (a := Sys.pRC s.next (g s.next 14) + 832 + 8 * 0) (b := v) (c := v >>> 32) (fun t ht => (H t ht).2) (by decide)
  exact go_goes hj hw m (pk_q q) fun t ht => ⟨d t ht, y t ht⟩
section
variable {b s : State} {j : Nat}
/-- **the first round**: the 304 bytes are noted -/
theorem first_round (a : Asks b s j) (k4 : Sys.kept s.mem j 0 = 4) (j3 : j < 3) (I : Its false (Sys.kept s.mem j 7) 304) :
    (NoRing s) ∧ (∀ (t : State), Sys.Round s t → (phase t = 10) ∧ (Has Wide (copied s.mem (lay j (Sys.kept s.mem j 7)) (PRC j + 1296) 304) s t)) := by
  obtain ⟨c14, j3', _, _⟩ := who_at a.start a.rounds a.who
  obtain ⟨o, mm, q, k⟩ := asks_at a
  have f : phase s = 8 ∨ phase s = 12 := a.now.imp (fun h => h.1) fun h => h.1
  have g0 : rg s.next 0 = 4 := UInt64.toNat_inj.1 ((rg_at a.start a.rounds a.who f 0 (by decide)).trans k4)
  have g7 := rg_at a.start a.rounds a.who f 7 (by decide); simp only [UInt64.reduceToNat] at g7
  obtain ⟨s1, s2⟩ := spot_at s.next (a := rg s.next 7) (n := 304) (w := 0) c14 j3'
  rw [g7] at s1 s2
  have n0 := s1.2 I
  have e := s2 n0 (by decide)
  have li := lay_in j I (by decide)
  have pj : PRC j = 0x1330000 + 2048 * j := rfl
  have mj : MEM j = 0x2000000 + 0x4000000 * j := rfl
  rw [asks_4 g0, if_pos (by rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact ⟨n0, UInt64.lt_iff_toNat_lt.2 (by rw [c14]; exact j3)⟩)] at mm
  refine ⟨by show Quiets _; rw [mm]; exact nxt_q (rcd_q q), fun t ht => ?_⟩
  unfold Sys.Round at ht; rw [mm] at ht
  refine ⟨Sys.nxt_f (by decide) t ht, nxt_h (by decide) (cp_h (A := lay j (Sys.kept s.mem j 7)) (B := PRC j + 1296) (N := 304) (by rw [e]; omega) (prc_at _ c14 j3' _ (by decide)) (by decide) k fun i hi => .inl (by unfold Sys.Fixed; omega)) wide_scrap t ht⟩
/-! ## The second round -/
/-- what `child` sees: the numbers of the note, and the two tables of rights -/
structure Sees (s t : State) (j u : Nat) : Prop where
  who : (g t.next 14).toNat = j
  code : (l8 t.next 976).toNat = n8 s.mem u
  c : (l8 t.next 984).toNat = n8 s.mem (u + 8)
  input : (l8 t.next 992).toNat = n8 s.mem (u + 16)
  n : (l8 t.next 1000).toNat = n8 s.mem (u + 24)
  few1 : (l8 t.next 1008).toNat = n8 s.mem (u + 32)
  few2 : (l8 t.next 1016).toNat = n8 s.mem (u + 40)
  /-- the rights asked for are a part of the parent's -/
  within : Few s.mem (u + 32) → (((part 9 t.next 720 (l8 t.next 704) 1024 (l8 t.next 1008) == 1) = true ∧ (part 9 t.next 848 (l8 t.next 712) 1152 (l8 t.next 1016) == 1) = true) ↔ (table s.mem (u + 32)).within (table s.mem (ROW j)))
  mm : Sys.m t.next = child t.next []
theorem sees {t : State} {u : Nat} (B : Sys.Start b) (r : Sys.Rounds b t) (j3 : j < 3) (f : phase t = 10) (w : n8 s.mem (CEL + 112) = j) (fw : Few s.mem (ROW j)) (M : ∀ (i : Nat), Wide i → t.mem i = copied s.mem u (PRC j + 1296) 304 i) : Sees s t j u := by
  have pj : PRC j = 0x1330000 + 2048 * j := rfl
  have tj : CEL = 0x1200000 := rfl
  have e : n8 t.mem (CEL + 112) = j := (Sys.n8_congr fun i hi => by rw [M _ (.inl (by unfold Sys.Fixed; omega))]; unfold copied; exact if_neg (by omega)).trans w
  obtain ⟨c14, _, c4, _⟩ := who_at B r e
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  have sh : Sys.shows (n8 t.mem (CEL + 32)) (n8 t.mem (CEL + 112)) = (PRC j + 832, 768) := by rw [e]; unfold Sys.shows; rw [show n8 t.mem (CEL + 32) = 10 from f]; rfl
  have see : ∀ (i : Nat), i < 768 → look t.next (512 + i) = t.mem (PRC j + 832 + i) := fun i hi => by have := G.shown i (by rw [sh]; exact hi); rw [sh] at this; exact this
  have old : ∀ (i : Nat), i < 272 → look t.next (704 + i) = s.mem (ROW j + i) := fun i hi => by
    rw [show 704 + i = 512 + (192 + i) by omega, see _ (by omega), M _ (.inl (by unfold Sys.Fixed; omega))]; unfold copied; rw [if_neg (by omega)]; exact congrArg s.mem (by unfold ROW; omega)
  have new : ∀ (i : Nat), i < 304 → look t.next (976 + i) = s.mem (u + i) := fun i hi => by
    rw [show 976 + i = 512 + (464 + i) by omega, see _ (by omega), M _ (.inl (by unfold Sys.Fixed; omega))]; unfold copied; rw [if_pos (by omega)]; exact congrArg s.mem (by omega)
  have num : ∀ (a : UInt64) (k : Nat), a.toNat = 976 + k → k + 8 ≤ 304 → (l8 t.next a).toNat = n8 s.mem (u + k) := fun a k ha hk => by
    rw [Sys.l8_look _ _ (by omega), ha]; exact Sys.n8_congr fun i hi => by rw [Nat.add_assoc, new _ (by omega)]; exact congrArg s.mem (by omega)
  have n1 := num 1008 32 rfl (by decide); have n2 := num 1016 40 rfl (by decide)
  refine ⟨c14, num 976 0 rfl (by decide), num 984 8 rfl (by decide), num 992 16 rfl (by decide), num 1000 24 rfl (by decide), n1, n2, fun fe => ?_, Sys.m_10 (c4.trans f)⟩
  obtain ⟨q1, _⟩ := Sys.table_congr (m := s.mem) (m' := look t.next) (a := u + 32) (a' := 1008) (fun i hi => by rw [show 1008 + i = 976 + (32 + i) by omega, new _ (by omega)]; exact congrArg s.mem (by omega)) fe
  obtain ⟨p1, p2⟩ := Sys.table_congr (m := s.mem) (m' := look t.next) (a := ROW j) (a' := 704) (fun i hi => (old i hi).symm) fw
  have o1 : (l8 t.next 704).toNat ≤ 8 := by rw [Sys.l8_look _ _ (by decide)]; exact p2.1
  have o2 : (l8 t.next 712).toNat ≤ 8 := by rw [Sys.l8_look _ _ (by decide)]; exact p2.2
  have m1 : (l8 t.next 1008).toNat ≤ 8 := by rw [n1]; exact fe.1
  have m2 : (l8 t.next 1016).toNat ≤ 8 := by rw [n2]; exact fe.2
  have a1 := (Sys.table_look t.next 1008 1016 1024 1152 rfl rfl rfl (by decide) m1 m2).1
  have a2 := (Sys.table_look t.next 704 712 720 848 rfl rfl rfl (by decide) o1 o2).1
  rw [q1, p1, show (1008 : Nat) = (1008 : UInt64).toNat from rfl, show (704 : Nat) = (704 : UInt64).toNat from rfl, ← a1, ← a2, beq_iff_eq, beq_iff_eq, Sys.part_iff 9 _ _ _ _ _ (by omega) (by omega), Sys.part_iff 9 _ _ _ _ _ (by omega) (by omega)]
  exact Iff.rfl
end
end Deal
