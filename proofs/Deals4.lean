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
  rcases a.now with ⟨f8, l, d⟩ | ⟨f12, n3, n6⟩
  · exact ⟨_, (left_at a.start a.rounds f8 a.who a.ring).asks a.why l d, noted_q _, noted_k _ fun i h => by unfold Wide Sys.Fixed at h; have e : CEL = 0x1200000 := rfl; omega⟩
  · obtain ⟨_, _, c4, _⟩ := who_at a.start a.rounds a.who
    have g2 : ¬ (g s.next 2 / 65536 == 3) = true := fun h => n3 (by
      have := congrArg UInt64.toNat (beq_iff_eq.1 h); obtain ⟨_, _, _, _, G⟩ := (Sys.always a.rounds a.start).good; rw [UInt64.toNat_div, cell G 2 (by decide)] at this; exact this)
    have g6 : ¬ (rg s.next 0 == 6) = true := fun h => n6 (by
      have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [rg_at a.start a.rounds a.who (.inr f12) 0 (by decide)] at this; exact this)
    exact ⟨_, by rw [Sys.m_12 (c4.trans f12), if_neg g2, if_neg g6], take_q nil_q, take_k nil_k fun i h => by unfold Wide Sys.Fixed at h; unfold Noted; have e : CEL = 0x1200000 := rfl; omega⟩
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
theorem cp_q {x o : List UInt8} {a b n : UInt64} (h : Quiets o) : Quiets (cp x a b n o) := rcd_q h
theorem zer_q {x o : List UInt8} {a n : UInt64} (h : Quiets o) : Quiets (zer x a n o) := rcd_q h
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
/-- the condition in `child` -/
def good (x : List UInt8) : Bool := g x 14 < 3 && spot x (g x 14) (l8 x 976) (l8 x 984) 0 != 0 && spot x (g x 14) (l8 x 992) (l8 x 1000) 0 != 0 && l8 x 984 ≤ 0x1FF000 && l8 x 1000 ≤ 0x100000 && l8 x 1008 ≤ 8 && l8 x 1016 ≤ 8 && part 9 x 720 (l8 x 704) 1024 (l8 x 1008) == 1 && part 9 x 848 (l8 x 712) 1152 (l8 x 1016) == 1
theorem child_eq (x o : List UInt8) : child x o = if good x = true then begin' x (g x 14 + 1) (l8 x 1000) (cp x (Sys.pRC x (g x 14) + 1328) (Sys.pRC x (g x 14 + 1) + 1024) 272 (cp x (spot x (g x 14) (l8 x 992) (l8 x 1000) 0) (Sys.mEM x (g x 14 + 1) + 0x200000) (l8 x 1000) (cp x (spot x (g x 14) (l8 x 976) (l8 x 984) 0) (Sys.mEM x (g x 14 + 1)) (l8 x 984) (zer x (Sys.mEM x (g x 14 + 1)) 0x4000000 o))))
    else answer x (if (l8 x 984 ≤ 0x1FF000 && l8 x 1000 ≤ 0x100000 && l8 x 1008 ≤ 8 && l8 x 1016 ≤ 8) = true then (if (spot x (g x 14) (l8 x 976) (l8 x 984) 0 == 0) = true then 0 - 14 else Sys.no (spot x (g x 14) (l8 x 992) (l8 x 1000) 0) 13) else 0 - 7) o := rfl
/-- **it is done exactly if it may be done** -/
theorem good_iff {t : State} {u : Nat} (j3 : j < 3) (S : Sees s t j u) : (good t.next = true) ↔ (Few s.mem (u + 32)) ∧ (Fine j s.mem (n8 s.mem u) (n8 s.mem (u + 8)) (n8 s.mem (u + 16)) (n8 s.mem (u + 24)) (table s.mem (u + 32))) := by
  have p := (spot_at t.next (a := l8 t.next 976) (n := l8 t.next 984) (w := 0) S.who (by omega)).1
  have q := (spot_at t.next (a := l8 t.next 992) (n := l8 t.next 1000) (w := 0) S.who (by omega)).1
  rw [S.code, S.c] at p; rw [S.input, S.n] at q
  have z : ((0 : UInt64) == 1) = false := by decide
  rw [z] at p q
  have c1 : (l8 t.next 984 ≤ 0x1FF000) ↔ n8 s.mem (u + 8) ≤ 0x1FF000 := by rw [UInt64.le_iff_toNat_le, S.c]; exact Iff.rfl
  have c2 : (l8 t.next 1000 ≤ 0x100000) ↔ n8 s.mem (u + 24) ≤ 0x100000 := by rw [UInt64.le_iff_toNat_le, S.n]; exact Iff.rfl
  have c3 : (l8 t.next 1008 ≤ 8) ↔ n8 s.mem (u + 32) ≤ 8 := by rw [UInt64.le_iff_toNat_le, S.few1]; exact Iff.rfl
  have c4 : (l8 t.next 1016 ≤ 8) ↔ n8 s.mem (u + 40) ≤ 8 := by rw [UInt64.le_iff_toNat_le, S.few2]; exact Iff.rfl
  have c0 : g t.next 14 < 3 := UInt64.lt_iff_toNat_lt.2 (by rw [S.who]; exact j3)
  have w := S.within
  unfold good; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; rw [p, q, c1, c2, c3, c4]; unfold Fine Few at *
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨⟨h5, h6⟩, j3, h1, h2, h3, h4, (w ⟨h5, h6⟩).1 ⟨h7, h8⟩⟩
  · rintro ⟨⟨h5, h6⟩, _, h1, h2, h3, h4, h7⟩; obtain ⟨h7, h8⟩ := (w ⟨h5, h6⟩).2 h7; exact ⟨⟨⟨⟨⟨⟨⟨⟨c0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
/-- the noted bytes and all others, after the first round -/
theorem noted_says {t v : State} {u x : Nat} (M : ∀ (i : Nat), Wide i → t.mem i = copied s.mem u (PRC j + 1296) 304 i) (d : v.disk = s.disk) (r : Sys.kept v.mem j 0 = x) (k : ∀ (i : Nat), Wide i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → v.mem i = t.mem i) : (v.disk = s.disk) ∧ (Says j s v x (note j)) :=
  ⟨d, r, fun i h h' h'' => by rw [k i (.inl h) h', M i (.inl h)]; unfold copied; unfold note at h''; rw [if_neg (by omega)]⟩
/-- **refused** -/
theorem not_started : NotStarted := fun b s j a k4 F => by
  obtain ⟨c14, j3', _, _⟩ := who_at a.start a.rounds a.who
  by_cases c : (Its false (Sys.kept s.mem j 7) 304) ∧ (j < 3)
  · obtain ⟨I, j3⟩ := c; right
    obtain ⟨r1, r2⟩ := first_round a k4 j3 I
    refine ⟨r1, fun t ht => ?_⟩
    obtain ⟨f, M, d⟩ := r2 t ht
    obtain ⟨_, _, _, _, G⟩ := (Sys.always a.rounds a.start).good
    have S := sees a.start (.more a.rounds ht) j3 f a.who (G.inv.rows j (by omega)).1 M
    refine ⟨f, ?_⟩
    have no : ¬ good t.next = true := fun g => by obtain ⟨fe, fi⟩ := (good_iff j3 S).1 g; exact F _ _ _ _ _ ⟨I, ⟨rfl, rfl, rfl, rfl⟩, fe, rfl⟩ fi
    have mm := S.mm; rw [child_eq, if_neg no] at mm
    obtain ⟨o, c', e, l, post⟩ := answer_goes (f := t.mem) j3' S.who mm nil_q nil_k
    refine ⟨o, c', e, l, fun bad v w h => ?_⟩
    obtain ⟨p1, p2, p3⟩ := post bad v w h
    have say := fun (x : Nat) (hx : Sys.kept v.mem j 0 = x) => noted_says M (p1.trans d) hx p3
    have out : ∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ (Sys.kept v.mem j 0 = err e) := by
      rw [p2]; split
      · split
        · exact ⟨14, by decide, by decide, by decide⟩
        · unfold Sys.no; split
          · exact ⟨14, by decide, by decide, by decide⟩
          · exact ⟨13, by decide, by decide, by decide⟩
      · exact ⟨7, by decide, by decide, by decide⟩
    obtain ⟨e, e1, e2, e3⟩ := out
    exact ⟨(say _ e3).1, e, e1, e2, (say _ e3).2⟩
  · left
    obtain ⟨o, mm, q, k⟩ := asks_at a
    have f : phase s = 8 ∨ phase s = 12 := a.now.imp (fun h => h.1) fun h => h.1
    have g0 : rg s.next 0 = 4 := UInt64.toNat_inj.1 ((rg_at a.start a.rounds a.who f 0 (by decide)).trans k4)
    have g7 := rg_at a.start a.rounds a.who f 7 (by decide); simp only [UInt64.reduceToNat] at g7
    have s1 := (spot_at s.next (a := rg s.next 7) (n := 304) (w := 0) c14 j3').1
    rw [g7] at s1
    rw [asks_4 g0, if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact fun h => c ⟨s1.1 h.1, by have := UInt64.lt_iff_toNat_lt.1 h.2; rw [c14] at this; exact this⟩)] at mm
    obtain ⟨o', c', e, l, post⟩ := answer_goes (f := s.mem) j3' c14 mm q k
    refine ⟨o', c', e, l, fun bad v w h => ?_⟩
    obtain ⟨p1, p2, p3⟩ := post bad v w h
    have out : ∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ (Sys.kept v.mem j 0 = err e) := by
      rw [p2]; unfold Sys.no; split
      · exact ⟨14, by decide, by decide, by decide⟩
      · exact ⟨11, by decide, by decide, by decide⟩
    obtain ⟨e, e1, e2, e3⟩ := out
    exact ⟨p1, e, e1, e2, e3, fun i h h' _ => p3 i (.inl h) h'⟩
/-- where the bytes come from; if there are none, it does not matter -/
theorem from_at {x : List UInt8} {i a n : UInt64} {A N : Nat} (hi : i.toNat = j) (hj : j ≤ 3) (ha : a.toNat = A) (hn : n.toNat = N) (I : Its false A N) (small : N ≤ 0x1FF000) :
    ∃ (P : Nat), ((spot x i a n 0).toNat % 4294967296 = P) ∧ (n.toNat % 4294967296 = N) ∧ (∀ (k : Nat), k < N → (P + k = lay j A + k) ∧ (MEM j ≤ P + k) ∧ (P + k < MEM j + 0x4000000)) := by
  obtain ⟨s1, s2⟩ := spot_at x (a := a) (n := n) (w := 0) hi hj
  rw [ha, hn] at s1; rw [ha, hn] at s2
  refine ⟨_, rfl, by rw [hn]; omega, fun k hk => ?_⟩
  have e := s2 (s1.2 I) (by omega); have l := lay_in j I (by omega)
  have mj : MEM j = 0x2000000 + 0x4000000 * j := rfl
  rw [e]; omega
/-- **started** -/
theorem start_rounds : StartRounds := fun b s j code c input n q a k4 A F => by
  obtain ⟨c14, j3', _, _⟩ := who_at a.start a.rounds a.who
  obtain ⟨I, ⟨rfl, rfl, rfl, rfl⟩, fe, rfl⟩ := A
  have j3 := F.1
  obtain ⟨r1, r2⟩ := first_round a k4 j3 I
  refine ⟨r1, fun t ht => ?_⟩
  obtain ⟨f, M, d⟩ := r2 t ht
  obtain ⟨_, _, _, _, G⟩ := (Sys.always a.rounds a.start).good
  have S := sees a.start (.more a.rounds ht) j3 f a.who (G.inv.rows j (by omega)).1 M
  refine ⟨f, ?_⟩
  have mm := S.mm; rw [child_eq, if_pos ((good_iff j3 S).2 ⟨fe, F⟩)] at mm
  have li := lay_in j I (by decide)
  generalize lay j (Sys.kept s.mem j 7) = u at *
  obtain ⟨_, Ic, In, cs, ns, _⟩ := F
  obtain ⟨P, hP, hc, pP⟩ := from_at (x := t.next) S.who j3' S.code S.c Ic cs
  obtain ⟨Q, hQ, hn, pQ⟩ := from_at (x := t.next) S.who j3' S.input S.n In (by omega)
  have sn := S.n
  have hw : (g t.next 14 + 1).toNat = j + 1 := by rw [UInt64.toNat_add, S.who]; simp only [UInt64.reduceToNat]; omega
  have pj : ∀ (k : Nat), PRC k = 0x1330000 + 2048 * k := fun _ => rfl
  have mj : ∀ (k : Nat), MEM k = 0x2000000 + 0x4000000 * k := fun _ => rfl
  have pj0 := pj j; have pj1 := pj (j + 1); have mj0 := mj j; have mj1 := mj (j + 1)
  have inM : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → Wide i := fun i h1 h2 => .inl (by unfold Sys.Fixed; omega)
  have m0 : (Sys.mEM t.next (g t.next 14 + 1)).toNat % 4294967296 = MEM (j + 1) := by have := mem_at t.next hw (by omega) 0 (by decide); rw [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this; exact this
  have h1 := zer_h (x := t.next) (n := 0x4000000) (N := 0x4000000) m0 (by decide) (by decide) (nil_k (s := t) (F := Wide))
  have h2 := cp_h (x := t.next) hP m0 hc h1 fun i hi => inM _ (pP i hi).2.1 (pP i hi).2.2
  have h3 := cp_h (x := t.next) hQ (mem_at t.next hw (by omega) 0x200000 (by decide)) hn h2 fun i hi => inM _ (pQ i hi).2.1 (pQ i hi).2.2
  have h4 := cp_h (x := t.next) (n := 272) (N := 272) (prc_at t.next S.who j3' 1328 (by decide)) (prc_at t.next hw (by omega) 1024 (by decide)) (by decide) h3 fun i hi => .inl (by unfold Sys.Fixed; simp only [UInt64.reduceToNat]; omega)
  obtain ⟨o', e', q', k'⟩ := begin_b (n := l8 t.next 1000) hw (by omega) (cp_q (cp_q (cp_q (zer_q nil_q)))) h4
  rw [e'] at mm
  simp only [UInt64.reduceToNat] at k'
  obtain ⟨o9, c9, e9, l9, post⟩ := go_goes (by omega) hw mm q' k'
  refine ⟨o9, c9, e9, l9, fun bad v w h => ?_⟩
  obtain ⟨B, dv⟩ := post bad v w h
  rw [sn] at B
  generalize n8 s.mem (u + 8) = c at *
  generalize n8 s.mem (u + 24) = n at *
  generalize n8 s.mem u = code at *
  generalize n8 s.mem (u + 16) = input at *
  have ts : ∀ (i : Nat), Wide i → ¬ note j i → t.mem i = s.mem i := fun i h1 h2 => by rw [M i h1]; unfold copied; unfold note at h2; exact if_neg (by omega)
  have sM : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → t.mem i = s.mem i := fun i h1 h2 => ts i (inM i h1 h2) (by unfold note; omega)
  have rj : ROW (j + 1) = PRC (j + 1) + 1024 := rfl
  have len : ∀ (a n : Nat), (Sys.slice s.mem a n).length = n := fun a n => by unfold Sys.slice; rw [List.length_map, List.length_range]
  have at' : ∀ (a n i : Nat), i < n → (Sys.slice s.mem a n).getD i 0 = s.mem (a + i) := fun a n i h => by unfold Sys.slice; simp [List.getD, h]
  have row : ∀ (i : Nat), i < 272 → v.mem (ROW (j + 1) + i) = s.mem (u + 32 + i) := fun i hi => by
    rw [B.rest _ (.inl (by unfold Sys.Fixed; omega)) (by omega) (by omega) (by unfold CEL; omega)]; unfold copied zeroed
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), M _ (.inl (by unfold Sys.Fixed; omega))]; unfold copied; rw [if_pos (by omega)]; exact congrArg s.mem (by omega)
  refine ⟨dv.trans d, ⟨fun i hi => ?_, by rw [len]; exact B.regs, ⟨B.mx, B.low⟩, (Sys.table_congr (fun i hi => (row i hi).symm) fe).1.symm⟩, fun i hn hi => ?_⟩
  · rw [B.mem i hi]; unfold Sys.image; rw [len, len]
    by_cases c1 : i < c
    · rw [if_pos c1, if_neg (by omega), if_neg (by omega), at' _ _ _ c1]; unfold copied zeroed
      obtain ⟨x1, x2, x3⟩ := pP i c1
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show P + (MEM (j + 1) + i - MEM (j + 1)) = P + i by omega, if_neg (by omega), sM _ x2 x3]; exact congrArg s.mem x1
    rw [if_neg c1]
    by_cases c2 : 0x1FF000 ≤ i ∧ i < 0x1FF040
    · rw [if_pos c2, if_pos c2]; exact (B.rest _ (.inr (by omega)) (by omega) (by omega) (by unfold CEL; omega)).symm
    rw [if_neg c2, if_neg c2]
    by_cases c3 : 0x1FF100 ≤ i ∧ i < 0x1FF210
    · rw [if_pos c3, if_pos c3]; exact (B.rest _ (.inl (by unfold Sys.Fixed; omega)) (by omega) (by omega) (by unfold CEL; omega)).symm
    rw [if_neg c3, if_neg c3]; unfold copied zeroed; rw [if_neg (by omega)]
    by_cases c4 : 0x200000 ≤ i ∧ i < 0x200000 + n
    · obtain ⟨x1, x2, x3⟩ := pQ (i - 0x200000) (by omega)
      generalize MEM (j + 1) = Z at mj1 ⊢
      have y0 : Z + 0x200000 ≤ Z + i ∧ Z + i < Z + 0x200000 + n := by omega
      have y1 : Q + (Z + i - (Z + 0x200000)) = Q + (i - 0x200000) := by rw [Nat.add_sub_add_left]
      have y2 : ¬ (Z ≤ Q + (i - 0x200000) ∧ Q + (i - 0x200000) < Z + c) := by omega
      have y3 : ¬ (Z ≤ Q + (i - 0x200000) ∧ Q + (i - 0x200000) < Z + 0x4000000) := by omega
      rw [if_pos c4, if_pos y0, at' _ _ _ (by omega), y1, if_neg y2, if_neg y3, sM _ x2 x3]; exact congrArg s.mem x1
    · rw [if_neg c4, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · have t0 : TAB 0 = 0x1340000 := rfl
    have t1 : TAB (j + 1 + 1) = 0x1340000 + 16384 * (j + 1 + 1) := rfl
    have t2 : TAB (j + 1) = 0x1340000 + 16384 * (j + 1) := rfl
    have p0 := pj 0; have z0 := mj 0
    have W : Wide i := .inl (by unfold Sys.Fixed; omega)
    rw [B.rest i W (by omega) (by omega) (by unfold CEL; omega)]; unfold copied zeroed
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact ts i W hn
end
end Deal
