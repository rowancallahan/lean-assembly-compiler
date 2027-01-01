-- SPDX-License-Identifier: GPL-2.0-only
import Deals4
import Guarded
import Unwritten
import Waits
/-! # One round of `sys` for each case: what a program asks for
Proofs of `ReadRound`, `WriteRound`, `RefusedRound`, `OtherRound`, `PrintRound` and `FlushRound` of proofs/Deal.lean. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce run zer nxt say leave quit go reg g rg cell kept spot lies asks answer told no fetch store raw Only slice BLK)
open Sandbox (Rights)
/-! ## What `sys` sees of a process that asks -/
section
variable {b s : State} {j : Nat}
/-- the registers, the rights and our disk, as `sys` sees them -/
structure Seen (s : State) (j : Nat) : Prop where
  j3 : j ≤ 3
  who : (g s.next 14).toNat = j
  r0 : (rg s.next 0).toNat = kept s.mem j 0
  r6 : (rg s.next 6).toNat = kept s.mem j 6
  r7 : (rg s.next 7).toNat = kept s.mem j 7
  disk : (g s.next 9).toNat % 4294967296 = n8 s.mem (CEL + 72) % 4294967296
  read : Sys.may 9 s.next 720 (Sys.l8 s.next 704) (rg s.next 7) = 1 ↔ Sandbox.may (table s.mem (ROW j)).read (kept s.mem j 7)
  write : Sys.may 9 s.next 848 (Sys.l8 s.next 712) (rg s.next 7) = 1 ↔ Sandbox.may (table s.mem (ROW j)).write (kept s.mem j 7)
  writes : Sys.l8 s.next 712 = 0 ↔ (table s.mem (ROW j)).write = []
theorem seen (a : Asks b s j) : Seen s j := by
  have f : phase s = 8 ∨ phase s = 12 := a.now.imp (fun h => h.1) fun h => h.1
  obtain ⟨c14, j3, _, cg⟩ := who_at a.start a.rounds a.who
  have k := fun (k : UInt64) hk => rg_at a.start a.rounds a.who f k hk
  obtain ⟨_, _, _, _, G⟩ := (Sys.always a.rounds a.start).good
  have r7 := k 7 (by decide)
  have sh : Sys.shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC j + 832, 464) := by rw [a.who]; unfold Sys.shows; exact if_pos f
  have h : ∀ i, i < 272 → Sys.look s.next (704 + i) = s.mem (ROW j + i) := fun i hi => by
    have := G.shown (192 + i) (by rw [sh]; show _ < 464; omega); rw [sh] at this
    rw [show 704 + i = 512 + (192 + i) by omega, this]; congr 1; show PRC j + 832 + (192 + i) = _; unfold ROW; omega
  obtain ⟨r1, _⟩ := G.inv.rows j (by omega)
  obtain ⟨e, f'⟩ := Sys.table_congr (fun i hi => (h i hi).symm) r1
  have n1 : (Sys.l8 s.next 704).toNat ≤ 8 := by rw [Sys.l8_look s.next 704 (by decide)]; exact f'.1
  have n2 : (Sys.l8 s.next 712).toNat ≤ 8 := by rw [Sys.l8_look s.next 712 (by decide)]; exact f'.2
  have rr : Sys.rights' s.next = table s.mem (ROW j) := (Sys.table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1.trans e.symm
  have rd : (table s.mem (ROW j)).read = Sys.spaces (Sys.l8 s.next 704).toNat s.next 720 := by rw [← rr]; rfl
  have wr : (table s.mem (ROW j)).write = Sys.spaces (Sys.l8 s.next 712).toNat s.next 848 := by rw [← rr]; rfl
  refine ⟨j3, c14, k 0 (by decide), k 6 (by decide), r7, ?_, ?_, ?_, ?_⟩
  · have c9 : g s.next 9 = UInt64.ofNat (n8 s.mem (CEL + 8 * 9)) := cg 9 (by decide)
    rw [c9, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Sys.n8_lt _ _)]
  · rw [rd, Sys.may_iff _ _ _ _ (by omega), r7]; rfl
  · rw [wr, Sys.may_iff _ _ _ _ (by omega), r7]; rfl
  · rw [wr]; constructor
    · intro z; rw [z]; rfl
    · intro z; apply UInt64.toNat_inj.1
      have : (Sys.spaces (Sys.l8 s.next 712).toNat s.next 848).length = (Sys.l8 s.next 712).toNat := by
        have len : ∀ (n : Nat) (y : List UInt8) (p : UInt64), (Sys.spaces n y p).length = n := fun n => by
          induction n with
          | zero => intros; rfl
          | succ n ih => intro y p; simp [Sys.spaces, ih]
        exact len _ _ _
      rw [z] at this; exact this.symm
end
/-! ## The process goes on -/
section
variable {s : State} {j : Nat}
/-- `go_goes`, with what the disk has said (`bad`) -/
theorem go_heeds {o : List UInt8} {w : UInt64} {post : Prop → State → Prop} (hj : j ≤ 3) (hw : w.toNat = j) (m : Sys.m s.next = go s.next w o) (q : Quiets o)
    (h : ∀ (bad : Prop) (v : State) (l : List Files.Order), Sys.Heeds bad (n8 s.mem (CEL + 72) % 4294967296) o s v l → post bad v) : GoesOn s j post := by
  have a1 : Sys.pRC s.next w = UInt64.ofNat (PRC j) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega)
  have a2 : Sys.tAB s.next w = UInt64.ofNat (TAB j) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.tAB TAB; rw [UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega)
  refine ⟨o, _, by rw [m]; unfold go; rw [Sand.nxt_behind, Sys.rcd_eq, a1, a2], ?_, h⟩
  obtain ⟨l, rfl, _⟩ := q; rw [Sys.records_length]; omega
/-- where rax of process `j` is kept -/
theorem rax_at {x : List UInt8} {w : UInt64} (hj : j ≤ 3) (hw : w.toNat = j) : (Sys.pRC x w + 832).toNat % 4294967296 = PRC j + 832 := by
  unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
/-- an answer that `sys` gives itself: only rax changes -/
theorem says_goes {o : List UInt8} {r : UInt64} (S : Seen s j) (m : Sys.m s.next = answer s.next r o) (q : Quiets o) (h : After o s (Keeps Wide s)) :
    GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v r.toNat noByte := by
  obtain ⟨p, c, e, l, k⟩ := answer_goes S.j3 S.who m q (keeps_has h)
  refine ⟨p, c, e, l, fun bad v lo g => ?_⟩
  obtain ⟨d, x, y⟩ := k bad v lo g
  exact ⟨d, x, fun i hi ho _ => y i (.inl hi) ho⟩
end
/-! ## The statements -/
theorem slice_list {m : Sys.Mem} {a : Nat} {l : List UInt8} (n : l.length = 512) (h : ∀ i, i < 512 → m (a + i) = l.getD i 0) : slice m a 512 = l := by
  refine List.ext_getElem (by simp [slice, n]) fun i h1 h2 => ?_
  have hi : i < 512 := by omega
  simp [slice, h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
/-- **a block is read** -/
theorem read_round : ReadRound := fun b s j a k0 may its => by
  have S := seen a
  have j3 := S.j3
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  have n512 : (512 : UInt64).toNat = 512 := rfl
  obtain ⟨s1, s2⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 1) S.who j3
  have p0 := s1.2 (by rw [S.r6, n512]; exact its)
  have p1 := s2 p0 (by decide)
  rw [S.r6] at p1
  obtain ⟨p2, p3⟩ := lay_in j its (by decide)
  have e0 : ¬ (rg s.next 0 == 0) = true := fun h => by
    have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [S.r0, k0] at this; exact absurd this (by decide)
  have e1 : (rg s.next 0 == 1) = true := beq_iff_eq.2 (UInt64.toNat_inj.1 (S.r0.trans k0))
  have c : (spot s.next (g s.next 14) (rg s.next 6) 512 1 != 0 && Sys.may 9 s.next 720 (Sys.l8 s.next 704) (rg s.next 7) == 1) = true := by
    rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.2 p0, beq_iff_eq.2 (S.read.2 may)⟩
  generalize ep : spot s.next (g s.next 14) (rg s.next 6) 512 1 = p at c p1
  have mm' : Sys.m s.next = go s.next (g s.next 14) (cp s.next (Sys.cEL s.next + 24) (Sys.pRC s.next (g s.next 14) + 832) 8 (cp s.next (Sys.bLK s.next) p 512 (fetch s.next (rg s.next 7) o))) := by
    rw [mm]; unfold asks; dsimp only; rw [if_neg e0, if_pos e1, ep, if_pos c]; rfl
  have qq : Quiets (cp s.next (Sys.cEL s.next + 24) (Sys.pRC s.next (g s.next 14) + 832) 8 (cp s.next (Sys.bLK s.next) p 512 (fetch s.next (rg s.next 7) o))) :=
    rcd_q (rcd_q (rcd_q q))
  refine go_heeds j3 S.who mm' qq fun bad v l h => ?_
  unfold cp fetch at h
  obtain ⟨v1, _, h1, _, ob1, _⟩ := Sys.heeds_rcd h
  obtain ⟨v2, _, h2, _, ob2, _⟩ := Sys.heeds_rcd h1
  obtain ⟨v3, _, h3, _, ob3, w3, _⟩ := Sys.heeds_rcd h2
  obtain ⟨k3, d3⟩ := keep v3 (Sys.log_exec h3.log)
  have M : MEM j = 0x2000000 + 0x4000000 * j := rfl
  have c24 : (Sys.cEL s.next + 24).toNat % 4294967296 = CEL + 24 := by simp only [Sys.cEL]; decide
  have cb : (Sys.bLK s.next).toNat % 4294967296 = BLK := by simp only [Sys.bLK]; decide
  have cp1 : p.toNat % 4294967296 = lay j (kept s.mem j 6) := by rw [p1]; exact Nat.mod_eq_of_lt (by omega)
  have crax := rax_at (x := s.next) j3 S.who
  have n8' : (8 : UInt64).toNat % 4294967296 = 8 := rfl
  have n512' : (512 : UInt64).toNat % 4294967296 = 512 := rfl
  have kb : (rg s.next 7).toNat % 4294967296 + 4294967296 * ((rg s.next 7 >>> 32).toNat % 4294967296) = kept s.mem j 7 := by rw [Sys.two_words, S.r7]
  replace ob1 := ob1.1; replace ob2 := ob2.1; replace ob3 := ob3.1
  rw [c24, crax, n8'] at ob1; simp [Sys.Obey] at ob1; obtain ⟨d1, _, o1, m1⟩ := ob1
  rw [cb, cp1, n512'] at ob2; simp [Sys.Obey] at ob2; obtain ⟨d2, _, o2, m2⟩ := ob2
  have K15 : (15 : UInt64).toNat % 4294967296 = 15 := rfl
  rw [K15] at ob3 w3; unfold Sys.Obey at ob3; rw [S.disk, kb] at ob3; simp at ob3; obtain ⟨d3', _, o3, data⟩ := ob3
  have E : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have R : PRC j = 0x1330000 + 2048 * j := rfl
  have disk : v.disk = s.disk := by rw [d1, d2, d3', d3]
  have rax : kept v.mem j 0 = Sys.said v2 := by
    refine Sys.n8_congr fun i hi => ?_
    rw [show PRC j + 832 + 8 * 0 + i = PRC j + 832 + i by omega, m1 i hi, o2 (CEL + 24 + i) (by omega)]
  have data' : slice v.mem (lay j (kept s.mem j 6)) 512 = slice v2.mem BLK 512 := Sys.slice_ext fun i hi => by
    rw [o1 _ (by omega), m2 i hi]
  have frame : ∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ¬ (lay j (kept s.mem j 6) ≤ i ∧ i < lay j (kept s.mem j 6) + 512) → v.mem i = s.mem i := fun i hi ho hb => by
    have hi' := hi; unfold Sys.Fixed at hi'
    rw [o1 i (by omega), o2 i (by omega), o3 i (by omega) (by omega)]; exact k3 i (.inl hi)
  refine ⟨disk, ?_⟩
  rcases data with ⟨z, dat⟩ | ⟨z, dat⟩
  · refine .inl ⟨⟨rax.trans z, frame⟩, data'.trans (slice_list (a.full _) fun i hi => by rw [dat i hi, d3, List.getD_eq_getElem?_getD])⟩
  · refine .inr ⟨w3 (.inl rfl) (by show Sys.said v2 ≠ 0; unfold Sys.said; rw [z]; decide), ⟨rax.trans z, frame⟩, ?_⟩
    rw [data']; exact slice_list (by simp) fun i hi => by rw [dat i hi, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]; rfl
/-- the copy of the disk's answer to rax -/
theorem told_rax {t u : State} {x : List UInt8} {w : UInt64} {j : Nat} (hj : j ≤ 3) (hw : w.toNat = j)
    (ob : Sys.Obey ((1 : UInt64).toNat % 4294967296) ((Sys.cEL x + 24).toNat % 4294967296) ((Sys.pRC x w + 832).toNat % 4294967296) ((8 : UInt64).toNat % 4294967296) t u) :
    (u.disk = t.disk) ∧ (kept u.mem j 0 = Sys.said t) ∧ (∀ (i : Nat), (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → u.mem i = t.mem i) := by
  have c24 : (Sys.cEL x + 24).toNat % 4294967296 = CEL + 24 := by simp only [Sys.cEL]; decide
  rw [show (1 : UInt64).toNat % 4294967296 = 1 from rfl, c24, rax_at hj hw, show (8 : UInt64).toNat % 4294967296 = 8 from rfl] at ob
  simp [Sys.Obey] at ob; obtain ⟨d, _, o, m⟩ := ob
  refine ⟨d, Sys.n8_congr fun i hi => ?_, fun i hi => o i (by omega)⟩
  rw [show PRC j + 832 + 8 * 0 + i = PRC j + 832 + i by omega, m i hi]
/-- **a block is written** -/
theorem write_round : WriteRound := fun b s j a k0 may its => by
  have S := seen a
  have j3 := S.j3
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  have n512 : (512 : UInt64).toNat = 512 := rfl
  obtain ⟨s1, s2⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 0) S.who j3
  have p0 := s1.2 (by rw [S.r6, n512]; exact its)
  have p1 := s2 p0 (by decide)
  rw [S.r6] at p1
  obtain ⟨p2, p3⟩ := lay_in j its (by decide)
  have rg0 : rg s.next 0 = 2 := UInt64.toNat_inj.1 (S.r0.trans k0)
  have c : (spot s.next (g s.next 14) (rg s.next 6) 512 0 != 0 && Sys.may 9 s.next 848 (Sys.l8 s.next 712) (rg s.next 7) == 1) = true := by
    rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.2 p0, beq_iff_eq.2 (S.write.2 may)⟩
  generalize ep : spot s.next (g s.next 14) (rg s.next 6) 512 0 = p at c p1
  have mm' : Sys.m s.next = go s.next (g s.next 14) (cp s.next (Sys.cEL s.next + 24) (Sys.pRC s.next (g s.next 14) + 832) 8 (store s.next (rg s.next 7) (cp s.next p (Sys.bLK s.next) 512 o))) := by
    rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_pos (by decide), ep, if_pos c]; rfl
  refine go_heeds j3 S.who mm' (rcd_q (rcd_q (rcd_q q))) fun bad v l h => ?_
  unfold cp store at h
  obtain ⟨v1, _, h1, _, ob1, _⟩ := Sys.heeds_rcd h
  obtain ⟨v2, _, h2, _, ob2, w2, z2, _⟩ := Sys.heeds_rcd h1
  obtain ⟨v3, _, h3, _, ob3, _⟩ := Sys.heeds_rcd h2
  obtain ⟨k3, d3⟩ := keep v3 (Sys.log_exec h3.log)
  obtain ⟨d1, rax, o1⟩ := told_rax j3 S.who ob1.1
  have M : MEM j = 0x2000000 + 0x4000000 * j := rfl
  have E : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have R : PRC j = 0x1330000 + 2048 * j := rfl
  have cb : (Sys.bLK s.next).toNat % 4294967296 = BLK := by simp only [Sys.bLK]; decide
  have cp1 : p.toNat % 4294967296 = lay j (kept s.mem j 6) := by rw [p1]; exact Nat.mod_eq_of_lt (by omega)
  have kb : (rg s.next 7).toNat % 4294967296 + 4294967296 * ((rg s.next 7).toNat >>> 32 % 4294967296) = kept s.mem j 7 := by rw [Sys.two_words', S.r7]
  replace ob3 := ob3.1
  rw [cb, cp1, show (512 : UInt64).toNat % 4294967296 = 512 from rfl, show (1 : UInt64).toNat % 4294967296 = 1 from rfl] at ob3
  simp [Sys.Obey] at ob3; obtain ⟨d2, _, o3, m3⟩ := ob3
  have K6 : (6 : UInt64).toNat % 4294967296 = 6 := rfl
  rw [K6] at ob2 w2 z2
  obtain ⟨ob, done, _⟩ := ob2
  unfold Sys.Obey at ob; simp at ob; obtain ⟨o2, _, other⟩ := ob
  rw [S.disk] at other done
  rw [kb] at other
  rw [Sys.two_words, S.r7] at done
  have others : ∀ (e q : Nat), (e ≠ n8 s.mem (CEL + 72) % 4294967296 ∨ q ≠ kept s.mem j 7) → v.disk e q = s.disk e q := fun e q h => by
    rw [d1, other e q (by omega), d2, d3]
  have frame : ∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ¬ noByte i → v.mem i = s.mem i := fun i hi ho _ => by
    have hi' := hi; unfold Sys.Fixed at hi'
    rw [o1 i ho, o2 i (by omega), o3 i (by omega)]; exact k3 i (.inl hi)
  refine ⟨others, ?_⟩
  rcases z2 (.inr (.inl rfl)) with z | z
  · refine .inl ⟨⟨rax.trans z, frame⟩, ?_⟩
    rw [d1, done rfl z]
    refine Sys.slice_ext fun i hi => ?_
    rw [m3 i hi]; exact k3 _ (.inl (by unfold Sys.Fixed; omega))
  · exact .inr ⟨w2 (.inr rfl) (by rw [z]; decide), rax.trans z, frame⟩
/-- `sys` refuses with `-e`, or with -14 if the memory is not its own -/
theorem no_says {s : State} {j : Nat} {o : List UInt8} {p e : UInt64} {I : Prop} [Decidable I] {x : Nat} (S : Seen s j) (hp : p ≠ 0 ↔ I) (m : Sys.m s.next = answer s.next (no p e) o) (q : Quiets o) (h : After o s (Keeps Wide s))
    (hx : x = if I then (0 - e).toNat else err 14) : GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v x noByte := by
  have : (no p e).toNat = x := by
    rw [hx]; unfold no; by_cases c : I
    · rw [if_neg (by simpa using hp.2 c), if_pos c]
    · rw [if_pos (beq_iff_eq.2 (Decidable.byContradiction fun z => c (hp.1 z))), if_neg c]; rfl
  rw [← this]; exact says_goes S m q h
/-- **refused**: the rights do not give the block -/
theorem refused_round : RefusedRound := fun b s j a w => by
  have S := seen a
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  have n512 : (512 : UInt64).toNat = 512 := rfl
  rcases w with ⟨k0, not⟩ | ⟨k0, not⟩
  · obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 1) S.who S.j3
    rw [S.r6, n512] at s1
    have rg0 : rg s.next 0 = 1 := UInt64.toNat_inj.1 (S.r0.trans k0)
    have c : ¬ (spot s.next (g s.next 14) (rg s.next 6) 512 1 != 0 && Sys.may 9 s.next 720 (Sys.l8 s.next 704) (rg s.next 7) == 1) = true := fun h => by
      rw [Bool.and_eq_true] at h; exact not (S.read.1 (beq_iff_eq.1 h.2))
    refine no_says (p := spot s.next (g s.next 14) (rg s.next 6) 512 1) (e := 13) S s1 ?_ q keep ?_
    · rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_pos (by decide), if_neg c]
    · rw [k0]; rfl
  · obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 0) S.who S.j3
    rw [S.r6, n512] at s1
    have rg0 : rg s.next 0 = 2 := UInt64.toNat_inj.1 (S.r0.trans k0)
    have c : ¬ (spot s.next (g s.next 14) (rg s.next 6) 512 0 != 0 && Sys.may 9 s.next 848 (Sys.l8 s.next 712) (rg s.next 7) == 1) = true := fun h => by
      rw [Bool.and_eq_true] at h; exact not (S.write.1 (beq_iff_eq.1 h.2))
    refine no_says (p := spot s.next (g s.next 14) (rg s.next 6) 512 0) (e := 13) S s1 ?_ q keep ?_
    · rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg c]
    · rw [k0]; rfl
/-- an error, and nothing has changed -/
theorem errs {s : State} {j : Nat} {e : Nat} (h0 : 0 < e) (h1 : e < 4096) (h : GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (err e) noByte) :
    GoesOn s j fun _ v => (v.disk = s.disk) ∧ ∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ Says j s v (err e) noByte := by
  obtain ⟨p, c, m, l, k⟩ := h
  exact ⟨p, c, m, l, fun bad v lo g => ⟨(k bad v lo g).1, e, h0, h1, (k bad v lo g).2⟩⟩
/-- **anything else** -/
theorem other_round : OtherRound := fun b s j a w => by
  have S := seen a
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  have n512 : (512 : UInt64).toNat = 512 := rfl
  rcases w with ⟨k0, not⟩ | ⟨k0, not⟩ | ⟨k0, not⟩ | k5
  · obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 1) S.who S.j3
    rw [S.r6, n512] at s1
    have rg0 : rg s.next 0 = 1 := UInt64.toNat_inj.1 (S.r0.trans k0)
    have p0 : spot s.next (g s.next 14) (rg s.next 6) 512 1 = 0 := Decidable.byContradiction fun z => not (s1.1 z)
    refine errs (e := 14) (by decide) (by decide) (no_says (p := spot s.next (g s.next 14) (rg s.next 6) 512 1) (e := 13) S s1 ?_ q keep (if_neg not).symm)
    rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_pos (by decide), p0, if_neg (by simp)]
  · obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 0) S.who S.j3
    rw [S.r6, n512] at s1
    have rg0 : rg s.next 0 = 2 := UInt64.toNat_inj.1 (S.r0.trans k0)
    have p0 : spot s.next (g s.next 14) (rg s.next 6) 512 0 = 0 := Decidable.byContradiction fun z => not (s1.1 z)
    refine errs (e := 14) (by decide) (by decide) (no_says (p := spot s.next (g s.next 14) (rg s.next 6) 512 0) (e := 13) S s1 ?_ q keep (if_neg not).symm)
    rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_pos (by decide), p0, if_neg (by simp)]
  · obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 7) (n := rg s.next 6) (w := 0) S.who S.j3
    rw [S.r7, S.r6] at s1
    have rg0 : rg s.next 0 = 3 := UInt64.toNat_inj.1 (S.r0.trans k0)
    have c : ¬ (spot s.next (g s.next 14) (rg s.next 7) (rg s.next 6) 0 != 0 && decide (rg s.next 6 ≤ 4096)) = true := fun h => by
      rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, S.r6] at h; exact not ⟨s1.1 h.1, h.2⟩
    have m' : Sys.m s.next = answer s.next (no (spot s.next (g s.next 14) (rg s.next 7) (rg s.next 6) 0) 22) o := by
      rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg c]
    by_cases I : Its (0 == 1) (kept s.mem j 7) (kept s.mem j 6)
    · exact errs (e := 22) (by decide) (by decide) (no_says S s1 m' q keep (if_pos I).symm)
    · exact errs (e := 14) (by decide) (by decide) (no_says S s1 m' q keep (if_neg I).symm)
  · have ne : ∀ (v : UInt64), v.toNat ≤ 5 → ¬ (rg s.next 0 == v) = true := fun v hv h => by
      have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [S.r0] at this; omega
    have m' : Sys.m s.next = answer s.next (0 - 38) o := by
      rw [mm]; unfold asks; dsimp only
      rw [if_neg (ne 0 (by decide)), if_neg (ne 1 (by decide)), if_neg (ne 2 (by decide)), if_neg (ne 3 (by decide)), if_neg (ne 4 (by decide)), if_neg (ne 5 (by decide))]
    exact errs (e := 38) (by decide) (by decide) (says_goes S m' q keep)
/-- **a text is printed** -/
theorem print_round : PrintRound := fun b s j a k0 its small => by
  have S := seen a
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  obtain ⟨s1, _⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 7) (n := rg s.next 6) (w := 0) S.who S.j3
  rw [S.r7, S.r6] at s1
  have rg0 : rg s.next 0 = 3 := UInt64.toNat_inj.1 (S.r0.trans k0)
  have c : (spot s.next (g s.next 14) (rg s.next 7) (rg s.next 6) 0 != 0 && decide (rg s.next 6 ≤ 4096)) = true := by
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, S.r6]; exact ⟨s1.2 its, small⟩
  generalize ep : spot s.next (g s.next 14) (rg s.next 7) (rg s.next 6) 0 = p at c
  have m' : Sys.m s.next = answer s.next 0 (raw s.next p (rg s.next 6) 7 o) := by
    rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), ep, if_pos c]
  have E : CEL = 0x1200000 := rfl
  have W : ∀ (i : Nat), Wide i → 0x1200038 ≤ i := fun i h => by unfold Wide Sys.Fixed at h; omega
  have keep' : After (raw s.next p (rg s.next 6) 7 o) s (Keeps Wide s) := by
    unfold raw
    refine r8_k (run_k (cp_k (pk_k keep fun i h => .inr ?_) fun i h => .inr ?_) fun i h => by have := W i h; unfold Wide Sys.Fixed at h; omega)
    · have := W i h; simp only [UInt64.reduceToNat]; omega
    · have := W i h; have := S.r6; simp only [UInt64.reduceToNat]; omega
  exact says_goes S m' (rcd_q (rcd_q (rcd_q (rcd_q q)))) keep'
/-- **a flush** -/
theorem flush_round : FlushRound := fun b s j a k0 => by
  have S := seen a
  have j3 := S.j3
  obtain ⟨o, mm, q, keep⟩ := asks_at a
  have rg0 : rg s.next 0 = 5 := UInt64.toNat_inj.1 (S.r0.trans k0)
  have m0 : Sys.m s.next = (if (Sys.l8 s.next 712 == 0) = true then answer s.next (0 - 13) o else told s.next (rcd s.next 14 (g s.next 9) 0 0 o)) := by
    rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  by_cases none : (table s.mem (ROW j)).write = []
  · rw [if_pos (beq_iff_eq.2 (S.writes.2 none))] at m0
    obtain ⟨p, c, e, l, k⟩ := says_goes S m0 q keep
    refine ⟨p, c, e, l, fun bad v lo g => ⟨(k bad v lo g).1, ?_⟩⟩
    rw [if_pos none]; exact (k bad v lo g).2
  · rw [if_neg (fun h => none (S.writes.1 (beq_iff_eq.1 h)))] at m0
    refine go_heeds j3 S.who m0 (rcd_q (rcd_q q)) fun bad v l h => ?_
    unfold cp at h
    obtain ⟨v1, _, h1, _, ob1, _⟩ := Sys.heeds_rcd h
    obtain ⟨v2, _, h2, _, ob2, _, z2, _⟩ := Sys.heeds_rcd h1
    obtain ⟨k2, d2⟩ := keep v2 (Sys.log_exec h2.log)
    obtain ⟨d1, rax, o1⟩ := told_rax j3 S.who ob1.1
    have K14 : (14 : UInt64).toNat % 4294967296 = 14 := rfl
    rw [K14] at ob2 z2; replace ob2 := ob2.1; simp [Sys.Obey] at ob2; obtain ⟨d, _, o2⟩ := ob2
    have E : CEL = 0x1200000 := rfl
    have frame : ∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ¬ noByte i → v.mem i = s.mem i := fun i hi ho _ => by
      have hi' := hi; unfold Sys.Fixed at hi'
      rw [o1 i ho, o2 i (by omega)]; exact k2 i (.inl hi)
    refine ⟨by rw [d1, d, d2], ?_⟩
    rw [if_neg none]
    rcases z2 (.inr (.inr rfl)) with z | z
    · exact .inl ⟨rax.trans z, frame⟩
    · exact .inr ⟨rax.trans z, frame⟩
/-- **the fourteen statements** -/
theorem rounds : Rounds := ⟨read_round, write_round, refused_round, other_round, print_round, flush_round, start_rounds, not_started, ended_round, on_round, look_round, wait_round, over_round, prompt_round⟩
end Deal
