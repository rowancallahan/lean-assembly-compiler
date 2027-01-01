-- SPDX-License-Identifier: GPL-2.0-only
import Starts
import Begun
import Given
/-! # The second look at the disk does not stop the machine
Two rounds after Enter (state 6) `sys` looks whether the disk is still ours, and stops the machine if it is not: blocks 0 and 1 have just been read again. Here: as long as nobody puts in another disk, it goes on. For in our model only `sys` writes to the disk, and never to blocks 0 and 1 (`limits` in sys.lean takes only limits that lie behind partition 1). -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
section
variable {E : Mem → Prop} {L : Rights} {Z : Prop} {D : Nat → Nat → List UInt8} {d : Nat} {s : State}
/-- **the round behind the words**: what the next one sees of block 1, which has just been read, and of the limits in our memory -/
theorem line_seen (G : Good E Z L D d s) (f : n8 s.mem (CEL + 32) = 4) (w0 : 0 < n8 s.mem (CEL + 8)) (w2 : n8 s.mem (CEL + 8) ≤ 256) :
    After (m s.next) s (fun t => (∀ (i : Nat), i < 512 → look t.next (1280 + i) = (s.disk (d % 4294967296) 1).getD i 0) ∧ (∀ (i : Nat), i < 272 → look t.next (1792 + i) = s.mem (LIM + i))) := by
  have c1 : (g s.next 1).toNat = n8 s.mem (CEL + 8) := cell G 1 (by decide)
  have c9 : (g s.next 9).toNat = d := (cell G 9 (by decide)).trans G.inv.ours
  rw [m_4 ((cell G 4 (by decide)).trans f)]; unfold line
  have b1 : ¬ (g s.next 1 == 0 || 256 < g s.next 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, c1, UInt64.reduceToNat]
    rintro (h | h)
    · rw [h] at c1; have : (0 : UInt64).toNat = 0 := rfl; omega
    · omega
  rw [if_neg b1]; generalize s.next = x at *; generalize g x 1 = n at *
  have e2 : CEL = 18874368 := rfl
  have e4 : BLK = 20054016 := rfl
  have e5 : LIM = 20152592 := rfl
  have nm : n.toNat % 4294967296 = n.toNat := by omega
  let W : Mem → Prop := fun m => ∀ (i : Nat), i < 272 → m (20152592 + i) = s.mem (20152592 + i)
  let V1 : Mem → Prop := fun m => (W m) ∧ (∀ (i : Nat), i < 512 → m (20054016 + i) = (s.disk (d % 4294967296) 1).getD i 0)
  let V2 : Mem → Prop := fun m => (W m) ∧ (∀ (i : Nat), i < 512 → m (20054528 + i) = (s.disk (d % 4294967296) 1).getD i 0)
  let V3 : Mem → Prop := fun m => (∀ (i : Nat), i < 272 → m (20055040 + i) = s.mem (20152592 + i)) ∧ (∀ (i : Nat), i < 512 → m (20054528 + i) = (s.disk (d % 4294967296) 1).getD i 0)
  have keep : ∀ (a l : Nat) (m m' : Mem), (a + l ≤ 20152592 ∨ 20152864 ≤ a) → W m → (∀ (i : Nat), (i < a ∨ a + l ≤ i) → m' i = m i) → W m' := fun a l m m' o q h i hi => (h _ (by omega)).trans (q i hi)
  have h0 : After [] s (fun t => W t.mem) := after_nil fun _ _ => rfl
  have h1 := zer_st (x := x) (a := wRD x) (n := 256) (Q := W) (R := W) h0 (by decide) fun m m' q h _ => by
    simp only [wRD, UInt64.reduceToNat, Nat.reduceMod] at h; exact keep _ _ m m' (by decide) q h
  have h2 := zer_st (x := x) (a := nEW x) (n := 272) (Q := W) (R := W) h1 (by decide) fun m m' q h _ => by
    simp only [nEW, UInt64.reduceToNat, Nat.reduceMod] at h; exact keep _ _ m m' (by decide) q h
  have h3 := cp_st (x := x) (a := oUT x) (b := wRD x) (n := n) (Q := W) (R := W) h2 fun m m' q h _ => by
    rw [nm] at h; simp only [wRD, UInt64.reduceToNat, Nat.reduceMod] at h; exact keep _ _ m m' (by omega) q h
  have h4 := pk_st (x := x) (a := cEL x + 8 * 13) (v := n - 1) (Q := W) (R := W) h3 fun m m' q h _ => by
    have ea : (cEL x + 8 * 13).toNat % 4294967296 = 18874472 := by simp only [cEL]; decide
    rw [ea] at h; exact keep _ _ m m' (by decide) q h
  have hd : After (ce x 13 (n - 1) (cp x (oUT x) (wRD x) n (zer x (nEW x) 272 (zer x (wRD x) 256 [])))) s (fun t => t.disk = s.disk) :=
    disk_st (disk_st (disk_st (disk_st (after_nil rfl) (by decide)) (by decide)) (by decide)) (by decide)
  have k1 := load_st (x := x) (b := 1) (Q := W) (R := V1) (fun t ht => ⟨h4 t ht, hd t ht⟩) fun m m' q h g => by
    rw [c9, e4] at g; rw [e4] at h; exact ⟨keep _ _ m m' (by decide) q h, g⟩
  have k2 := cp_st (x := x) (a := bLK x) (b := bLK x + 512) (n := 512) (Q := V1) (R := V2) k1 fun m m' q h g => by
    simp only [bLK, UInt64.reduceToNat, UInt64.reduceAdd, Nat.reduceMod] at h g; exact ⟨keep _ _ m m' (by decide) q.1 h, fun i hi => (g i hi).trans (q.2 i hi)⟩
  have k3 := cp_st (x := x) (a := lIM x) (b := bLK x + 1024) (n := 272) (Q := V2) (R := V3) k2 fun m m' q h g => by
    simp only [bLK, lIM, UInt64.reduceToNat, UInt64.reduceAdd, Nat.reduceMod] at h g; exact ⟨fun i hi => (g i hi).trans (q.1 i hi), fun i hi => (h _ (by omega)).trans (q.2 i hi)⟩
  have hd' : After (cp x (lIM x) (bLK x + 1024) 272 (cp x (bLK x) (bLK x + 512) 512 (load x 1 (ce x 13 (n - 1) (cp x (oUT x) (wRD x) n (zer x (nEW x) 272 (zer x (wRD x) 256 []))))))) s (fun t => t.disk = s.disk) :=
    disk_st (disk_st (disk_st hd (by decide)) (by decide)) (by decide)
  have h5 := load_st (x := x) (b := 0) (Q := V3) (R := V3) (fun t ht => ⟨k3 t ht, hd' t ht⟩) fun m m' q h _ => by
    rw [e4] at h; exact ⟨fun i hi => (h _ (by omega)).trans (q.1 i hi), fun i hi => (h _ (by omega)).trans (q.2 i hi)⟩
  refine after_mono (nxt_st (f := 6) (a := wRD x) (n := 1552) (Q := V3) (by decide) (.inr (by simp only [wRD]; decide)) h5) fun t h => ?_
  obtain ⟨m, ⟨q1, q2⟩, v, k, nx, g⟩ := h; simp only [wRD, UInt64.reduceToNat, Nat.reduceAdd] at v k nx g
  have lk : ∀ (i : Nat), i < 2064 → look t.next i = t.mem i := fun i hi => by rw [nx]; exact slice_look _ _ _ hi
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [lk _ (by omega), show 1280 + i = 512 + (768 + i) by omega, g (768 + i) (by omega), show 20053760 + (768 + i) = 20054528 + i by omega]; exact q2 i hi
  · rw [lk _ (by omega), show 1792 + i = 512 + (1280 + i) by omega, g (1280 + i) (by omega), show 20053760 + (1280 + i) = 20055040 + i by omega]; exact q1 i hi
end
/-- a block that stands in the input from `a` on, as numbers -/
theorem seen_8 {x : List UInt8} {b : List UInt8} {p : UInt64} {a k : Nat} (h : ∀ (i : Nat), i < 512 → look x (a + i) = b.getD i 0) (e : p.toNat = a + k) (hk : k + 8 ≤ 512) (ha : a ≤ 4096) : (l8 x p).toNat = n8 (look b) k := by
  rw [l8_look _ _ (by omega), e]; exact n8_congr fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega)
theorem seen_4 {x : List UInt8} {b : List UInt8} {p : UInt64} {a k : Nat} (h : ∀ (i : Nat), i < 512 → look x (a + i) = b.getD i 0) (e : p.toNat = a + k) (hk : k + 4 ≤ 512) (ha : a ≤ 4096) : (l4 x p).toNat = p32 b k := by
  rw [l4_look _ _ (by omega), e]; unfold p32
  have q : ∀ (j : Nat), j < 4 → x.getD (a + k + j) 0 = b.getD (k + j) 0 := fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega)
  have q0 := q 0 (by decide); have q1 := q 1 (by decide); have q2 := q 2 (by decide); have q3 := q 3 (by decide)
  rw [Nat.add_zero, Nat.add_zero] at q0; rw [q0, q1, q2, q3]
/-- once a disk is ours, its blocks 0 and 1 are as they were at the start, block 0 is one of ours, and the limits in our memory are those of block 1, byte by byte -/
theorem low_blocks {b s : State} (B : Start b) (r : Rounds b s) (f : ¬ starting (phase s)) : ∃ (d : Nat) (L : Rights), (Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d s) ∧ (Ours (b.disk (d % 4294967296) 0)) ∧
    (∀ (q : Nat), q < 2 → s.disk (d % 4294967296) q = b.disk (d % 4294967296) q) ∧ (d < 600) := by
  unfold phase at f
  cases always r B with
  | begins G e => exact absurd (by rw [e]; unfold starting; decide) f
  | first d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | tables d i _ G e => exact absurd (by rw [e]; unfold starting; decide) f
  | gates d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | search d G e => exact absurd (by rcases e with e | e <;> rw [e] <;> unfold starting <;> decide) f
  | mark d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | limits d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | runs d L G o l w _ few =>
    refine ⟨d, L, G, o, fun q hq => G.inv.disk _ _ (.inr fun h => ?_), few⟩
    have := w q h; have := o.2.2; unfold behind at *; omega
/-- **the second look finds what was there at the start**: two rounds after Enter `sys` does not stop the machine. Nobody else writes to the disk or puts in another one: in this model only `sys` changes a disk -/
theorem again_goes {b s t u : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (r1 : Round s t) (r2 : Round t u) :
    m u.next = rights 17 u.next 512 0 0 [] := by
  obtain ⟨_, _, _, _, _, f6, _, _, _, _, short, _, _, seen0, du⟩ := line_there B r f key n0 n2 z r1 r2
  obtain ⟨d, L, G, o, low, few⟩ := low_blocks B r (by rw [f]; unfold starting; decide)
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  have Gt := run_stage hE G t r1; have Gu := run_stage hE Gt u r2
  obtain ⟨pt, sp⟩ := enter_round G f key n0 n2 t r1
  have ll : (lineOf s).length = n8 s.mem (CEL + 96) := by simp [lineOf, slice]
  have wl : n8 t.mem (CEL + 8) = (joined (Sandbox.words (lineOf s) [])).length + 1 := by rw [sp.1, words_ok (lineOf s) (by omega)]; simp
  have w1 : 0 < n8 t.mem (CEL + 8) := by omega
  have w2 : n8 t.mem (CEL + 8) ≤ 256 := by omega
  obtain ⟨one, lims⟩ := line_seen Gt pt w1 w2 u r2
  have dt : ∀ (e q : Nat), t.disk e q = s.disk e q := quiet G (by rw [f]; decide) r1
  rw [G.inv.ours] at seen0; rw [low 0 (by decide)] at seen0; rw [dt, low 1 (by decide)] at one
  obtain ⟨more, _, _, k1, k2, raw⟩ := Gt.inv.more
  have c23 : (g u.next 23).toNat = behind (b.disk (d % 4294967296) 0) := by
    refine (cell Gu 23 (by decide)).trans ((Gu.inv.more.1.2.2.resolve_left fun e => ?_).1)
    omega
  have q1 : l8 u.next 768 = 0x20584F42444E4153 := UInt64.toNat_inj.1 ((seen_8 (k := 0) seen0 rfl (by decide) (by decide)).trans o.1)
  have q2 : l4 u.next 776 = 0x4B534944 := UInt64.toNat_inj.1 ((seen_4 (k := 8) seen0 rfl (by decide) (by decide)).trans o.2.1)
  have q3 : l4 u.next 1222 + l4 u.next 1226 = g u.next 23 := UInt64.toNat_inj.1 (by
    have a := p32_lt (b.disk (d % 4294967296) 0) 454; have a' := p32_lt (b.disk (d % 4294967296) 0) 458
    rw [UInt64.toNat_add, seen_4 (k := 454) seen0 rfl (by decide) (by decide), seen_4 (k := 458) seen0 rfl (by decide) (by decide), c23]; unfold behind; omega)
  have q4 : l8 u.next 1280 = 0x20584F42444E4153 := UInt64.toNat_inj.1 ((seen_8 (k := 0) one rfl (by decide) (by decide)).trans k1)
  have q5 : l8 u.next 1288 = 0x5354494D494C := UInt64.toNat_inj.1 ((seen_8 (k := 8) one rfl (by decide) (by decide)).trans k2)
  have q6 : alike 34 u.next 1296 1792 = 1 := alike_yes _ _ _ _ fun i hi => by
    have a : ∀ (p : UInt64), p.toNat ≤ 1792 → (p + 8 * UInt64.ofNat i).toNat = p.toNat + 8 * i := fun p hp => by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
    have a1 := a 1296 (by decide); have a2 := a 1792 (by decide); simp only [UInt64.reduceToNat] at a1 a2
    refine UInt64.toNat_inj.1 ?_; rw [l8_look _ _ (by omega), l8_look _ _ (by omega), a1, a2]
    refine n8_congr fun j hj => ?_
    rw [show 1296 + 8 * i + j = 1280 + (16 + (8 * i + j)) by omega, one _ (by omega), show 1792 + 8 * i + j = 1792 + (8 * i + j) by omega, lims _ (by omega), raw _ (by omega)]; rfl
  rw [m_6' f6]; unfold again; exact if_pos (by rw [q1, q2, q3, q4, q5, q6]; simp)
end Sys
