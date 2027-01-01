-- SPDX-License-Identifier: GPL-2.0-only
import Began
/-! # The first part of the base, on: the disks, and the head of the loop -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal low)
variable [P : Progs] [B : Boots] [A : Answers] {T : List Ins → Cpu → Prop} {m0 : Mem}
def L6 : List (Nat × UInt64) := [(2402287640, B.add + 2382364672), (2402287632, B.boss)] ++ L5
def L7 : List (Nat × UInt64) := [(2402287616, UInt64.ofNat B.devs), (2159018120, UInt64.ofNat B.devs)] ++ L6
macro "lists'" : tactic => `(tactic| simp only [L7, L6, L0, L1, L2, L3, L4, L5, List.cons_append, List.nil_append])
macro "known'" h:term : tactic => `(tactic| exact Olds.at' $h (by lists'; simp only [List.mem_cons, true_or, or_true]))
macro "speaks'" h:term : tactic => `(tactic| exact Olds.speaks $h (by lists'; simp only [List.mem_cons, true_or, or_true]) (by lists'; simp only [List.mem_cons, true_or, or_true]) (by lists'; simp only [List.mem_cons, true_or, or_true]) (by lists'; simp only [List.mem_cons, true_or, or_true]))
macro "away'" : tactic => `(tactic| (lists'; simp))
theorem b125 {c : Cpu} (sy : A.says 124 c) (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L6 → Begins T (behind 125) c') : Begins T (behind 124) c := by
  have bo : ld8 c.mem 2159018096 = B.boss := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  rcases Classical.em (c.reg 0 = 0) with z | z
  · refine .now (stop 124 c ⟨.inr (.inl ⟨.inr rfl, z⟩), sy, ?_⟩); rw [open_124]; apply does; unfold first_124; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks h⟩⟩
  refine .code (U := fun l c2 => (l = behind 125) ∧ (Old m0 c2.mem L6)) ?_ ?_
  · · rw [open_124]; apply does; unfold first_124; walk [z, bo, ad]
      refine ⟨by decide +kernel, move_ok (L := 125) 64 (Code.RING + 0x3F00) (Code.W + 0x1370000) rfl (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun c1 _ m1 => .now ⟨rfl, ?_⟩⟩
      have o1 := h.off (x := 2402287624) (n := 8) (m' := write c.mem 2402287624 (word (c.reg 0 - ld8 c.mem 2159018136))) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by free) (by away)
      have o2 := (o1.put 2402287632 B.boss (by free) (by away)).put 2402287640 (B.add + 2382364672) (by free) (by away)
      exact o2.off (x := 2402746368) (n := 64) (fun a ha => by rw [m1]; dsimp only; nums; exact write_off _ _ _ _ (by rw [slice_len]; omega)) (by free) (by away)
  · rintro l c2 ⟨rfl, o⟩; exact next c2 o
theorem b105 {c : Cpu} (name : slice m0 Code.BLOCKS 16 = BLOCK_GUID) (h : Old m0 c.mem L6) (next : ∀ (c' : Cpu), Old m0 c'.mem L6 → (c'.reg 0 = 0 → (B.devs < 18446744073709551616) ∧ (ld8 c'.mem 2159018120 = UInt64.ofNat B.devs) ∧ (ld8 c'.mem 2159018128 = B.list)) → A.says 105 c' → Begins T (behind 105) c') : Begins T (behind 125) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known' h
  have ad : ld8 c.mem 2159018000 = B.add := by known' h
  have fn : ld8 c.mem 2159022392 = B.fn 312 := by known' h
  refine to_call (m0 := m0) 105 (by decide +kernel) L6 (fun c => (c.reg 0 = B.fn 312) ∧ (c.reg 1 = 2) ∧ (c.reg 2 = UInt64.ofNat Code.BLOCKS + B.add) ∧ (slice c.mem Code.BLOCKS 16 = BLOCK_GUID) ∧ (c.reg 8 = 0) ∧ (c.reg 9 = UInt64.ofNat (Code.V + 136) + B.add) ∧ (c.reg 10 = UInt64.ofNat (Code.V + 144) + B.add))
    (fun _ q => .devs q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_125]; apply does; unfold first_125 Code.real; walk [gt, ad, fn]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, (slice_congr fun i h1 h2 => h.low i (by unfold Code.BLOCKS Code.START at h2; nums; omega)).trans name, rfl, rfl, rfl⟩, h⟩
  · obtain ⟨m3, e⟩ := R.devs q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
    exact next c3 (o.off (x := 2159018120) (n := 16) (fun a ha => m3 a (by nums; omega)) (by free) (by away')) e sy
theorem b106 {c : Cpu} (sy : A.says 105 c) (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (h : Old m0 c.mem L6) (k : c.reg 0 = 0 → (B.devs < 18446744073709551616) ∧ (ld8 c.mem 2159018120 = UInt64.ofNat B.devs) ∧ (ld8 c.mem 2159018128 = B.list))
    (next : ∀ (c' : Cpu), B.devs ≤ 600 → Old m0 c'.mem L7 → (∀ (k : Nat), k < B.devs → ld8 c'.mem (2159083520 + 8 * k) = B.w8 (B.list + UInt64.ofNat (8 * k))) → Begins T (behind 106) c') : Begins T (behind 105) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known' h
  have ad : ld8 c.mem 2159018000 = B.add := by known' h
  have cp : ld8 c.mem 2159018032 = B.copy := by known' h
  rcases Classical.em (c.reg 0 = 0) with z | z
  rotate_left
  · refine .now (stop 105 c ⟨.inl ⟨.inr (.inr (.inl rfl)), z⟩, sy, ?_⟩); rw [open_105]; apply does; unfold first_105 Code.real; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks' h⟩⟩
  obtain ⟨k0, k1, k2⟩ := k z
  rcases Classical.em (601 ≤ UInt64.ofNat B.devs) with lt | lt
  · refine .now (stop 105 c ⟨.inr (.inr ⟨rfl, by have := UInt64.le_iff_toNat_le.1 lt; rw [UInt64.toNat_ofNat'] at this; simp only [UInt64.reduceToNat] at this; omega⟩), sy, ?_⟩)
    rw [open_105]; apply does; unfold first_105 Code.real; walk [z, gt, ad, cp, k1, k2, lt]; have h1 := h.put 2402287616 (UInt64.ofNat B.devs) (by free) (by away'); exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks' h1⟩⟩
  refine to_call (m0 := m0) 106 (by decide +kernel) L7 (fun c => (B.devs ≤ 600) ∧ (Looks 2159083520 (8 * B.devs) B.list c)) (fun c q => Looks.wants (.inr (.inr (.inr (.inr (.inl rfl))))) (by have := q.1; have dv : Code.DEV = 2159149056 := rfl; unfold Shelf; nums; rw [dv]; omega) c q.2) ?_ fun c2 c3 q o R sy => ?_
  · have le : B.devs ≤ 600 := by have := mt UInt64.le_iff_toNat_le.2 lt; rw [UInt64.toNat_ofNat'] at this; simp only [UInt64.reduceToNat] at this; omega
    rw [open_105]; apply does; unfold first_105 Code.real; walk [z, gt, ad, cp, k1, k2, lt]
    have e : UInt64.ofNat B.devs <<< 3 = UInt64.ofNat (8 * B.devs) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega)
    exact .now ⟨rfl, rfl, rfl, ⟨le, rfl, rfl, e, rfl⟩, (h.also k1).put _ _ (by free) (by away')⟩
  · have le := q.1
    have e := q.2.gives (.inr (.inr (.inr (.inr (.inl rfl))))) (by have dv : Code.DEV = 2159149056 := rfl; unfold Shelf; nums; rw [dv]; omega) R
    exact next c3 le (o.copied e (by unfold Free; nums; omega) (by lists'; simp; omega)) fun k hk => ld_of e (8 * k) (by omega)
/-! ## The loop over the disks -/
/-- in the round for disk `i`: the disks before `j` are written down -/
structure Loop (m0 m : Mem) (i j : Nat) : Prop where
  old : Olds B.devs m0 m L7
  now : ld8 m 2159018136 = UInt64.ofNat i
  few : B.devs ≤ 600
  names : ∀ (k : Nat), k < B.devs → ld8 m (2159083520 + 8 * k) = B.w8 (B.list + UInt64.ofNat (8 * k))
  dev : ∀ (k : Nat), k < j → (ld8 m (2159149056 + 64 * k) = B.block k) ∧ (ld8 m (2159149056 + 64 * k + 8) = B.w8 (B.media k) <<< 32 >>> 32) ∧ (ld8 m (2159149056 + 64 * k + 16) = B.w8 (B.block k + 24)) ∧ (ld8 m (2159149056 + 64 * k + 24) = B.w8 (B.block k + 32)) ∧ (ld8 m (2159149056 + 64 * k + 40) = B.w8 (B.media k))
  /-- and what `sys` gets about each: the number of the medium and the four facts, the size of a block, the last block; then 0, or that the disk is in the old IDE mode, if the firmware had an answer there; and two numbers that only newer firmware has -/
  told : ∀ (k : Nat), k < j → (ld8 m (2402287648 + 48 * k) = B.w8 (B.media k)) ∧ (ld8 m (2402287648 + 48 * k + 8) = B.w8 (B.media k + UInt64.ofNat 8)) ∧ (ld8 m (2402287648 + 48 * k + 16) = B.w8 (B.media k + UInt64.ofNat 24)) ∧
    ((ld8 m (2402287648 + 48 * k + 24) = 0) ∨ (∃ (c : Cpu), (A.says 128 c) ∧ (c.reg 0 = 0))) ∧ (B.w8 (B.block k) < 0x20001 → (ld8 m (2402287648 + 48 * k + 32) = 0) ∧ (ld8 m (2402287648 + 48 * k + 40) = 0))
  most : j ≤ B.devs
  still : ∀ (a : Nat), 48 * j ≤ a → a < 48 * B.devs → m (2402287648 + a) = 0
theorem Loop.off {m m' : Mem} {i j : Nat} (h : Loop m0 m i j) {x n : Nat} (e : ∀ (a : Nat), (a < x ∨ x + n ≤ a) → m' a = m a) (f : Free 0 x n) (w : ∀ q ∈ L7, q.1 + 8 ≤ x ∨ x + n ≤ q.1)
    (g1 : x + n ≤ 2159018136 ∨ 2159018144 ≤ x) (g2 : x + n ≤ 2159083520 ∨ 2159083520 + 8 * B.devs ≤ x) (g3 : x + n ≤ 2159149056 ∨ 2159149056 + 64 * j ≤ x) : Loop m0 m' i j := by
  have g4 : x + n ≤ 2402287648 ∨ 2402746368 ≤ x := by unfold Free at f; nums at f; omega
  have few := h.few
  refine ⟨h.old.off e (by unfold Free at f ⊢; nums at f ⊢; omega) w, ?_, h.few, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, h.most, fun a h1 h2 => (e _ (by have := h.most; omega)).trans (h.still a h1 h2)⟩
  · rw [← h.now]; exact ld_congr fun a h1 h2 => e a (by omega)
  · rw [← h.names k hk]; exact ld_congr fun a h1 h2 => e a (by omega)
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.dev k hk
    exact ⟨(ld_congr fun a h1 h2 => e a (by omega)).trans d1, (ld_congr fun a h1 h2 => e a (by omega)).trans d2, (ld_congr fun a h1 h2 => e a (by omega)).trans d3, (ld_congr fun a h1 h2 => e a (by omega)).trans d4, (ld_congr fun a h1 h2 => e a (by omega)).trans d5⟩
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.told k hk; have l := h.most
    have y : ∀ (z : Nat), z ≤ 40 → ld8 m' (2402287648 + 48 * k + z) = ld8 m (2402287648 + 48 * k + z) := fun z hz => ld_congr fun a h1 h2 => e a (by omega)
    exact ⟨(y 0 (by decide)).trans d1, (y 8 (by decide)).trans d2, (y 16 (by decide)).trans d3, d4.imp (fun d => (y 24 (by decide)).trans d) id, fun z => ⟨(y 32 (by decide)).trans (d5 z).1, (y 40 (by decide)).trans (d5 z).2⟩⟩
theorem Loop.copied {m m' : Mem} {i j a n : Nat} {p : UInt64} (h : Loop m0 m i j) (e : m' = write m a (B.rd p n)) (f : Free 0 a n) (w : ∀ q ∈ L7, q.1 + 8 ≤ a ∨ a + n ≤ q.1) (g1 : a + n ≤ 2159018136 ∨ 2159018144 ≤ a) (g2 : a + n ≤ 2159083520 ∨ 2159083520 + 8 * B.devs ≤ a) (g3 : a + n ≤ 2159149056 ∨ 2159149056 + 64 * j ≤ a) : Loop m0 m' i j :=
  h.off (fun x hx => by rw [e]; exact write_off _ _ _ _ (by rw [rd_len]; omega)) f w g1 g2 g3
theorem b107 {c : Cpu} (few : B.devs ≤ 600) (h : Old m0 c.mem L7) (n : ∀ (k : Nat), k < B.devs → ld8 c.mem (2159083520 + 8 * k) = B.w8 (B.list + UInt64.ofNat (8 * k))) (next : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem 0 0 → Begins T (behind 107) c') : Begins T (behind 106) c := by
  refine .code (U := fun l c2 => (l = behind 107) ∧ (c2.reg 11 = 2159017984) ∧ (Loop m0 c2.mem 0 0)) ?_ (by rintro l c2 ⟨rfl, g, o⟩; exact next c2 g o)
  rw [open_106]; apply does; unfold first_106; walk []
  have o := h.off (x := 2159018136) (n := 8) (m' := write c.mem 2159018136 (word 0)) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by free) (by away')
  exact .now ⟨rfl, rfl, ⟨o.low, fun i hi no => o.zero i hi (by unfold Said at no ⊢; omega), o.num⟩, ld_same _ _ _, few,
    fun k hk => (ld_congr fun a h1 h2 => write_off _ _ _ _ (by rw [word_len]; omega)).trans (n k hk), fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega), Nat.zero_le _, fun a _ ha => by have z := o.zero (0x1300020 + a) (by omega) (by unfold Said; omega); nums at z; rw [← z]; exact congrArg _ (by omega)⟩
theorem small64 {n : Nat} (h : n < 18446744073709551616) : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega
/-- the head of this loop: no disk is left, or the firmware is asked what disk `i` can do -/
theorem b108 {c : Cpu} {i : Nat} (name : slice m0 Code.BLOCKS 16 = BLOCK_GUID) (g11 : c.reg 11 = 2159017984) (h : Loop m0 c.mem i i) (hi : i ≤ B.devs) (last : ∀ (c' : Cpu), i = B.devs → c'.reg 11 = 2159017984 → Loop m0 c'.mem i i → Begins T (behind 110) c')
    (next : ∀ (c' : Cpu), i < B.devs → Loop m0 c'.mem i i → (c'.reg 0 = 0 → ld8 c'.mem 2159018144 = B.block i) → A.says 108 c' → Begins T (behind 108) c') : Begins T (behind 107) c := by
  have o := h.old; have few := h.few; have now := h.now
  have gt : ld8 c.mem 2159018016 = B.gate := by known' o
  have ad : ld8 c.mem 2159018000 = B.add := by known' o
  have fn : ld8 c.mem 2159022232 = B.fn 152 := by known' o
  have dv : ld8 c.mem 2159018120 = UInt64.ofNat B.devs := by known' o
  have cm : (UInt64.ofNat B.devs ≤ UInt64.ofNat i) = (B.devs ≤ i) := by rw [UInt64.le_iff_toNat_le, small64 (by omega), small64 (by omega)]
  by_cases lt : B.devs ≤ i
  · refine .code (U := fun l c2 => (l = behind 110) ∧ (c2.reg 11 = 2159017984) ∧ (Loop m0 c2.mem i i)) ?_ (by rintro l c2 ⟨rfl, g, o⟩; exact last c2 (by omega) g o)
    rw [open_107]; apply does; unfold first_107 Code.real; walk [g11, now, dv, cm, lt]; exact ⟨by decide +kernel, .now ⟨rfl, g11, h⟩⟩
  have e8 : ((2159083520 : UInt64) + UInt64.ofNat i <<< 3).toNat = 2159083520 + 8 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, small64 (by omega)]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  have nm := h.names i (by omega)
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 108 :: behind 108)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place 108) ∧ (c2.reg 0 = B.fn 152) ∧ (c2.reg 1 = B.w8 (B.list + UInt64.ofNat (8 * i))) ∧ (c2.reg 2 = UInt64.ofNat Code.BLOCKS + B.add) ∧ (c2.reg 8 = UInt64.ofNat (Code.V + 160) + B.add) ∧ (c2.mem = c.mem)) ?_ ?_
  · rw [open_107]; apply does; unfold first_107 Code.real
    have nh : Code.HANDLES = 2159083520 := rfl
    rw [nh]; generalize hz : (2159083520 : UInt64) + UInt64.ofNat i <<< 3 = z at e8
    walk [g11, now, dv, cm, lt, hz, e8, nm, gt, ad, fn]
    exact ⟨fun _ => .now ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
  · rintro l c2 ⟨rfl, g, g', q0, q1, q2, q8, m2⟩
    have nam : slice c2.mem Code.BLOCKS 16 = BLOCK_GUID := by rw [m2]; exact (slice_congr fun i h1 h2 => o.low i (by unfold Code.BLOCKS Code.START at h2; nums; omega)).trans name
    refine .call g g' (by decide +kernel) (.open' i (by omega) q0 q1 q2 nam q8) fun c3 R sy => ?_
    obtain ⟨m3, e⟩ := R.open' i (by omega) q0 q1 q2 nam q8; rw [m2] at m3
    exact next c3 (by omega) (h.off (x := 2159018144) (n := 8) (fun a ha => m3 a (by nums; omega)) (by free) (by away') (by omega) (by omega) (by omega)) e sy
/-- what the firmware has said about disk `i`, in the place for copies -/
structure Heard (m : Mem) (i : Nat) : Prop where
  this : ld8 m 2159018144 = B.block i
  rev : ld8 m 2159026688 = B.w8 (B.block i)
  media : ld8 m 2159026696 = B.media i
  read : ld8 m 2159026712 = B.w8 (B.block i + 24)
  write : ld8 m 2159026720 = B.w8 (B.block i + 32)
theorem b109 {c : Cpu} {i : Nat} (sy : A.says 108 c) (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (hi : i < B.devs) (h : Loop m0 c.mem i i) (th : c.reg 0 = 0 → ld8 c.mem 2159018144 = B.block i) (next : ∀ (c' : Cpu), Loop m0 c'.mem i i → Heard c'.mem i → Begins T (behind 109) c') : Begins T (behind 108) c := by
  have o := h.old; have few := h.few
  have gt : ld8 c.mem 2159018016 = B.gate := by known' o
  have ad : ld8 c.mem 2159018000 = B.add := by known' o
  have cp : ld8 c.mem 2159018032 = B.copy := by known' o
  have f : B.Fixed (B.block i) 48 := .inr (.inr (.inr (.inr (.inr ⟨i, hi, .inl rfl⟩))))
  have s : Shelf 2159026688 48 := by unfold Shelf; decide
  rcases Classical.em (c.reg 0 = 0) with z | z
  rotate_left
  · refine .now (stop 108 c ⟨.inl ⟨.inr (.inr (.inr rfl)), z⟩, sy, ?_⟩); rw [open_108]; apply does; unfold first_108 Code.real; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks' o⟩⟩
  refine .code (U := fun l c2 => ((l = .jr 14 :: (.lab 109 :: behind 109)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place 109) ∧ (Looks 2159026688 48 (B.block i) c2) ∧ (c2.mem = c.mem))) ?_ ?_
  · have th := th z; rw [open_108]; apply does; unfold first_108 Code.real; walk [z, gt, ad, cp, th]; exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · rintro l c2 ⟨rfl, g, g', q, m2⟩
    refine .call g g' (by decide +kernel) (q.wants f s) fun c3 R _ => ?_
    have e := q.gives f s ⟨R, not_flushing g' (by decide +kernel)⟩; rw [m2] at e
    exact next c3 (h.copied e (by free) (by away') (by omega) (by omega) (by omega)) ⟨(ld_congr fun a h1 h2 => by rw [e]; exact write_off _ _ _ _ (by rw [rd_len]; omega)).trans (th z), (by have e0 := ld_of e 0 (by decide); simp only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at e0; exact e0), ld_of e 8 (by decide), ld_of e 24 (by decide), ld_of e 32 (by decide)⟩
theorem b111 {c : Cpu} {i : Nat} (hi : i < B.devs) (h : Loop m0 c.mem i i) (r : Heard c.mem i) (next : ∀ (c' : Cpu), Loop m0 c'.mem i i → Heard c'.mem i → ld8 c'.mem 2159026944 = B.w8 (B.media i) → (∀ (x : Nat), x + 8 ≤ 48 → ld8 c'.mem (2159026944 + x) = B.w8 (B.media i + UInt64.ofNat x)) → Begins T (behind 111) c') : Begins T (behind 109) c := by
  have o := h.old; have few := h.few; have md := r.media
  have gt : ld8 c.mem 2159018016 = B.gate := by known' o
  have ad : ld8 c.mem 2159018000 = B.add := by known' o
  have cp : ld8 c.mem 2159018032 = B.copy := by known' o
  have f : B.Fixed (B.media i) 48 := .inr (.inr (.inr (.inr (.inr ⟨i, hi, .inr rfl⟩))))
  have s : Shelf 2159026944 48 := by unfold Shelf; decide
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 111 :: behind 111)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place 111) ∧ (Looks 2159026944 48 (B.media i) c2) ∧ (c2.mem = c.mem)) ?_ ?_
  · rw [open_109]; apply does; unfold first_109 Code.real; walk [gt, ad, cp, md]; exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · rintro l c2 ⟨rfl, g, g', q, m2⟩
    refine .call g g' (by decide +kernel) (q.wants f s) fun c3 R _ => ?_
    have e := q.gives f s ⟨R, not_flushing g' (by decide +kernel)⟩; rw [m2] at e
    have k : ∀ (x : Nat), x + 8 ≤ 2159026944 → ld8 c3.mem x = ld8 c.mem x := fun x hx => ld_congr fun a h1 h2 => by rw [e]; exact write_off _ _ _ _ (by rw [rd_len]; omega)
    have e0 := ld_of e 0 (by decide); simp only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at e0
    exact next c3 (h.copied e (by free) (by away') (by omega) (by omega) (by omega)) ⟨(k _ (by decide)).trans r.this, (k _ (by decide)).trans r.rev, (k _ (by decide)).trans r.media, (k _ (by decide)).trans r.read, (k _ (by decide)).trans r.write⟩ e0 (fun x hx => ld_of e x hx)
theorem ld_low (m : Mem) (b y k : Nat) (v : UInt64) (h : k + 8 ≤ b) : ld8 (write m (b + y) (word v)) k = ld8 m k := ld_other' _ _ _ _ (by omega)
theorem ld_low2 (m : Mem) (b y z k : Nat) (v : UInt64) (h : k + 8 ≤ b) : ld8 (write m (b + y + z) (word v)) k = ld8 m k := ld_other' _ _ _ _ (by omega)
theorem place64 {i : Nat} (h : i ≤ 600) : ((2159149056 : UInt64) + UInt64.ofNat i <<< 6).toNat = 2159149056 + 64 * i := by
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, small64 (by omega)]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
theorem place48 {i : Nat} (h : i ≤ 600) : ((2402287648 : UInt64) + UInt64.ofNat i * 48).toNat = 2402287648 + 48 * i := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, small64 (by omega)]; simp only [UInt64.reduceToNat]; omega
theorem mods {a k : Nat} (h : a + k < 18446744073709551616) : (a + k) % 18446744073709551616 = a + k := Nat.mod_eq_of_lt h
/-- disk `i` is written down: in 48 bytes of ours and 48 that `sys` gets -/
theorem Loop.add {m m' : Mem} {i : Nat} (h : Loop m0 m i i) (hi : i < B.devs) (e : ∀ (a : Nat), (a < 2159149056 + 64 * i ∨ 2159149056 + 64 * i + 48 ≤ a) → (a < 2402287648 + 48 * i ∨ 2402287648 + 48 * i + 48 ≤ a) → m' a = m a)
    (dv : (ld8 m' (2159149056 + 64 * i) = B.block i) ∧ (ld8 m' (2159149056 + 64 * i + 8) = B.w8 (B.media i) <<< 32 >>> 32) ∧ (ld8 m' (2159149056 + 64 * i + 16) = B.w8 (B.block i + 24)) ∧ (ld8 m' (2159149056 + 64 * i + 24) = B.w8 (B.block i + 32)) ∧ (ld8 m' (2159149056 + 64 * i + 40) = B.w8 (B.media i)))
    (tv : (ld8 m' (2402287648 + 48 * i) = B.w8 (B.media i)) ∧ (ld8 m' (2402287648 + 48 * i + 8) = B.w8 (B.media i + UInt64.ofNat 8)) ∧ (ld8 m' (2402287648 + 48 * i + 16) = B.w8 (B.media i + UInt64.ofNat 24)) ∧ (ld8 m' (2402287648 + 48 * i + 24) = 0) ∧ (B.w8 (B.block i) < 0x20001 → (ld8 m' (2402287648 + 48 * i + 32) = 0) ∧ (ld8 m' (2402287648 + 48 * i + 40) = 0))) : Loop m0 m' i (i + 1) := by
  have few := h.few; have l7 : ∀ q ∈ L7 (B := B), (q.1 + 8 ≤ 2159149056) ∨ (2402287616 ≤ q.1 ∧ q.1 + 8 ≤ 2402287648) := by lists'; simp
  have y : ∀ {x : Nat}, (x + 8 ≤ 2159149056 + 64 * i ∨ (2159149056 + 64 * i + 48 ≤ x ∧ x + 8 ≤ 2402287648 + 48 * i)) → ld8 m' x = ld8 m x := fun {x} hx => ld_congr fun a h1 h2 => e a (by omega) (by omega)
  refine ⟨⟨fun a ha => ?_, fun a ha no => ?_, fun q hq => ?_⟩, (y (by omega)).trans h.now, few, fun k hk => (y (by omega)).trans (h.names k hk), fun k hk => ?_, fun k hk => ?_, hi, fun a h1 h2 => ?_⟩
  · nums at ha; exact (e a (by omega) (by omega)).trans (h.old.low a (by nums; exact ha))
  · refine (e _ ?_ ?_).trans (h.old.zero a ha no) <;> unfold Said at no <;> nums <;> omega
  · refine (y ?_).trans (h.old.num q hq); have := l7 q hq; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨d1, d2, d3, d4, d5⟩ := h.dev k hk
      exact ⟨(y (by omega)).trans d1, (y (by omega)).trans d2, (y (by omega)).trans d3, (y (by omega)).trans d4, (y (by omega)).trans d5⟩
    · exact dv
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨d1, d2, d3, d4, d5⟩ := h.told k hk
      exact ⟨(y (by omega)).trans d1, (y (by omega)).trans d2, (y (by omega)).trans d3, d4.imp (fun d => (y (by omega)).trans d) id, fun z => ⟨(y (by omega)).trans (d5 z).1, (y (by omega)).trans (d5 z).2⟩⟩
    · exact ⟨tv.1, tv.2.1, tv.2.2.1, .inl tv.2.2.2.1, tv.2.2.2.2⟩
  · exact (e _ (by omega) (by omega)).trans (h.still a (by omega) h2)
/-- .. and marked: the firmware had an answer -/
theorem Loop.mark {m : Mem} {i : Nat} {v : UInt64} (h : Loop m0 m i (i + 1)) (q : ∃ (c : Cpu), (A.says 128 c) ∧ (c.reg 0 = 0)) : Loop m0 (write m (2402287648 + 48 * i + 24) (word v)) i (i + 1) := by
  have few := h.few; have hi := h.most; have l7 : ∀ q ∈ L7 (B := B), (q.1 + 8 ≤ 2159149056) ∨ (2402287616 ≤ q.1 ∧ q.1 + 8 ≤ 2402287648) := by lists'; simp
  have e : ∀ (a : Nat), (a < 2402287648 + 48 * i + 24 ∨ 2402287648 + 48 * i + 32 ≤ a) → write m (2402287648 + 48 * i + 24) (word v) a = m a := fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)
  have y : ∀ {x : Nat}, (x + 8 ≤ 2402287648 + 48 * i + 24 ∨ 2402287648 + 48 * i + 32 ≤ x) → ld8 (write m (2402287648 + 48 * i + 24) (word v)) x = ld8 m x := fun {x} hx => ld_congr fun a h1 h2 => e a (by omega)
  refine ⟨⟨fun a ha => ?_, fun a ha no => ?_, fun q hq => ?_⟩, (y (by omega)).trans h.now, few, fun k hk => (y (by omega)).trans (h.names k hk), fun k hk => ?_, fun k hk => ?_, hi, fun a h1 h2 => (e _ (by omega)).trans (h.still a h1 h2)⟩
  · nums at ha; exact (e a (by omega)).trans (h.old.low a (by nums; exact ha))
  · refine (e _ ?_).trans (h.old.zero a ha no); unfold Said at no; nums; omega
  · refine (y ?_).trans (h.old.num q hq); have := l7 q hq; omega
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.dev k hk
    exact ⟨(y (by omega)).trans d1, (y (by omega)).trans d2, (y (by omega)).trans d3, (y (by omega)).trans d4, (y (by omega)).trans d5⟩
  · obtain ⟨d1, d2, d3, _, d5⟩ := h.told k hk
    exact ⟨(y (by omega)).trans d1, (y (by omega)).trans d2, (y (by omega)).trans d3, .inr q, fun z => ⟨(y (by omega)).trans (d5 z).1, (y (by omega)).trans (d5 z).2⟩⟩
theorem b131 {c : Cpu} {i : Nat} (hi : i < B.devs) (h : Loop m0 c.mem i i) (r : Heard c.mem i) (id : ld8 c.mem 2159026944 = B.w8 (B.media i)) (ids : ∀ (x : Nat), x + 8 ≤ 48 → ld8 c.mem (2159026944 + x) = B.w8 (B.media i + UInt64.ofNat x)) (next : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem i (i + 1) → Begins T (behind 131) c') : Begins T (behind 111) c := by
  have few := h.few; have now := h.now; obtain ⟨r1, r0, r2, r3, r4⟩ := r; have i8 : ld8 c.mem 2159026952 = B.w8 (B.media i + UInt64.ofNat 8) := ids 8 (by decide); have i24 : ld8 c.mem 2159026968 = B.w8 (B.media i + UInt64.ofNat 24) := ids 24 (by decide)
  have p6 := place64 (show i ≤ 600 by omega); have p4 := place48 (show i ≤ 600 by omega)
  refine .code (U := fun l c2 => (l = behind 131) ∧ (c2.reg 11 = 2159017984) ∧ (Loop m0 c2.mem i (i + 1))) ?_ (by rintro l c2 ⟨rfl, g, o⟩; exact next c2 g o)
  rw [open_111]; apply does; unfold first_111 Code.low
  have dv : Code.DEV = 2159149056 := rfl
  rw [dv]; generalize hz : (2159149056 : UInt64) + UInt64.ofNat i <<< 6 = z at p6; generalize hy : (2402287648 : UInt64) + UInt64.ofNat i * 48 = y at p4
  have a1 := mods (a := 2159149056 + 64 * i) (k := 8) (by omega); have a2 := mods (a := 2159149056 + 64 * i) (k := 16) (by omega); have a3 := mods (a := 2159149056 + 64 * i) (k := 24) (by omega); have a4 := mods (a := 2159149056 + 64 * i) (k := 32) (by omega); have a5 := mods (a := 2159149056 + 64 * i) (k := 40) (by omega)
  have b1 := mods (a := 2402287648 + 48 * i) (k := 8) (by omega); have b2 := mods (a := 2402287648 + 48 * i) (k := 16) (by omega); have b3 := mods (a := 2402287648 + 48 * i) (k := 32) (by omega); have b4 := mods (a := 2402287648 + 48 * i) (k := 40) (by omega)
  walk [now, r0, r1, r2, r3, r4, id, i8, i24, hz, hy, p6, p4, a1, a2, a3, a4, a5, b1, b2, b3, b4, ld_low, ld_low2]
  have nil : ∀ (k : Nat), k ≤ 40 → ld8 c.mem (2402287648 + 48 * i + k) = 0 := fun k hk => by
    have z : ∀ (a : Nat), 2402287648 + 48 * i + k ≤ a → a < 2402287648 + 48 * i + k + 8 → c.mem a = (fun _ => 0 : Mem) a := fun a h1 h2 => by have := h.still (a - 2402287648) (by omega) (by omega); rw [show 2402287648 + (a - 2402287648) = a by omega] at this; exact this
    rw [ld_congr z]; rfl
  repeat' first | apply And.intro | intro _ | omega | (show isPlace _; decide +kernel) | refine .now ⟨rfl, rfl, ?_⟩
  -- without and with the last two numbers
  · refine h.add hi (fun a o1 o2 => ?_) ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
    · dsimp only; iterate 9 rw [write_off _ _ _ _ (by rw [word_len]; omega)]
    all_goals (dsimp only; (repeat rw [ld_other' _ _ _ _ (by omega)]); first | (rw [ld_same]; try rfl) | exact nil _ (by decide))
  · refine h.add hi (fun a o1 o2 => ?_) ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, fun lt => absurd lt (UInt64.not_lt.2 (by assumption))⟩
    · dsimp only; iterate 11 rw [write_off _ _ _ _ (by rw [word_len]; omega)]
    all_goals (dsimp only; (repeat rw [ld_other' _ _ _ _ (by omega)]); first | (rw [ld_same]; try rfl) | exact nil _ (by decide))
theorem away48 (i k : Nat) (hk : k ≤ 40) : ∀ q ∈ L7 (B := B), q.1 + 8 ≤ 2402287648 + 48 * i + k ∨ 2402287648 + 48 * i + k + 8 ≤ q.1 := by lists'; simp; omega
theorem Loop.room {m m' : Mem} {i j x n : Nat} (h : Loop m0 m i j) (e : ∀ (a : Nat), (a < x ∨ x + n ≤ a) → m' a = m a) (lo : 2159030272 ≤ x) (hi : x + n ≤ 2159031808) : Loop m0 m' i j :=
  h.off e (by unfold Free; nums; omega) (by lists'; simp; omega) (by omega) (by omega) (by omega)
/-- is it a disk in the old IDE mode? -/
theorem b128 {c : Cpu} {i : Nat} (hi : i < B.devs) (g11 : c.reg 11 = 2159017984) (h : Loop m0 c.mem i (i + 1)) (next : ∀ (c' : Cpu), A.says 128 c' → Loop m0 c'.mem i (i + 1) → Begins T (behind 128) c') : Begins T (behind 131) c := by
  have o := h.old; have few := h.few; have now := h.now
  have gt : ld8 c.mem 2159018016 = B.gate := by known' o
  have ad : ld8 c.mem 2159018000 = B.add := by known' o
  have fn : ld8 c.mem 2159022232 = B.fn 152 := by known' o
  have dv : ld8 c.mem 2159018120 = UInt64.ofNat B.devs := by known' o
  have cm : (UInt64.ofNat B.devs ≤ UInt64.ofNat i) = (B.devs ≤ i) := by rw [UInt64.le_iff_toNat_le, small64 (by omega), small64 (by omega)]
  have lt : ¬ B.devs ≤ i := by omega
  have e8 : ((2159083520 : UInt64) + UInt64.ofNat i <<< 3).toNat = 2159083520 + 8 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, small64 (by omega)]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 128 :: behind 128)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place 128) ∧ (c2.reg 0 = B.fn 152) ∧ (c2.reg 8 = UInt64.ofNat 2159030272 + B.add) ∧ (Loop m0 c2.mem i (i + 1))) ?_ ?_
  · rw [open_131]; apply does; unfold first_131 Code.handle Code.real Code.X
    have nh : Code.HANDLES = 2159083520 := rfl
    rw [nh]; generalize hz : (2159083520 : UInt64) + UInt64.ofNat i <<< 3 = z at e8
    walk [g11, now, dv, cm, lt, hz, e8, gt, ad, fn]
    exact ⟨fun _ => .now ⟨rfl, rfl, rfl, rfl, rfl, h.room (x := 2159030280) (n := 8) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by decide) (by decide)⟩, by omega⟩
  · rintro l c2 ⟨rfl, g, g', q0, q8, l2⟩
    have rm : Room 2159030272 8 := by unfold Room; decide
    exact .call g g' (by decide +kernel) (.ask _ q0 q8 rm) fun c3 R y => next c3 y (l2.room (R.ask _ q0 q8 rm) (by decide) (by decide))
theorem b130 {c : Cpu} {i : Nat} (hs : A.says 128 c) (h : Loop m0 c.mem i (i + 1)) (over : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem i (i + 1) → Begins T (behind 129) c') (next : ∀ (c' : Cpu), (∃ (c : Cpu), (A.says 128 c) ∧ (c.reg 0 = 0)) → Loop m0 c'.mem i (i + 1) → Begins T (behind 130) c') : Begins T (behind 128) c := by
  have o := h.old
  have gt : ld8 c.mem 2159018016 = B.gate := by known' o
  have ad : ld8 c.mem 2159018000 = B.add := by known' o
  have cp : ld8 c.mem 2159018032 = B.copy := by known' o
  have rm : Room 2159030336 8 := by unfold Room; decide
  rcases Classical.em (c.reg 0 = 0) with z | z
  · refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 130 :: behind 130)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place 130) ∧ (c2.reg 0 = B.copy) ∧ (c2.reg 1 = UInt64.ofNat 2159030336 + B.add) ∧ (c2.reg 8 = UInt64.ofNat 8) ∧ (c2.mem = c.mem)) ?_ ?_
    · rw [open_128]; apply does; unfold first_128 Code.real Code.X; walk [z, gt, ad, cp]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rintro l c2 ⟨rfl, g, g', q0, q1, q8, m2⟩
      exact .call g g' (by decide +kernel) (.peek _ _ q0 q1 q8 rm) fun c3 R _ => next c3 ⟨c, hs, z⟩ (h.room (fun a ha => (R.peek _ _ q0 q1 q8 rm a ha).trans (by rw [m2])) (by decide) (by decide))
  · refine .code (U := fun l c2 => (l = behind 129) ∧ (c2.reg 11 = 2159017984) ∧ (c2.mem = c.mem)) ?_ ?_
    · rw [open_128]; apply does; unfold first_128 Code.real Code.X; walk [z]; exact ⟨by decide +kernel, .now ⟨rfl, rfl, rfl⟩⟩
    · rintro l c2 ⟨rfl, g, m2⟩; exact over c2 g (by rw [m2]; exact h)
theorem b129 {c : Cpu} {i : Nat} (hi : i < B.devs) (yes : ∃ (c : Cpu), (A.says 128 c) ∧ (c.reg 0 = 0)) (h : Loop m0 c.mem i (i + 1)) (next : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem i (i + 1) → Begins T (behind 129) c') : Begins T (behind 130) c := by
  have few := h.few; have now := h.now; have p4 := place48 (show i ≤ 600 by omega)
  have b1 := mods (a := 2402287648 + 48 * i) (k := 24) (by omega)
  refine .code (U := fun l c2 => (l = behind 129) ∧ (c2.reg 11 = 2159017984) ∧ (Loop m0 c2.mem i (i + 1))) ?_ (by rintro l c2 ⟨rfl, g, o⟩; exact next c2 g o)
  rcases Classical.em (ld8 c.mem 2159030336 = UInt64.ofNat Code.OLD) with z | z
  · rw [open_130]; apply does; unfold first_130 Code.X; generalize Code.OLD = old at z ⊢; generalize hy : (2402287648 : UInt64) + UInt64.ofNat i * 48 = y at p4
    walk [z, now, hy, p4, b1]
    exact ⟨fun _ _ => .now ⟨rfl, rfl, h.mark yes⟩, by omega⟩
  · rw [open_130]; apply does; unfold first_130 Code.X; generalize Code.OLD = old at z ⊢
    walk [z]; exact ⟨by decide +kernel, .now ⟨rfl, rfl, h⟩⟩
theorem b107' {c : Cpu} {i : Nat} (hi : i < B.devs) (g11 : c.reg 11 = 2159017984) (h : Loop m0 c.mem i (i + 1)) (next : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem (i + 1) (i + 1) → Begins T (behind 107) c') : Begins T (behind 129) c := by
  have few := h.few; have now := h.now
  have one : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, small64 (by omega), small64 (by omega)]; simp only [UInt64.reduceToNat]; omega)
  refine .code (U := fun l c2 => (l = behind 107) ∧ (c2.reg 11 = 2159017984) ∧ (Loop m0 c2.mem (i + 1) (i + 1))) ?_ (by rintro l c2 ⟨rfl, g, o⟩; exact next c2 g o)
  rw [open_129]; apply does; unfold first_129; walk [g11, now]; rw [one]
  have e : ∀ (a : Nat), (a < 2159018136 ∨ 2159018136 + 8 ≤ a) → write c.mem 2159018136 (word (UInt64.ofNat (i + 1))) a = c.mem a := fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)
  have y : ∀ {x : Nat}, (x + 8 ≤ 2159018136 ∨ 2159018144 ≤ x) → ld8 (write c.mem 2159018136 (word (UInt64.ofNat (i + 1)))) x = ld8 c.mem x := fun {x} hx => ld_congr fun a h1 h2 => e a (by omega)
  refine ⟨by decide +kernel, .now ⟨rfl, g11, h.old.off e (by unfold Free; nums; omega) (by away'), ld_same _ _ _, few, fun k hk => (y (by omega)).trans (h.names k hk), fun k hk => ?_, fun k hk => ?_, h.most, fun a h1 h2 => (e _ (by omega)).trans (h.still a h1 h2)⟩⟩
  rotate_left
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.told k hk
    exact ⟨(y (by omega)).trans d1, (y (by omega)).trans d2, (y (by omega)).trans d3, d4.imp (fun d => (y (by omega)).trans d) id, fun z => ⟨(y (by omega)).trans (d5 z).1, (y (by omega)).trans (d5 z).2⟩⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := h.dev k hk
  exact ⟨(ld_congr fun a h1 h2 => e a (by omega)).trans d1, (ld_congr fun a h1 h2 => e a (by omega)).trans d2, (ld_congr fun a h1 h2 => e a (by omega)).trans d3, (ld_congr fun a h1 h2 => e a (by omega)).trans d4, (ld_congr fun a h1 h2 => e a (by omega)).trans d5⟩
/-- all disks -/
theorem disks_ok (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (name : slice m0 Code.BLOCKS 16 = BLOCK_GUID) (last : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem B.devs B.devs → Begins T (behind 110) c') :
    ∀ (n i : Nat) (c : Cpu), i + n = B.devs → c.reg 11 = 2159017984 → Loop m0 c.mem i i → Begins T (behind 107) c := by
  intro n; induction n with
  | zero => intro i c e g h; exact b108 name g h (by omega) (fun c' e g h => last c' g (by subst e; exact h)) fun c' lt _ _ _ => absurd lt (by omega)
  | succ n ih =>
    intro i c e g h
    refine b108 name g h (by omega) (fun c' e _ _ => by omega) fun c1 lt h1 th sy => b109 sy stop lt h1 th fun c2 h2 r2 => b111 lt h2 r2 fun c3 h3 r3 id ids => b131 lt h3 r3 id ids fun c4 g4 h4 => b128 lt g4 h4 fun c5 s5 h5 => ?_
    have on : ∀ (c' : Cpu), c'.reg 11 = 2159017984 → Loop m0 c'.mem i (i + 1) → Begins T (behind 129) c' := fun c' g h => b107' lt g h fun c'' g h => ih (i + 1) c'' (by omega) g h
    exact b130 s5 h5 on fun c6 y6 h6 => b129 lt y6 h6 on
/-! ## The end, and the beginning -/
/-- the first record: `sys` runs on its 512 bytes, which are zeros -/
def firstRecord : List UInt8 := word (UInt64.ofNat (512 * 4294967296)) ++ word (UInt64.ofNat (3 * 4294967296))
/-- **what the first part leaves**: the firmware's numbers are in their place, the first record is there, and what `sys` finds is 0, but for what the base says about the disks (`Said`); it knows where BOSS and its own memory really are -/
structure Ready (m0 : Mem) (c : Cpu) : Prop where
  home : Home c.mem
  at' : At firstRecord Code.REC c
  zero : ∀ (i : Nat), i < 0x2000000 → ¬ Said B.devs i → c.mem (Code.W + i) = 0
  boss : ld8 c.mem (Code.W + 0x1300010) = B.boss
  real : ld8 c.mem (Code.W + 0x1300018) = UInt64.ofNat Code.W + B.add
  /-- how many disks; and about each what `Loop.told` says -/
  many : ld8 c.mem (Code.W + 0x1300000) = UInt64.ofNat B.devs
  told : ∀ (k : Nat), k < B.devs → (ld8 c.mem (Code.W + 0x1300020 + 48 * k) = B.w8 (B.media k)) ∧ (ld8 c.mem (Code.W + 0x1300020 + 48 * k + 8) = B.w8 (B.media k + UInt64.ofNat 8)) ∧ (ld8 c.mem (Code.W + 0x1300020 + 48 * k + 16) = B.w8 (B.media k + UInt64.ofNat 24)) ∧
    ((ld8 c.mem (Code.W + 0x1300020 + 48 * k + 24) = 0) ∨ (∃ (c : Cpu), (A.says 128 c) ∧ (c.reg 0 = 0))) ∧ (B.w8 (B.block k) < 0x20001 → (ld8 c.mem (Code.W + 0x1300020 + 48 * k + 32) = 0) ∧ (ld8 c.mem (Code.W + 0x1300020 + 48 * k + 40) = 0))
/-- whatever is known of the answers -/
theorem Ready.plain {m0 : Mem} {c : Cpu} (h : Ready m0 c) : Ready (A := whatever) m0 c :=
  Ready.mk (A := whatever) h.home h.at' h.zero h.boss h.real h.many fun k hk => by obtain ⟨a, b, e, f, g⟩ := h.told k hk; exact ⟨a, b, e, f.imp id fun ⟨c, _, z⟩ => ⟨c, trivial, z⟩, g⟩
theorem b110 {c : Cpu} (tab : ∀ (k : Nat), k < 6 → ld8 m0 (Code.TABLE + 8 * k) = P.at' k) (g11 : c.reg 11 = 2159017984) (h : Loop m0 c.mem B.devs B.devs) (last : ∀ (c' : Cpu), Ready m0 c' → T (behind Code.loop) c') : Begins T (behind 110) c := by
  refine .code (U := fun l c2 => (l = behind Code.loop) ∧ (Ready m0 c2)) ?_ (by rintro l c2 ⟨rfl, o⟩; exact .now (last c2 o))
  rw [open_110]; apply does; unfold first_110; walk [g11]
  have o := h.old
  have o4 := (((o.put 2159017984 2155872256 (by unfold Free; nums; omega) (by away')).put 2155872256 2199023255552 (by unfold Free; nums; omega) (by away')).put 2155872264 12884901888 (by unfold Free; nums; omega) (by away')).put 2159018200 2155872272 (by unfold Free; nums; omega) (by away')
  generalize hm : write (write (write (write c.mem 2159017984 (word 2155872256)) 2155872256 (word 2199023255552)) 2155872264 (word 12884901888)) 2159018200 (word 2155872272) = m4 at o4
  have k : ∀ (x : Nat), (x + 8 ≤ 2155872256 ∨ (2155872272 ≤ x ∧ x + 8 ≤ 2159017984) ∨ (2159017992 ≤ x ∧ x + 8 ≤ 2159018200) ∨ 2159018208 ≤ x) → ld8 m4 x = ld8 c.mem x := fun x hx => by
    rw [← hm, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega)]
  have g : ∀ {x : Nat} {v : UInt64}, (x, v) ∈ L7 → ld8 m4 x = v := fun hx => Olds.at' o4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
  refine ⟨by decide +kernel, .now ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.few, fun i hi => ?_⟩, ⟨?_, ?_, by decide, by decide, ?_, fun k hk => ?_⟩, o4.zero, ?_, ?_, ?_, fun i hi => ?_⟩⟩
  · exact g (x := 2159018000) (v := B.add) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018016) (v := B.gate) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018032) (v := B.copy) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159022232) (v := B.fn 152) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018096) (v := B.boss) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018056) (v := B.keys) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018040) (v := B.w8 (B.keys + 8)) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159022176) (v := B.fn 96) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159022328) (v := B.fn 248) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018072) (v := B.text) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018064) (v := B.w8 (B.text + 8)) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018104) (v := B.w8 (B.text + 40)) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2159018120) (v := UInt64.ofNat B.devs) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.dev i hi; rw [num_DEV]; replace hi : i < B.devs := hi; have few := h.few
    exact ⟨(k _ (by omega)).trans d1, (k _ (by omega)).trans d2, (k _ (by omega)).trans d3, (k _ (by omega)).trans d4, (k _ (by omega)).trans d5⟩
  · exact Olds.at' o4 (k := 2159017984) (v := 2155872256) (by simp only [List.mem_cons, true_or, or_true])
  · exact Olds.at' o4 (k := 2159018200) (v := 2155872272) (by simp only [List.mem_cons, true_or])
  · show slice m4 2155872256 (8 + 8) = _
    rw [slice_append, ← word_ld, ← word_ld, Olds.at' o4 (k := 2155872256) (v := 2199023255552) (by simp only [List.mem_cons, true_or, or_true]), Olds.at' o4 (k := 2155872256 + 8) (v := 12884901888) (by simp only [List.mem_cons, true_or, or_true])]; rfl
  · rw [← tab k hk]; exact ld_congr fun a h1 h2 => o4.low a (by nums at h2 ⊢; omega)
  · exact g (x := 2402287632) (v := B.boss) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · rw [UInt64.add_comm]; exact g (x := 2402287640) (v := B.add + 2382364672) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · exact g (x := 2402287616) (v := UInt64.ofNat B.devs) (by lists'; simp only [List.mem_cons, true_or, or_true])
  · obtain ⟨d1, d2, d3, d4, d5⟩ := h.told i hi; nums
    exact ⟨(k _ (by omega)).trans d1, (k _ (by omega)).trans d2, (k _ (by omega)).trans d3, d4.imp (fun d => (k _ (by omega)).trans d) id, fun z => ⟨(k _ (by omega)).trans (d5 z).1, (k _ (by omega)).trans (d5 z).2⟩⟩
/-- from the first instruction on: our numbers are written down, and what `sys` works on is made zero -/
theorem b90 : ∀ (n i : Nat) (c : Cpu), i + 8 * (n + 1) = 33554432 → (∀ (a : Nat), a < Code.REC → c.mem a = m0 a) → (∀ (k : Nat), k < i → c.mem (Code.W + k) = 0) → (∀ q ∈ L0, ld8 c.mem q.1 = q.2) → c.reg 11 = 2159017984 → c.reg 0 = 0 → (c.reg 3).toNat = Code.W + i → (c.reg 2).toNat = Code.W + 33554432 →
    (∀ (c' : Cpu), Old m0 c'.mem L0 → c'.reg 11 = 2159017984 → Begins T ([.ld 2 11 24] ++ (Code.real 1 (Code.V + 0x1000) ++ ([.num 8 384, .ld 0 11 48, .adr 15 100, .ld 14 11 32] ++ (.jr 14 :: (.lab 100 :: behind 100))))) c') → Begins T (behind 90) c := by
  have at90 : behind 90 = [.st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 90] ++ ([.ld 2 11 24] ++ (Code.real 1 (Code.V + 0x1000) ++ ([.num 8 384, .ld 0 11 48, .adr 15 100, .ld 14 11 32] ++ (.jr 14 :: (.lab 100 :: behind 100))))) := by decide +kernel
  revert at90; generalize [.ld 2 11 24] ++ (Code.real 1 (Code.V + 0x1000) ++ ([.num 8 384, .ld 0 11 48, .adr 15 100, .ld 14 11 32] ++ (.jr 14 :: (.lab 100 :: behind 100)))) = rest; intro at90
  intro n; induction n with
  | zero =>
    intro i c e lo z0 nu g11 g0 g3 g2 next
    have p := add_nat g3 8 (by nums; simp; omega); simp only [UInt64.reduceToNat] at p
    have lt : ¬ c.reg 3 + 8 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    refine .code (U := fun l c2 => (l = rest) ∧ (c2.reg 11 = 2159017984) ∧ (c2.mem = write c.mem (Code.W + i) (word 0))) ?_ ?_
    · rw [at90]; apply does; nums at g3; walk [g0, g3, lt]; exact ⟨fun _ _ => .now ⟨rfl, g11, rfl⟩, by omega⟩
    · rintro l c2 ⟨rfl, g, m2⟩
      refine next c2 ⟨fun a ha => ?_, fun j hj _ => ?_, fun q hq => ?_⟩ g
      · nums at ha; rw [m2, write_off _ _ _ _ (by rw [word_len]; nums; omega)]; exact lo a (by nums; omega)
      · rw [m2, word0]; split
        · rfl
        · exact z0 j (by omega)
      · rw [← nu q hq, m2]; have w : q.1 + 8 ≤ Code.W := by revert q; nums; lists'; simp
        exact ld_other' _ _ _ _ (by omega)
  | succ n ih =>
    intro i c e lo z0 nu g11 g0 g3 g2 next
    have p := add_nat g3 8 (by nums; simp; omega); simp only [UInt64.reduceToNat] at p
    have lt : c.reg 3 + 8 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    refine .code (U := fun l c2 => (∃ (y : Nat), (y = 90) ∧ (l = behind y)) ∧ (c2.reg 11 = 2159017984) ∧ (c2.reg 0 = 0) ∧ ((c2.reg 3).toNat = Code.W + i + 8) ∧ (c2.reg 2 = c.reg 2) ∧ (c2.mem = write c.mem (Code.W + i) (word 0))) ?_ ?_
    · rw [at90]; apply does; nums at g3 p; walk [g0, g3, lt]; exact ⟨fun _ _ => ⟨by decide +kernel, .now ⟨rfl, g11, g0, p, rfl, rfl⟩⟩, by omega⟩
    · rintro l c2 ⟨⟨y, rfl, rfl⟩, g, r0, r3, r2, m2⟩
      refine ih (i + 8) c2 (by omega) (fun a ha => ?_) (fun j hj => ?_) (fun q hq => ?_) g r0 (by rw [r3]; omega) (by rw [r2]; exact g2) next
      · nums at ha; rw [m2, write_off _ _ _ _ (by rw [word_len]; nums; omega)]; exact lo a (by nums; omega)
      · rw [m2, word0]; split
        · rfl
        · exact z0 j (by omega)
      · rw [← nu q hq, m2]; have w : q.1 + 8 ≤ Code.W := by revert q; nums; lists'; simp
        exact ld_other' _ _ _ _ (by omega)
/-- **The first part of the base**: started as entry.S and `PREP` start it (r12: what leads to a real address, rsi: the boot services, r14: the gate, r13: the system table, rdi: CopyMem), with the image in its place, the machine stops, or it comes to the head of the loop, and all is `Ready` -/
theorem began_why {c : Cpu} (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : slice c.mem Code.BLOCKS 16 = BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → ld8 c.mem (Code.TABLE + 8 * k) = P.at' k) :
    Begins (fun l c' => (∃ (n : Nat), (l = behind n) ∧ (Broken n c')) ∨ ((l = behind Code.loop) ∧ (Ready c.mem c'))) prog c := by
  have stop : ∀ (n : Nat) (c' : Cpu), Broken n c' → (fun l c' => (∃ (n : Nat), (l = behind n) ∧ (Broken n c')) ∨ ((l = behind Code.loop) ∧ (Ready c.mem c'))) (behind n) c' := fun n _ w => .inl ⟨n, rfl, w⟩
  refine .code (U := fun l c2 => (l = behind 90) ∧ (c2.reg 11 = 2159017984) ∧ (c2.reg 0 = 0) ∧ (c2.reg 3 = 2382364672) ∧ (c2.reg 2 = 2415919104) ∧ (∀ (a : Nat), a < Code.REC → c2.mem a = c.mem a) ∧ (∀ q ∈ L0, ld8 c2.mem q.1 = q.2)) ?_ ?_
  · rw [open_start]; apply does; unfold first_start; walk [add, boot, gate, system, copy]
    have ow : (2382364672 : UInt64) + UInt64.ofNat Code.OWN = 2415919104 := rfl
    refine .now ⟨rfl, rfl, rfl, rfl, ow, fun a ha => ?_, fun a b hq => ?_⟩
    · dsimp only; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    · simp only [L0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ld_same, ld_other']
  · rintro l c2 ⟨rfl, g11, g0, g3, g2, lo, nu⟩
    refine b90 4194303 0 c2 (by decide) lo (fun k hk => absurd hk (by omega)) nu g11 g0 (by rw [g3]; rfl) (by rw [g2]; rfl) fun c3 o3 g => ?_
    refine b100 o3 g fun c h => b101 h fun c h => b102 h fun c h => b103 h fun c h => b104 h fun c h => b119 h fun c h => b120 h fun c h r sy => b126 stop h r sy fun c h => b121 h fun c h => b127 h fun c h => b122 h fun c h sy => b123 sy stop h fun c h sy => b124 sy stop h fun c h sy => b125 sy stop h fun c h => ?_
    refine b105 name h fun c h k sy => b106 sy stop h k fun c few h n => b107 few h n fun c g h => ?_
    exact disks_ok stop name (fun c g h => b110 tab g h fun c r => .inr ⟨rfl, r⟩) _ 0 c (Nat.zero_add _) g h
/-- a number in the memory of `sys`, as the base and as `sys` read it -/
theorem n8_view (m : Mem) (a : Nat) : Sys.n8 (view m) a = (ld8 m (Code.W + a)).toNat := by
  have l : ∀ (b : Nat), slice m b 8 = [m b, m (b + 1), m (b + 2), m (b + 3), m (b + 4), m (b + 5), m (b + 6), m (b + 7)] := fun b => rfl
  have b0 := (m (Code.W + a)).toNat_lt; have b1 := (m (Code.W + a + 1)).toNat_lt; have b2 := (m (Code.W + a + 2)).toNat_lt; have b3 := (m (Code.W + a + 3)).toNat_lt; have b4 := (m (Code.W + a + 4)).toNat_lt; have b5 := (m (Code.W + a + 5)).toNat_lt; have b6 := (m (Code.W + a + 6)).toNat_lt; have b7 := (m (Code.W + a + 7)).toNat_lt
  unfold ld8; rw [l, UInt64.toNat_ofNat']; unfold Sys.n8 view nat8 nat4; simp only [List.getD_cons_zero, List.getD_cons_succ, ← Nat.add_assoc, Nat.reducePow]; omega
/-- **and that is `Start`**, from which on `never` and the other theorems about `sys` speak: with the disks as they are, and the 512 bytes that the first record gives to `sys` -/
theorem ready_start {m0 : Mem} {c : Cpu} (h : Ready m0 c) (d : Disks) : Sys.Start ⟨view c.mem, d, slice (view c.mem) 0 512⟩ := by
  have en := B.end'; have few : B.devs ≤ 600 := h.home.few
  have low : ∀ (i : Nat), i < 512 → view c.mem i = 0 := fun i hi => h.zero i (by omega) (by unfold Said; omega)
  refine ⟨fun i hi => h.zero i ?_ ?_, fun i => ?_, ?_, ?_⟩
  · rcases hi with hi | ⟨hi, no⟩
    · omega
    · unfold Sys.Kept at hi; unfold Sys.Extra at hi no; omega
  · unfold Said; rcases hi with hi | ⟨hi, no⟩
    · omega
    · unfold Sys.Kept at hi; unfold Sys.Extra at hi no; omega
  · dsimp only; rcases Nat.lt_or_ge i 512 with lt | ge
    · unfold Sys.look; rw [slice_get _ _ _ _ lt, Nat.zero_add]; exact low i lt
    · unfold Sys.look; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [slice_len]; exact ge)]; rfl
  · unfold Sys.Real; dsimp only; rw [n8_view, h.real]; exact en
  · dsimp only; rw [n8_view, h.boss]; have := B.boss_low; omega
end Sand
