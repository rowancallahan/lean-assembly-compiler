/- Nano/Run/GrowRun: the machine code that moves a full list to a block of the next size (`growT`), and the push that uses it. -/
import Nano.Run.AllocRun
import Nano.Run.Grow
namespace CallProbe
open Templates SimW SafeRun

section
variable {KL : LayW} {C : List J} {hb : Nat}

/-- the parts of the routine -/
theorem grow_parts {q : Nat} (hC : At C q (growT q)) :
    At C q [.addi 10 1 0, .addi 31 31 (-8), .ld 5 31 8, .ld 6 5 8, .addi 7 0 1, .slli 7 7 28, .bgeu 6 7 2, .jal 0 2, .jal 0 ((6 : Int) - ((q + 8 : Nat) : Int))] ∧
    At C (q + 9) headT ∧ At C (q + 13) sizeT ∧
    At C (q + 17) [.slli 7 7 1, .addi 15 15 8, .jal 1 (((29 : Nat) : Int) - ((q + 19 : Nat) : Int)), .ld 14 31 16, .ld 7 14 0, .sd 7 5 0, .addi 15 5 0] ∧
    At C (q + 24) copyT ∧
    At C (q + 37) [.ld 5 31 16, .jal 1 (((11 : Nat) : Int) - ((q + 38 : Nat) : Int)), .ld 5 31 0, .addi 31 31 16, .sd 5 31 0, .ld 6 31 (-8), .ld 7 5 0, .addi 7 7 1, .addi 1 10 0, .jalr 0 1] :=
  ⟨hC.left, hC.right.left, hC.right.right.left, hC.right.right.right.left, hC.right.right.right.right.left, hC.right.right.right.right.right⟩

/-- memory `m` after the numbers k .. k + j - 1 were copied from block `b` to block `a` -/
def cpM (a b k j : Nat) (m : Nat → UInt64) : Nat → UInt64 := fun y => if a + 16 + 8 * k ≤ y ∧ y < a + 16 + 8 * (k + j) ∧ (y - a) % 8 = 0 then m (y - a + b) else m y

/-- one number more: a `ld` and a `sd` -/
theorem copy_step {pc a b k j N : Nat} {o : Int} {s s1 : St} (hl : C[pc]? = some (.ld 11 14 o)) (hs : C[pc + 1]? = some (.sd 11 15 o)) (ho : o = 16 + 8 * j ∧ j < 4) (hj : k + j < N)
    (h14 : (s1.x 14).toNat = b + 8 * k) (h15 : (s1.x 15).toNat = a + 8 * k) (hm : s1.m = cpM a b k j s.m) (hw : ∀ i, i < N → wok KL (a + 16 + 8 * i) ∧ wok KL (b + 16 + 8 * i))
    (hd : a + 16 + 8 * N ≤ b + 16 ∨ b + 16 + 8 * N ≤ a + 16) :
    ∃ s2, SStarX KL C (pc, s1) (pc + 2, s2) ∧ (∀ r, r ≠ 11 → s2.x r = s1.x r) ∧ s2.m = cpM a b k (j + 1) s.m := by
  obtain ⟨wa, wb⟩ := hw (k + j) hj
  refine ⟨poke (put s1 11 (s1.m (b + 16 + 8 * (k + j)))) (a + 16 + 8 * (k + j)) (s1.m (b + 16 + 8 * (k + j))), ?_, fun r h => by simp [h], ?_⟩
  · refine Templates.SStarX.ld hl (b + 16 + 8 * (k + j)) (by omega) wb ⟨by decide, by decide, by decide, by omega, by omega⟩ ?_
    refine Templates.SStarX.sd hs (a + 16 + 8 * (k + j)) (by simp [h15]; omega) wa ⟨by decide, by decide, by omega, by omega⟩ ?_
    simp only [put_x, ite_true]; exact .refl _
  · funext y; simp only [poke_m, put_m, hm, cpM]
    by_cases e : y = a + 16 + 8 * (k + j)
    · subst e; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right e]
      by_cases q : a + 16 + 8 * k ≤ y ∧ y < a + 16 + 8 * (k + j) ∧ (y - a) % 8 = 0
      · rw [ite_eq_left q, ite_eq_left (by omega)]
      · rw [ite_eq_right q, ite_eq_right (by omega)]

/-- one round up to the counter: four numbers -/
theorem copy_four {P a b k N : Nat} {s : St} (hC : At C P copyT) (hj : k + 4 ≤ N) (h14 : (s.x 14).toNat = b + 8 * k) (h15 : (s.x 15).toNat = a + 8 * k)
    (hw : ∀ i, i < N → wok KL (a + 16 + 8 * i) ∧ wok KL (b + 16 + 8 * i)) (hd : a + 16 + 8 * N ≤ b + 16 ∨ b + 16 + 8 * N ≤ a + 16) :
    ∃ s', SStarX KL C (P, s) (P + 8, s') ∧ (∀ r, r ≠ 11 → s'.x r = s.x r) ∧ s'.m = cpM a b k 4 s.m := by
  have m0 : s.m = cpM a b k 0 s.m := by funext y; exact (ite_eq_right (by omega)).symm
  obtain ⟨s1, r1, x1, m1⟩ := copy_step (KL := KL) (s := s) ((hC 0 (by decide)).trans rfl) ((hC 1 (by decide)).trans rfl) (by decide) (by omega : k + 0 < N) h14 h15 m0 hw hd
  obtain ⟨s2, r2, x2, m2⟩ := copy_step (KL := KL) (s := s) ((hC 2 (by decide)).trans rfl) ((hC 3 (by decide)).trans rfl) (by decide) (by omega : k + 1 < N) (by rw [x1 14 (by decide)]; exact h14) (by rw [x1 15 (by decide)]; exact h15) m1 hw hd
  obtain ⟨s3, r3, x3, m3⟩ := copy_step (KL := KL) (s := s) ((hC 4 (by decide)).trans rfl) ((hC 5 (by decide)).trans rfl) (by decide) (by omega : k + 2 < N) (by rw [x2 14 (by decide), x1 14 (by decide)]; exact h14)
    (by rw [x2 15 (by decide), x1 15 (by decide)]; exact h15) m2 hw hd
  obtain ⟨s4, r4, x4, m4⟩ := copy_step (KL := KL) (s := s) ((hC 6 (by decide)).trans rfl) ((hC 7 (by decide)).trans rfl) (by decide) (by omega : k + 3 < N) (by rw [x3 14 (by decide), x2 14 (by decide), x1 14 (by decide)]; exact h14)
    (by rw [x3 15 (by decide), x2 15 (by decide), x1 15 (by decide)]; exact h15) m3 hw hd
  exact ⟨s4, r1.trans (r2.trans (r3.trans r4)), fun r h => by rw [x4 r h, x3 r h, x2 r h, x1 r h], m4⟩

/-- **the copy loop**: 4 (n + 1) numbers, from the block at x14 to the one at x15, which does not overlap -/
theorem copy_loop {P a b : Nat} (hC : At C P copyT) (hP : P + 13 < C.length) (hC18 : C.length < 2 ^ 18) :
    ∀ (n k : Nat) (s : St), s.x 0 = 0 → (s.x 7).toNat = 4 * (n + 1) → (s.x 14).toNat = b + 8 * k → (s.x 15).toNat = a + 8 * k → a + 24 + 8 * (k + 4 * (n + 1)) < 2 ^ 62 → b + 24 + 8 * (k + 4 * (n + 1)) < 2 ^ 62 →
      (∀ i, i < k + 4 * (n + 1) → wok KL (a + 16 + 8 * i) ∧ wok KL (b + 16 + 8 * i)) → (a + 16 + 8 * (k + 4 * (n + 1)) ≤ b + 16 ∨ b + 16 + 8 * (k + 4 * (n + 1)) ≤ a + 16) →
      ∃ s', SStarX KL C (P, s) (P + 13, s') ∧ (∀ r, r ≠ 7 → r ≠ 11 → r ≠ 14 → r ≠ 15 → s'.x r = s.x r) ∧ s'.m = cpM a b k (4 * (n + 1)) s.m := by
  intro n; induction n with
  | zero =>
    intro k s h0 h7 h14 h15 ha hb hw hd
    obtain ⟨s1, r1, x1, m1⟩ := copy_four (KL := KL) hC (by omega) h14 h15 hw hd
    refine ⟨put (put (put s1 14 (UInt64.ofNat (b + 8 * k + 32))) 15 (UInt64.ofNat (a + 8 * k + 32))) 7 (UInt64.ofNat 0), r1.trans ?_, fun r h7 h11 h14 h15 => by simp [h7, h14, h15, x1 r h11], by simp [m1]⟩
    refine Templates.SStarX.addi ((hC 8 (by decide)).trans rfl) (b + 8 * k + 32) (by rw [x1 14 (by decide), h14]; omega) (by omega) (by decide) ?_
    refine Templates.SStarX.addi ((hC 9 (by decide)).trans rfl) (a + 8 * k + 32) (by simp [x1 15, h15]) (by omega) (by decide) ?_
    refine Templates.SStarX.addi ((hC 10 (by decide)).trans rfl) 0 (by simp [x1 7, h7]) (by omega) (by decide) ?_
    exact Templates.SStarX.beq (off := 2) ((hC 11 (by decide)).trans rfl) (by decide) (fun _ => .refl _) (fun q => absurd (by simp [x1 0, h0]) q)
  | succ n ih =>
    intro k s h0 h7 h14 h15 ha hb hw hd
    obtain ⟨s1, r1, x1, m1⟩ := copy_four (KL := KL) hC (by omega) h14 h15 hw hd
    obtain ⟨s', r, hx, hm⟩ := ih (k + 4) (put (put (put s1 14 (UInt64.ofNat (b + 8 * k + 32))) 15 (UInt64.ofNat (a + 8 * k + 32))) 7 (UInt64.ofNat (4 * (n + 1))))
      (by simp [x1 0, h0]) (by simp; omega) (by simp only [put_x]; simp; omega) (by simp only [put_x]; simp; omega) (by omega) (by omega) (fun i hi => hw i (by omega)) (by omega)
    refine ⟨s', r1.trans ?_, fun r h7 h11 h14 h15 => by rw [hx r h7 h11 h14 h15]; simp [h7, h14, h15, x1 r h11], ?_⟩
    · refine Templates.SStarX.addi ((hC 8 (by decide)).trans rfl) (b + 8 * k + 32) (by rw [x1 14 (by decide), h14]; omega) (by omega) (by decide) ?_
      refine Templates.SStarX.addi ((hC 9 (by decide)).trans rfl) (a + 8 * k + 32) (by simp [x1 15, h15]) (by omega) (by decide) ?_
      refine Templates.SStarX.addi ((hC 10 (by decide)).trans rfl) (4 * (n + 1)) (by simp [x1 7, h7]; omega) (by omega) (by decide) ?_
      refine Templates.SStarX.beq (off := 2) ((hC 11 (by decide)).trans rfl) (by decide) (fun q => ?_) (fun _ => ?_)
      · have := congrArg UInt64.toNat q; simp [x1 0, h0] at this; omega
      · exact Templates.SStarX.jmp ((hC 12 (by decide)).trans rfl) P (by omega) (by omega) r
    · rw [hm]; funext y; simp only [cpM, put_m, m1]
      by_cases q : a + 16 + 8 * (k + 4) ≤ y ∧ y < a + 16 + 8 * (k + 4 + 4 * (n + 1)) ∧ (y - a) % 8 = 0
      · rw [ite_eq_left q, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right q]
        by_cases q2 : a + 16 + 8 * k ≤ y ∧ y < a + 16 + 8 * (k + 4) ∧ (y - a) % 8 = 0
        · rw [ite_eq_left q2, ite_eq_left (by omega)]
        · rw [ite_eq_right q2, ite_eq_right (by omega)]

variable {s : St} {H : Hp}

/-- what the routine finds (it is called by a full list's push): the list `b` on the stack at x31, the number below it -/
structure GrowIn (KL : LayW) (C : List J) (hb : Nat) (s : St) (H : Hp) (b n r : UInt64) : Prop where
  x0 : s.x 0 = 0
  heap : HI hb H s
  hb0 : 0 < hb
  al : H.top % 8 = 0
  sp : H.top + 8 ≤ (s.x 31).toNat ∧ (s.x 31).toNat % 8 = 0 ∧ (s.x 31).toNat + 8 < 2 ^ 62
  odd : ∀ y v, H.m y = some v → y % 8 = 0
  cells : Cells KL hb ((s.x 31).toNat + 8)
  short : C.length < 2 ^ 18
  buf : s.m (s.x 31).toNat = b
  info : bufInfo hb H b = some (n, r)
  full : ¬ n.toNat < r.toNat

theorem GrowIn.cellsTop {b n r : UInt64} (h : GrowIn KL C hb s H b n r) : Cells KL hb H.top := fun y h1 h2 h3 => h.cells y h1 (by have := h.sp; omega) h3

/-- the words 0 to 7: x5 = b, x6 = its room; the stack pointer is at the number again -/
theorem grow_open {b n r : UInt64} (R : Routines C) (h : GrowIn KL C hb s H b n r) :
    ∃ s', SStarX KL C (53, s) (59, s') ∧ s'.m = s.m ∧ (s'.x 31).toNat = (s.x 31).toNat - 8 ∧ s'.x 10 = s.x 1 ∧ s'.x 5 = b ∧ s'.x 6 = r ∧ (s'.x 7).toNat = maxRoom ∧
      ∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 31 → s'.x q = s.x q := by
  obtain ⟨p, -⟩ := grow_parts R.grow
  obtain ⟨hbb, hrl, hrc, hlc, hcap⟩ := bufInfo_spec h.info
  obtain ⟨mr, wr, -⟩ := rd_word h.heap h.al h.cellsTop h.odd hrc
  obtain ⟨sp1, sp2, sp3⟩ := h.sp
  have lh := hread_lt hrc
  have e31 : (UInt64.ofNat ((s.x 31).toNat - 8)).toNat = (s.x 31).toNat - 8 := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨put (put (put (put (put (put s 10 (s.x 1)) 31 (UInt64.ofNat ((s.x 31).toNat - 8))) 5 b) 6 r) 7 (UInt64.ofNat 1)) 7 (UInt64.ofNat 1 <<< (28 : UInt64)), ?_, rfl, by simp only [put_x]; simpa using e31,
    by simp, by simp, by simp, by simp only [put_x, ite_true]; decide, fun q h5 h6 h7 h10 h31 => by simp [h5, h6, h7, h10, h31]⟩
  refine Templates.SStarX.addi ((p 0 (by simp)).trans rfl) (s.x 1).toNat (by omega) (s.x 1).toNat_lt (by decide) ?_
  refine Templates.SStarX.addi ((p 1 (by simp)).trans rfl) ((s.x 31).toNat - 8) (by simp only [put_x]; simp; omega) (by omega) (by decide) ?_
  refine Templates.SStarX.ld ((p 2 (by simp)).trans rfl) (s.x 31).toNat (by simp only [put_x, ite_true, e31]; omega) (h.cells _ (by omega) (by omega) sp2) (by decide) ?_
  refine Templates.SStarX.ld ((p 3 (by simp)).trans rfl) (b.toNat + 8) (by simp only [put_x, put_m, ite_true, h.buf]; omega) wr (by decide) ?_
  refine Templates.SStarX.addi ((p 4 (by simp)).trans rfl) 1 (by simp [h.x0]) (by omega) (by decide) ?_
  refine Templates.SStarX.slli ((p 5 (by simp)).trans rfl) (by decide) ?_
  simp only [put_m, h.buf, mr, UInt64.ofNat_toNat, put_x, ite_true]; exact .refl _

/-- **a block of the largest size**: to the stub for a full list, word 6; no memory is written -/
theorem grow_cap {b n r : UInt64} (R : Routines C) (h : GrowIn KL C hb s H b n r) (hr : maxRoom ≤ r.toNat) :
    ∃ s', SStarX KL C (53, s) (6, s') ∧ s'.m = s.m ∧ ∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 31 → s'.x q = s.x q := by
  obtain ⟨p, -⟩ := grow_parts R.grow
  obtain ⟨s1, r1, m1, -, -, -, x6, x7, xr⟩ := grow_open (KL := KL) R h
  have l := R.lt
  refine ⟨s1, r1.trans ?_, m1, xr⟩
  refine Templates.SStarX.bgeu (off := 2) ((p 6 (by simp)).trans rfl) (by decide) (fun _ => ?_) (fun q => by rw [x6, x7] at q; omega)
  exact Templates.SStarX.jmp ((p 8 (by simp)).trans rfl) 6 (by omega) (by have := h.short; omega) (.refl _)

/-- the words up to the call of `takeT` (word 72): the size is found -/
theorem grow_size {b n r : UInt64} (R : Routines C) (h : GrowIn KL C hb s H b n r) (hD : DownOk hb H) {i : Nat} (hi : sizeFrom nSizes 0 r.toNat = some i) (hi1 : i + 1 < nSizes)
    (hr : r.toNat < maxRoom) :
    ∃ s', SStarX KL C (53, s) (72, s') ∧ s'.m = s.m ∧ (s'.x 31).toNat = (s.x 31).toNat - 8 ∧ s'.x 10 = s.x 1 ∧ AtSize hb (i + 1) s' ∧
      ∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 14 → q ≠ 15 → q ≠ 31 → s'.x q = s.x q := by
  obtain ⟨p, pH, pS, pT, -⟩ := grow_parts R.grow
  obtain ⟨s1, r1, m1, x31, x10, -, x6, x7, xr⟩ := grow_open (KL := KL) R h
  have l := R.lt; have l18 := h.short
  obtain ⟨sp1, sp2, sp3⟩ := h.sp
  have lD := hread_lt hD
  obtain ⟨s2, r2, a2, m2, xr2⟩ := head_run (K := KL) (hb := hb) (s := s1) (H := H) pH ((xr 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0)
    ⟨by rw [xr 30 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.heap.1, by rw [m1]; exact h.heap.2⟩ (by omega) h.al h.cellsTop h.odd hD
  obtain ⟨s3, r3, -, ⟨a14, a15, a7⟩, m3, xr3⟩ := size_loop (K := KL) pS (by omega) l18 (by omega : hb < 2 ^ 62) nSizes 0 i s2 (by omega) hi
    (by rw [xr2 6 (by decide) (by decide) (by decide), x6]) a2
  have hci := capOf_lt hi1
  have hcs := capOf_succ i
  have n27 : nSizes = 27 := rfl
  have e7 : (s3.x 7 <<< (1 : UInt64)).toNat = capOf (i + 1) := by rw [hcs, UInt64.toNat_shiftLeft, a7]; simp [Nat.shiftLeft_eq]; omega
  have x3 : ∀ q, q ≠ 7 → q ≠ 14 → q ≠ 15 → s3.x q = s1.x q := fun q h7 h14 h15 => (xr3 q h7 h15).trans (xr2 q h7 h14 h15)
  refine ⟨put (put s3 7 (s3.x 7 <<< (1 : UInt64))) 15 (UInt64.ofNat (hb + 8 * i + 8)), r1.trans ?_, by simp [m3, m2, m1], by simp [x3, x31], by simp [x3, x10],
    ⟨by simp [a14], by simp only [put_x, ite_true, UInt64.toNat_ofNat']; omega, by simpa using e7⟩, fun q h5 h6 h7 h10 h14 h15 h31 => by simp [h7, h15, x3 q h7 h14 h15, xr q h5 h6 h7 h10 h31]⟩
  refine Templates.SStarX.bgeu (off := 2) ((p 6 (by simp)).trans rfl) (by decide) (fun q => by rw [x6, x7] at q; omega) (fun _ => ?_)
  refine Templates.SStarX.jmp ((p 7 (by simp)).trans rfl) 62 (by omega) (by omega) ?_
  refine r2.trans (r3.trans ?_)
  refine Templates.SStarX.slli ((pT 0 (by simp)).trans rfl) (by decide) ?_
  exact Templates.SStarX.addi ((pT 1 (by simp)).trans rfl) (hb + 8 * i + 8) (by simp [a15]) (by omega) (by decide) (.refl _)

/-- what the routine leaves: the list is in block `a`, whose address is in t0 and in the list's place on the stack; the number is in x6, the length with it in x7 -/
structure Grown (hb : Nat) (a : UInt64) (H' : Hp) (s s' : St) : Prop where
  hi : HI hb H' s'
  t0 : s'.x 5 = a
  x6 : s'.x 6 = s.m ((s.x 31).toNat - 8)
  regs : ∀ q, q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 11 → q ≠ 14 → q ≠ 15 → q ≠ 30 → s'.x q = s.x q
  top : s'.m (s.x 31).toNat = a
  mem : ∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat → y ≠ (s.x 31).toNat - 16 → s'.m y = s.m y

/-- **the routine does what `growS` says** -/
theorem grow_HI {b n r a : UInt64} {H' : Hp} (R : Routines C) (h : GrowIn KL C hb s H b n r) (hr : r.toNat < maxRoom) (hg : growS hb b r.toNat ((s.x 31).toNat - 8) H = some (a, H'))
    (hbase : KL.base = s.b) (hl : LinkOK C s) :
    ∃ s', Routine KL C 53 s s' ∧ Grown hb a H' s s' ∧ s'.x 7 = n + 1 := by
  obtain ⟨-, -, -, pT, pC, pE⟩ := grow_parts R.grow
  have l := R.lt; have l18 := h.short
  obtain ⟨sp1, sp2, sp3⟩ := h.sp
  obtain ⟨hbb, hrl, hrc, hlc, hcap⟩ := bufInfo_spec h.info
  have hnr : n = r := UInt64.toNat_inj.1 (by have := h.full; omega)
  -- the parts of `growS`
  simp only [growS, Option.bind_eq_some_iff] at hg
  obtain ⟨i, hi, hg⟩ := hg
  split at hg
  case isFalse => cases hg
  case isTrue hi1 =>
  obtain ⟨⟨a', H1⟩, ht, hg⟩ := Option.bind_eq_some_iff.1 hg
  unfold moveS at hg; split at hg
  case isFalse => cases hg
  case isTrue hF =>
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg hF
  obtain ⟨H2, hgv, ea, rfl⟩ := hg
  replace ea := ea.symm; subst ea
  obtain ⟨⟨f1, f2, f3, f4, f6, f7⟩, f5⟩ := hF
  have hcr := sizeFrom_le hi; have hcs := capOf_succ i; have hcp := capOf_pos i
  have hD : DownOk hb H := by unfold takeS at ht; split at ht; assumption; cases ht
  obtain ⟨t1, t2, t3, t4, t5⟩ := takeS_top ht h.al h.odd
  have h62 : H1.top < 2 ^ 62 := by omega
  -- up to the call; a block is taken
  obtain ⟨s1, r1, m1, x31, x10, aS, xr⟩ := grow_size (KL := KL) R h hD hi hi1 hr
  have b1 : s1.b = s.b := r1.star.b
  have w1 : s1.ly = s.ly := r1.star.w
  have y : ∀ q, q ≠ 1 → (link s1 72).x q = s1.x q := fun q hq => by simp [link, hq]
  have cS : Cells KL hb ((s.x 31).toNat - 8) := fun y q1 q2 q3 => h.cells y q1 (by omega) q3
  obtain ⟨s2, R2, T⟩ := take_HI (KL := KL) (s := link s1 72) (H := H) (i := i + 1) R.take hi1 (by obtain ⟨g1, g2, g3⟩ := aS; exact ⟨by rw [y 14 (by decide)]; exact g1, by rw [y 15 (by decide)]; exact g2,
      by rw [y 7 (by decide)]; exact g3⟩) (by rw [y 0 (by decide), xr 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x0)
    ⟨by rw [y 30 (by decide), xr 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.heap.1, by show ∀ a v, _ → _ → _ → s1.m a = v; rw [m1]; exact h.heap.2⟩ h.hb0
    (by rw [y 31 (by decide), x31]; omega) (by rw [y 31 (by decide), x31]; exact ht) (by rw [y 31 (by decide), x31]; exact cS) l18 h.al (by rw [y 31 (by decide), x31]; omega) h.odd
  have r2 := call_run (pc := 72) (s := s1) ((pT 2 (by simp)).trans rfl) (by rw [b1, St.w_eq w1]; exact hl _ _ ((pT 2 (by simp)).trans rfl)) (hbase.trans b1.symm) (by omega) l18 R2
  obtain ⟨I2, z31, z16, z5, zr, zm⟩ := T
  rw [y 31 (by decide), x31] at z31 z16 zm
  have zm' : ∀ y, y < hb ∨ H1.top ≤ y → y ≠ (s.x 31).toNat - 16 → s2.m y = s.m y := fun y q1 q2 => by rw [zm y q1 (by omega)]; show s1.m y = s.m y; rw [m1]
  have zx : ∀ q, q ≠ 1 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 14 → q ≠ 15 → q ≠ 30 → q ≠ 31 → s2.x q = s.x q := fun q q1 q5 q6 q7 q10 q14 q15 q30 q31 => by
    rw [zr q q5 q6 q7 q14 q15 q30 q31, y q q1, xr q q5 q6 q7 q10 q14 q15 q31]
  have z10 : s2.x 10 = s.x 1 := by rw [zr 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y 10 (by decide), x10]
  have zb : s2.m (s.x 31).toNat = b := by rw [zm' _ (by omega) (by omega)]; exact h.buf
  have c1 : Cells KL hb H1.top := fun y q1 q2 q3 => h.cells y q1 (by omega) q3
  obtain ⟨mn, wn, -, -, bal⟩ := rd_word I2 t3 c1 t4 f5
  have wa : wok KL a.toNat := c1 _ (by omega) (by omega) f2
  have w31 : wok KL (s.x 31).toNat := h.cells _ (by omega) (by omega) sp2
  -- the copy
  let s3 : St := put (poke (put (put s2 14 b) 7 (UInt64.ofNat r.toNat)) a.toNat (UInt64.ofNat r.toNat)) 15 (UInt64.ofNat a.toNat)
  have r3 : SStarX KL C (73, s2) (77, s3) := by
    refine Templates.SStarX.ld ((pT 3 (by simp)).trans rfl) (s.x 31).toNat (by omega) w31 (by decide) ?_
    rw [zb]
    refine Templates.SStarX.ld ((pT 4 (by simp)).trans rfl) b.toNat (by simp) wn (by decide) ?_
    rw [put_m, mn]
    refine Templates.SStarX.sd ((pT 5 (by simp)).trans rfl) a.toNat (by simp [z5]) wa (by decide) ?_
    refine Templates.SStarX.addi ((pT 6 (by simp)).trans rfl) a.toNat (by simp [z5]) a.toNat_lt (by decide) ?_
    simp only [put_x, ite_true]; exact .refl _
  obtain ⟨s4, r4, xr4, m4⟩ := copy_loop (KL := KL) (a := a.toNat) (b := b.toNat) pC (by omega) l18 (r.toNat / 4 - 1) 0 s3
    (by simp only [s3, put_x, poke_x]; simp [zx 0, h.x0]) (by simp [s3]; omega) (by simp [s3]) (by simp [s3]) (by omega) (by omega)
    (fun i hi => ⟨c1 _ (by omega) (by omega) (by omega), c1 _ (by omega) (by omega) (by omega)⟩) (by omega)
  have x4 : ∀ q, q ≠ 7 → q ≠ 11 → q ≠ 14 → q ≠ 15 → s4.x q = s2.x q := fun q q7 q11 q14 q15 => by rw [xr4 q q7 q11 q14 q15]; simp [s3, q7, q14, q15]
  have m4' : ∀ y, s4.m y = if y = a.toNat then UInt64.ofNat r.toNat else if a.toNat + 16 ≤ y ∧ y < a.toNat + 16 + 8 * r.toNat ∧ (y - a.toNat) % 8 = 0 then s2.m (y - a.toNat + b.toNat) else s2.m y := by
    intro y; rw [m4, show 4 * (r.toNat / 4 - 1 + 1) = r.toNat by omega]; simp only [cpM, s3, put_m, poke_m, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    by_cases q : a.toNat + 16 ≤ y ∧ y < a.toNat + 16 + 8 * r.toNat ∧ (y - a.toNat) % 8 = 0
    · rw [ite_eq_left q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left q]
    · rw [ite_eq_right q, ite_eq_right q]
  have o4 : ∀ y, y < hb ∨ H1.top ≤ y → s4.m y = s2.m y := fun y q => by rw [m4', ite_eq_right (by omega), ite_eq_right (by omega)]
  have I4 : HI hb (copyH a.toNat b.toNat r.toNat H1) s4 := ⟨by rw [x4 30 (by decide) (by decide) (by decide) (by decide)]; exact I2.1, fun y v q1 q2 hv => by
    rw [m4']; simp only [copyH] at hv; have q2 : y < H1.top := q2
    split at hv
    · rename_i e; rw [ite_eq_left e]; exact Option.some.inj hv
    · rename_i e; rw [ite_eq_right e]; split at hv
      · rename_i e; rw [ite_eq_left e]; exact I2.2 _ _ (by omega) (by omega) hv
      · rename_i e; rw [ite_eq_right e]; exact I2.2 _ _ q1 q2 hv⟩
  have A4 : ∀ y v, (copyH a.toNat b.toNat r.toNat H1).m y = some v → y % 8 = 0 := fun y v hv => by
    simp only [copyH] at hv; split at hv
    · omega
    · split at hv
      · omega
      · exact t4 y v hv
  -- the old block is given back
  let s5 : St := put s4 5 b
  have r5 : SStarX KL C (90, s4) (91, s5) := by
    refine Templates.SStarX.ld ((pE 0 (by simp)).trans rfl) (s.x 31).toNat (by rw [x4 31 (by decide) (by decide) (by decide) (by decide)]; omega) w31 (by decide) ?_
    rw [o4 _ (by omega), zb]; exact .refl _
  have r15 := (((r1.trans r2).trans r3).trans r4).trans r5
  have b5 : s5.b = s.b := r15.star.b
  have w5 : s5.ly = s.ly := r15.star.w
  have y5 : ∀ q, q ≠ 1 → q ≠ 5 → (link s5 91).x q = s4.x q := fun q q1 q5 => by simp [link, s5, q1, q5]
  obtain ⟨s6, R6, I6, xr6, o6⟩ := give_HI (K := KL) (s := link s5 91) (H := copyH a.toNat b.toNat r.toNat H1) R.give l18
    (by rw [y5 0 (by decide) (by decide), x4 0 (by decide) (by decide) (by decide) (by decide)]; simp [zx 0, h.x0])
    ⟨by rw [y5 30 (by decide) (by decide)]; exact I4.1, I4.2⟩ h62 t3 c1 A4 (by simp only [link, s5, put_x]; exact ⟨hbb, bal⟩) (by simp only [link, s5, put_x]; exact hgv)
  have r6 := call_run (pc := 91) (s := s5) ((pE 1 (by simp)).trans rfl) (by rw [b5, St.w_eq w5]; exact hl _ _ ((pE 1 (by simp)).trans rfl)) (hbase.trans b5.symm) (by omega) l18 R6
  have x6 : ∀ q, q ≠ 1 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 11 → q ≠ 14 → q ≠ 15 → s6.x q = s2.x q := fun q q1 q5 q6 q7 q11 q14 q15 => by
    rw [xr6 q q6 q7 q14 q15, y5 q q1 q5, x4 q q7 q11 q14 q15]
  have m6 : ∀ y, y < hb ∨ H1.top ≤ y → s6.m y = s2.m y := fun y q => (o6 y q).trans (o4 y q)
  have e2 : H2.top = H1.top ∧ H2.m a.toNat = some (UInt64.ofNat r.toNat) := by
    unfold giveS at hgv; split at hgv
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hgv
      obtain ⟨_, -, j, hj, _, -, rfl⟩ := hgv
      have := sizeFrom_lt hj
      exact ⟨rfl, (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))⟩
    · cases hgv
  have ma : s6.m a.toNat = UInt64.ofNat r.toNat := I6.2 _ _ (by omega) (by omega) e2.2
  -- the end
  have g31 : (s6.x 31).toNat = (s.x 31).toNat - 16 := by rw [x6 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), z31]; omega
  have e31 : (UInt64.ofNat (s.x 31).toNat).toNat = (s.x 31).toNat := by simp
  have v0 : s6.m ((s.x 31).toNat - 8) = s.m ((s.x 31).toNat - 8) := by rw [m6 _ (by omega), zm' _ (by omega) (by omega)]
  let s7 : St := put (put (put (put (poke (put (put s6 5 a) 31 (UInt64.ofNat (s.x 31).toNat)) (s.x 31).toNat a) 6 (s.m ((s.x 31).toNat - 8))) 7 (UInt64.ofNat r.toNat)) 7 (UInt64.ofNat (r.toNat + 1))) 1 (UInt64.ofNat (s.x 1).toNat)
  have r7 : SStarX KL C (92, s6) (99, s7) := by
    refine Templates.SStarX.ld ((pE 2 (by simp)).trans rfl) ((s.x 31).toNat - 16) (by omega) (h.cells _ (by omega) (by omega) (by omega)) (by decide) ?_
    rw [m6 _ (by omega), show s2.m ((s.x 31).toNat - 16) = a from z16]
    refine Templates.SStarX.addi ((pE 3 (by simp)).trans rfl) (s.x 31).toNat (by simp only [put_x]; simp; omega) (s.x 31).toNat_lt (by decide) ?_
    refine Templates.SStarX.sd ((pE 4 (by simp)).trans rfl) (s.x 31).toNat (by simp only [put_x, ite_true, e31]; omega) w31 (by decide) ?_
    refine Templates.SStarX.ld ((pE 5 (by simp)).trans rfl) ((s.x 31).toNat - 8) (by simp only [put_x, poke_x, ite_true, e31]; omega) (h.cells _ (by omega) (by omega) (by omega)) (by decide) ?_
    rw [show (poke (put (put s6 5 a) 31 (UInt64.ofNat (s.x 31).toNat)) (s.x 31).toNat ((put (put s6 5 a) 31 (UInt64.ofNat (s.x 31).toNat)).x 5)).m ((s.x 31).toNat - 8) = s.m ((s.x 31).toNat - 8) from
      (ite_eq_right (by omega)).trans v0]
    refine Templates.SStarX.ld ((pE 6 (by simp)).trans rfl) a.toNat (by simp) wa (by decide) ?_
    rw [show (put (poke (put (put s6 5 a) 31 (UInt64.ofNat (s.x 31).toNat)) (s.x 31).toNat ((put (put s6 5 a) 31 (UInt64.ofNat (s.x 31).toNat)).x 5)) 6 (s.m ((s.x 31).toNat - 8))).m a.toNat = UInt64.ofNat r.toNat from
      (ite_eq_right (by omega)).trans ma]
    refine Templates.SStarX.addi ((pE 7 (by simp)).trans rfl) (r.toNat + 1) (by simp) (by omega) (by decide) ?_
    refine Templates.SStarX.addi ((pE 8 (by simp)).trans rfl) (s.x 1).toNat (by
      simp only [put_x, poke_x]; simp [x6 10, z10]) (s.x 1).toNat_lt (by decide) ?_
    simp only [put_x, ite_true]; exact .refl _
  refine ⟨s7, ⟨99, (r15.trans r6).trans r7, (pE 9 (by simp)).trans rfl, by simp [s7]⟩, ⟨⟨?_, fun y v q1 q2 hv => ?_⟩, by simp [s7], by simp [s7], ?_, by simp [s7], ?_⟩, by simp only [s7, put_x]; rw [hnr]; exact UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp)⟩
  · simp only [s7, put_x, poke_x]; simpa using I6.1
  · simp only [s7, put_m, poke_m]; rw [ite_eq_right (by omega)]; exact I6.2 y v q1 q2 hv
  · intro q q5 q6 q7 q10 q11 q14 q15 q30
    by_cases q1 : q = 1
    · subst q1; simp [s7]
    · by_cases q31 : q = 31
      · subst q31; simp [s7]
      · simp [s7, q1, q5, q6, q7, q31, x6 q q1 q5 q6 q7 q11 q14 q15, zx q q1 q5 q6 q7 q10 q14 q15 q30 q31]
  · intro y q1 q2 q3
    simp only [s7, put_m, poke_m]; rw [ite_eq_right q2, m6 y (by omega), zm' y (by omega) q3]
end
end CallProbe
