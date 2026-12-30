/- Nano/Run/AllocRun: the machine code of the allocator's two routines, and the general step "jump to a routine and come back" (`call_run`), which knows nothing
of the routine but that it runs safely from its first word to a `jalr x0, ra` with ra kept.  Routines by hand use the same step. -/
import Nano.Run.StarRules
import Nano.Run.AllocCode
namespace CallProbe
open Templates SimW SafeRun

/-- a safe run (`SStarX`) from the routine's first word `L` to its return, ra as it was -/
def Routine (K : LayW) (C : List J) (L : Nat) (s s' : St) : Prop :=
  ∃ e, SStarX K C (L, s) (e, s') ∧ C[e]? = some (.jalr 0 1) ∧ s'.x 1 = s.x 1

/-- the cells that the allocator may touch: aligned words from the heap's start to the stack pointer -/
def Cells (K : LayW) (hb sp : Nat) : Prop := ∀ a, hb ≤ a → a + 8 ≤ sp → a % 8 = 0 → wok K a

/-- the state in which a `jal ra` at `pc` enters a routine -/
def link (s : St) (pc : Nat) : St := put s 1 (UInt64.ofNat (s.b + s.lo (pc + 1)))

/-- **jump to a routine and come back**: the run goes on behind the `jal`, in the state that the routine left -/
theorem call_run {K : LayW} {C : List J} {pc L : Nat} {s s' : St} (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hl : s.b + s.lo (pc + 1) < 2 ^ 64)
    (hK : K.base = s.b) (hL : L < C.length) (hC : C.length < 2 ^ 18) (hr : Routine K C L (link s pc) s') : SStarX K C (pc, s) (pc + 1, s') := by
  obtain ⟨e, h1, h2, h3⟩ := hr
  have hp : pc < C.length := (List.getElem?_eq_some_iff.1 hj).1
  have hb : s'.b = s.b := h1.star.b
  have hw : s'.ly = s.ly := h1.star.w
  have e1 : s.b + s.lo (pc + 1) = s'.b + s'.lo (pc + 1) := by simp only [St.lo, hb, hw]
  refine .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega) (b := (L, link s pc)) ?_
    (h1.trans (Templates.SStarX.ret h2 (by rw [h3, ← e1]; simp [link]) (by omega) (hb.trans hK.symm)))
  rw [s_jal hj, wr_put (by decide)]; simp only [link]; congr 2; omega

/-! ## free (`giveT`) -/

/-- **the search for the size**: words 5 to 8 -/
theorem size_loop {K : LayW} {C : List J} {L B c : Nat} (hC : At C L giveT) (hl : C.length < 2 ^ 18) (hB : B < 2 ^ 62) : ∀ (n i j : Nat) (s : St), i + n = nSizes → sizeFrom n i c = some j →
    (s.x 6).toNat = c → (s.x 7).toNat = capOf i → (s.x 15).toNat = B + 8 * i →
    ∃ s', SStarX K C (L + 5, s) (L + 9, s') ∧ j < nSizes ∧ (s'.x 15).toNat = B + 8 * j ∧ s'.m = s.m ∧ ∀ r, r ≠ 7 → r ≠ 15 → s'.x r = s.x r
  | 0, i, j, s, _, h, _, _, _ => by cases h
  | n + 1, i, j, s, hn, h, h6, h7, h15 => by
    have hi : i < nSizes := by omega
    have hci := capOf_lt hi
    have hn27 : nSizes = 27 := rfl
    have e : (giveT).length = 14 := rfl
    have lt := (List.getElem?_eq_some_iff.1 ((hC 13 (by decide)).trans (show giveT[13]? = some (.jalr 0 1) from rfl))).1
    unfold sizeFrom at h
    by_cases hc : c ≤ capOf i
    · rw [ite_eq_left hc] at h; cases h
      exact ⟨s, Templates.SStarX.bgeu ((hC 5 (by decide)).trans rfl) (by decide) (fun _ => .refl _) (fun q => by omega), hi, h15, rfl, fun _ _ _ => rfl⟩
    · rw [ite_eq_right hc] at h
      have e7 : (s.x 7 <<< (1 : UInt64)).toNat = capOf (i + 1) := by
        rw [capOf_succ, UInt64.toNat_shiftLeft, h7]; simp [Nat.shiftLeft_eq]; omega
      obtain ⟨s', r, hj, h1, h2, h3⟩ := size_loop hC hl hB n (i + 1) j (put (put s 7 (s.x 7 <<< (1 : UInt64))) 15 (UInt64.ofNat (B + 8 * i + 8))) (by omega) h (by simpa using h6)
        (by simpa using e7) (by simp only [put_x, ite_true]; rw [UInt64.toNat_ofNat']; omega)
      refine ⟨s', Templates.SStarX.bgeu ((hC 5 (by decide)).trans rfl) (by decide) (fun q => by omega) fun _ => Templates.SStarX.slli ((hC 6 (by decide)).trans rfl) (by decide)
        (Templates.SStarX.addi ((hC 7 (by decide)).trans rfl) (B + 8 * i + 8) (by simp [h15]) (by omega) (by decide) (Templates.SStarX.jmp ((hC 8 (by decide)).trans rfl) (L + 5) (by omega) (by omega) r)), hj, h1, h2,
        fun r h7 h15 => (h3 r h7 h15).trans (by simp [h7, h15])⟩

/-- **the routine does what `giveS` says**; x6, x7, x14, x15 are lost -/
theorem give_HI {K : LayW} {C : List J} {L hb : Nat} {s : St} {H H' : Hp} (hC : At C L giveT) (hl : C.length < 2 ^ 18) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h62 : H.top < 2 ^ 62)
    (al : H.top % 8 = 0) (hw : Cells K hb H.top) (hA : ∀ y v, H.m y = some v → y % 8 = 0) (h5 : hb ≤ (s.x 5).toNat ∧ (s.x 5).toNat % 8 = 0) (hg : giveS hb (s.x 5) H = some H') :
    ∃ s', Routine K C L s s' ∧ HI hb H' s' ∧ (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s'.x r = s.x r) ∧ ∀ a, a < hb ∨ H.top ≤ a → s'.m a = s.m a := by
  obtain ⟨h1, h2⟩ := hI
  -- a word that `giveS` reads
  have rd : ∀ {a v}, hread hb H a = some v → s.m a = v ∧ wok K a ∧ hb ≤ a ∧ a < H.top ∧ a % 8 = 0 := fun {a v} h => by
    have l := hread_lt h
    have e : H.m a = some v := by simpa only [hread, l, and_self, ite_true] using h
    have h8 := hA _ _ e
    exact ⟨h2 _ _ l.1 l.2 e, hw _ l.1 (by omega) h8, l.1, l.2, h8⟩
  unfold giveS at hg; split at hg
  case isFalse => cases hg
  case isTrue hD =>
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
  obtain ⟨c, hc, i, hi, d, hd, rfl⟩ := hg
  obtain ⟨mD, wD, lD, uD, -⟩ := rd hD
  obtain ⟨mc, wc, lc, uc, -⟩ := rd hc
  obtain ⟨md, wd, ld, ud, ed⟩ := rd hd
  have t5 := (s.x 5).toNat_lt
  have w5 : wok K (s.x 5).toNat := hw _ h5.1 (by omega) h5.2
  have eB : (s.x 30 - UInt64.ofNat (H.top - hb)).toNat = hb := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', h1]; omega
  let s1 : St := put (put (put (put (put s 6 c) 14 (UInt64.ofNat (H.top - hb))) 14 (s.x 30 - UInt64.ofNat (H.top - hb))) 15 (UInt64.ofNat hb)) 7 (UInt64.ofNat 4)
  obtain ⟨s2, r2, hi27, x15, m2, x2⟩ := size_loop (K := K) hC hl (by omega : hb < 2 ^ 62) nSizes 0 i s1 (by omega) hi (by simp [s1]) (by simp [s1, capOf])
    (by simp only [s1, put_x]; simp; omega)
  have y5 : s2.x 5 = s.x 5 := by rw [x2 5 (by decide) (by decide)]; simp [s1]
  have y14 : s2.x 14 = s.x 30 - UInt64.ofNat (H.top - hb) := by rw [x2 14 (by decide) (by decide)]; simp [s1]
  have y1 : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s2.x r = s.x r := fun r q6 q7 q14 q15 => by rw [x2 r q7 q15]; simp [s1, q6, q7, q14, q15]
  have m2' : s2.m = s.m := by rw [m2]; rfl
  have eb : (s.x 5 - (s.x 30 - UInt64.ofNat (H.top - hb))) = UInt64.ofNat ((s.x 5).toNat - hb) := by
    apply UInt64.toNat.inj; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), eB, UInt64.toNat_ofNat']; omega
  refine ⟨poke (put (poke (put s2 6 d) (s.x 5).toNat d) 6 (UInt64.ofNat ((s.x 5).toNat - hb))) (hb + 8 * i) (UInt64.ofNat ((s.x 5).toNat - hb)), ⟨L + 13, ?_, (hC 13 (by decide)).trans rfl, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Templates.SStarX.ld ((hC 0 (by decide)).trans rfl) ((s.x 5).toNat + 8) (by omega) wc (by decide) ?_
    rw [mc]
    refine Templates.SStarX.ld ((hC 1 (by decide)).trans rfl) (H.top - 8) (by simp [h1]; omega) wD (by decide) ?_
    rw [put_m, mD]
    refine Templates.SStarX.alu ((hC 2 (by decide)).trans rfl) (by decide) ?_
    refine Templates.SStarX.addi ((hC 3 (by decide)).trans rfl) hb (by simp [aluf, OpTab.row, eB]) (by omega) (by decide) ?_
    refine Templates.SStarX.addi ((hC 4 (by decide)).trans rfl) 4 (by simp [hx0]) (by omega) (by decide) ?_
    have e1 : (put (put (put (put (put s 6 c) 14 (UInt64.ofNat (H.top - hb))) 14 (aluf 2 ((put (put s 6 c) 14 (UInt64.ofNat (H.top - hb))).x 30) ((put (put s 6 c) 14 (UInt64.ofNat (H.top - hb))).x 14))) 15
        (UInt64.ofNat hb)) 7 (UInt64.ofNat 4)) = s1 := by simp [s1, aluf, OpTab.row]
    rw [e1]
    refine r2.trans ?_
    refine Templates.SStarX.ld ((hC 9 (by decide)).trans rfl) (hb + 8 * i) (by omega) wd (by decide) ?_
    rw [m2', md]
    refine Templates.SStarX.sd ((hC 10 (by decide)).trans rfl) (s.x 5).toNat (by simp [y5]) w5 (by decide) ?_
    refine Templates.SStarX.alu ((hC 11 (by decide)).trans rfl) (by decide) ?_
    refine Templates.SStarX.sd ((hC 12 (by decide)).trans rfl) (hb + 8 * i) (by simp [x15]) wd (by decide) ?_
    have e2 : aluf 2 ((poke (put s2 6 d) (s.x 5).toNat ((put s2 6 d).x 6)).x 5) ((poke (put s2 6 d) (s.x 5).toNat ((put s2 6 d).x 6)).x 14) = UInt64.ofNat ((s.x 5).toNat - hb) := by
      simp [aluf, OpTab.row, y5, y14, eb]
    rw [e2]; simp only [put_x, ite_true]; exact .refl _
  · simp [y1]
  · simp [y1, h1]
  · intro a v ha1 ha2 hv
    simp only [poke_m, put_m, m2'] at hv ⊢
    split at hv
    · rename_i e; rw [ite_eq_left e]; exact Option.some.inj hv
    · rename_i e; rw [ite_eq_right e]; split at hv
      · rename_i e'; rw [ite_eq_left e']; exact Option.some.inj hv
      · rename_i e'; rw [ite_eq_right e']; exact h2 a v ha1 ha2 hv
  · intro r q6 q7 q14 q15; simp [q6, y1 r q6 q7 q14 q15]
  · intro a ha; simp only [poke_m, put_m, m2']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## bnew (`takeT`): the first free block, else new memory; its address is pushed -/
/-- what `bnew` leaves: block `a` pushed, heap image `H'` -/
structure Took (hb : Nat) (a : UInt64) (H' : Hp) (s s' : St) : Prop where
  hi : HI hb H' s'
  sp : (s'.x 31).toNat = (s.x 31).toNat - 8
  top : s'.m ((s.x 31).toNat - 8) = a
  t0 : s'.x 5 = a
  regs : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r
  mem : ∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat - 8 → s'.m y = s.m y

/-- what a taken block's heap looks like; the word that the new top needs lies below it -/
theorem takeS_top {hb i sp : Nat} {H H' : Hp} {a : UInt64} (h : takeS hb i sp H = some (a, H')) (al : H.top % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) :
    H'.top + 8 ≤ sp ∧ H.top ≤ H'.top ∧ H'.top % 8 = 0 ∧ (∀ y v, H'.m y = some v → y % 8 = 0) ∧ hb + 8 ≤ H.top := by
  unfold takeS at h; split at h
  case isFalse => cases h
  case isTrue hD =>
  have lD := hread_lt hD
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  have ld := hread_lt hd
  have ed : H.m (hb + 8 * i) = some d := by simpa only [hread, ld, and_self, ite_true] using hd
  have e8 := hA _ _ ed
  split at h
  · unfold newS at h; split at h
    · rename_i c; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      refine ⟨c.1, by simp only; omega, by simp only; omega, fun y v hv => ?_, by omega⟩
      simp only at hv; split at hv
      · omega
      split at hv
      · omega
      split at hv
      · omega
      split at hv
      · exact hA y v hv
      · cases hv
    · cases h
  · split at h
    · rename_i c; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨n, hn, -, rfl⟩ := h
      have ln := hread_lt hn
      have en : H.m (hb + d.toNat) = some n := by simpa only [hread, ln, and_self, ite_true] using hn
      refine ⟨c, Nat.le_refl _, al, fun y v hv => ?_, by omega⟩
      simp only at hv; split at hv
      · rename_i e; rw [e]; exact hA _ _ en
      split at hv
      · rename_i e; rw [e]; exact e8
      · exact hA y v hv
    · cases h

/-- where the push stands in the routine at `L` -/
def pushAt (L i : Nat) : Nat := L + 21 + (liT 6 (UInt64.ofNat ((capOf i + 2) * 8))).length + (liT 7 (UInt64.ofNat (capOf i))).length

/-- the parts of the routine -/
theorem take_parts {C : List J} {L tgt i : Nat} (hC : At C L (takeT tgt L i)) {W K : UInt64} (hW : UInt64.ofNat ((capOf i + 2) * 8) = W) (hK : UInt64.ofNat (capOf i) = K) :
    At C L [.ld 6 30 (-8), .alu 2 6 30 6, .ld 7 6 (8 * i), .beq 7 0 7, .alu 1 5 6 7, .ld 7 5 0, .sd 7 6 (8 * i), .sd 0 5 0, .jal 0 ((13 + (liT 6 W).length + (liT 7 K).length : Nat) : Int), .jal 0 0,
      .addi 5 30 (-8)] ∧
    At C (L + 11) (liT 6 W) ∧ At C (L + 11 + (liT 6 W).length) [.alu 1 6 6 30, .bgeu 31 6 2, .jal 0 ((tgt : Int) - ((L + 11 + (liT 6 W).length + 2 : Nat) : Int))] ∧
    At C (L + 14 + (liT 6 W).length) (liT 7 K) ∧
    At C (L + 14 + (liT 6 W).length + (liT 7 K).length) [.sd 7 5 8, .ld 7 5 0, .alu 1 7 7 6, .alu 2 7 7 30, .sd 0 5 0, .addi 30 6 0, .sd 7 30 (-8)] ∧
    At C (L + 21 + (liT 6 W).length + (liT 7 K).length) (pushA tgt (L + 21 + (liT 6 W).length + (liT 7 K).length) 5 ++ [.jalr 0 1]) := by
  simp only [takeT, hW, hK] at hC
  have p1 := hC.left
  have p2 := hC.right
  have p3 := p2.right; have p4 := p3.right; have p5 := p4.right; have p6 := p5.right
  simp only [List.length_cons, List.length_nil] at p2 p3 p4 p5 p6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j 10 with q | q
    · rw [p1 j q]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have : j = 10 := by simp at hj; omega
      subst this; exact p2.left 0 (by simp)
  · exact p3.left
  · have := p4.left; rwa [show L + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + (0 + 1) + (liT 6 W).length = L + 11 + (liT 6 W).length by omega] at this
  · have := p5.left; rwa [show L + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + (0 + 1) + (liT 6 W).length + (0 + 1 + 1 + 1) = L + 14 + (liT 6 W).length by omega] at this
  · have := p6.left; rwa [show L + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + (0 + 1) + (liT 6 W).length + (0 + 1 + 1 + 1) + (liT 7 K).length = L + 14 + (liT 6 W).length + (liT 7 K).length by omega] at this
  · have := p6.right; simp only [List.length_cons, List.length_nil] at this
    rwa [show L + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + (0 + 1) + (liT 6 W).length + (0 + 1 + 1 + 1) + (liT 7 K).length + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      L + 21 + (liT 6 W).length + (liT 7 K).length by omega] at this

section
variable {KL : LayW} {C : List J} {L tgt hb i : Nat} {s : St} {H H' : Hp} {a : UInt64}

/-- a word that the allocator reads: the memory has it, and the code may read it -/
theorem rd_word (hI : HI hb H s) (al : H.top % 8 = 0) (hw : Cells KL hb H.top) (hA : ∀ y v, H.m y = some v → y % 8 = 0) {a : Nat} {v : UInt64} (h : hread hb H a = some v) :
    s.m a = v ∧ wok KL a ∧ hb ≤ a ∧ a < H.top ∧ a % 8 = 0 := by
  have l := hread_lt h
  have e : H.m a = some v := by simpa only [hread, l, and_self, ite_true] using h
  have h8 := hA _ _ e
  exact ⟨hI.2 _ _ l.1 l.2 e, hw _ l.1 (by omega) h8, l.1, l.2, h8⟩

/-- the words 0 to 2: x6 = the heap's start, x7 = the head for size i -/
theorem take_head (hC : At C L (takeT tgt L i)) (hI : HI hb H s) (h62 : H.top < 2 ^ 62) (al : H.top % 8 = 0) (hw : Cells KL hb H.top) (hA : ∀ y v, H.m y = some v → y % 8 = 0)
    (hi : i < nSizes) (hD : DownOk hb H) {d : UInt64} (hd : hread hb H (hb + 8 * i) = some d) :
    ∃ b : UInt64, b.toNat = hb ∧ SStarX KL C (L, s) (L + 3, put (put s 6 b) 7 d) := by
  obtain ⟨p, -⟩ := take_parts hC rfl rfl
  obtain ⟨mD, wD, lD, uD, -⟩ := rd_word hI al hw hA hD
  obtain ⟨md, wd, ld, ud, ed⟩ := rd_word hI al hw hA hd
  have h1 := hI.1
  have n27 : nSizes = 27 := rfl
  have eB : (s.x 30 - UInt64.ofNat (H.top - hb)).toNat = hb := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', h1]; omega
  refine ⟨_, eB, ?_⟩
  refine Templates.SStarX.ld ((p 0 (by simp)).trans rfl) (H.top - 8) (by omega) wD (by decide) ?_
  rw [mD]
  refine Templates.SStarX.alu ((p 1 (by simp)).trans rfl) (by decide) ?_
  have e1 : put (put s 6 (UInt64.ofNat (H.top - hb))) 6 (aluf 2 ((put s 6 (UInt64.ofNat (H.top - hb))).x 30) ((put s 6 (UInt64.ofNat (H.top - hb))).x 6)) =
      put s 6 (s.x 30 - UInt64.ofNat (H.top - hb)) := by
    simp only [put, aluf, OpTab.row]; congr 1; funext r; simp only [CallProbe.upd]; split <;> simp
  rw [e1]
  refine Templates.SStarX.ld ((p 2 (by simp)).trans rfl) (hb + 8 * i) (by simp [eB]) wd ⟨by decide, by decide, by decide, by omega, by omega⟩ ?_
  rw [put_m, md]; exact .refl _

/-- **no block of this size is free**: up to the test whether a new one fits (word 12 + ..): x5 = its address, x6 = the new top -/
theorem take_new (hC : At C L (takeT tgt L i)) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h62 : H.top < 2 ^ 62) (al : H.top % 8 = 0) (hw : Cells KL hb H.top)
    (hA : ∀ y v, H.m y = some v → y % 8 = 0) (hi : i < nSizes) (hD : DownOk hb H) (hd : hread hb H (hb + 8 * i) = some 0) :
    ∃ s', SStarX KL C (L, s) (L + 12 + (liT 6 (UInt64.ofNat ((capOf i + 2) * 8))).length, s') ∧ s'.m = s.m ∧ (s'.x 5).toNat = H.top - 8 ∧
      (s'.x 6).toNat = H.top + 8 * (capOf i + 2) ∧ ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s'.x r = s.x r := by
  generalize hW : UInt64.ofNat ((capOf i + 2) * 8) = W
  obtain ⟨p, p6, q, -⟩ := take_parts hC hW rfl
  have hci := capOf_lt hi
  have hWn : W.toNat = (capOf i + 2) * 8 := by rw [← hW, UInt64.toNat_ofNat']; omega
  have h1 := hI.1
  have lD := hread_lt hD
  -- the state in front of `li`, for each b
  have big : ∀ b : UInt64, b.toNat = hb → ∃ s', SStarX KL C (L + 3, put (put s 6 b) 7 0) (L + 12 + (liT 6 W).length, s') ∧ s'.m = s.m ∧ (s'.x 5).toNat = H.top - 8 ∧
      (s'.x 6).toNat = H.top + 8 * (capOf i + 2) ∧ ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s'.x r = s.x r := fun b hb' => by
    obtain ⟨s2, r2, x2, m2, b2⟩ := SafeRun.li_srun (K := KL) (d := 6) (put (put (put s 6 b) 7 0) 5 (UInt64.ofNat (H.top - 8))) (by decide) (by decide) (by simp [hx0]) p6
    refine ⟨put s2 6 (aluf 1 (s2.x 6) (s2.x 30)), ?_, by simp [m2], by rw [show (put s2 6 _).x 5 = s2.x 5 from rfl, x2]; simp [CallProbe.upd, UInt64.toNat_ofNat']; omega, ?_, fun r h5 h6 h7 => by
      simp [x2, CallProbe.upd, h5, h6, h7]⟩
    · refine Templates.SStarX.beq ((p 3 (by simp)).trans rfl) (by decide) (fun _ => ?_) (fun q => absurd (by simp [hx0]) q)
      refine Templates.SStarX.addi ((p 10 (by simp)).trans rfl) (H.top - 8) (by simp [h1]; omega) (by omega) (by decide) ?_
      refine r2.trans ?_
      refine Templates.SStarX.alu ((q 0 (by simp)).trans rfl) (by decide) ?_
      rw [show L + 11 + (liT 6 W).length + 0 + 1 = L + 12 + (liT 6 W).length by omega]; exact .refl _
    · simp only [put_x, ite_true, aluf, OpTab.row]; rw [x2]; simp [CallProbe.upd, UInt64.toNat_add, h1, hWn]; omega
  obtain ⟨b, hb', r0⟩ := take_head (KL := KL) hC hI (by omega) al hw hA hi hD hd
  obtain ⟨s', r, h⟩ := big b hb'
  exact ⟨s', r0.trans r, h⟩

/-- **from the first word to the push**: the block is taken as `takeS` says; the room for the push itself (the 8 bytes) is not asked for yet -/
theorem take_pre (hC : At C L (takeT tgt L i)) (hi : i < nSizes) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h0 : 0 < hb) (hsp : (s.x 31).toNat + 8 < 2 ^ 62)
    (ht : takeS hb i ((s.x 31).toNat + 8) H = some (a, H')) (hw : Cells KL hb (s.x 31).toNat) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0)
    (als : (s.x 31).toNat % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) :
    ∃ s1, SStarX KL C (L, s) (pushAt L i, s1) ∧ At C (pushAt L i) (pushA tgt (pushAt L i) 5 ++ [.jalr 0 1]) ∧ HI hb H' s1 ∧
      s1.x 5 = a ∧ s1.x 31 = s.x 31 ∧ (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s1.x r = s.x r) ∧ ∀ y, y < hb ∨ H'.top ≤ y → s1.m y = s.m y := by
  have T := takeS_top ht al hA
  have hci := capOf_lt hi
  have hw' : Cells KL hb H.top := fun y h1 h2 h3 => hw y h1 (by omega) h3
  have h1 := hI.1
  unfold pushAt
  unfold takeS at ht; split at ht
  case isFalse => cases ht
  case isTrue hD =>
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨mD, wD, lD, uD, -⟩ := rd_word hI al hw' hA hD
  obtain ⟨md, wd, ld, ud, ed⟩ := rd_word hI al hw' hA hd
  split at ht
  · rename_i hd0; subst hd0
    unfold newS at ht; split at ht
    case isFalse => cases ht
    case isTrue hroom =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, hH⟩ := ht
    have htop : H'.top = H.top + 8 * (capOf i + 2) := by rw [← hH]
    have hm' : ∀ y, H'.m y = if y = H.top - 8 then some 0 else if y = H.top then some (UInt64.ofNat (capOf i)) else if y = H.top + 8 * (capOf i + 1) then
      some (UInt64.ofNat (H.top + 8 * (capOf i + 2) - hb)) else if y < H.top then H.m y else none := fun y => by rw [← hH]
    clear hH
    obtain ⟨s1, r1, m1, x5, x6, xr⟩ := take_new (KL := KL) hC hx0 hI (by omega) al hw' hA hi hD hd
    generalize hW : UInt64.ofNat ((capOf i + 2) * 8) = W at r1 ⊢
    generalize hK : UInt64.ofNat (capOf i) = K at hm' ⊢
    obtain ⟨-, -, q, q7, e, hpush⟩ := take_parts hC hW hK
    have z1 : s1.x 0 = 0 := by rw [xr 0 (by decide) (by decide) (by decide)]; exact hx0
    have y30 : s1.x 30 = s.x 30 := xr 30 (by decide) (by decide) (by decide)
    have y31 : s1.x 31 = s.x 31 := xr 31 (by decide) (by decide) (by decide)
    obtain ⟨s2, r2, x2, m2, b2⟩ := SafeRun.li_srun (K := KL) (d := 7) s1 (by decide) (by decide) z1 q7
    have a5 : s2.x 5 = s1.x 5 := by rw [x2]; simp [CallProbe.upd]
    have a6 : s2.x 6 = s1.x 6 := by rw [x2]; simp [CallProbe.upd]
    have a7 : s2.x 7 = K := by rw [x2]; simp [CallProbe.upd]
    have a30 : s2.x 30 = s.x 30 := by rw [x2, ← y30]; simp [CallProbe.upd]
    have ar : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s2.x r = s.x r := fun r h5 h6 h7 => by rw [x2, ← xr r h5 h6 h7]; simp [CallProbe.upd, h7]
    have w1 : wok KL H.top := hw _ (by omega) (by omega) al
    have w2 : wok KL (H.top - 8) := wD
    have w3 : wok KL (H.top + 8 * (capOf i + 1)) := hw _ (by omega) (by omega) (by omega)
    have eD : UInt64.ofNat (H.top - hb) + s1.x 6 - s.x 30 = UInt64.ofNat (H.top + 8 * (capOf i + 2) - hb) := by
      have e1 : (UInt64.ofNat (H.top - hb) + s1.x 6).toNat = H.top - hb + (H.top + 8 * (capOf i + 2)) := by rw [UInt64.toNat_add, UInt64.toNat_ofNat', x6]; omega
      apply UInt64.toNat.inj; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; omega), e1, UInt64.toNat_ofNat']; omega
    let V := UInt64.ofNat (H.top + 8 * (capOf i + 2) - hb)
    let s3 : St := ⟨CallProbe.upd (CallProbe.upd s2.x 7 V) 30 (s1.x 6), CallProbe.upd (CallProbe.upd (CallProbe.upd s.m H.top K) (H.top - 8) 0) (H.top + 8 * (capOf i + 1)) V, s2.b, s2.ly⟩
    refine ⟨s3, r1.trans ?_, hpush, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine Templates.SStarX.bgeu (off := 2) ((show L + 12 + (liT 6 W).length = L + 11 + (liT 6 W).length + 1 by omega) ▸ (q 1 (by simp)).trans rfl) (by decide) (fun _ => ?_)
        (fun c => by rw [y31, x6] at c; omega)
      rw [show L + 12 + (liT 6 W).length + 2 = L + 14 + (liT 6 W).length by omega]
      refine r2.trans ?_
      refine Templates.SStarX.sd ((e 0 (by simp)).trans rfl) H.top (by rw [a5, x5]; omega) w1 (by decide) ?_
      refine Templates.SStarX.ld ((e 1 (by simp)).trans rfl) (H.top - 8) (by simp [a5, x5]) w2 (by decide) ?_
      refine Templates.SStarX.alu ((e 2 (by simp)).trans rfl) (by decide) ?_
      refine Templates.SStarX.alu ((e 3 (by simp)).trans rfl) (by decide) ?_
      refine Templates.SStarX.sd ((e 4 (by simp)).trans rfl) (H.top - 8) (by simp [a5, x5]) w2 (by decide) ?_
      refine Templates.SStarX.addi ((e 5 (by simp)).trans rfl) (H.top + 8 * (capOf i + 2)) (by simp [a6, x6]) (by omega) (by decide) ?_
      refine Templates.SStarX.sd ((e 6 (by simp)).trans rfl) (H.top + 8 * (capOf i + 1)) (by simp; omega) w3 (by decide) ?_
      have c1 : (H.top - 8 : Nat) ≠ H.top := by omega
      have c0 : s2.x 0 = 0 := by rw [ar 0 (by decide) (by decide) (by decide)]; exact hx0
      have fin : ∀ (st : St), st = s3 → SStarX KL C (L + 14 + (liT 6 W).length + (liT 7 K).length + 6 + 1, st) (L + 21 + (liT 6 W).length + (liT 7 K).length, s3) := fun st h => by
        rw [h, show L + 14 + (liT 6 W).length + (liT 7 K).length + 6 + 1 = L + 21 + (liT 6 W).length + (liT 7 K).length by omega]; exact .refl _
      refine fin _ ?_
      have hD5 : s2.m = s.m := by rw [m2, m1]
      simp only [s3, put, poke, St.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext r
        by_cases e30 : r = 30
        · subst e30; simp only [CallProbe.upd, ite_true]; rw [← x6, UInt64.ofNat_toNat]
        · by_cases e7 : r = 7
          · subst e7; simp [CallProbe.upd, aluf, OpTab.row, a6, a30, hD5, c1, mD, V, eD]
          · simp [CallProbe.upd, e30, e7]
      · funext y
        have n1 : H.top + 8 * (capOf i + 1) ≠ H.top - 8 := by omega
        simp only [CallProbe.upd, a7, hD5]
        by_cases q1 : y = H.top + 8 * (capOf i + 1)
        · simp [q1, aluf, OpTab.row, a6, a30, c1, mD, V, eD]
        · by_cases q2 : y = H.top - 8
          · simp [q1, q2, c0, Ne.symm n1]
          · by_cases q3 : y = H.top <;> simp [q1, q2, q3, Ne.symm c1]
    · show (s1.x 6).toNat = H'.top; omega
    · intro y v q1 q2 hv
      rw [hm'] at hv
      simp only [s3, CallProbe.upd]
      split at hv
      · rename_i c; rw [ite_eq_right (by omega), ite_eq_left c]; exact Option.some.inj hv
      · rename_i c0; split at hv
        · rename_i c; rw [ite_eq_right (by omega), ite_eq_right c0, ite_eq_left c]; exact Option.some.inj hv
        · rename_i c1; split at hv
          · rename_i c; rw [ite_eq_left c]; exact Option.some.inj hv
          · rename_i c2; rw [ite_eq_right c2, ite_eq_right c0, ite_eq_right c1]
            split at hv
            · exact hI.2 y v q1 (by omega) hv
            · cases hv
    · simp only [s3, CallProbe.upd]; simp [a5]; rw [← UInt64.ofNat_toNat (x := s1.x 5), x5]
    · simp [s3, CallProbe.upd, ar]
    · intro r h5 h6 h7 h30 h31; simp [s3, CallProbe.upd, h7, h30, ar r h5 h6 h7]
    · intro y hy; simp only [s3, CallProbe.upd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rename_i hd0
    rw [ite_eq_left (by omega)] at ht
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨n, hn, rfl, hH⟩ := ht
    have htop : H'.top = H.top := by rw [← hH]
    have hm' : ∀ y, H'.m y = if y = hb + d.toNat then some 0 else if y = hb + 8 * i then some n else H.m y := fun y => by rw [← hH]
    clear hH
    obtain ⟨mn, wn, ln, un, en⟩ := rd_word hI al hw' hA hn
    generalize hW : UInt64.ofNat ((capOf i + 2) * 8) = W
    generalize hK : UInt64.ofNat (capOf i) = K
    obtain ⟨p, -, -, -, -, hpush⟩ := take_parts hC hW hK
    obtain ⟨b, hb', r0⟩ := take_head (KL := KL) hC hI (by omega) al hw' hA hi hD hd
    have lp := (List.getElem?_eq_some_iff.1 (hpush.right.at 0 (by simp))).1
    simp only [pushA_len] at lp
    have n27 : nSizes = 27 := rfl
    have ebd : b + d = UInt64.ofNat (hb + d.toNat) := by
      apply UInt64.toNat.inj; rw [UInt64.toNat_add, hb', UInt64.toNat_ofNat']
    have e5 : (UInt64.ofNat (hb + d.toNat)).toNat = hb + d.toNat := by rw [UInt64.toNat_ofNat']; omega
    let s3 : St := put (put (poke (poke s (hb + 8 * i) n) (hb + d.toNat) 0) 6 b) 7 n
    have hj : SStarX KL C (L, s) (L + 21 + (liT 6 W).length + (liT 7 K).length, put s3 5 (UInt64.ofNat (hb + d.toNat))) := by
      refine r0.trans ?_
      refine Templates.SStarX.beq ((p 3 (by simp)).trans rfl) (by decide) (fun q => absurd (by simpa [hx0] using q) hd0) (fun _ => ?_)
      refine Templates.SStarX.alu ((p 4 (by simp)).trans rfl) (by decide) ?_
      have ea1 : aluf 1 ((put (put s 6 b) 7 d).x 6) ((put (put s 6 b) 7 d).x 7) = UInt64.ofNat (hb + d.toNat) := by simp [aluf, OpTab.row, ebd]
      rw [ea1]
      refine Templates.SStarX.ld ((p 5 (by simp)).trans rfl) (hb + d.toNat) (by simp only [put_x, ite_true, e5]; omega) wn (by decide) ?_
      refine Templates.SStarX.sd ((p 6 (by simp)).trans rfl) (hb + 8 * i) (by simp [hb']) wd ⟨by decide, by decide, by omega, by omega⟩ ?_
      refine Templates.SStarX.sd ((p 7 (by simp)).trans rfl) (hb + d.toNat) (by simp only [put_x, poke_x]; simp; omega) wn (by decide) ?_
      refine Templates.SStarX.jmp ((p 8 (by simp)).trans rfl) (L + 21 + (liT 6 W).length + (liT 7 K).length) (by omega) (by omega) ?_
      have : ∀ st : St, st = put s3 5 (UInt64.ofNat (hb + d.toNat)) → SStarX KL C (L + 21 + (liT 6 W).length + (liT 7 K).length, st)
        (L + 21 + (liT 6 W).length + (liT 7 K).length, put s3 5 (UInt64.ofNat (hb + d.toNat))) := fun st h => h ▸ .refl _
      refine this _ ?_
      simp only [s3, put, poke, St.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext r; simp only [CallProbe.upd, mn]
        by_cases e5 : r = 5 <;> by_cases e6 : r = 6 <;> by_cases e7 : r = 7 <;> simp [e5, e6, e7] <;> omega
      · funext y; simp [CallProbe.upd, mn, hx0]
    refine ⟨_, hj, hpush, ⟨by simp [s3, hI.1, htop], fun y v q1 q2 hv => ?_⟩, by simp, by simp [s3], fun r h5 h6 h7 h30 h31 => by simp [s3, h5, h6, h7], fun y hy => ?_⟩
    · rw [hm'] at hv; simp only [s3, put_m, poke_m]
      split at hv
      · rename_i c; rw [ite_eq_left c]; exact Option.some.inj hv
      · rename_i c; rw [ite_eq_right c]; split at hv
        · rename_i c; rw [ite_eq_left c]; exact Option.some.inj hv
        · rename_i c; rw [ite_eq_right c]; exact hI.2 y v q1 (by omega) hv
    · simp only [s3, put_m, poke_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the address of the block is pushed, and the routine returns -/
theorem took_push {q : Nat} {s1 : St} (hC : At C q (pushA tgt q 5 ++ [.jalr 0 1])) (hI : HI hb H' s1)
    (h5 : s1.x 5 = a) (hsp : s1.x 31 = s.x 31) (hr : H'.top + 8 ≤ (s.x 31).toNat)
    (regs : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s1.x r = s.x r) (mem : ∀ y, y < hb ∨ H'.top ≤ y → s1.m y = s.m y)
    (hw : wok KL ((s.x 31).toNat - 8)) : ∃ s', SStarX KL C (q, s1) (q + 4, s') ∧ C[q + 4]? = some (.jalr 0 1) ∧ Took hb a H' s s' := by
  have t31 := (s.x 31).toNat_lt
  have h30 := hI.1
  have p := hC.left
  have e8 : (UInt64.ofNat ((s.x 31).toNat - 8)).toNat = (s.x 31).toNat - 8 := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨poke (put s1 31 (UInt64.ofNat ((s.x 31).toNat - 8))) ((s.x 31).toNat - 8) a, ?_, (hC.right.at 0 (by simp)).trans rfl, ⟨by simp [h30], fun y v h1 h2 hv => ?_⟩, by simp only [poke_x, put_x, ite_true, e8],
    by simp, by simp [h5], fun r r5 r6 r7 r30 r31 => by simp [r31, regs r r5 r6 r7 r30 r31], fun y h1 h2 => by simp only [poke_m, put_m]; rw [ite_eq_right h2]; exact mem y h1⟩
  · refine Templates.SStarX.addi ((p 0 (by simp [pushA_len])).trans rfl) ((s.x 31).toNat - 8) (by rw [hsp]; omega) (by omega) (by decide) ?_
    refine Templates.SStarX.bgeu (off := 2) ((p 1 (by simp [pushA_len])).trans rfl) (by decide) (fun _ => ?_) (fun c => by simp only [put_x, ite_true, e8] at c; simp at c; omega)
    refine Templates.SStarX.sd ((p 3 (by simp [pushA_len])).trans rfl) ((s.x 31).toNat - 8) (by simp only [put_x, ite_true, e8]; omega) hw (by decide) ?_
    have : (put s1 31 (UInt64.ofNat ((s.x 31).toNat - 8))).x 5 = a := by simp [h5]
    rw [this]; exact .refl _
  · simp only [poke_m, put_m]; rw [ite_eq_right (by omega)]; exact hI.2 y v h1 h2 hv

/-- eight bytes more do not change what is taken -/
theorem takeS_more {sp : Nat} (h : takeS hb i sp H = some (a, H')) (hs : sp + 8 < 2 ^ 62) : takeS hb i (sp + 8) H = some (a, H') := by
  unfold takeS at h ⊢; split at h
  case isFalse => cases h
  case isTrue hD =>
  rw [ite_eq_left hD]
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hd, Option.bind_some]
  split at h
  · rename_i h0; rw [ite_eq_left h0]; unfold newS at h ⊢; split at h
    · rename_i c; rw [ite_eq_left ⟨by omega, hs⟩]; exact h
    · cases h
  · rename_i h0; rw [ite_eq_right h0]; split at h
    · rw [ite_eq_left (by omega)]; exact h
    · cases h

/-- **the routine does what `takeS` says** -/
theorem take_HI (hC : At C L (takeT tgt L i)) (hi : i < nSizes) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h0 : 0 < hb) (hsp : (s.x 31).toNat + 8 < 2 ^ 62)
    (ht : takeS hb i (s.x 31).toNat H = some (a, H')) (hw : Cells KL hb (s.x 31).toNat) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0)
    (als : (s.x 31).toNat % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) : ∃ s', Routine KL C L s s' ∧ Took hb a H' s s' := by
  obtain ⟨s1, r, hp, hI1, h5, h31, hr, hm⟩ := take_pre (KL := KL) hC hi hx0 hI h0 hsp (takeS_more ht hsp) hw hC18 al als hA
  have t := takeS_top ht al hA
  obtain ⟨s', r2, g3, T⟩ := took_push (KL := KL) hp hI1 h5 h31 t.1 hr hm (hw _ (by omega) (by omega) (by omega))
  exact ⟨s', ⟨_, r.trans r2, g3, T.regs 1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩, T⟩

/-- the block does not fit: the check in front of new memory leaves to the stub `tgt`; nothing was written -/
theorem take_full (hC : At C L (takeT tgt L i)) (hi : i < nSizes) (hx0 : s.x 0 = 0) (hI : HI hb H s) (h62 : H.top < 2 ^ 62) (al : H.top % 8 = 0) (hw : Cells KL hb H.top)
    (hA : ∀ y v, H.m y = some v → y % 8 = 0) (hD : DownOk hb H) (hd : hread hb H (hb + 8 * i) = some 0) (hf : (s.x 31).toNat < H.top + 8 * (capOf i + 2))
    (h1C : tgt < C.length) (hC18 : C.length < 2 ^ 18) :
    ∃ s', SStarX KL C (L, s) (tgt, s') ∧ s'.m = s.m ∧ ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s'.x r = s.x r := by
  obtain ⟨s1, r1, m1, x5, x6, xr⟩ := take_new (KL := KL) hC hx0 hI h62 al hw hA hi hD hd
  obtain ⟨-, -, q, -⟩ := take_parts hC (W := UInt64.ofNat ((capOf i + 2) * 8)) rfl rfl
  refine ⟨s1, r1.trans ?_, m1, xr⟩
  generalize (liT 6 (UInt64.ofNat ((capOf i + 2) * 8))).length = l at q ⊢
  refine Templates.SStarX.bgeu (off := 2) ((show L + 12 + l = L + 11 + l + 1 by omega) ▸ (q 1 (by simp)).trans rfl) (by decide)
    (fun c => by rw [xr 31 (by decide) (by decide) (by decide), x6] at c; omega) (fun _ => ?_)
  exact Templates.SStarX.jmp ((show L + 12 + l + 1 = L + 11 + l + 2 by omega) ▸ (q 2 (by simp)).trans rfl) tgt (by omega) (by omega) (.refl _)
end

/-! ## the start -/
/-- memory after `initT`: the heads of the lists of free blocks are 0, the last word says how far the start is away -/
def initM (hb : Nat) (m : Nat → UInt64) : Nat → UInt64 := fun a => if a = hb + 8 * nSizes then UInt64.ofNat (8 * nSizes + 8) else
  if hb ≤ a ∧ a < hb + 8 * nSizes ∧ (a - hb) % 8 = 0 then 0 else m a

theorem initM_out {hb : Nat} (m : Nat → UInt64) {a : Nat} (h : a < hb ∨ hb + 224 ≤ a) : initM hb m a = m a := by
  have n27 : nSizes = 27 := rfl
  unfold initM; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the loop of `initT` from the head for size `j` on -/
theorem init_loop {KL : LayW} {C : List J} {hb : Nat} (hC : At C 59 initT) (hC18 : C.length < 2 ^ 18) (h64 : hb + 8 * nSizes + 8 < 2 ^ 62)
    (hw : ∀ i, i < nSizes → wok KL (hb + 8 * i)) : ∀ (n j : Nat), n + j = nSizes → ∀ s : St, s.x 0 = 0 → (s.x 5).toNat = hb + 8 * j → (s.x 6).toNat = hb + 8 * nSizes →
      ∃ s', SStarX KL C (61, s) (65, s') ∧ (∀ r, r ≠ 5 → s'.x r = s.x r) ∧
        s'.m = fun a => if hb + 8 * j ≤ a ∧ a < hb + 8 * nSizes ∧ (a - hb) % 8 = 0 then 0 else s.m a := by
  have n27 : nSizes = 27 := rfl
  have lC : 67 < C.length := (List.getElem?_eq_some_iff.1 (hC 8 (by simp [initT]))).1
  intro n; induction n with
  | zero => intro j hj s h0 h5 h6
            refine ⟨s, Templates.SStarX.bgeu (off := 4) ((hC 2 (by simp [initT])).trans rfl) (by decide) (fun _ => .refl _) (fun c => by omega), fun _ _ => rfl, ?_⟩
            funext a; rw [ite_eq_right (by omega)]
  | succ n ih => intro j hj s h0 h5 h6
                 obtain ⟨s', r, hx, hm⟩ := ih (j + 1) (by omega) (put (poke s (hb + 8 * j) 0) 5 (UInt64.ofNat (hb + 8 * j + 8))) (by simp [h0])
                   (by simp only [put_x, ite_true, UInt64.toNat_ofNat']; omega) (by simp [h6])
                 refine ⟨s', ?_, fun r h => by rw [hx r h]; simp [h], ?_⟩
                 · refine Templates.SStarX.bgeu (off := 4) ((hC 2 (by simp [initT])).trans rfl) (by decide) (fun c => by omega) (fun _ => ?_)
                   refine Templates.SStarX.sd ((hC 3 (by simp [initT])).trans rfl) (hb + 8 * j) (by omega) (hw _ (by omega)) (by decide) ?_
                   rw [h0]
                   refine Templates.SStarX.addi ((hC 4 (by simp [initT])).trans rfl) (hb + 8 * j + 8) (by simp [h5]) (by omega) (by decide) ?_
                   exact Templates.SStarX.jmp ((hC 5 (by simp [initT])).trans rfl) 61 (by omega) (by omega) r
                 · rw [hm]; funext a; simp only [put_m, poke_m]
                   by_cases e : a = hb + 8 * j
                   · rw [ite_eq_right (by omega), ite_eq_left e, ite_eq_left (by omega)]
                   · by_cases e2 : hb + 8 * j ≤ a ∧ a < hb + 8 * nSizes ∧ (a - hb) % 8 = 0
                     · rw [ite_eq_left (by omega), ite_eq_left e2]
                     · rw [ite_eq_right (by omega), ite_eq_right e, ite_eq_right e2]

/-- **the routine makes the empty heap** -/
theorem init_HI {KL : LayW} {C : List J} {hb : Nat} {s : St} (hC : At C 59 initT) (hC18 : C.length < 2 ^ 18) (h64 : hb + 8 * nSizes + 8 < 2 ^ 62)
    (hw : ∀ i, i ≤ nSizes → wok KL (hb + 8 * i)) (h0 : s.x 0 = 0) (h12 : (s.x 12).toNat + 16 = hb) :
    ∃ s', Routine KL C 59 s s' ∧ s'.m = initM hb s.m ∧ ∀ r, r ≠ 5 → r ≠ 6 → s'.x r = s.x r := by
  have n27 : nSizes = 27 := rfl
  obtain ⟨s1, r, hx, hm⟩ := init_loop (KL := KL) hC hC18 h64 (fun i hi => hw i (by omega)) nSizes 0 rfl (put (put s 5 (UInt64.ofNat hb)) 6 (UInt64.ofNat (hb + 8 * nSizes)))
    (by simp [h0]) (by simp [UInt64.toNat_ofNat']; omega) (by simp [UInt64.toNat_ofNat']; omega)
  have hr : ∀ r, r ≠ 5 → r ≠ 6 → s1.x r = s.x r := fun r h5 h6 => by rw [hx r h5]; simp [h5, h6]
  refine ⟨poke (put s1 5 (UInt64.ofNat 224)) (hb + 8 * nSizes) (UInt64.ofNat 224), ⟨67, ?_, (hC 8 (by simp [initT])).trans rfl, ?_⟩, ?_, fun r h5 h6 => by simp [h5, hr r h5 h6]⟩
  · refine Templates.SStarX.addi ((hC 0 (by simp [initT])).trans rfl) hb (by omega) (by omega) (by decide) ?_
    refine Templates.SStarX.addi ((hC 1 (by simp [initT])).trans rfl) (hb + 8 * nSizes) (by simp; omega) (by omega) (by decide) ?_
    refine r.trans ?_
    refine Templates.SStarX.addi ((hC 6 (by simp [initT])).trans rfl) 224 (by rw [hr 0 (by decide) (by decide), h0]; rfl) (by omega) (by decide) ?_
    refine Templates.SStarX.sd ((hC 7 (by simp [initT])).trans rfl) (hb + 8 * nSizes) (by rw [put_x, ite_eq_right (by decide), hx 6 (by decide)]; simp [UInt64.toNat_ofNat']; omega)
      (hw _ (Nat.le_refl _)) (by decide) ?_
    simp only [put_x, ite_true]; exact .refl _
  · simp [hr 1 (by decide) (by decide)]
  · funext a; simp [hm, initM, n27]
end CallProbe
