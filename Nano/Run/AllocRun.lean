/- Nano/Run/AllocRun: the machine code of the allocator's two routines, and the general step "jump to a routine and come back" (`call_run`), which knows nothing
of the routine but that it runs safely from its first word to a `jalr x0, ra` with ra kept.  Routines by hand use the same step. -/
import Nano.Run.SafeRun
import Nano.Run.Alloc
namespace CallProbe
open Templates SimW SafeRun

/-- `k` steps, each one safe on the target (`SR`), lead from the routine's first word `L` to its return, ra as it was -/
def Routine (K : LayW) (C : List J) (L k : Nat) (s s' : St) : Prop :=
  ∃ e, run C k (L, s) = some (e, s') ∧ SR K C k (L, s) ∧ C[e]? = some (.jalr 0 1) ∧ s'.x 1 = s.x 1

/-- the cells that the allocator may touch: aligned words from the heap's start to the stack pointer -/
def Cells (K : LayW) (hb sp : Nat) : Prop := ∀ a, hb ≤ a → a + 8 ≤ sp → a % 8 = 0 → wok K a

/-- the state in which a `jal ra` at `pc` enters a routine -/
def link (s : St) (pc : Nat) : St := wr s 1 (UInt64.ofNat (s.b + s.lo (pc + 1)))

/-- **jump to a routine and come back**: after `k + 2` steps the run goes on behind the `jal`, in the state that the routine left -/
theorem call_run {K : LayW} {C : List J} {pc L k : Nat} {s s' : St} (hj : C[pc]? = some (.jal 1 ((L : Int) - (pc : Int)))) (hl : s.b + s.lo (pc + 1) < 2 ^ 64)
    (hK : K.base = s.b) (hL : L < C.length) (hC : C.length < 2 ^ 18) (hr : Routine K C L k (link s pc) s') :
    run C (k + 2) (pc, s) = some (pc + 1, s') ∧ SR K C (k + 2) (pc, s) := by
  obtain ⟨e, h1, h0, h2, h3⟩ := hr
  have hp : pc < C.length := (List.getElem?_eq_some_iff.1 hj).1
  have a : run C 1 (pc, s) = some (L, link s pc) := by
    simp only [run, s_jal hj, Option.bind_some, link]; congr 2; omega
  have hb : s'.b = s.b := by rw [(run_star h1).b]; exact wr_b _ _ _
  have hw : s'.ly = s.ly := by rw [(run_star h1).w]; exact wr_w _ _ _
  have hx : s'.x 1 = UInt64.ofNat (s.b + s.lo (pc + 1)) := by rw [h3]; simp [link, wr, upd_same]
  have hr1 : (s'.x 1).toNat = s.b + s.lo (pc + 1) := by rw [hx, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hl
  have c : run C 1 (e, s') = some (pc + 1, s') := by
    simp only [run, step, h2, Option.bind_some, hr1, hb, hw, link_div, wr, ite_true]
  have sa : SR K C 1 (pc, s) := SR.one (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
  have sc : SR K C 1 (e, s') := SR.one (by simp only [SafeX, h2]; exact ⟨trivial, by decide, pc + 1, by rw [hr1, hK]; simp only [St.lo, hw]⟩)
  exact ⟨by rw [show k + 2 = 1 + (k + 1) by omega, run_add a, run_add h1, c],
    by rw [show k + 2 = 1 + (k + 1) by omega]; exact sa.add a (h0.add h1 sc)⟩

/-! ## free: the block in t0 becomes the first of the list -/
def giveT : List J := [.ld 6 30 (-8), .sd 6 5 0, .alu 2 6 30 5, .sd 6 30 (-8), .jalr 0 1]

theorem give_run {K : LayW} {C : List J} {L : Nat} (s : St) (hC : At C L giveT) (h8 : 8 ≤ (s.x 30).toNat) (w1 : wok K ((s.x 30).toNat - 8))
    (w2 : wok K (s.x 5).toNat) : ∃ s', Routine K C L 4 s s' ∧ s'.m = upd (upd s.m (s.x 5).toNat (s.m ((s.x 30).toNat - 8))) ((s.x 30).toNat - 8) (s.x 30 - s.x 5) ∧
      ∀ r, r ≠ 6 → s'.x r = s.x r := by
  have hs : ∀ i, i < 5 → C[L + i]? = giveT[i]? := fun i hi => hC i (by simp [giveT]; omega)
  have h0 := hs 0 (by omega); have h1 := hs 1 (by omega); have h2 := hs 2 (by omega); have h3 := hs 3 (by omega); have h4 := hs 4 (by omega)
  simp [giveT] at h0 h1 h2 h3 h4
  have e8 : ea (s.x 30) (-8) = (s.x 30).toNat - 8 := by unfold ea; omega
  refine ⟨⟨upd s.x 6 (s.x 30 - s.x 5), upd (upd s.m (s.x 5).toNat (s.m ((s.x 30).toNat - 8))) ((s.x 30).toNat - 8) (s.x 30 - s.x 5), s.b, s.ly⟩,
    ⟨L + 4, ?_, ?_, h4, by simp [upd_ne]⟩, rfl, fun r hr => by simp [upd, hr]⟩
  · simp [run, step, h0, h1, h2, h3, wr, e8, ea_zero, upd_ne, upd_same, upd_upd, aluf, OpTab.row]
  · intro j hj c hc
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp [run] at hc; subst hc; simp only [SafeX, h0, e8]; exact ⟨by decide, by decide, by decide, by decide, by omega, w1⟩
    · simp [run, step, h0, wr] at hc; subst hc
      simp only [SafeX, h1, upd_ne _ _ (show (5 : Nat) ≠ 6 by decide), ea_zero]; exact ⟨by decide, by decide, by decide, by decide, by omega, w2⟩
    · simp [run, step, h0, h1, wr] at hc; subst hc; simp [SafeX, h2]
    · simp [run, step, h0, h1, h2, wr] at hc; subst hc
      simp only [SafeX, h3, upd_ne _ _ (show (30 : Nat) ≠ 6 by decide), e8]; exact ⟨by decide, by decide, by decide, by decide, by omega, w1⟩

/-- the routine does what `giveS` says -/
theorem give_HI {K : LayW} {C : List J} {L hb : Nat} {s : St} {H H' : Hp} (hC : At C L giveT) (hI : HI hb H s) (h8 : hb + 8 ≤ H.top)
    (hw : Cells K hb H.top) (al : H.top % 8 = 0) (h5 : hb ≤ (s.x 5).toNat ∧ (s.x 5).toNat % 8 = 0)
    (hb' : (s.x 5).toNat + 8 ≤ H.top - 8) (hg : giveS hb (s.x 5) H = some H') :
    ∃ s', Routine K C L 4 s s' ∧ HI hb H' s' ∧ (∀ r, r ≠ 6 → s'.x r = s.x r) ∧ ∀ a, a < hb ∨ H.top ≤ a → s'.m a = s.m a := by
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨s', r, hm, hx⟩ := give_run s hC (by omega) (hw _ (by omega) (by omega) (by omega)) (hw _ h5.1 (by omega) h5.2)
  simp only [giveS, Option.map_eq_some_iff] at hg
  obtain ⟨d, hd, rfl⟩ := hg
  have hd' : s.m (H.top - 8) = d := by
    have l := hread_lt hd
    refine h2 _ _ l.1 l.2 ?_
    simpa only [hread, l, and_self, ite_true] using hd
  refine ⟨s', r, ⟨by rw [hx 30 (by decide)]; exact h1, fun a v ha1 ha2 hv => ?_⟩, hx, fun a ha => ?_⟩
  · rw [hm, h1]; simp only at hv ha2
    split at hv
    · rename_i e; subst e; cases hv; rw [upd_same]
      apply UInt64.toNat.inj; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1, UInt64.toNat_ofNat']
      have := (s.x 30).toNat_lt; omega
    · rename_i e; rw [upd_other _ _ e]
      split at hv
      · rename_i e'; subst e'; cases hv; rw [upd_same, hd']
      · rename_i e'; rw [upd_other _ _ e']; exact h2 a v ha1 ha2 hv
  · rw [hm, h1, upd_other _ _ (by omega), upd_other _ _ (by omega)]

/-! ## bnew: the first free block, else new memory; its address is pushed -/
/-- (word 7 is never reached: a `beq` of this machine jumps 2 or 7 words) -/
def takeT (tgt q κ : Nat) : List J :=
  let W : UInt64 := UInt64.ofNat ((κ + 2) * 8)
  let l := (liT 6 W).length
  let l' := (liT 7 (UInt64.ofNat κ)).length
  [.ld 6 30 (-8), .beq 6 0 7, .alu 2 5 30 6, .ld 6 5 0, .sd 6 30 (-8), .sd 0 5 0, .jal 0 ((10 + l + l' : Nat) : Int), .jal 0 0] ++ ([.addi 5 30 (-8)] ++
    (liT 6 W ++ ([.alu 1 6 6 30, .bgeu 31 6 2, .jal 0 ((tgt : Int) - ((q + 9 + l + 2 : Nat) : Int))] ++
    (liT 7 (UInt64.ofNat κ) ++ ([.sd 0 5 0, .sd 7 5 8, .addi 30 6 0, .sd 0 30 (-8)] ++ (pushA tgt (q + 16 + l + l') 5 ++ [.jalr 0 1]))))))

/-- what `bnew` leaves: block `a` pushed, heap image `H'` -/
structure Took (hb : Nat) (a : UInt64) (H' : Hp) (s s' : St) : Prop where
  hi : HI hb H' s'
  sp : (s'.x 31).toNat = (s.x 31).toNat - 8
  top : s'.m ((s.x 31).toNat - 8) = a
  t0 : s'.x 5 = a
  regs : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r
  mem : ∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat - 8 → s'.m y = s.m y

/-- a block is only given while there is room for its address on the stack -/
theorem takeS_room {hb κ sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : takeS hb κ sp H = some r) : H.top + 8 ≤ sp := by
  unfold takeS at h; obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> split at h
  · rename_i c; omega
  · cases h
  · assumption
  · cases h

/-- the last part, from the push on: `s1` holds the block in t0 and the heap `H'` -/
theorem took_push {K : LayW} {C : List J} {hb tgt q : Nat} {a : UInt64} {H' : Hp} {s s1 : St} (hC : At C q (pushA tgt q 5 ++ [.jalr 0 1])) (hI : HI hb H' s1)
    (h5 : s1.x 5 = a) (hsp : s1.x 31 = s.x 31) (hr : H'.top + 8 ≤ (s.x 31).toNat)
    (regs : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s1.x r = s.x r) (mem : ∀ y, y < hb ∨ H'.top ≤ y → s1.m y = s.m y)
    (hw : wok K ((s.x 31).toNat - 8)) : ∃ s', run C 3 (q, s1) = some (q + 4, s') ∧ SR K C 3 (q, s1) ∧ C[q + 4]? = some (.jalr 0 1) ∧ Took hb a H' s s' := by
  have hp := push_run (s := s1) (by simpa [pushA] using hC.left) (by decide) (by decide) (by rw [hI.1, hsp]; exact hr)
  have hj := hC.right.at 0 (by simp)
  refine ⟨_, hp, push_sr (by simpa [pushA] using hC.left) (by decide) (by rw [hI.1, hsp]; exact hr) (by rw [hsp]; exact hw), by simpa [pushA_len] using hj, ⟨by simp only [upd_ne _ _ (show (30 : Nat) ≠ 31 by decide)]; exact hI.1, fun y v h1 h2 hv => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hsp]; rw [upd_other _ _ (by omega)]; exact hI.2 y v h1 h2 hv
  · simp only [upd_same, hsp, UInt64.toNat_ofNat']; have := (s.x 31).toNat_lt; omega
  · simp only [hsp, upd_same, h5]
  · simp only [upd_ne _ _ (show (5 : Nat) ≠ 31 by decide), h5]
  · intro r r5 r6 r7 r30 r31; simp only [upd_ne _ _ r31]; exact regs r r5 r6 r7 r30 r31
  · intro y h1 h2; simp only [hsp]; rw [upd_other _ _ h2]; exact mem y h1

/-- where the push stands in the routine at `L` -/
def pushAt (L κ : Nat) : Nat := L + 16 + (liT 6 (UInt64.ofNat ((κ + 2) * 8))).length + (liT 7 (UInt64.ofNat κ)).length

/-- **from the first word to the push**: the block is taken as `takeS` says; the room for the push itself (the 8 bytes) is not asked for yet -/
theorem take_pre {KL : LayW} {C : List J} {L tgt hb κ : Nat} {s : St} {H H' : Hp} {a : UInt64} (hC : At C L (takeT tgt L κ)) (hx0 : s.x 0 = 0) (hI : HI hb H s)
    (h8 : 0 < hb ∧ hb + 8 ≤ H.top) (hsp : (s.x 31).toNat + 8 < 2 ^ 62) (ht : takeS hb κ ((s.x 31).toNat + 8) H = some (a, H'))
    (hw : Cells KL hb (s.x 31).toNat) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0) (als : (s.x 31).toNat % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) :
    ∃ k s1, run C k (L, s) = some (pushAt L κ, s1) ∧ SR KL C k (L, s) ∧ At C (pushAt L κ) (pushA tgt (pushAt L κ) 5 ++ [.jalr 0 1]) ∧ HI hb H' s1 ∧
      s1.x 5 = a ∧ s1.x 31 = s.x 31 ∧ (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → r ≠ 31 → s1.x r = s.x r) ∧ ∀ y, y < hb ∨ H'.top ≤ y → s1.m y = s.m y := by
  obtain ⟨h1, h2⟩ := hI
  unfold pushAt
  generalize hW : UInt64.ofNat ((κ + 2) * 8) = W at hC
  generalize hK : UInt64.ofNat κ = K at hC
  simp only [takeT, hW, hK] at hC
  have p1 := hC.left
  have p2 := hC.right
  simp only [List.length_cons, List.length_nil] at p2
  have i0 := p1.at 0 (by simp); have i1 := p1.at 1 (by simp); have i2 := p1.at 2 (by simp); have i3 := p1.at 3 (by simp)
  have i4 := p1.at 4 (by simp); have i5 := p1.at 5 (by simp); have i6 := p1.at 6 (by simp)
  simp at i0 i1 i2 i3 i4 i5 i6
  have e8 : ea (s.x 30) (-8) = H.top - 8 := by unfold ea; omega
  have q1 := p2.right
  have q2 := q1.right
  have q3 := q2.right
  have q4 := q3.right
  have q5 := q4.right
  simp only [List.length_cons, List.length_nil] at q1 q2 q3 q4 q5
  have hpush : At C (L + 16 + (liT 6 W).length + (liT 7 K).length) (pushA tgt (L + 16 + (liT 6 W).length + (liT 7 K).length) 5 ++ [.jalr 0 1]) := by
    have e : L + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + (0 + 1) + (liT 6 W).length + (0 + 1 + 1 + 1) + (liT 7 K).length + (0 + 1 + 1 + 1 + 1) =
      L + 16 + (liT 6 W).length + (liT 7 K).length := by omega
    rw [e] at q5; exact q5
  have ht' := ht
  unfold takeS at ht
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.1 ht
  have hdl := hread_lt hd
  have wt : wok KL (H.top - 8) := hw _ hdl.1 (by have := takeS_room ht'; omega) (by omega)
  have hdm : s.m (H.top - 8) = d := h2 _ _ hdl.1 hdl.2 (by simpa only [hread, hdl, and_self, ite_true] using hd)
  split at ht
  · rename_i hd0
    subst hd0
    split at ht
    · rename_i hroom
      obtain ⟨hr1, -, hr3⟩ := hroom
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, hH⟩ := ht
      have htop : H'.top = H.top + 8 * (κ + 2) := by rw [← hH]
      have hm' : ∀ y, H'.m y = if y = H.top - 8 then some 0 else if y = H.top then some (UInt64.ofNat κ) else if y = H.top + 8 * (κ + 1) then some 0
        else if y < H.top then H.m y else none := fun y => by rw [← hH]
      clear hH
      have hWn : W.toNat = (κ + 2) * 8 := by rw [← hW, UInt64.toNat_ofNat']; omega
      have t8 : (UInt64.ofNat (H.top - 8)).toNat = H.top - 8 := by rw [UInt64.toNat_ofNat']; omega
      have j7 := p2.at 0 (by simp); simp at j7
      let s1 : St := ⟨upd (upd s.x 6 0) 5 (UInt64.ofNat (H.top - 8)), s.m, s.b, s.ly⟩
      have r1 : run C 3 (L, s) = some (L + 9, s1) := by
        have : ((L : Int) + 1 + 7).toNat = L + 8 := by omega
        simp [run, step, i0, i1, wr, e8, hdm, upd_ne, upd_same, hx0, this, j7, s1]
      have g1' : SR KL C 3 (L, s) := by
        intro j hj c hc
        have : ((L : Int) + 1 + 7).toNat = L + 8 := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp [run] at hc; subst hc; simp only [SafeX, i0, e8]; exact ⟨by decide, by decide, by decide, by decide, by omega, wt⟩
        · simp [run, step, i0, wr] at hc; subst hc; simp [SafeX, i1]
        · simp [run, step, i0, i1, wr, e8, hdm, upd_ne, upd_same, hx0, this] at hc; subst hc
          simp only [SafeX, j7, upd_ne _ _ (show (30 : Nat) ≠ 6 by decide)]; exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
      have z1 : s1.x 0 = 0 := by simp [s1, upd_ne, hx0]
      obtain ⟨s2, r2, x2, m2, b2⟩ := li_run (d := 6) s1 (by decide) z1 (by simpa using q1.left)
      have a30 : s2.x 30 = s.x 30 := by rw [x2]; simp [s1, upd_ne]
      have a31 : s2.x 31 = s.x 31 := by rw [x2]; simp [s1, upd_ne]
      have a6 : s2.x 6 = W := by rw [x2]; simp [upd_same]
      have hsum : (W + s.x 30).toNat = H.top + 8 * (κ + 2) := by rw [UInt64.toNat_add, hWn, h1]; omega
      have j0 := q2.at 0 (by simp); have j1 := q2.at 1 (by simp); simp at j0 j1
      let s3 : St := ⟨upd s2.x 6 (W + s.x 30), s2.m, s2.b, s2.ly⟩
      have r3 : run C 2 (L + 9 + (liT 6 W).length, s2) = some (L + 9 + (liT 6 W).length + 3 + 1 - 1, s3) := by
        have c1 : (W + s.x 30).toNat ≤ (s.x 31).toNat := by omega
        have al : aluf 1 W (s.x 30) = W + s.x 30 := by simp [aluf, OpTab.row]
        have c2 : ((L + 8 + 1 + (liT 6 W).length + 1 : Nat) : Int) + 2 = ((L + 9 + (liT 6 W).length + 3 : Nat) : Int) := by omega
        rw [show L + 9 + (liT 6 W).length = L + 8 + 1 + (liT 6 W).length by omega]
        simp only [run, step, j0, j1, Option.bind_some, wr, a6, a30, al, show ¬ (6 : Nat) = 0 by decide, ite_false, upd_same,
          upd_ne _ _ (show (31 : Nat) ≠ 6 by decide), a31, c1, ite_true, s3, c2, Int.toNat_natCast]
        congr 2
      have g3' : SR KL C 2 (L + 9 + (liT 6 W).length, s2) := by
        intro j hj c hc
        rw [show L + 9 + (liT 6 W).length = L + 8 + 1 + (liT 6 W).length by omega] at hc
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [run] at hc; subst hc; simp [SafeX, j0]
        · simp [run, step, j0, wr] at hc; subst hc; simp [SafeX, j1]
      have z3 : s3.x 0 = 0 := by simp only [s3, upd_ne _ _ (show (0 : Nat) ≠ 6 by decide)]; rw [x2]; simp [s1, upd_ne, hx0]
      obtain ⟨s4, r4, x4, m4, b4⟩ := li_run (d := 7) s3 (by decide) z3 (by simpa using q3.left)
      have b5 : s4.x 5 = UInt64.ofNat (H.top - 8) := by rw [x4]; simp [s3, x2, s1, upd_ne, upd_same]
      have b6 : s4.x 6 = W + s.x 30 := by rw [x4]; simp [s3, upd_ne, upd_same]
      have b7 : s4.x 7 = K := by rw [x4]; simp [upd_same]
      have b0 : s4.x 0 = 0 := by rw [x4]; simp only [upd_ne _ _ (show (0 : Nat) ≠ 7 by decide)]; exact z3
      have b31 : s4.x 31 = s.x 31 := by rw [x4]; simp [s3, a31, upd_ne]
      have mm : s4.m = s.m := by rw [m4]; exact m2
      have k0 := q4.at 0 (by simp); have k1 := q4.at 1 (by simp); have k2 := q4.at 2 (by simp); have k3 := q4.at 3 (by simp); simp at k0 k1 k2 k3
      let s5 : St := ⟨upd s4.x 30 (W + s.x 30), upd (upd (upd s.m (H.top - 8) 0) H.top K) (H.top + 8 * (κ + 1)) 0, s4.b, s4.ly⟩
      have r5 : run C 4 (L + 9 + (liT 6 W).length + 3 + (liT 7 K).length, s4) = some (L + 16 + (liT 6 W).length + (liT 7 K).length, s5) := by
        have e1 : ea (UInt64.ofNat (H.top - 8)) 8 = H.top := by unfold ea; rw [t8]; omega
        have e2 : ea (W + s.x 30) (-8) = H.top + 8 * (κ + 1) := by unfold ea; rw [hsum]; omega
        have e3 : UInt64.ofNat (W + s.x 30).toNat = W + s.x 30 := UInt64.ofNat_toNat
        have pp : L + 9 + (liT 6 W).length + 3 + (liT 7 K).length = L + 8 + 1 + (liT 6 W).length + 3 + (liT 7 K).length := by omega
        rw [pp]
        simp only [run, step, k0, k1, k2, k3, Option.bind_some, wr, b0, b5, b6, b7, mm, ea_zero, t8, e1, e2, e3, upd_same, s5,
          upd_ne _ _ (show (0 : Nat) ≠ 30 by decide), show ¬ (30 : Nat) = 0 by decide, ite_false]
        congr 2; omega
      have g5' : SR KL C 4 (L + 9 + (liT 6 W).length + 3 + (liT 7 K).length, s4) := by
        have e1 : ea (UInt64.ofNat (H.top - 8)) 8 = H.top := by unfold ea; rw [t8]; omega
        have e2 : ea (UInt64.ofNat (H.top + 8 * (κ + 2))) (-8) = H.top + 8 * (κ + 1) := by unfold ea; rw [UInt64.toNat_ofNat']; omega
        intro j hj c hc
        rw [show L + 9 + (liT 6 W).length + 3 + (liT 7 K).length = L + 8 + 1 + (liT 6 W).length + 3 + (liT 7 K).length by omega] at hc
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · simp [run] at hc; subst hc; simp only [SafeX, k0, b5, ea_zero, t8]; exact ⟨by decide, by decide, by decide, by decide, by omega, wt⟩
        · simp [run, step, k0] at hc; subst hc; simp only [SafeX, k1, b5, e1, t8]
          exact ⟨by decide, by decide, by decide, by decide, by omega, hw _ (by omega) (by omega) al⟩
        · simp [run, step, k0, k1] at hc; subst hc; simp only [SafeX, k2, b6, hsum]; exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
        · simp [run, step, k0, k1, k2, wr] at hc; subst hc
          simp only [SafeX, k3, upd_same, b6, ea_zero, hsum, e2]
          refine ⟨by decide, by decide, by decide, by decide, by rw [UInt64.toNat_ofNat']; omega, ?_⟩; exact hw (H.top + 8 * (κ + 1)) (by omega) (by omega) (by omega)
      have hI' : HI hb H' s5 := by
        refine ⟨by simp only [s5, upd_same]; rw [hsum, htop], fun y v y1 y2 hv => ?_⟩
        simp only [s5]; rw [hm'] at hv
        split at hv
        · rename_i e; subst e; cases hv; rw [upd_other _ _ (by omega), upd_other _ _ (by omega), upd_same]
        · split at hv
          · rename_i e; subst e; cases hv; rw [upd_other _ _ (by omega), upd_same, ← hK]
          · split at hv
            · rename_i e; subst e; cases hv; rw [upd_same]
            · split at hv
              · rw [upd_other _ _ (by omega), upd_other _ _ (by omega), upd_other _ _ (by omega)]; exact h2 y v y1 (by assumption) hv
              · cases hv
      refine ⟨3 + ((liT 6 W).length + (2 + ((liT 7 K).length + 4))), s5, ?_, ?_, hpush, hI',
        by simp only [s5, upd_ne _ _ (show (5 : Nat) ≠ 30 by decide), b5], by simp only [s5, upd_ne _ _ (show (31 : Nat) ≠ 30 by decide), b31],
        fun r r5 r6 r7 r30 r31 => by simp only [s5, upd_ne _ _ r30, x4, upd_ne _ _ r7, s3, upd_ne _ _ r6, x2, s1, upd_ne _ _ r5],
        fun y hy => by simp only [s5]; rw [upd_other _ _ (by omega), upd_other _ _ (by omega), upd_other _ _ (by omega)]⟩
      · rw [run_add r1, run_add (by simpa using r2), run_add r3, run_add (by simpa using r4), r5]
      · exact g1'.add r1 (SR.add (by simpa using li_sr (K := KL) (d := 6) s1 (by decide) (by decide) z1 (by simpa using q1.left)) (by simpa using r2)
          (g3'.add r3 (SR.add (by simpa using li_sr (K := KL) (d := 7) s3 (by decide) (by decide) z3 (by simpa using q3.left)) (by simpa using r4) g5')))
    · cases ht
  · rename_i hd0
    split at ht
    · rename_i hroom
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ht
      obtain ⟨n, hn, rfl, hH⟩ := ht
      have htop : H'.top = H.top := by rw [← hH]
      have hm' : ∀ y, H'.m y = if y = H.top - d.toNat then some 0 else if y = H.top - 8 then some n else H.m y := fun y => by rw [← hH]
      clear hH
      have hnl := hread_lt hn
      have hnm : s.m (H.top - d.toNat) = n := h2 _ _ hnl.1 hnl.2 (by simpa only [hread, hnl, and_self, ite_true] using hn)
      have eb : (s.x 30 - d).toNat = H.top - d.toNat := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
      have ebb : UInt64.ofNat (H.top - d.toNat) = s.x 30 - d := by rw [← eb]; exact UInt64.ofNat_toNat
      let s1 : St := ⟨upd (upd s.x 6 n) 5 (s.x 30 - d), upd (upd s.m (H.top - 8) n) (H.top - d.toNat) 0, s.b, s.ly⟩
      have r1 : run C 7 (L, s) = some (L + 16 + (liT 6 W).length + (liT 7 K).length, s1) := by
        have c5 : upd (upd (upd s.x 6 d) 5 (s.x 30 - d)) 6 n = upd (upd s.x 6 n) 5 (s.x 30 - d) := by
          funext r; simp only [upd]; split <;> split <;> simp_all
        simp [run, step, i0, i1, i2, i3, i4, i5, i6, wr, e8, hdm, upd_ne, upd_same, hx0, hd0, aluf, OpTab.row, ea_zero, eb, hnm, s1, c5]
        try omega
      have k1 : SR KL C 7 (L, s) := by
        have ad : (H.top - d.toNat) % 8 = 0 := hA _ _ (by simpa only [hread, hnl, and_self, ite_true] using hn)
        have wa : wok KL (H.top - d.toNat) := hw _ (by omega) (by omega) ad
        intro j hj c hc
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [run, step, i0, i1, i2, i3, i4, i5, wr, e8, hdm, upd_ne, upd_same, hx0, hd0, aluf, OpTab.row, ea_zero, eb, hnm] at hc <;> subst hc
        · simp only [SafeX, i0, e8]; exact ⟨by decide, by decide, by decide, by decide, by omega, wt⟩
        · simp [SafeX, i1]
        · simp [SafeX, i2]
        · simp [SafeX, i3, upd_same, ea_zero, eb, wa]
        · simp only [SafeX, i4, upd_ne _ _ (show (30 : Nat) ≠ 6 by decide), upd_ne _ _ (show (30 : Nat) ≠ 5 by decide), e8]
          exact ⟨by decide, by decide, by decide, by decide, by omega, wt⟩
        · simp [SafeX, i5, upd_ne, upd_same, ea_zero, eb, wa]
        · simp only [SafeX, i6]; have := p2.at 0 (by simp); have := (List.getElem?_eq_some_iff.1 (hpush.right.at 0 (by simp))).1
          simp only [pushA_len] at this; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega
      have hI' : HI hb H' s1 := by
        refine ⟨by simp [s1, upd_ne, h1, htop], fun y v y1 y2 hv => ?_⟩
        simp only [s1]; rw [hm'] at hv; rw [htop] at y2
        split at hv
        · rename_i e; subst e; cases hv; rw [upd_same]
        · rename_i e; rw [upd_other _ _ e]; split at hv
          · rename_i e'; subst e'; cases hv; rw [upd_same]
          · rename_i e'; rw [upd_other _ _ e']; exact h2 y v y1 y2 hv
      refine ⟨7, s1, r1, k1, hpush, hI', by simp [s1, upd_same, ebb], by simp [s1, upd_ne], fun r r5 r6 _ _ _ => by simp [s1, upd, r5, r6],
        fun y hy => by simp only [s1]; rw [upd_other _ _ (by omega), upd_other _ _ (by omega)]⟩
    · cases ht

theorem takeS_more {hb κ sp : Nat} {H : Hp} {r : UInt64 × Hp} (h : takeS hb κ sp H = some r) (h62 : sp + 8 < 2 ^ 62) : takeS hb κ (sp + 8) H = some r := by
  unfold takeS at h ⊢; obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [h1, Option.bind_some]
  split at h <;> split at h
  · rename_i c1 c2; rw [ite_eq_left c1, ite_eq_left ⟨by omega, h62, c2.2.2⟩]; exact h
  · cases h
  · rename_i c1 c2; rw [ite_eq_right c1, ite_eq_left (by omega)]; exact h
  · cases h

/-- the heap after a block was taken: the top leaves room for the push, stays aligned, and all known cells stay aligned -/
theorem takeS_top {hb κ sp : Nat} {H H' : Hp} {a : UInt64} (h : takeS hb κ sp H = some (a, H')) (al : H.top % 8 = 0)
    (hA : ∀ y v, H.m y = some v → y % 8 = 0) (h8 : 8 ≤ H.top) : H'.top + 8 ≤ sp ∧ H.top ≤ H'.top ∧ H'.top % 8 = 0 ∧ ∀ y v, H'.m y = some v → y % 8 = 0 := by
  unfold takeS at h; obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> split at h
  · rename_i c1 c2; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, fun y v hv => ?_⟩
    simp only at hv; split at hv; · omega
    split at hv; · omega
    split at hv; · omega
    split at hv; · exact hA y v hv
    cases hv
  · cases h
  · rename_i c1 c2; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨n, hn, -, rfl⟩ := h
    refine ⟨c2, Nat.le_refl _, al, fun y v hv => ?_⟩
    have l := hread_lt hn
    simp only at hv; split at hv
    · rename_i e; subst e; exact hA _ n (by simpa only [hread, l, and_self, ite_true] using hn)
    split at hv; · omega
    exact hA y v hv
  · cases h

/-- **the routine does what `takeS` says** -/
theorem take_HI {KL : LayW} {C : List J} {L tgt hb κ : Nat} {s : St} {H H' : Hp} {a : UInt64} (hC : At C L (takeT tgt L κ)) (hx0 : s.x 0 = 0) (hI : HI hb H s)
    (h8 : 0 < hb ∧ hb + 8 ≤ H.top) (hsp : (s.x 31).toNat + 8 < 2 ^ 62) (ht : takeS hb κ (s.x 31).toNat H = some (a, H'))
    (hw : Cells KL hb (s.x 31).toNat) (hC18 : C.length < 2 ^ 18) (al : H.top % 8 = 0) (als : (s.x 31).toNat % 8 = 0) (hA : ∀ y v, H.m y = some v → y % 8 = 0) :
    ∃ k s', Routine KL C L k s s' ∧ Took hb a H' s s' := by
  obtain ⟨k, s1, r, g, hp, hI1, h5, h31, hr, hm⟩ := take_pre (KL := KL) hC hx0 hI h8 hsp (takeS_more ht hsp) hw hC18 al als hA
  have t := takeS_top ht al hA (by omega)
  obtain ⟨s', r2, g2, g3, T⟩ := took_push (K := KL) hp hI1 h5 h31 t.1 hr hm (hw _ (by omega) (by omega) (by omega))
  exact ⟨k + 3, s', ⟨_, by rw [run_add r, r2], g.add r g2, g3, T.regs 1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩, T⟩

/-! ## the assumptions can be met: a program that makes a list, frees it and makes a list -/
/-- `jal bnew; jal free; jal bnew;` a stop; then the two routines, for blocks of two words -/
def exC : List J := [.jal 1 9, .jal 1 3, .jal 1 7, .jal 0 0] ++ (giveT ++ takeT 3 9 2)
/-- the heap from byte 16 on, the stack from 4096 down, no free block -/
def exS : St := ⟨fun r => if r = 30 then 24 else if r = 31 then 4096 else 0, fun _ => 0, 0, LinkLay.lin 0⟩
def exH0 : Hp := ⟨24, fun a => if a = 16 then some 0 else none⟩

theorem exC_give : At exC 4 giveT := by
  intro i hi; simp only [exC]; rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]; congr 1; simp
theorem exC_take : At exC 9 (takeT 3 9 2) := by
  intro i _; simp only [exC, ← List.append_assoc]; rw [List.getElem?_append_right (by simp [giveT])]; congr 1 <;> simp [giveT]
theorem ex_link {s : St} (hb : s.b = 0) (hl : s.ly = LinkLay.lin 0) {pc : Nat} (h : pc < 9) : s.b + s.lo (pc + 1) < 2 ^ 64 := by
  rw [hb, St.lo_lin hl]; omega
theorem hi_link {hb : Nat} {H : Hp} {s : St} (h : HI hb H s) (pc : Nat) : HI hb H (link s pc) := by
  unfold link wr; simpa [HI, upd_ne] using h

/-- a target whose words are all of memory -/
def exK : LayW := ⟨0, 0, 2 ^ 64, 0, 0, 0, 0, fun _ => none⟩

/-- **every theorem here used once, on one program**: it runs to its stop, and the second list lies where the first one was -/
theorem ex_call : ∃ k s', run exC k (0, exS) = some (3, s') ∧ s'.m 4088 = 16 ∧ s'.m 4080 = 16 ∧ (s'.x 31).toNat = 4080 := by
  have cells : ∀ n, n ≤ 2 ^ 64 → Cells exK 16 n := fun n hn a h1 h2 h3 => ⟨Nat.zero_le _, by simp only [exK]; omega, h3⟩
  have hI0 : HI 16 exH0 exS := ⟨rfl, fun a v h1 h2 h3 => by
    have : v = 0 := by simp only [exH0] at h3; split at h3 <;> simp_all
    subst this; rfl⟩
  -- the first list
  obtain ⟨H1, t1, tp1, m1, A1⟩ : ∃ H1, takeS 16 2 4096 exH0 = some (16, H1) ∧ H1.top = 56 ∧ H1.m 48 = some 0 ∧ ∀ y v, H1.m y = some v → y % 8 = 0 := by
    refine ⟨_, rfl, rfl, rfl, fun y v h => ?_⟩
    simp only [exH0] at h; repeat (split at h <;> first | (subst y; rfl) | skip)
    all_goals simp_all
  obtain ⟨k1, s1, r1, T1⟩ := take_HI (KL := exK) (tgt := 3) (hb := 16) (κ := 2) (s := link exS 0) exC_take rfl (hi_link hI0 0) (by decide) (by decide) t1 (cells _ (by decide)) (by decide) (by decide) (by decide) (fun y v h => by simp only [exH0] at h; split at h <;> simp_all)
  have c1 := (call_run (C := exC) (pc := 0) (L := 9) rfl (ex_link rfl rfl (by decide)) rfl (by decide) (by decide) r1).1
  have b1 : s1.b = 0 := (run_star c1).b
  have w1 : s1.ly = LinkLay.lin 0 := (run_star c1).w
  have x1 : s1.x 0 = 0 := T1.regs 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p1 : (s1.x 31).toNat = 4088 := T1.sp
  have q1 : s1.m 4088 = 16 := T1.top
  -- it is freed
  have l5 : (link s1 1).x 5 = 16 := by unfold link wr; simpa [upd_ne] using T1.t0
  obtain ⟨H2, g, tp2, m2, n2, A2⟩ : ∃ H2, giveS 16 16 H1 = some H2 ∧ H2.top = 56 ∧ H2.m 48 = some 40 ∧ H2.m 16 = some 0 ∧
      ∀ y v, H2.m y = some v → y % 8 = 0 := by
    refine ⟨_, by simp only [giveS, hread, tp1, show 16 ≤ 56 - 8 ∧ 56 - 8 < 56 by decide, show 56 - 8 = 48 by decide, m1, Option.map_some]; rfl, rfl, rfl, rfl, fun y v h => ?_⟩
    simp only at h; split at h
    · subst y; rfl
    · split at h
      · subst y; rfl
      · exact A1 y v h
  obtain ⟨s2, r2, I2, y2, z2⟩ := give_HI (K := exK) (hb := 16) (s := link s1 1) exC_give (hi_link T1.hi 1) (by rw [tp1]; decide) (cells _ (by rw [tp1]; decide)) (by rw [tp1])
    (by rw [l5]; decide) (by rw [l5, tp1]; decide) (by rw [l5]; exact g)
  have c2 := (call_run (C := exC) (pc := 1) (L := 4) rfl (ex_link b1 w1 (by decide)) b1.symm (by decide) (by decide) r2).1
  have b2 : s2.b = 0 := (run_star c2).b.trans b1
  have w2 : s2.ly = LinkLay.lin 0 := (run_star c2).w.trans w1
  have x2 : s2.x 0 = 0 := (y2 0 (by decide)).trans (by unfold link wr; simpa [upd_ne] using x1)
  have p2 : (s2.x 31).toNat = 4088 := by rw [y2 31 (by decide)]; unfold link wr; simpa [upd_ne] using p1
  have q2 : s2.m 4088 = 16 := (z2 4088 (.inr (by rw [tp1]; decide))).trans (by unfold link wr; simpa using q1)
  -- the second list
  have lp : ((link s2 2).x 31).toNat = 4088 := by unfold link wr; simpa [upd_ne] using p2
  obtain ⟨H3, t3, tp3⟩ : ∃ H3, takeS 16 2 4088 H2 = some (16, H3) ∧ H3.top = 56 := by
    have h := takeS_reuse (hb := 16) (κ := 2) (sp := 4088) (H := H2) (d := 40) (n := 0) (by simp [hread, tp2, m2]) (by decide) (by rw [tp2]; decide)
      (by rw [tp2]; simp [hread, tp2, n2])
    rw [tp2] at h; exact h
  obtain ⟨k3, s3, r3, T3⟩ := take_HI (KL := exK) (tgt := 3) (hb := 16) (κ := 2) (s := link s2 2) exC_take (by unfold link wr; simpa [upd_ne] using x2) (hi_link I2 2)
    (by rw [tp2]; decide) (by rw [lp]; decide) (by rw [lp]; exact t3) (cells _ (by rw [lp]; decide)) (by decide) (by rw [tp2]) (by rw [lp]) A2
  have c3 := (call_run (C := exC) (pc := 2) (L := 9) rfl (ex_link b2 w2 (by decide)) b2.symm (by decide) (by decide) r3).1
  refine ⟨(k1 + 2) + ((4 + 2) + (k3 + 2)), s3, by rw [run_add c1, run_add c2, c3], ?_, ?_, ?_⟩
  · refine (T3.mem 4088 (.inr (by rw [tp3]; decide)) (by rw [lp]; decide)).trans (by unfold link wr; simpa using q2)
  · have := T3.top; rwa [lp] at this
  · have := T3.sp; rwa [lp] at this
end CallProbe
