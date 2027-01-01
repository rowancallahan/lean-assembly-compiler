/- Nano/Run/PushEV: **the push** (`bpushT`): it writes the number where the block has room; a full list is moved by the routine `growT` first.  `fin2_bpush`: the push does what `bpushF` says;
`fin2_bpushK`: where `bpushFF` fails, the run ends at the stub of that failure, word 6 (the list has the largest size) or word 1 (no memory). -/
import Nano.Run.AllocEV
import Nano.Run.GrowRun
namespace Templates
open CallProbe SimW SafeRun
section
variable {KL : LayW} {C : List J} {hb E0 q : Nat} {s : St} {H H' : Hp}

/-- a list that has moved: the top is still below the stack pointer, and no odd address is written -/
theorem growS_top {r sp : Nat} {b a : UInt64} (h : growS hb b r sp H = some (a, H')) (al : H.top % 8 = 0) (A : HAl H) (hb8 : b.toNat % 8 = 0) :
    H'.top + 8 ≤ sp ∧ H'.top % 8 = 0 ∧ HAl H' := by
  simp only [growS, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  case isFalse => cases h
  case isTrue =>
  obtain ⟨⟨a', H1⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t1, -, t3, t4, -⟩ := takeS_top ht al A
  unfold moveS at h; split at h
  case isFalse => cases h
  case isTrue hF =>
  obtain ⟨⟨-, f2, -, -⟩, -⟩ := hF
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h f2
  obtain ⟨H2, hg, -, rfl⟩ := h
  have A4 : HAl (copyH a'.toNat b.toNat r H1) := fun y v hv => by
    simp only [copyH] at hv; split at hv
    · omega
    · split at hv
      · omega
      · exact t4 y v hv
  obtain ⟨g1, g2⟩ := giveS_top hg A4 hb8
  rw [g1]; exact ⟨t1, t3, g2⟩

/-- the first six words: x5 = the list, x6 = the number, x7 = the length with it, x14 = the block's room.  (The new length comes first because the ARM encoder knows `bgeu` over a call, not `bltu`) -/
theorem push_open {b n r : UInt64} (hC : At C q (bpushT 53 q)) (hR : HRel hb s H) (K : StkOK KL hb E0 2 s) (A : HAl H) (he : E0 < 2 ^ 62)
    (hB : s.m ((s.x 31).toNat + 8) = b) (hi : bufInfo hb H b = some (n, r)) :
    ∃ s', SStarX KL C (q, s) (q + 6, s') ∧ s'.m = s.m ∧ (s'.x 31).toNat = (s.x 31).toNat + 8 ∧ s'.x 5 = b ∧ s'.x 6 = s.m (s.x 31).toNat ∧ s'.x 7 = n + 1 ∧ s'.x 14 = r ∧
      ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 14 → i ≠ 31 → s'.x i = s.x i := by
  obtain ⟨hbb, hrl, hrc, hlc, hcap⟩ := bufInfo_spec hi
  have ht := K.top; have h31 : hb ≤ (s.x 31).toNat := by have := hR.hbTop; have := hR.topSp; omega
  have l := hread_lt hrc
  have en1 : UInt64.ofNat (n.toNat + 1) = n + 1 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp)
  have ln := hread_lt hrl; have h62 := hR.topSp
  refine ⟨put (put (put (put (put (put s 6 (s.m (s.x 31).toNat)) 5 b) 31 (UInt64.ofNat ((s.x 31).toNat + 8))) 7 n) 14 r) 7 (UInt64.ofNat (n.toNat + 1)), ?_, rfl, by simp only [put_x]; simp; omega,
    by simp, by simp, by simp [en1], by simp, fun i h5 h6 h7 h14 h31 => by simp [h5, h6, h7, h14, h31]⟩
  refine Templates.SStarX.ld ((hC 0 (by simp [bpushT])).trans rfl) (s.x 31).toNat (by omega) (by simpa using K.wok h31 (i := 0) (by omega)) (by decide) ?_
  refine Templates.SStarX.ld ((hC 1 (by simp [bpushT])).trans rfl) ((s.x 31).toNat + 8) (by simp) (K.wok h31 (i := 1) (by omega)) (by decide) ?_
  refine Templates.SStarX.addi ((hC 2 (by simp [bpushT])).trans rfl) ((s.x 31).toNat + 8) (by simp) (by omega) (by decide) ?_
  refine Templates.SStarX.ld ((hC 3 (by simp [bpushT])).trans rfl) b.toNat (by simp [hB]) (hread_wok hR K A hrl) (by decide) ?_
  refine Templates.SStarX.ld ((hC 4 (by simp [bpushT])).trans rfl) (b.toNat + 8) (by simp [hB]) (hread_wok hR K A hrc) (by decide) ?_
  simp only [put_m, hB, hread_mem hR hrl, hread_mem hR hrc]
  exact Templates.SStarX.addi ((hC 5 (by simp [bpushT])).trans rfl) (n.toNat + 1) (by simp) (by have := K.a31; omega) (by decide) (.refl _)

/-- the last four words of a push, for a routine written by hand too: the number in x6 goes behind the list in the block x5, whose length with it is in x7 -/
def putT : List J := [.slli 15 7 3, .alu 1 15 15 5, .sd 6 15 8, .sd 7 5 0]

theorem push_tail (hC : At C q (bpushT 53 q)) : At C (q + 8) putT := by
  intro i hi; have := hC (8 + i) (by simp [bpushT, putT] at hi ⊢; omega)
  rw [show q + 8 + i = q + (8 + i) by omega, this]; simp only [putT, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem putS_al {a n v : UInt64} (A : HAl H) (ha : a.toNat % 8 = 0) : HAl (putS a n v H).2 := by
  intro y w hw; simp only [putS] at hw; split at hw
  · omega
  · split at hw
    · omega
    · exact A y w hw

/-- `n` numbers were there -/
theorem put_run {a n v : UInt64} (hC : At C q putT) (I : HI hb H s) (h5 : s.x 5 = a) (h6 : s.x 6 = v) (h7 : s.x 7 = n + 1) (cl : Cells KL hb H.top)
    (hF : hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 24 + 8 * n.toNat ≤ H.top) (h62 : H.top < 2 ^ 62) :
    ∃ s', SStarX KL C (q, s) (q + 4, s') ∧ HI hb (putS a n v H).2 s' ∧ (∀ i, i ≠ 7 → i ≠ 15 → s'.x i = s.x i) ∧ ∀ y, y < hb ∨ H.top ≤ y → s'.m y = s.m y := by
  obtain ⟨f1, f2, f3⟩ := hF
  have e1 : (n + 1).toNat = n.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have en : ((n + 1) <<< (3 : UInt64)).toNat = 8 * n.toNat + 8 := by rw [UInt64.toNat_shiftLeft, e1]; simp [Nat.shiftLeft_eq]; omega
  have e15 : (aluf 1 ((n + 1) <<< Nat.toUInt64 3) a).toNat = 8 * n.toNat + 8 + a.toNat := by show ((n + 1) <<< (3 : UInt64) + a).toNat = _; rw [UInt64.toNat_add, en]; omega
  refine ⟨poke (poke (put (put s 15 ((n + 1) <<< Nat.toUInt64 3)) 15 (aluf 1 ((n + 1) <<< Nat.toUInt64 3) a)) (a.toNat + 16 + 8 * n.toNat) v) a.toNat (n + 1), ?_, ⟨?_, fun y w y1 y2 hw => ?_⟩,
    fun i _ i15 => by simp [i15], fun y hy => ?_⟩
  · refine Templates.SStarX.slli ((hC 0 (by simp [putT])).trans rfl) (by decide) ?_
    refine Templates.SStarX.alu ((hC 1 (by simp [putT])).trans rfl) (by decide) ?_
    simp only [put_x, h5, h7, ite_true, show ((5 : Nat) = 15) = False by decide, ite_false]
    refine Templates.SStarX.sd ((hC 2 (by simp [putT])).trans rfl) (a.toNat + 16 + 8 * n.toNat) (by simp only [put_x, ite_true, e15]; omega) (cl _ (by omega) (by omega) (by omega)) (by decide) ?_
    refine Templates.SStarX.sd ((hC 3 (by simp [putT])).trans rfl) a.toNat (by simp [h5]) (cl _ (by omega) (by omega) f2) (by decide) ?_
    simp [h6, h7]; exact .refl _
  · show _ = H.top; simp only [poke_x, put_x]; simpa using I.1
  · simp only [poke_m, put_m]; simp only [putS] at hw y2
    split at hw
    · rename_i e; rw [ite_eq_left e]; exact Option.some.inj hw
    · rename_i e; rw [ite_eq_right e]; split at hw
      · rename_i e; rw [ite_eq_left e]; exact Option.some.inj hw
      · rename_i e; rw [ite_eq_right e]; exact I.2 y w y1 y2 hw
  · simp only [poke_m, put_m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- behind the first seven words of the push of a full list: the call of `growT` finds what it needs -/
theorem push_call {b n r : UInt64} (R : Routines C) (hC : At C q (bpushT 53 q)) (z0 : s.x 0 = 0) (hR : HRel hb s H) (K : StkOK KL hb E0 2 s) (A : HAl H) (he : E0 < 2 ^ 62) (hC18 : C.length < 2 ^ 18)
    (hB : s.m ((s.x 31).toNat + 8) = b) (hi : bufInfo hb H b = some (n, r)) (hf : ¬ n.toNat < r.toNat) :
    ∃ s', SStarX KL C (q, s) (q + 7, s') ∧ s'.m = s.m ∧ (s'.x 31).toNat = (s.x 31).toNat + 8 ∧ (∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 14 → i ≠ 31 → s'.x i = s.x i) ∧
      SStarX KL C (q + 7, s') (53, link s' (q + 7)) ∧ GrowIn KL C hb (link s' (q + 7)) H b n r := by
  obtain ⟨s1, r1, m1, x31, x5, x6, x7, x14, xr⟩ := push_open hC hR K A he hB hi
  have hj : C[q + 7]? = some (.jal 1 (((53 : Nat) : Int) - ((q + 7 : Nat) : Int))) := (hC 7 (by simp [bpushT])).trans rfl
  have l := R.lt; have lq := (List.getElem?_eq_some_iff.1 hj).1
  have ht := K.top; have h1 := hR.hbTop; have h2 := hR.topSp; have h3 := hR.hb16
  obtain ⟨-, -, -, hlc, hcap⟩ := bufInfo_spec hi
  have e1 : (n + 1).toNat = n.toNat + 1 := by have := K.a31; rw [UInt64.toNat_add]; simp; omega
  refine ⟨s1, r1.trans ?_, m1, x31, xr, ?_, ?_⟩
  · refine Templates.SStarX.bgeu (off := 2) ((hC 6 (by simp [bpushT])).trans rfl) (by decide) (fun h => absurd (by rw [x7, x14, e1] at h; omega) hf) (fun _ => .refl _)
  · refine .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega) ?_ (.refl _)
    rw [s_jal hj, wr_put (by decide)]; simp only [link]; congr 2; omega
  · have y : ∀ i, i ≠ 1 → (link s1 (q + 7)).x i = s1.x i := fun i h => link_x _ _ h
    refine ⟨by rw [y 0 (by decide), xr 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact z0,
      ⟨by rw [y 30 (by decide), xr 30 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hR.t5, by rw [link_m, m1]; exact hR.cells⟩, by omega, hR.top8,
      by rw [y 31 (by decide), x31]; have := K.a31; omega, A, ?_, hC18, by rw [y 31 (by decide), x31, link_m, m1]; exact hB, hi, hf⟩
    rw [y 31 (by decide), x31]; intro y h1 h2 h3
    exact ⟨by have := K.lo; omega, by have := K.hi; omega, h3⟩

/-- **the push does what `bpushF` says** -/
theorem fin2_bpush {Inv : St → Prop} (R : Routines C) (hcb : ∀ s, Inv s → LinkOK C s) (hC18 : C.length < 2 ^ 18) (he : E0 < 2 ^ 62) (hC : At C q (bpushT 53 q)) :
    Fin2S KL C q 12 Inv hb E0 (bpushF hb) := by
  intro s2 H2 v H3 I2 z2 hR hl K2 A2 hF
  simp only [bpushF, Option.bind_eq_some_iff] at hF
  obtain ⟨⟨n, r⟩, hbi, hF⟩ := hF
  obtain ⟨hbb, hrl, hrc, hlc, hcap⟩ := bufInfo_spec hbi
  have hal := bufInfo_al hbi
  have ht := K2.top; have h1 := hR.hbTop; have h2 := hR.topSp; have h3 := hR.hb16
  have cl : ∀ T, T ≤ (s2.x 31).toNat → Cells KL hb T := fun T hT y y1 y2 y3 => ⟨by have := K2.lo; omega, by have := K2.hi; omega, y3⟩
  simp only at hF hlc hcap hrc hrl
  split at hF
  · -- there is room
    rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hF)
    have e1 : (n + 1).toNat = n.toNat + 1 := by have := K2.a31; rw [UInt64.toNat_add]; simp; omega
    obtain ⟨s1, r1, m1, x31, x5, x6, x7, x14, xr⟩ := push_open hC hR K2 A2 he rfl hbi
    obtain ⟨s3, r3, I3, y3, o3⟩ := put_run (KL := KL) (H := H2) (push_tail hC) ⟨by rw [xr 30 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hR.t5, by rw [m1]; exact hR.cells⟩ x5 x6 x7
      (cl _ h2) ⟨hbb, by omega, by omega⟩ (by omega)
    have y31 : (s3.x 31).toNat = (s2.x 31).toNat + 8 := by rw [y3 31 (by decide) (by decide), x31]
    refine ⟨s3, r1.trans (Templates.SStarX.bgeu (off := 2) ((hC 6 (by simp [bpushT])).trans rfl) (by decide) (fun _ => r3) (fun h => by rw [x7, x14, e1] at h; omega)), y31,
      by rw [o3 _ (by omega), m1], by rw [y3 5 (by decide) (by decide), x5], ⟨h3, h1, (by show H2.top ≤ _; omega), hR.top8, I3⟩, ?_,
      fun i i5 i6 i7 i14 i15 i31 _ _ _ _ => by rw [y3 i i7 i15, xr i i5 i6 i7 i14 i31], fun y y1 y2 => by rw [o3 y (by omega), m1]⟩
    exact putS_al A2 hal
  · split at hF
    · cases hF
    -- the list moves
    rename_i hlt hrm
    obtain ⟨⟨a, H1⟩, hg, hF⟩ := Option.map_eq_some_iff.1 hF
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
    obtain ⟨s1, r1, m1, x31, xr, -, G⟩ := push_call (KL := KL) R hC z2 hR K2 A2 he hC18 rfl hbi hlt
    have b1 : s1.b = s2.b := r1.star.b
    have w1 : s1.ly = s2.ly := r1.star.w
    have lk : LinkOK C s1 := fun n off h => by rw [b1, St.w_eq w1]; exact hcb s2 I2 n off h
    have hj : C[q + 7]? = some (.jal 1 (((53 : Nat) : Int) - ((q + 7 : Nat) : Int))) := (hC 7 (by simp [bpushT])).trans rfl
    have e31 : ((link s1 (q + 7)).x 31).toNat = (s2.x 31).toNat + 8 := by rw [link_x _ _ (by decide), x31]
    obtain ⟨g1, g2, g3⟩ := growS_top hg hR.top8 A2 hal
    obtain ⟨g4, g5, g6⟩ := growS_fit hg
    obtain ⟨s4, r4, G4, x7⟩ := grow_HI (KL := KL) (H' := H1) (a := a) R G (by omega) (by rw [e31]; exact hg) (K2.base.symm.trans b1.symm) lk
    have r5 := call_run hj (lk _ _ hj) (K2.base.symm.trans b1.symm) (by have := R.lt; omega) hC18 r4
    have hnr : n.toNat = r.toNat := by omega
    obtain ⟨s3, r3, I3, y3, o3⟩ := put_run (KL := KL) (H := H1) (v := s2.m (s2.x 31).toNat) (push_tail hC) G4.hi G4.t0 (by rw [G4.x6, e31, link_m, m1]; rfl) x7 (cl _ (by omega)) ⟨g4, g5, by omega⟩ (by omega)
    have gm := G4.mem; have gt := G4.top; rw [e31] at gm gt
    have y4 : ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 14 → i ≠ 15 → i ≠ 1 → i ≠ 10 → i ≠ 11 → i ≠ 30 → s4.x i = s1.x i := fun i i5 i6 i7 i14 i15 i1 i10 i11 i30 => by
      rw [G4.regs i i5 i6 i7 i10 i11 i14 i15 i30, link_x _ _ i1]
    refine ⟨s3, (r1.trans r5).trans r3, by rw [y3 31 (by decide) (by decide), y4 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x31],
      by rw [o3 _ (by omega)]; exact gt, by rw [y3 5 (by decide) (by decide)]; exact G4.t0,
      ⟨h3, (by show hb ≤ H1.top; omega), (by show H1.top ≤ _; rw [y3 31 (by decide) (by decide), y4 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x31]; omega), g2, I3⟩, ?_,
      fun i i5 i6 i7 i14 i15 i31 i1 i10 i11 i30 => by rw [y3 i i7 i15, y4 i i5 i6 i7 i14 i15 i1 i10 i11 i30, xr i i5 i6 i7 i14 i31],
      fun y y1 y2 => by rw [o3 y (by omega), gm y (by omega) y1 (by omega), link_m, m1]⟩
    exact putS_al g3 g5

/-- **no memory for the larger block**: to the out-of-memory stub, word 1 -/
theorem grow_room {b n r : UInt64} (R : Routines C) (h : GrowIn KL C hb s H b n r) (hr : r.toNat < maxRoom) (hF : growF hb b r.toNat ((s.x 31).toNat - 8) H = .error .room) :
    ∃ s', SStarX KL C (53, s) (1, s') ∧ (∀ q, q ≠ 1 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 10 → q ≠ 14 → q ≠ 15 → q ≠ 30 → q ≠ 31 → s'.x q = s.x q) ∧
      ∀ y, y < hb ∨ (s.x 31).toNat - 8 ≤ y → s'.m y = s.m y := by
  obtain ⟨-, -, -, pT, -, -⟩ := grow_parts R.grow
  have l := R.lt; have l18 := h.short
  obtain ⟨sp1, sp2, sp3⟩ := h.sp
  unfold growF at hF
  rcases bind_cap hF with hF | ⟨i, hi, hF⟩
  · exact absurd hF (ofO_ne_cap (by decide) _)
  replace hi : sizeFrom nSizes 0 r.toNat = some i := by cases e : sizeFrom nSizes 0 r.toNat <;> rw [e] at hi <;> cases hi; rfl
  split at hF
  case isFalse => cases hF
  case isTrue hi1 =>
  rcases bind_cap hF with hF | ⟨_, _, hF⟩
  case inr => exact absurd hF (ofO_ne_cap (by decide) _)
  obtain ⟨s1, r1, m1, x31, x10, aS, xr⟩ := grow_size (KL := KL) R h (takeF_down hF) hi hi1 hr
  have hj : C[72]? = some (.jal 1 (((29 : Nat) : Int) - ((72 : Nat) : Int))) := (pT 2 (by simp)).trans rfl
  have y : ∀ q, q ≠ 1 → (link s1 72).x q = s1.x q := fun q hq => link_x _ _ hq
  have j1 : SStarX KL C (72, s1) (29, link s1 72) := .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
    (by rw [s_jal hj, wr_put (by decide)]; rfl) (.refl _)
  obtain ⟨s2, r2, x2, m2⟩ := take_room (KL := KL) (s := link s1 72) (H := H) R.take hi1 (by obtain ⟨g1, g2, g3⟩ := aS; exact ⟨by rw [y 14 (by decide)]; exact g1, by rw [y 15 (by decide)]; exact g2,
      by rw [y 7 (by decide)]; exact g3⟩) (by rw [y 0 (by decide), xr 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x0)
    ⟨by rw [y 30 (by decide), xr 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.heap.1, by rw [link_m, m1]; exact h.heap.2⟩ h.hb0
    (by rw [y 31 (by decide), x31]; have := h.al; omega) l18 h.al (by rw [y 31 (by decide), x31]; intro y q1 q2 q3; exact h.cells y q1 (by omega) q3) h.odd (by rw [y 31 (by decide), x31]; exact hF)
  refine ⟨s2, r1.trans (j1.trans r2), fun q q1 q5 q6 q7 q10 q14 q15 q30 q31 => by rw [x2 q q5 q6 q7 q14 q15 q30 q31, y q q1, xr q q5 q6 q7 q10 q14 q15 q31],
    fun z hz => by rw [m2 z (by rw [y 31 (by decide), x31]; exact hz), link_m, m1]⟩

/-- **where the push fails**, the run ends at the stub of the failure -/
theorem fin2_bpushK {fk : Fail} {tg p : Nat} {Inv G : St → Prop} (R : Routines C) (hC18 : C.length < 2 ^ 18) (he : E0 < 2 ^ 62)
    (hk : fk ≠ .stuck) (t1 : fk = .room → tg = 1) (t6 : fk = .cap → tg = 6) (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (hC : At C q (bpushT 53 q)) :
    Fin2Cap fk tg KL C q p Inv G hb E0 (bpushFF hb) := by
  intro s2 H2 I2 z2 hR hl K2 A2 h8 hF
  have nb : fk ≠ .big := fun e => absurd (e ▸ hF) (bpushFF_big _ _ _ _ _)
  unfold bpushFF at hF
  rcases bind_cap hF with hF | ⟨⟨n, r⟩, hbi, hF⟩
  · exact absurd hF (ofO_ne_cap hk _)
  replace hbi : bufInfo hb H2 (s2.m ((s2.x 31).toNat + 8)) = some (n, r) := by cases e : bufInfo hb H2 (s2.m ((s2.x 31).toNat + 8)) <;> rw [e] at hbi <;> cases hbi; rfl
  simp only at hF; split at hF
  · cases hF
  rename_i hlt
  obtain ⟨s1, r1, m1, x31, xr, j1, G1⟩ := push_call (KL := KL) R hC z2 hR K2 A2 he hC18 rfl hbi hlt
  have e31 : ((link s1 (q + 7)).x 31).toNat = (s2.x 31).toNat + 8 := by rw [link_x _ _ (by decide), x31]
  -- both ends keep x0, x8, x28, x29 and the memory outside of the heap and the free stack
  have fin : ∀ s3, SStarX KL C (53, link s1 (q + 7)) (tg, s3) → (∀ i, i ≠ 1 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 14 → i ≠ 15 → i ≠ 30 → i ≠ 31 → s3.x i = (link s1 (q + 7)).x i) →
      (∀ y, y < hb ∨ (s2.x 31).toNat ≤ y → s3.m y = (link s1 (q + 7)).m y) → ∃ s3, SStarX KL C (q, s2) (tg, s3) ∧ G s3 ∧ Z0 fk s3 := fun s3 r3 x3 m3 => by
    have r4 := r1.trans (j1.trans r3)
    have x : ∀ i, i ≠ 1 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 14 → i ≠ 15 → i ≠ 30 → i ≠ 31 → s3.x i = s2.x i := fun i i1 i5 i6 i7 i10 i14 i15 i30 i31 => by
      rw [x3 i i1 i5 i6 i7 i10 i14 i15 i30 i31, link_x _ _ i1, xr i i5 i6 i7 i14 i31]
    refine ⟨s3, r4, hG _ (hI s2 s3 I2 (x 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (x 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (x 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) r4.star.b r4.star.w fun y hy => ?_),
      (x 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans z2, fun e => absurd e nb⟩
    rw [m3 y (by omega), link_m, m1]
  split at hF
  · rename_i hrm; cases hF
    obtain ⟨s3, r3, m3, x3⟩ := grow_cap (KL := KL) R G1 hrm
    exact fin s3 (by rw [t6 rfl]; exact r3) (fun i _ i5 i6 i7 i10 _ _ _ i31 => x3 i i5 i6 i7 i10 i31) fun y _ => by rw [m3]
  · rename_i hrm
    have hF := map_cap hF
    cases fk with
    | stuck => exact absurd rfl hk
    | big => exact absurd rfl nb
    | cap =>
      exfalso; unfold growF at hF
      rcases bind_cap hF with hF | ⟨i, -, hF⟩
      · exact absurd hF (ofO_ne_cap hk _)
      split at hF
      · rcases bind_cap hF with hF | ⟨_, _, hF⟩
        · exact takeF_cap _ _ _ _ hF
        · exact absurd hF (ofO_ne_cap hk _)
      · cases hF
    | room =>
      obtain ⟨s3, r3, x3, m3⟩ := grow_room (KL := KL) R G1 (by omega) (by rw [e31]; exact hF)
      exact fin s3 (by rw [t1 rfl]; exact r3) x3 fun y hy => m3 y (by rw [e31]; exact hy)
end
end Templates
