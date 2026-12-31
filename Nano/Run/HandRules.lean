/- Nano/Run/HandRules: **how to prove the machine code of a routine** (`Placed`): one rule per instruction (`SStarX.ld` .., Nano/Run/StarRules), to be used from the first instruction to the last, and
`placed_of`, which says what a routine finds when it is called (`Called`) and what it must leave (`Returned`). -/
import Nano.Run.HandCode
import Nano.Run.StarRules
import Nano.Run.PushEV
namespace Templates
open CallProbe SimW

/-! ## the calling convention -/

/-- **what a routine finds**: p argument words on the stack, the last one at x31; the heap `H` between hb and x30; the stack ends at `E0`; the return address in x1 -/
structure Called (KL : LayW) (IG : St → Prop) (hb E0 p : Nat) (s : St) (args : List UInt64) (H : Hp) (ret : Nat) : Prop where
  inv : IG s
  x0 : s.x 0 = 0
  heap : HRel hb s H
  len : args.length = p
  arg : ∀ i, i < p → s.m ((s.x 31).toNat + 8 * (p - 1 - i)) = args.getD i 0
  room : (s.x 31).toNat + 8 * p ≤ E0
  link : s.x 1 = UInt64.ofNat (s.b + s.lo ret)
  link64 : s.b + s.lo ret < 2 ^ 64
  lo : KL.lo ≤ hb
  hi : E0 ≤ KL.hi
  base : s.b = KL.base
  sp8 : (s.x 31).toNat % 8 = 0
  cells : HAl H

/-- **what it must leave**: the q result words in place of the arguments, the last one in x5 too, the heap `H'`, and everything else as it was: x8, x28, x29, the
memory below the heap and above the arguments -/
structure Returned (hb p q : Nat) (s s' : St) (vs : List UInt64) (H' : Hp) : Prop where
  x0 : s'.x 0 = 0
  x8 : s'.x 8 = s.x 8
  x28 : s'.x 28 = s.x 28
  x29 : s'.x 29 = s.x 29
  sp : (s'.x 31).toNat = (s.x 31).toNat + 8 * p - 8 * q
  len : vs.length = q
  res : ∀ i, i < q → s'.m ((s.x 31).toNat + 8 * p - 8 * (i + 1)) = vs.getD i 0
  heap : HRel hb s' H'
  cells : HAl H'
  top : TopR q s'
  above : ∀ a, (s.x 31).toNat + 8 * p ≤ a → s'.m a = s.m a
  below : ∀ a, a < hb → s'.m a = s.m a

/-- what it must leave when it stops: x8 may be lost -/
structure Stopped (hb p : Nat) (s s' : St) : Prop where
  x0 : s'.x 0 = 0
  x28 : s'.x 28 = s.x 28
  x29 : s'.x 29 = s.x 29
  above : ∀ a, (s.x 31).toNat + 8 * p ≤ a → s'.m a = s.m a
  below : ∀ a, a < hb → s'.m a = s.m a

/-- **the rule for a routine's code**: where `run` gives a result the code goes back with it, and where `run` stops it goes to the stub for this kind of stop;
`nb`: it never stops for a Nat of 2^64 or more -/
theorem placed_of {p q : Nat} {c : RCode} {g : HandRun} (good : ∀ L, GL (c L)) (ne : ∀ L, c L ≠ []) (keeps : ∀ L, (c L).all dstOk = true)
    (nb : ∀ hb args sp H, g.run hb args sp H ≠ .error .big)
    (h : ∀ KL C IG hb E0 L, Host KL C IG hb E0 → At C L (c L) → ∀ s args H ret, Called KL IG hb E0 p s args H ret →
      (∀ vs H', g.run hb args (s.x 31).toNat H = .ok (vs, H') → ∃ s', SStarX KL C (L, s) (ret, s') ∧ Returned hb p q s s' vs H') ∧
      (∀ fk, fk ≠ .stuck → g.run hb args (s.x 31).toNat H = .error fk → ∃ s', SStarX KL C (L, s) (stubW fk, s') ∧ Stopped hb p s s')) : Placed p q c g := by
  refine ⟨fun KL C IG hb E0 L hH hA => ⟨⟨fun s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩,
    fun fk hk => ⟨fun s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩⟩, good, ne, keeps⟩
  · obtain ⟨s', r, R⟩ := (h KL C IG hb E0 L hH hA s args H ret ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11, a12, a13, a14⟩).1 vs H' (by
      simp only [oD] at a15; revert a15; cases g.run hb args (s.x 31).toNat H with
      | ok r => simp
      | error e => simp)
    have hs := r.star
    exact ⟨s', r, hH.ig s s' a1 R.x28 R.x29 hs.b hs.w fun a ha => by
        rcases Nat.lt_or_ge a hb with q | q
        · exact R.below a q
        · exact R.above a (by omega), R.x0, R.sp, R.len, R.res, R.x8, R.heap, R.cells, R.top, R.above⟩
  · obtain ⟨s', r, R⟩ := (h KL C IG hb E0 L hH hA s args H ret ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11, a12, a13, a14⟩).2 fk hk a15
    have hs := r.star
    exact ⟨s', r, hH.ig s s' a1 R.x28 R.x29 hs.b hs.w fun a ha => by
        rcases Nat.lt_or_ge a hb with q | q
        · exact R.below a q
        · exact R.above a (by omega), R.x0, fun e => absurd (e ▸ a15) (nb _ _ _ _)⟩

/-- a word of the heap that `run` reads: the memory has it, and the code may read it -/
theorem Called.word {KL : LayW} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret) {a : Nat} {v : UInt64}
    (hr : hread hb H a = some v) : s.m a = v ∧ wok KL a ∧ a + 8 ≤ (s.x 31).toNat ∧ hb ≤ a := by
  have l := hread_lt hr
  have e : H.m a = some v := by unfold hread at hr; rwa [ite_eq_left l] at hr
  have := h.cells a v e; have := h.heap.top8; have := h.heap.topSp; have := h.room; have := h.lo; have := h.hi
  exact ⟨hread_mem h.heap hr, ⟨by omega, by omega, by omega⟩, by omega, l.1⟩
/-- a word of the arguments -/
theorem Called.slot {KL : LayW} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret) {i : Nat} (hi : i < p) :
    wok KL ((s.x 31).toNat + 8 * i) := by
  have := h.heap.hbTop; have := h.heap.topSp; have := h.room; have := h.lo; have := h.hi; have := h.sp8
  exact ⟨by omega, by omega, by omega⟩

/-! ## the allocator, called from a routine.  `jal ra` writes x1: a routine that calls keeps its return address elsewhere -/

/-- what stays true from the call of a routine to its return, whatever it has done so far: the heap is `H`, the stack pointer in its place -/
structure Mid (KL : LayW) (C : List J) (hb E0 : Nat) (s : St) (H : Hp) : Prop where
  x0 : s.x 0 = 0
  heap : HRel hb s H
  cells : HAl H
  sp8 : (s.x 31).toNat % 8 = 0
  sp : (s.x 31).toNat ≤ E0
  lo : KL.lo ≤ hb
  hi : E0 ≤ KL.hi
  base : s.b = KL.base
  link : LinkOK C s
  len : C.length < 2 ^ 18
  s62 : (s.x 31).toNat + 8 < 2 ^ 62

theorem Called.mid {KL : LayW} {C : List J} {IG : St → Prop} {hb E0 p : Nat} {s : St} {args : List UInt64} {H : Hp} {ret : Nat} (h : Called KL IG hb E0 p s args H ret)
    (hH : Host KL C IG hb E0) (hp : 0 < p) : Mid KL C hb E0 s H :=
  ⟨h.x0, h.heap, h.cells, h.sp8, by have := h.room; omega, h.lo, h.hi, h.base, hH.link s h.inv, hH.len, by have := h.room; have := hH.e62; omega⟩

section
variable {KL : LayW} {C : List J} {hb E0 pc : Nat} {s : St} {H : Hp}

theorem Mid.cell (h : Mid KL C hb E0 s H) {a : Nat} (h1 : hb ≤ a) (h2 : a + 8 ≤ (s.x 31).toNat) (h3 : a % 8 = 0) : wok KL a :=
  ⟨by have := h.lo; omega, by have := h.hi; have := h.sp; omega, h3⟩
/-- registers and stack may change, as long as x0, the heap, its top and the code base stay -/
theorem Mid.keep (h : Mid KL C hb E0 s H) {s' : St} (x0 : s'.x 0 = 0) (x30 : s'.x 30 = s.x 30) (b : s'.b = s.b) (ly : s'.ly = s.ly) (sp8 : (s'.x 31).toNat % 8 = 0)
    (sp : (s'.x 31).toNat ≤ E0) (sp1 : H.top ≤ (s'.x 31).toNat) (s62 : (s'.x 31).toNat + 8 < 2 ^ 62) (hm : ∀ a, hb ≤ a → a < H.top → s'.m a = s.m a) : Mid KL C hb E0 s' H :=
  ⟨x0, HRel_stack h.heap x30 sp1 hm, h.cells, sp8, sp, h.lo, h.hi, by rw [b]; exact h.base, fun n off q => by rw [b, St.w_eq ly]; exact h.link n off q, h.len, s62⟩

/-- a register gets a value -/
theorem Mid.put (h : Mid KL C hb E0 s H) {r : Nat} (hr : r ≠ 0 ∧ r ≠ 30 ∧ r ≠ 31) (w : UInt64) : Mid KL C hb E0 (put s r w) H :=
  h.keep (by simpa [Ne.symm hr.1] using h.x0) (by simp [Ne.symm hr.2.1]) rfl rfl (by simpa [Ne.symm hr.2.2] using h.sp8) (by simpa [Ne.symm hr.2.2] using h.sp)
    (by simpa [Ne.symm hr.2.2] using h.heap.topSp) (by simpa [Ne.symm hr.2.2] using h.s62) fun _ _ _ => rfl
/-- a word of the stack is written -/
theorem Mid.stack (h : Mid KL C hb E0 s H) {a : Nat} (ha : H.top ≤ a) (w : UInt64) : Mid KL C hb E0 (poke s a w) H :=
  h.keep h.x0 rfl rfl rfl h.sp8 h.sp h.heap.topSp h.s62 fun _ _ q => ite_eq_right (by omega)
theorem Mid.word (h : Mid KL C hb E0 s H) {a : Nat} {v : UInt64} (hr : hread hb H a = some v) : s.m a = v ∧ wok KL a := by
  have l := hread_lt hr
  have e : H.m a = some v := by unfold hread at hr; rwa [ite_eq_left l] at hr
  have h8 := h.cells a v e; have := h.heap.top8; have := h.heap.topSp
  exact ⟨hread_mem h.heap hr, h.cell l.1 (by omega) h8⟩
/-- a word of the heap is written -/
theorem Mid.write (h : Mid KL C hb E0 s H) {a : Nat} (v : UInt64) (h1 : hb ≤ a) (h2 : a < H.top) (h3 : a % 8 = 0) :
    wok KL a ∧ Mid KL C hb E0 (poke s a v) ⟨H.top, fun c => if c = a then some v else H.m c⟩ := by
  have t1 := h.heap.top8; have t2 := h.heap.topSp
  refine ⟨h.cell h1 (by omega) h3, h.x0, ⟨h.heap.hb16, h.heap.hbTop, t2, t1, h.heap.t5, fun c u q1 q2 q3 => ?_⟩, fun c u q => ?_, h.sp8, h.sp, h.lo, h.hi, h.base, h.link, h.len, h.s62⟩
  · simp only [poke_m] at q3 ⊢; split at q3
    · rename_i e; rw [ite_eq_left e]; cases q3; rfl
    · rename_i e; rw [ite_eq_right e]; exact h.heap.cells c u q1 q2 q3
  · simp only at q; split at q
    · rename_i e; rw [e]; exact h3
    · exact h.cells c u q

/-- where a taken block lies -/
theorem takeS_at {κ sp : Nat} {a : UInt64} {H' : Hp} (h : takeS hb κ sp H = some (a, H')) (hA : HAl H) (h8 : H.top % 8 = 0) (hs : sp < 2 ^ 64) :
    hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ H.top ≤ H'.top := by
  unfold takeS at h; split at h
  case isFalse => cases h
  case isTrue hD =>
  have hd8 := hread_lt hD
  obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · unfold newS at h; split at h
    · cases h; simp only [UInt64.toNat_ofNat']; omega
    · cases h
  · split at h
    · obtain ⟨n, h2, h3⟩ := Option.map_eq_some_iff.1 h
      have l2 := hread_lt h2
      have e2 : H.m (hb + d.toNat) = some n := by unfold hread at h2; rwa [ite_eq_left l2] at h2
      have := hA _ _ e2
      cases h3; simp only [UInt64.toNat_ofNat']; omega
    · cases h

/-- **take a block for a new list**: `jal ra` to word 25.  Its address `a` is pushed and is in x5; x1, x6, x7, x14, x15 are lost -/
theorem SStarX.take (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((25 : Nat) - (pc : Int)))) {a : UInt64} {H' : Hp}
    (ht : takeS hb iniSize (s.x 31).toNat H = some (a, H')) :
    ∃ s', SStarX KL C (pc, s) (pc + 1, s') ∧ Mid KL C hb E0 s' H' ∧ (s'.x 31).toNat = (s.x 31).toNat - 8 ∧ s'.m ((s.x 31).toNat - 8) = a ∧ s'.x 5 = a ∧
      (∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r) ∧ (∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat - 8 → s'.m y = s.m y) ∧
      s'.b = s.b ∧ s'.ly = s.ly := by
  have e62 := h.s62; have hsp := h.sp; have r4 := h.heap.top8
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have lm : (link s pc).m = s.m := link_m s pc
  obtain ⟨t1, t2, t3, t4, h8⟩ := takeS_top ht r4 h.cells
  obtain ⟨s', r, T⟩ := new_HI (KL := KL) (s := link s pc) hR.new (by rw [lx 0 (by decide)]; exact h.x0)
    ⟨by rw [lx 30 (by decide)]; exact h.heap.t5, fun a v h1 h2 h3 => by rw [lm]; exact h.heap.cells a v h1 h2 h3⟩ (by have := h.heap.hb16; omega)
    (by rw [lx 31 (by decide)]; omega) (by rw [lx 31 (by decide)]; exact ht) (by rw [lx 31 (by decide)]; exact fun y h1 h2 h3 => h.cell h1 h2 h3) h.len r4
    (by rw [lx 31 (by decide)]; exact h.sp8) h.cells
  have sr := call_run (L := 25) hj (h.link _ _ hj) h.base.symm (by have := hR.lt; omega) h.len r
  obtain ⟨Hi, sp, top, t0, regs, mem⟩ := T
  rw [lx 31 (by decide)] at sp top mem
  rw [lm] at mem
  have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r := fun r q1 q5 q6 q7 q14 q15 q30 q31 => (regs r q5 q6 q7 q14 q15 q30 q31).trans (lx r q1)
  have hl := sr.star
  refine ⟨s', sr, ⟨(rg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0,
    ⟨h.heap.hb16, by have := h.heap.hbTop; omega, by omega, t3, Hi⟩, t4, by have := h.sp8; omega, by omega, h.lo, h.hi, hl.b.trans h.base, fun n off q => by
      rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by omega⟩, sp, top, t0, rg, mem, hl.b, hl.w⟩

/-- .. and when there is no room for it: the run ends at the stub for that, word 1 -/
theorem SStarX.take_room {p : Nat} (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((25 : Nat) - (pc : Int))))
    (ht : takeF hb iniSize (s.x 31).toNat H = .error .room) : ∃ s', SStarX KL C (pc, s) (stubW .room, s') ∧ Stopped hb p s s' := by
  have e62 := h.s62; have hsp := h.sp
  obtain ⟨s', r, z, -, e28, e29, hm⟩ := room_run (KL := KL) (L := 25) hj hR.new h.len h.heap h.x0 (fun y h1 h2 h3 => h.cell h1 h2 h3) (by omega) h.cells ht
  exact ⟨s', r, z, e28, e29, fun a ha => hm a (.inr (by omega)), fun a ha => hm a (.inl ha)⟩

/-- **give a block back**: `jal ra` to word 11, with its address in x5; x1, x6, x7, x14, x15 are lost -/
theorem SStarX.give (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((11 : Nat) - (pc : Int)))) {H' : Hp}
    (h5 : hb ≤ (s.x 5).toNat ∧ (s.x 5).toNat % 8 = 0 ∧ (s.x 5).toNat + 16 ≤ H.top) (hg : giveS hb (s.x 5) H = some H') :
    ∃ s', SStarX KL C (pc, s) (pc + 1, s') ∧ Mid KL C hb E0 s' H' ∧ (∀ r, r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s'.x r = s.x r) ∧ (∀ y, y < hb ∨ H.top ≤ y → s'.m y = s.m y) ∧
      s'.b = s.b ∧ s'.ly = s.ly := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have lm : (link s pc).m = s.m := link_m s pc
  have hsp := h.heap.topSp; have r4 := h.heap.top8
  obtain ⟨s', r, Hi, regs, mem⟩ := give_HI (K := KL) (s := link s pc) hR.give h.len (by rw [lx 0 (by decide)]; exact h.x0)
    ⟨by rw [lx 30 (by decide)]; exact h.heap.t5, fun a v h1 h2 h3 => by rw [lm]; exact h.heap.cells a v h1 h2 h3⟩ (by have := h.s62; omega) r4
    (fun y h1 h2 h3 => h.cell h1 (by omega) h3) h.cells (by rw [lx 5 (by decide)]; exact ⟨h5.1, h5.2.1⟩) (by rw [lx 5 (by decide)]; exact hg)
  have sr := call_run (L := 11) hj (h.link _ _ hj) h.base.symm (by have := hR.lt; omega) h.len r
  rw [lm] at mem
  have rg : ∀ r, r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → s'.x r = s.x r := fun r q1 q6 q7 q14 q15 => (regs r q6 q7 q14 q15).trans (lx r q1)
  have hl := sr.star
  have htp : H'.top = H.top ∧ ∀ a v, H'.m a = some v → a % 8 = 0 := giveS_top hg h.cells h5.2.1
  refine ⟨s', sr, ⟨(rg 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0, ⟨h.heap.hb16, by rw [htp.1]; exact h.heap.hbTop, by rw [htp.1, rg 31 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp,
    by rw [htp.1]; exact r4, Hi⟩, htp.2, by rw [rg 31 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.sp8, by rw [rg 31 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.sp, h.lo, h.hi, hl.b.trans h.base,
    fun n off q => by rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by rw [rg 31 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.s62⟩, rg, mem, hl.b, hl.w⟩

/-- what `growT` finds when a routine calls it at `pc` -/
theorem growIn {b n r : UInt64} (h : Mid KL C hb E0 s H) (h8 : H.top + 8 ≤ (s.x 31).toNat) (hw : (s.x 31).toNat + 8 ≤ E0) (hB : s.m (s.x 31).toNat = b) (hi : bufInfo hb H b = some (n, r))
    (hf : ¬ n.toNat < r.toNat) : GrowIn KL C hb (link s pc) H b n r := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have := h.s62; have := h.heap.hb16; have := h.sp8
  exact ⟨by rw [lx 0 (by decide)]; exact h.x0, ⟨by rw [lx 30 (by decide)]; exact h.heap.t5, h.heap.cells⟩, by omega, h.heap.top8, by rw [lx 31 (by decide)]; omega, h.cells,
    by rw [lx 31 (by decide)]; exact fun y h1 h2 h3 => ⟨by have := h.lo; omega, by have := h.hi; omega, h3⟩, h.len, by rw [lx 31 (by decide)]; exact hB, hi, hf⟩

/-- **move a full list**: `jal ra` to word 53, the list's address on top of the stack.  Then the block `a` is there and in x5, x6 = the word below the stack pointer, x7 = the length;
x1, x10, x11, x14, x15 are lost, and the word 16 bytes below the stack pointer -/
theorem SStarX.grow {b n r a : UInt64} {H' : Hp} (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((53 : Nat) - (pc : Int)))) (h8 : H.top + 8 ≤ (s.x 31).toNat)
    (hw : (s.x 31).toNat + 8 ≤ E0) (hB : s.m (s.x 31).toNat = b) (hi : bufInfo hb H b = some (n, r)) (hf : ¬ n.toNat < r.toNat) (hr : r.toNat < maxRoom)
    (hg : growS hb b r.toNat ((s.x 31).toNat - 8) H = some (a, H')) :
    ∃ s', SStarX KL C (pc, s) (pc + 1, s') ∧ Mid KL C hb E0 s' H' ∧ s'.x 5 = a ∧ s'.x 6 = s.m ((s.x 31).toNat - 8) ∧ s'.x 7 = n + 1 ∧ s'.m (s.x 31).toNat = a ∧
      (∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 30 → s'.x r = s.x r) ∧
      (∀ y, y < hb ∨ H'.top ≤ y → y ≠ (s.x 31).toNat → y ≠ (s.x 31).toNat - 16 → s'.m y = s.m y) ∧ s'.b = s.b ∧ s'.ly = s.ly := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have e31 : ((link s pc).x 31).toNat = (s.x 31).toNat := by rw [lx 31 (by decide)]
  obtain ⟨g1, g2, g3⟩ := growS_top hg h.heap.top8 h.cells (bufInfo_al hi)
  obtain ⟨g4, g5, g6⟩ := growS_fit hg
  obtain ⟨s', r', G, x7⟩ := grow_HI (KL := KL) (H' := H') (a := a) hR (growIn (pc := pc) h h8 hw hB hi hf) hr (by rw [e31]; exact hg) h.base.symm h.link
  have sr := call_run (L := 53) hj (h.link _ _ hj) h.base.symm (by have := hR.lt; omega) h.len r'
  have x6 := G.x6; have gt := G.top; have gm := G.mem
  rw [e31] at x6 gt gm
  have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 30 → s'.x r = s.x r := fun r q1 q5 q6 q7 q10 q11 q14 q15 q30 =>
    (G.regs r q5 q6 q7 q10 q11 q14 q15 q30).trans (lx r q1)
  have x31 := rg 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl := sr.star
  have := h.s62
  exact ⟨s', sr, ⟨(rg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0,
    ⟨h.heap.hb16, by omega, by rw [x31]; omega, g2, G.hi⟩, g3, by rw [x31]; exact h.sp8, by rw [x31]; exact h.sp, h.lo, h.hi, hl.b.trans h.base, fun n off q => by
      rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by rw [x31]; exact h.s62⟩, G.t0, x6, x7, gt, rg, gm, hl.b, hl.w⟩

/-- a list of the largest size: the run ends at the stub for a full list, word 6 -/
theorem SStarX.grow_full {p : Nat} {b n r : UInt64} (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((53 : Nat) - (pc : Int)))) (h8 : H.top + 8 ≤ (s.x 31).toNat)
    (hw : (s.x 31).toNat + 8 ≤ E0) (hB : s.m (s.x 31).toNat = b) (hi : bufInfo hb H b = some (n, r)) (hf : ¬ n.toNat < r.toNat) (hr : maxRoom ≤ r.toNat) :
    ∃ s', SStarX KL C (pc, s) (stubW .cap, s') ∧ Stopped hb p s s' := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  obtain ⟨s', r', m', x'⟩ := grow_cap (KL := KL) hR (growIn (pc := pc) h h8 hw hB hi hf) hr
  have l := hR.lt; have := h.len; have lp := (List.getElem?_eq_some_iff.1 hj).1
  have j1 : SStarX KL C (pc, s) (53, link s pc) := .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
    (by rw [s_jal hj, wr_put (by decide)]; simp only [link]; congr 2; omega) (.refl _)
  have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 31 → s'.x r = s.x r := fun r q1 q5 q6 q7 q10 q31 => (x' r q5 q6 q7 q10 q31).trans (lx r q1)
  exact ⟨s', j1.trans r', (rg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0, rg 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    rg 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fun a _ => by rw [m']; rfl, fun a _ => by rw [m']; rfl⟩

/-- the state behind `putT` -/
theorem SStarX.append {a n v : UInt64} (h : Mid KL C hb E0 s H) (hC : At C pc putT) (h5 : s.x 5 = a) (h6 : s.x 6 = v) (h7 : s.x 7 = n + 1)
    (hF : hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 24 + 8 * n.toNat ≤ H.top) :
    ∃ s', SStarX KL C (pc, s) (pc + 4, s') ∧ Mid KL C hb E0 s' (putS a n v H).2 ∧ (∀ i, i ≠ 7 → i ≠ 15 → s'.x i = s.x i) ∧ (∀ y, y < hb ∨ H.top ≤ y → s'.m y = s.m y) ∧
      s'.b = s.b ∧ s'.ly = s.ly := by
  have t1 := h.heap.top8; have t2 := h.heap.topSp; have := h.s62
  obtain ⟨s', r, I, rg, hm⟩ := put_run (KL := KL) hC ⟨h.heap.t5, h.heap.cells⟩ h5 h6 h7 (fun y q1 q2 q3 => h.cell q1 (by omega) q3) hF (by omega)
  have hl := r.star
  have x31 := rg 31 (by decide) (by decide)
  exact ⟨s', r, ⟨(rg 0 (by decide) (by decide)).trans h.x0, ⟨h.heap.hb16, h.heap.hbTop, by rw [x31]; exact t2, t1, I⟩, putS_al h.cells hF.2.1, by rw [x31]; exact h.sp8, by rw [x31]; exact h.sp, h.lo, h.hi,
    hl.b.trans h.base, fun n off q => by rw [show s'.b = s.b from hl.b, St.w_eq (show s'.ly = s.ly from hl.w)]; exact h.link n off q, h.len, by rw [x31]; exact h.s62⟩, rg, hm, hl.b, hl.w⟩

/-- .. and when there is no room for a larger block -/
theorem SStarX.grow_room {p : Nat} {b n r : UInt64} (h : Mid KL C hb E0 s H) (hR : Routines C) (hj : C[pc]? = some (.jal 1 ((53 : Nat) - (pc : Int)))) (h8 : H.top + 8 ≤ (s.x 31).toNat)
    (hw : (s.x 31).toNat + 8 ≤ E0) (hB : s.m (s.x 31).toNat = b) (hi : bufInfo hb H b = some (n, r)) (hf : ¬ n.toNat < r.toNat) (hr : r.toNat < maxRoom)
    (hF : growF hb b r.toNat ((s.x 31).toNat - 8) H = .error .room) : ∃ s', SStarX KL C (pc, s) (stubW .room, s') ∧ Stopped hb p s s' := by
  have lx : ∀ r, r ≠ 1 → (link s pc).x r = s.x r := fun r hr => link_x s pc hr
  have e31 : ((link s pc).x 31).toNat = (s.x 31).toNat := by rw [lx 31 (by decide)]
  obtain ⟨s', r', x', m'⟩ := Templates.grow_room (KL := KL) hR (growIn (pc := pc) h h8 hw hB hi hf) hr (by rw [e31]; exact hF)
  have l := hR.lt; have := h.len; have lp := (List.getElem?_eq_some_iff.1 hj).1
  have j1 : SStarX KL C (pc, s) (53, link s pc) := .head (by simp only [SafeX, hj]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega)
    (by rw [s_jal hj, wr_put (by decide)]; simp only [link]; congr 2; omega) (.refl _)
  have rg : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 30 → r ≠ 31 → s'.x r = s.x r := fun r q1 q5 q6 q7 q10 q14 q15 q30 q31 =>
    (x' r q1 q5 q6 q7 q10 q14 q15 q30 q31).trans (lx r q1)
  rw [e31] at m'
  exact ⟨s', j1.trans r', (rg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x0,
    rg 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    rg 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fun a ha => m' a (.inr (by omega)), fun a ha => m' a (.inl ha)⟩
end
end Templates
