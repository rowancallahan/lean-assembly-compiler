/- The x86-64 target (the J → x86-64 translator, X86K/JX86.lean) as a general target (`GTarget`), over any machine `M`
with the abstract block facts `X86Sem M X W` (X86K/XSem.lean) and permissions `X` / `W`:
* `x86Target M X W`: registers `xReg` (all 16 GPRs hold J registers; the unmapped J registers are 16, which no block
  writes), no scratch GPR (the blocks' scratch is xmm, not observed), image relation `XV` (X86K/XImg.lean: one block per
  J instruction, every J pc an anchor, nothing dead), permissions `PermOK` (the code executable, the data blocks
  readable / writable), loader `PermLoader X W` (= `LoaderMaps`); all three from Nano/Run/PermTarget.lean.
* `xLaws`: its `GTarget.Laws`, from `X86Sem` (the segment law is ONE J step per segment, `stepX`). -/
import X86K.XImg
import Nano.Run.PermTarget
set_option autoImplicit false
namespace X86K
open Proven.Top JT SimW CallProbe

/-- **the x86-64 target** -/
@[reducible] noncomputable def x86Target (M : Machine) (X W : M.State → Nat → Prop) : GTarget where
  M := M
  reg := xReg
  scratch := []
  lay K C I := JTarget.LayOK M I.code.length K ∧ XV C I
  m0 s a := ((M.observe s).memory (UInt64.ofNat a)).map UInt8.toBitVec
  inv K _ I s := PermOK X W K I.code.length s
  valid := XV
  loader := PermLoader X W

variable {M : Machine} {X W : M.State → Nat → Prop}

/-! ## registers -/

/-- the accepted J registers (not x0): hardware register < 16, and `C.e102` says so -/
theorem xReg_e102 : ∀ r < 32, (C.e102 r.toUInt64 = 1 ↔ xReg r < 16) := by decide

theorem xReg_le : ∀ r < 32, xReg r ≤ 16 := by decide

theorem xReg_zero : xReg 0 = 16 := by decide

/-- `xReg` is injective on the accepted J registers -/
theorem xReg_inj : ∀ r < 32, ∀ j < 32, xReg r < 16 → xReg j = xReg r → j = r := by decide

theorem xReg_toU (r : Nat) : (xReg r).toUInt64 = C.e101 r.toUInt64 := by
  unfold xReg; simp

theorem e102_01 (r : UInt64) : C.e102 r = 0 ∨ C.e102 r = 1 := by
  unfold C.e102; split <;> simp

theorem ofNat_addN (a n : Nat) : UInt64.ofNat a + n.toUInt64 = UInt64.ofNat (a + n) := by
  apply UInt64.toNat_inj.1; simp [UInt64.toNat_add]

/-! ## the block at the pc -/

/-- the facts of a valid image that the steps use -/
theorem img_facts {K : LayW} {C : List J} {I : Img} (hl : (x86Target M X W).lay K C I) :
    I = ximg C ∧ XWf C ∧ K.base + xoffs C C.length ≤ M.ramEnd := by
  obtain ⟨hL, hI, hW⟩ := hl
  subst hI
  have := hL.bhi
  simp only [ximg, bs, List.length_map, xcode_len] at this
  exact ⟨rfl, hW, this⟩

theorem xoffs_le (C : List J) {p q : Nat} (h : p ≤ q) : xoffs C p ≤ xoffs C q := by
  rcases Nat.lt_or_eq_of_le h with h' | rfl
  · exact Nat.le_of_lt (xoffs_mono C h')
  · exact Nat.le_refl _

theorem xoffs_succ (C : List J) {pc : Nat} (h : pc < C.length) : xoffs C (pc + 1) = xoffs C pc + (xblk C pc).length := by
  rw [xblk_len C pc h]; rfl

theorem xblk_some {C : List J} {pc : Nat} {j : J} (hC : C[pc]? = some j) : xblk C pc = xb (ztab C) pc j := by
  unfold xblk; rw [hC]

/-- **the block of J pc `pc` at the machine's pc** -/
theorem rel_block (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) (hC : C[pc]? = some j) :
    (M.observe s).programCounter.toNat = K.base + xoffs C pc ∧ BlockAt M X s (bs (xb (ztab C) pc j)) := by
  obtain ⟨hI, hW, hE⟩ := img_facts hl
  subst hI
  have hR32 := S.ram.2
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hC
  have hs := xoffs_succ C hlt
  have hn := xoffs_le C (show pc + 1 ≤ C.length by omega)
  rw [xblk_some hC] at hs
  have hpc : (M.observe s).programCounter.toNat = K.base + xoffs C pc := by
    rw [hR.pc]; simp only [ximg, Img.off]; simp; omega
  refine ⟨hpc, hR.cfg, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [hpc]
    have hk' : k < (xblk C pc).length := by rw [xblk_some hC]; simpa [bs] using hk
    have hg := xcode_get C pc hlt k hk'
    have ha : xoffs C pc + k < (bs (xcode C)).length := by
      simp only [bs, List.length_map, xcode_len]; rw [xblk_some hC] at hk'; omega
    have h1 : (M.observe s).memory (UInt64.ofNat (K.base + (xoffs C pc + k))) = (bs (xcode C))[xoffs C pc + k]? := by
      rw [List.getElem?_eq_getElem ha]; exact hR.code _ ha
    rw [Nat.add_assoc, h1, List.getElem?_eq_getElem ha]
    have h2 : (bs (xcode C))[xoffs C pc + k]? = (bs (xb (ztab C) pc j))[k]? := by
      simp only [bs, List.getElem?_map, hg, xblk_some hC]
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hk] at h2
    exact h2
  · simp only [bs, List.length_map] at hk
    rw [hpc]
    exact hR.inv.1 _ (by omega) (by simp only [ximg, bs, List.length_map, xcode_len]; omega)
  · simp only [bs, List.length_map]; rw [hpc]; omega

/-! ## the relation after a block -/

/-- a block of `L` bytes that writes J register `rd` (hardware `xReg rd`) and falls through -/
theorem rel_set {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) (hpcl : pc < C.length)
    {rd : Nat} (hrd : xReg rd < 16) (hrd32 : rd < 32) {vl : UInt64}
    (hg : GoesK M X W s (setRegX (M.observe s) (xblk C pc).length (xReg rd) vl)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd vl) s' := by
  obtain ⟨hI, -, -⟩ := img_facts hl
  subst hI
  obtain ⟨s', r, c, o, kp⟩ := hg
  have hd0 : rd ≠ 0 := fun e => by subst e; rw [xReg_zero] at hrd; omega
  have Ob := hR.toObsRel.wr (o' := M.observe s') (by have e := congrArg MachineState.memory o; exact e) (fun r' hr _ => by
    rw [o]; simp only [setRegX]; exact ite_eq_right (fun q => hr rd (by omega) hrd32 q.symm)) rd vl
  refine ⟨s', r, { Ob with
                   cfg := c
                   pc := ?_
                   code := fun a h => (by rw [o]; exact hR.code a h)
                   bb := (CallProbe.wr_b _ _ _).trans hR.bb
                   lk := (CallProbe.wr_w _ _ _).trans hR.lk
                   x := fun j h0 h32 _ => ?_
                   inv := perm_keep hR.inv kp }⟩
  · rw [o]; simp only [setRegX]; rw [hR.pc]
    show UInt64.ofNat (K.base + xoffs C pc) + _ = UInt64.ofNat (K.base + xoffs C (pc + 1))
    rw [ofNat_addN, xoffs_succ C hpcl, Nat.add_assoc]
  · rw [o]; simp only [setRegX]
    show (if xReg j = xReg rd then vl else _) = _
    by_cases e : j = rd
    · subst e; simp [CallProbe.wr, hd0, CallProbe.upd]
    · rw [ite_eq_right (fun q => e (xReg_inj rd hrd32 j h32 hrd q)), hR.x j h0 h32 (fun f => f)]
      simp [CallProbe.wr, hd0, CallProbe.upd, e]

/-- a jump to J pc `pc'` that writes no register -/
theorem rel_jump {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) {pc' : Nat}
    (hg : GoesK M X W s (jumpTo (M.observe s) (UInt64.ofNat (K.base + xoffs C pc')))) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc', st) s' := by
  obtain ⟨hI, -, -⟩ := img_facts hl
  subst hI
  obtain ⟨s', r, c, o, kp⟩ := hg
  have Ob := hR.toObsRel.regs (o' := M.observe s') (by have e := congrArg MachineState.memory o; exact e)
    (fun r' _ _ => by have e := congrFun (by have e := congrArg MachineState.register o; exact e) r'; exact e) hR.x0 rfl
  exact ⟨s', r, { Ob with
                  cfg := c
                  pc := (by rw [o]; rfl)
                  code := fun a h => (by rw [o]; exact hR.code a h)
                  bb := hR.bb
                  lk := hR.lk
                  x := fun j h0 h32 hd => (by rw [o]; exact hR.x j h0 h32 hd)
                  inv := perm_keep hR.inv kp }⟩

/-- a jump to J pc `pc'` that writes J register `rd` (the link of `jal`) -/
theorem rel_jumpSet {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) {pc' : Nat}
    {rd : Nat} (hrd : xReg rd < 16) (hrd32 : rd < 32) {vl : UInt64}
    (hg : GoesK M X W s (jumpSet (M.observe s) (xReg rd) vl (UInt64.ofNat (K.base + xoffs C pc')))) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc', CallProbe.wr st rd vl) s' := by
  obtain ⟨hI, -, -⟩ := img_facts hl
  subst hI
  obtain ⟨s', r, c, o, kp⟩ := hg
  have hd0 : rd ≠ 0 := fun e => by subst e; rw [xReg_zero] at hrd; omega
  have Ob := hR.toObsRel.wr (o' := M.observe s') (by have e := congrArg MachineState.memory o; exact e) (fun r' hr _ => by
    rw [o]; simp only [jumpSet]; exact ite_eq_right (fun q => hr rd (by omega) hrd32 q.symm)) rd vl
  refine ⟨s', r, { Ob with
                   cfg := c
                   pc := (by rw [o]; rfl)
                   code := fun a h => (by rw [o]; exact hR.code a h)
                   bb := (CallProbe.wr_b _ _ _).trans hR.bb
                   lk := (CallProbe.wr_w _ _ _).trans hR.lk
                   x := fun j h0 h32 _ => ?_
                   inv := perm_keep hR.inv kp }⟩
  · rw [o]; simp only [jumpSet]
    show (if xReg j = xReg rd then vl else _) = _
    by_cases e : j = rd
    · subst e; simp [CallProbe.wr, hd0, CallProbe.upd]
    · rw [ite_eq_right (fun q => e (xReg_inj rd hrd32 j h32 hrd q)), hR.x j h0 h32 (fun f => f)]
      simp [CallProbe.wr, hd0, CallProbe.upd, e]

/-- data bytes are not code (the layout's code and data blocks are disjoint) -/
theorem code_lt {K : LayW} {C : List J} {I : Img} (hl : (x86Target M X W).lay K C I) : K.base + I.code.length ≤ M.ramEnd :=
  hl.1.bhi

/-- an 8-byte store to the work cell `a` with J's new value -/
theorem rel_store8 (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) (hpcl : pc < C.length)
    {a : Nat} (ha : wok K a) {vl : UInt64} {n : Nat} (hn : n = (xblk C pc).length)
    (hg : GoesK M X W s (storeX (M.observe s) n a 8 vl)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, { st with m := CallProbe.upd st.m a vl }) s' := by
  have hL := hl.1
  obtain ⟨hI, -, -⟩ := img_facts hl
  subst hI hn
  obtain ⟨s', r, c, o, kp⟩ := hg
  have hR32 := S.ram.2
  have hwa := hL.wlo; have hcw := hL.cw; have hbh := hL.bhi
  have Ob := hR.toObsRel.store8_mem (o' := M.observe s') hL hR32 ha vl (fun _ => by rw [o]; rfl)
    (by have e := congrArg MachineState.register o; exact e)
  unfold wok at ha
  refine ⟨s', r, { Ob with
                   cfg := c
                   pc := ?_
                   code := ?_
                   bb := hR.bb
                   lk := hR.lk
                   x := fun j h0 h32 hd => (by rw [o]; exact hR.x j h0 h32 hd)
                   inv := perm_keep hR.inv kp }⟩
  · rw [o]; simp only [storeX]; rw [hR.pc]
    show UInt64.ofNat (K.base + xoffs C pc) + _ = UInt64.ofNat (K.base + xoffs C (pc + 1))
    rw [ofNat_addN, xoffs_succ C hpcl, Nat.add_assoc]
  · intro x hx
    rw [o]; simp only [storeX]
    rw [toNat_ofNat_lt (by omega), ite_eq_right (by omega)]
    exact hR.code x hx

/-- a byte store to a `sok` byte `a` (a work cell's byte or an output byte) with J's new memory -/
theorem rel_store1 (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) (hpcl : pc < C.length)
    {a : Nat} (ha : sok K a) {vl : UInt64} {n : Nat} (hn : n = (xblk C pc).length)
    (hg : GoesK M X W s (storeX (M.observe s) n a 1 vl)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, { st with m := CallProbe.sbm st.m a vl }) s' := by
  have hL := hl.1
  obtain ⟨hI, -, -⟩ := img_facts hl
  subst hI hn
  obtain ⟨s', r, c, o, kp⟩ := hg
  have hR32 := S.ram.2
  have hwa := hL.wlo; have hwb := hL.whi; have hcw := hL.cw; have hbh := hL.bhi; have hoc := hL.oc
  have hob := hL.obh; have hol := hL.obl
  have ha' : (K.lo ≤ a - a % 8 ∧ a - a % 8 + 8 ≤ K.hi) ∨ (K.ob ≤ a ∧ a < K.ob + K.ol) := by
    unfold sok wok outB at ha; omega
  have Ob := hR.toObsRel.store1_mem (o' := M.observe s') hL hR32 ha vl (fun u => by
    rw [o]; simp only [storeX]
    by_cases e : u.toNat = a
    · rw [ite_eq_left (by omega), ite_eq_left e, e, Nat.sub_self]; simp [cbyte]
    · rw [ite_eq_right (by omega), ite_eq_right e]) (by have e := congrArg MachineState.register o; exact e)
  refine ⟨s', r, { Ob with
                   cfg := c
                   pc := ?_
                   code := ?_
                   bb := hR.bb
                   lk := hR.lk
                   x := fun j h0 h32 hd => (by rw [o]; exact hR.x j h0 h32 hd)
                   inv := perm_keep hR.inv kp }⟩
  · rw [o]; simp only [storeX]; rw [hR.pc]
    show UInt64.ofNat (K.base + xoffs C pc) + _ = UInt64.ofNat (K.base + xoffs C (pc + 1))
    rw [ofNat_addN, xoffs_succ C hpcl, Nat.add_assoc]
  · intro x hx
    rw [o]; simp only [storeX]
    rw [toNat_ofNat_lt (by omega), ite_eq_right (by omega)]
    exact hR.code x hx

end X86K
