/- One J step of the x86-64 target is a machine run (`stepX`), per J kind, from the block facts `X86Sem`: the block of
the J instruction at the pc (`rel_block`), its form (`xb_*`: the translator's emitter for the kind and the J
instruction's fields), the validity the translator checked (`xok_*`), the block fact, and the relation after it
(`rel_set` / `rel_jump` / `rel_jumpSet` / `rel_store8` / `rel_store1`). -/
import X86K.XTarget
set_option autoImplicit false
namespace X86K
open Proven.Top JT SimW CallProbe

variable {M : Machine} {X W : M.State → Nat → Prop}

/-! ## numbers -/

theorem sx_iu (f : Int) (h1 : -2 ^ 31 ≤ f) (h2 : f < 2 ^ 31) : sx (iu f) = UInt64.ofInt f := by
  apply UInt64.toNat_inj.1
  have e := iu_toNat f
  unfold sx; split <;> rename_i h <;> rw [e] at h ⊢ <;> simp only [ofInt_toNat', UInt64.toNat_ofNat'] <;> omega

theorem e102_both {a b : UInt64} (h : C.e102 a * C.e102 b * 8 ≠ 0) : C.e102 a = 1 ∧ C.e102 b = 1 := by
  rcases e102_01 a with ha | ha <;> rcases e102_01 b with hb | hb <;> simp_all

/-- the accepted register `r` (< 32): its hardware register is < 16 -/
theorem acc {r : Nat} (hr : r < 32) (h : C.e102 r.toUInt64 = 1) : xReg r < 16 := (xReg_e102 r hr).1 h

theorem acc0 {r : Nat} (h : xReg r < 16) : r ≠ 0 := fun e => by subst e; rw [xReg_zero] at h; omega

/-! ## the kinds -/

theorem xb_ld (z : Buf) (i d n : Nat) (off : Int) :
    xb z i (.ld d n off) = C.e107 [] 139 (xReg d).toUInt64 (xReg n).toUInt64 (iu off) := by
  simp [xb, C.e141, jk, jA, jB, jC, jop, xReg_toU]

theorem xok_ld {N i d n : Nat} {off : Int} (h : xok N i (.ld d n off)) :
    C.e102 d.toUInt64 = 1 ∧ C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC, jop] at h
  exact e102_both (by simpa using h)

theorem xb_addi (z : Buf) (i d n : Nat) (imm : Int) :
    xb z i (.addi d n imm) = if iu imm = 0 then
        (if n.toUInt64 = 0 then C.e106 [] 49 (xReg d).toUInt64 (xReg d).toUInt64 else C.e106 [] 137 (xReg n).toUInt64 (xReg d).toUInt64)
      else if n.toUInt64 = 0 then C.e112 [] 199 0 (xReg d).toUInt64 (iu imm)
      else C.e107 [] 141 (xReg d).toUInt64 (xReg n).toUInt64 (iu imm) := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_addi {N i d n : Nat} {imm : Int} (h : xok N i (.addi d n imm)) :
    C.e102 d.toUInt64 = 1 ∧ (n.toUInt64 = 0 ∨ C.e102 n.toUInt64 = 1) := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 d.toUInt64 with h1 | h1 <;> simp_all
  rcases e102_01 n.toUInt64 with h2 | h2 <;> simp_all

theorem xb_sd (z : Buf) (i t n : Nat) (off : Int) :
    xb z i (.sd t n off) = if t.toUInt64 = 0 then C.e110 [] (xReg n).toUInt64 (iu off)
      else C.e107 [] 137 (xReg t).toUInt64 (xReg n).toUInt64 (iu off) := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_sd {N i t n : Nat} {off : Int} (h : xok N i (.sd t n off)) :
    C.e102 n.toUInt64 = 1 ∧ (t.toUInt64 = 0 ∨ C.e102 t.toUInt64 = 1) := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 n.toUInt64 with h1 | h1 <;> simp_all
  rcases e102_01 t.toUInt64 with h2 | h2 <;> simp_all

theorem xb_lbu (z : Buf) (i d n : Nat) (off : Int) :
    xb z i (.lbu d n off) = C.e108 [] (xReg d).toUInt64 (xReg n).toUInt64 (iu off) := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_lbu {N i d n : Nat} {off : Int} (h : xok N i (.lbu d n off)) :
    C.e102 d.toUInt64 = 1 ∧ C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 d.toUInt64 with a | a <;> rcases e102_01 n.toUInt64 with b | b <;> simp_all

theorem xb_sb (z : Buf) (i t n : Nat) (off : Int) :
    xb z i (.sb t n off) = C.e109 [] (xReg t).toUInt64 (xReg n).toUInt64 (iu off) := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_sb {N i t n : Nat} {off : Int} (h : xok N i (.sb t n off)) :
    C.e102 t.toUInt64 = 1 ∧ C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  exact e102_both (by simpa using h)

theorem xb_slli (z : Buf) (i d n sh : Nat) :
    xb z i (.slli d n sh) = C.e113 (if d.toUInt64 = n.toUInt64 then [] else C.e106 [] 137 (xReg n).toUInt64 (xReg d).toUInt64) 4 (xReg d).toUInt64
      sh.toUInt64 := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xb_srli (z : Buf) (i d n sh : Nat) :
    xb z i (.srli d n sh) = C.e113 (if d.toUInt64 = n.toUInt64 then [] else C.e106 [] 137 (xReg n).toUInt64 (xReg d).toUInt64) 5 (xReg d).toUInt64
      sh.toUInt64 := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_slli {N i d n sh : Nat} (h : xok N i (.slli d n sh)) : C.e102 d.toUInt64 = 1 ∧ C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 d.toUInt64 with a | a <;> rcases e102_01 n.toUInt64 with b | b <;> simp_all

theorem xok_srli {N i d n sh : Nat} (h : xok N i (.srli d n sh)) : C.e102 d.toUInt64 = 1 ∧ C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 d.toUInt64 with a | a <;> rcases e102_01 n.toUInt64 with b | b <;> simp_all

theorem xb_jalr (z : Buf) (i d n : Nat) : xb z i (.jalr d n) = C.e116 [] (xReg n).toUInt64 := by
  simp [xb, C.e141, jk, jA, jB, jC, xReg_toU]

theorem xok_jalr {N i d n : Nat} (h : xok N i (.jalr d n)) : C.e102 n.toUInt64 = 1 := by
  unfold xok at h; simp [C.e140, jk, jA, jB, jC] at h
  rcases e102_01 n.toUInt64 with b | b <;> simp_all

/-- the frame of a step: the J instruction at the pc, its validity, its block at the machine's pc -/
structure At (S : X86Sem M X W) (K : LayW) (C : List J) (I : Img) (s0 s : M.State) (pc : Nat) (st : CallProbe.St)
    (j : J) : Prop where
  hl : (x86Target M X W).lay K C I
  hR : (x86Target M X W).Rel K C I s0 (pc, st) s
  hc : C[pc]? = some j
  hpcl : pc < C.length
  ok : xok C.length pc j
  jok : JOK j
  pcN : (M.observe s).programCounter.toNat = K.base + xoffs C pc
  blk : BlockAt M X s (bs (xb (ztab C) pc j))
  ram : M.ramEnd ≤ 2 ^ 32

theorem at_of (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s) (hc : C[pc]? = some j) :
    At S K C I s0 s pc st j := by
  obtain ⟨-, hW, -⟩ := img_facts hl
  obtain ⟨h1, h2⟩ := rel_block S hl hR hc
  exact ⟨hl, hR, hc, (List.getElem?_eq_some_iff.1 hc).1, hW.ok pc j hc, hW.jok j (List.mem_of_getElem? hc), h1, h2,
    S.ram.2⟩

/-- the register of an accepted J register holds its J value -/
theorem At.reg {S : X86Sem M X W} {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {r : Nat} (hr : xReg r < 16) (h32 : r < 32) :
    (M.observe s).register (xReg r) = st.x r := by
  obtain ⟨hI, -, -⟩ := img_facts A.hl
  have hR := A.hR
  subst hI
  exact hR.x r (Nat.pos_of_ne_zero (acc0 hr)) h32 (fun f => f)

theorem At.W8 {S : X86Sem M X W} {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {a : Nat} (ha : wok K a) : ∀ k < 8, W s (a + k) :=
  fun k hk => A.hR.inv.2 _ (Or.inl (by unfold wok at ha; omega))

theorem At.Wb {S : X86Sem M X W} {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {a : Nat} (ha : bok K a) : W s a :=
  A.hR.inv.2 _ (by unfold bok wok io outB at ha; unfold DataK; omega)

theorem At.Ws {S : X86Sem M X W} {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {a : Nat} (ha : sok K a) : W s a :=
  A.hR.inv.2 _ (by unfold sok wok outB at ha; unfold DataK; omega)

/-- an effective address J computes is the machine's 64-bit sum -/
theorem At.ea {S : X86Sem M X W} {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {r : Nat} (hr : xReg r < 16) (h32 : r < 32) {off : Int}
    (h1 : -2048 ≤ off) (h2 : off < 2048) (h0 : 0 ≤ ((st.x r).toNat : Int) + off)
    (hlt : ((st.x r).toNat : Int) + off < 2 ^ 64) :
    CallProbe.ea (st.x r) off = ((M.observe s).register (xReg r) + sx (iu off)).toNat := by
  rw [A.reg hr h32, sx_iu off (by omega) (by omega), ← ea_wrap _ _ h0 hlt]
  simp [CallProbe.ea]; omega

theorem wok_lt {M : Machine} {n : Nat} {K : LayW} (hL : JTarget.LayOK M n K) (hR : M.ramEnd ≤ 2 ^ 32) {a : Nat}
    (ha : wok K a) : a + 8 ≤ 2 ^ 32 := by
  have := hL.whi; unfold wok at ha; omega

theorem step_ld (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd rs : Nat} {off : Int} (A : At S K C I s0 s pc st (.ld rd rs off))
    (hS : rd < 32 ∧ rs < 32 ∧ -2048 ≤ off ∧ off < 2048 ∧ 0 ≤ ((st.x rs).toNat : Int) + off ∧ wok K (CallProbe.ea (st.x rs) off)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (st.m (CallProbe.ea (st.x rs) off))) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨e1, e2⟩ := xok_ld A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2
  have hB := A.blk; rw [xb_ld] at hB
  have hlt := wok_lt A.hl.1 A.ram h6
  have hA := A.ea r2 h2 h3 h4 h5 (by unfold CallProbe.ea at hlt; omega)
  have g := S.ld s (xReg rd) (xReg rs) (iu off) _ (st.m (CallProbe.ea (st.x rs) off)) r1 r2 hB hA (by omega) (A.W8 h6)
    (fun k hk => A.hR.w _ h6 k hk)
  have hn : (xblk C pc).length = 8 := by rw [xblk_some A.hc, xb_ld]; simp
  rw [← hn] at g
  exact rel_set A.hl A.hR A.hpcl r1 h1 g

theorem toU_eq0 {n : Nat} (h : n < 32) : n.toUInt64 = 0 ↔ n = 0 := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; simp at this; omega
  · intro e; subst e; rfl

/-- the block of `addi rd, rs, imm` (a `mov`, `xor`, `mov imm32` or `lea`) writes rs + imm (x0 reads 0) -/
theorem blk_addi (S : X86Sem M X W) {s : M.State} {z : Buf} {i rd rs : Nat} {imm : Int} (r1 : xReg rd < 16)
    (r2 : ¬ rs.toUInt64 = 0 → xReg rs < 16) (hB : BlockAt M X s (bs (xb z i (.addi rd rs imm)))) :
    GoesK M X W s (setRegX (M.observe s) (xb z i (.addi rd rs imm)).length (xReg rd)
      ((if rs.toUInt64 = 0 then 0 else (M.observe s).register (xReg rs)) + sx (iu imm))) := by
  rw [xb_addi] at hB ⊢
  by_cases h0 : iu imm = 0
  · have e : sx (iu imm) = 0 := by rw [h0]; decide
    simp only [ite_eq_left h0] at hB ⊢
    by_cases z0 : rs.toUInt64 = 0
    · simp only [ite_eq_left z0] at hB ⊢
      have g := S.alu1 s 49 (xReg rd) (xReg rd) r1 r1 (by decide) hB
      rw [e]; simpa [opX] using g
    · simp only [ite_eq_right z0] at hB ⊢
      have g := S.movR s (xReg rs) (xReg rd) (r2 z0) r1 hB
      rw [e]; simpa using g
  · simp only [ite_eq_right h0] at hB ⊢
    by_cases z0 : rs.toUInt64 = 0
    · simp only [ite_eq_left z0] at hB ⊢
      have g := S.movI s (xReg rd) (iu imm) r1 hB
      simpa using g
    · simp only [ite_eq_right z0] at hB ⊢
      have g := S.lea s (xReg rd) (xReg rs) (iu imm) r1 (r2 z0) hB
      simpa using g

theorem step_addi (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd rs : Nat} {imm : Int} (A : At S K C I s0 s pc st (.addi rd rs imm))
    (hS : rd < 32 ∧ rs < 32 ∧ -2048 ≤ imm ∧ imm < 2048 ∧ 0 ≤ ((st.x rs).toNat : Int) + imm ∧
      ((st.x rs).toNat : Int) + imm < 2 ^ 64) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (UInt64.ofNat (CallProbe.ea (st.x rs) imm))) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨e1, e2⟩ := xok_addi A.ok
  have r1 := acc h1 e1
  have g := blk_addi S r1 (fun hz => acc h2 (e2.resolve_left hz)) A.blk
  have hv : (if rs.toUInt64 = 0 then 0 else (M.observe s).register (xReg rs)) = st.x rs := by
    split
    · rename_i z; rw [(toU_eq0 h2).1 z]; exact A.hR.x0.symm
    · rename_i z; exact A.reg (acc h2 (e2.resolve_left z)) h2
  have hn : (xblk C pc).length = (xb (ztab C) pc (.addi rd rs imm)).length := by rw [xblk_some A.hc]
  rw [← hn, hv, sx_iu imm (by omega) (by omega), ← ea_wrap _ _ h5 h6] at g
  exact rel_set A.hl A.hR A.hpcl r1 h1 g

theorem step_sd (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {r2 r1 : Nat} {off : Int} (A : At S K C I s0 s pc st (.sd r2 r1 off))
    (hS : r2 < 32 ∧ r1 < 32 ∧ -2048 ≤ off ∧ off < 2048 ∧ 0 ≤ ((st.x r1).toNat : Int) + off ∧ wok K (CallProbe.ea (st.x r1) off)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0
      (pc + 1, { st with m := CallProbe.upd st.m (CallProbe.ea (st.x r1) off) (st.x r2) }) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨e1, e2⟩ := xok_sd A.ok
  have rb := acc h2 e1
  have hB := A.blk; rw [xb_sd] at hB
  have hlt := wok_lt A.hl.1 A.ram h6
  have hA := A.ea rb h2 h3 h4 h5 (by unfold CallProbe.ea at hlt; omega)
  by_cases z : r2 = 0
  · subst z
    have hx0 : st.x 0 = 0 := A.hR.x0
    rw [ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)] at hB
    have g := S.sd0 s (xReg r1) (iu off) _ rb hB hA (by omega) (A.W8 h6)
    rw [hx0]
    exact rel_store8 S A.hl A.hR A.hpcl h6 (by rw [xblk_some A.hc, xb_sd, ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)]; simp) g
  · have hz : ¬ r2.toUInt64 = 0 := fun e => z ((toU_eq0 h1).1 e)
    have rt := acc h1 (e2.resolve_left hz)
    rw [ite_eq_right hz] at hB
    have g := S.sd s (xReg r2) (xReg r1) (iu off) _ rt rb hB hA (by omega) (A.W8 h6)
    rw [A.reg rt h1] at g
    exact rel_store8 S A.hl A.hR A.hpcl h6 (by rw [xblk_some A.hc, xb_sd, ite_eq_right hz]; simp) g

theorem step_lbu (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd rs : Nat} {off : Int} (A : At S K C I s0 s pc st (.lbu rd rs off))
    (hS : rd < 32 ∧ rs < 32 ∧ -2048 ≤ off ∧ off < 2048 ∧ 0 ≤ ((st.x rs).toNat : Int) + off ∧ bok K (CallProbe.ea (st.x rs) off)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (CallProbe.lbm st.m (CallProbe.ea (st.x rs) off))) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨e1, e2⟩ := xok_lbu A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2
  have hB := A.blk; rw [xb_lbu] at hB
  have hL := A.hl.1
  have hwhi := hL.whi; have hib := hL.ibh; have hob := hL.obh
  have hlt : CallProbe.ea (st.x rs) off < 2 ^ 32 := by
    have := A.ram; unfold bok wok io outB at h6; omega
  have hA := A.ea r2 h2 h3 h4 h5 (by unfold CallProbe.ea at hlt; omega)
  -- the byte, from the work cells or the input / output bytes
  have hy : (M.observe s).memory (UInt64.ofNat (CallProbe.ea (st.x rs) off)) =
      some (cbyte (st.m (CallProbe.ea (st.x rs) off - CallProbe.ea (st.x rs) off % 8)) (CallProbe.ea (st.x rs) off % 8)) := by
    rcases h6 with hw | hio
    · have := A.hR.w _ hw (CallProbe.ea (st.x rs) off % 8) (Nat.mod_lt _ (by decide))
      rwa [show CallProbe.ea (st.x rs) off - CallProbe.ea (st.x rs) off % 8 + CallProbe.ea (st.x rs) off % 8 =
        CallProbe.ea (st.x rs) off by omega] at this
    · exact A.hR.bw _ hio
  have g := S.lbu s (xReg rd) (xReg rs) (iu off) _ _ r1 r2 hB hA (A.Wb h6) hy
  rw [← lbm_cbyte] at g
  have hn : (xblk C pc).length = 9 := by rw [xblk_some A.hc, xb_lbu]; simp
  rw [← hn] at g
  exact rel_set A.hl A.hR A.hpcl r1 h1 g

theorem step_sb (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {r2 r1 : Nat} {off : Int} (A : At S K C I s0 s pc st (.sb r2 r1 off))
    (hS : r2 < 32 ∧ r1 < 32 ∧ -2048 ≤ off ∧ off < 2048 ∧ 0 ≤ ((st.x r1).toNat : Int) + off ∧ sok K (CallProbe.ea (st.x r1) off)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0
      (pc + 1, { st with m := CallProbe.sbm st.m (CallProbe.ea (st.x r1) off) (st.x r2) }) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨e1, e2⟩ := xok_sb A.ok
  have rt := acc h1 e1; have rb := acc h2 e2
  have hB := A.blk; rw [xb_sb] at hB
  have hL := A.hl.1
  have hwhi := hL.whi; have hob := hL.obh
  have hlt : CallProbe.ea (st.x r1) off < 2 ^ 32 := by
    have := A.ram; unfold sok wok outB at h6; omega
  have hA := A.ea rb h2 h3 h4 h5 (by unfold CallProbe.ea at hlt; omega)
  have g := S.sb s (xReg r2) (xReg r1) (iu off) _ rt rb hB hA (A.Ws h6)
  rw [A.reg rt h1] at g
  exact rel_store1 S A.hl A.hR A.hpcl h6 (by rw [xblk_some A.hc, xb_sb]; simp) g

theorem step_sh (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd rs sh x : Nat} {j : J} (A : At S K C I s0 s pc st j) (hx : x = 4 ∨ x = 5)
    (hj : xb (ztab C) pc j = _root_.C.e113 (if rd.toUInt64 = rs.toUInt64 then [] else _root_.C.e106 [] 137 (xReg rs).toUInt64 (xReg rd).toUInt64)
      x.toUInt64 (xReg rd).toUInt64 sh.toUInt64)
    (e1 : _root_.C.e102 rd.toUInt64 = 1) (e2 : _root_.C.e102 rs.toUInt64 = 1) (h1 : rd < 32) (h2 : rs < 32) (hsh : sh < 64) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd
      (if x = 4 then st.x rs <<< sh.toUInt64 else st.x rs >>> sh.toUInt64)) s' := by
  have r1 := acc h1 e1; have r2 := acc h2 e2
  have hB := A.blk; rw [hj] at hB
  by_cases e : rd.toUInt64 = rs.toUInt64
  · have ed : rd = rs := by have := congrArg UInt64.toNat e; simp at this; omega
    subst ed
    rw [ite_eq_left e] at hB hj
    have g := S.shI1 s x (xReg rd) sh r1 hx hsh hB
    have hn : (xblk C pc).length = 4 := by rw [xblk_some A.hc, hj]; simp
    rw [A.reg r1 h1] at g
    generalize (if x = 4 then st.x rd <<< sh.toUInt64 else st.x rd >>> sh.toUInt64) = u at g ⊢
    rw [← hn] at g
    exact rel_set A.hl A.hR A.hpcl r1 h1 g
  · rw [ite_eq_right e] at hB hj
    have g := S.shI s x (xReg rs) (xReg rd) sh r2 r1 hx hsh hB
    have hn : (xblk C pc).length = 7 := by rw [xblk_some A.hc, hj]; simp
    rw [← hn, A.reg r2 h2] at g
    exact rel_set A.hl A.hR A.hpcl r1 h1 g

theorem step_jalr (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd rs : Nat} (A : At S K C I s0 s pc st (.jalr rd rs))
    (hS : rd = 0 ∧ rs < 32 ∧ ∃ j, (st.x rs).toNat = K.base + st.lo j) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0
      (st.ly.un ((st.x rs).toNat - st.b), CallProbe.wr st rd (UInt64.ofNat (st.b + st.lo (pc + 1)))) s' := by
  obtain ⟨rfl, h2, j, hj⟩ := hS
  have r2 := acc h2 (xok_jalr A.ok)
  have hB := A.blk; rw [xb_jalr] at hB
  have g := S.jmpR s (xReg rs) r2 hB
  rw [A.reg r2 h2] at g
  obtain ⟨hI, -, -⟩ := img_facts A.hl
  have hb : st.b = K.base := A.hR.bb
  have hly : st.ly = I.ly := A.hR.lk
  have hw : CallProbe.wr st 0 (UInt64.ofNat (st.b + st.lo (pc + 1))) = st := by simp [CallProbe.wr]
  rw [hw, hb, hj, Nat.add_sub_cancel_left]
  have hun : st.ly.un (st.lo j) = j := by unfold St.lo; exact st.ly.inv j
  rw [hun]
  have ht : st.x rs = UInt64.ofNat (K.base + xoffs C j) := by
    apply UInt64.toNat_inj.1
    rw [hj]; subst hI; unfold St.lo; rw [hly]; simp only [ximg]
    have := (st.x rs).toNat_lt; rw [hj] at this; unfold St.lo at this; rw [hly] at this; simp only [ximg] at this
    simp; omega
  rw [ht] at g
  exact rel_jump A.hl A.hR g

/-! ## jumps -/

theorem ztab_get (C : List J) {t : Nat} (h : t ≤ C.length) (hn : C.length < 2 ^ 60) : bget (ztab C) t.toUInt64 = (xoffs C t).toUInt64 := by
  unfold bget ztab
  have ht : t.toUInt64.toNat = t := by simp; omega
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- a rel32 jump: from the end of a block at offset `P` (`L` bytes) to offset `T` -/
theorem jrel (base P T L : Nat) (hP : P + L < 2 ^ 30) (hT : T < 2 ^ 30) (hb : base ≤ 2 ^ 32) :
    UInt64.ofNat (base + P) + L.toUInt64 + sx (T.toUInt64 - (P.toUInt64 + L.toUInt64)) = UInt64.ofNat (base + T) := by
  apply UInt64.toNat_inj.1
  have e : (T.toUInt64 - (P.toUInt64 + L.toUInt64)).toNat = (T + 2 ^ 64 - (P + L)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_add]; simp; omega
  unfold sx; rw [e]
  split <;> rename_i h <;> simp [UInt64.toNat_add] <;> omega

/-- the J offset of a jump as the target J pc -/
theorem tgt_toU {pc : Nat} {off : Int} (h0 : 0 ≤ (pc : Int) + off) (h1 : (pc : Int) + off < 2 ^ 60) (hpc : pc < 2 ^ 60) :
    pc.toUInt64 + iu off = (((pc : Int) + off).toNat).toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, iu_toNat]; simp; omega

theorem e127_ok {n pc : Nat} {off : Int} (hn : n < 2 ^ 60) (h0 : 0 ≤ (pc : Int) + off) (h1 : (pc : Int) + off < 2 ^ 60)
    (hpc : pc < 2 ^ 60) (h : C.e127 n.toUInt64 pc.toUInt64 (iu off) ≠ 0) : ((pc : Int) + off).toNat ≤ n := by
  unfold C.e127 at h
  split at h
  · exact absurd rfl h
  · rename_i h'
    rw [tgt_toU h0 h1 hpc, UInt64.lt_iff_toNat_lt] at h'
    simp at h'; omega

theorem xok_br {N pc a b : Nat} {off : Int} {j : J} (hk : jk j = 9 ∨ jk j = 10 ∨ jk j = 11 ∨ jk j = 12 ∨ jk j = 15)
    (hA : jA j = a.toUInt64) (hB : jB j = b.toUInt64) (hC : jC j = iu off) (h : xok N pc j) :
    C.e102 a.toUInt64 = 1 ∧ (b.toUInt64 = 0 ∨ C.e102 b.toUInt64 = 1) ∧ C.e127 N.toUInt64 pc.toUInt64 (iu off) ≠ 0 := by
  unfold xok at h; rw [hA, hB, hC] at h
  rcases e102_01 a.toUInt64 with h1 | h1 <;> rcases e102_01 b.toUInt64 with h2 | h2 <;>
    rcases hk with k | k | k | k | k <;> rw [k] at h <;> simp [C.e140, h1, h2] at h <;> simp_all
  all_goals (intro e; simp [e] at h)

theorem xb_br (z : Buf) (pc : Nat) {a b : Nat} {off : Int} {j : J} {k : UInt64} (hk' : jk j = k)
    (hk : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 15) (hA : jA j = a.toUInt64) (hB : jB j = b.toUInt64) (hC : jC j = iu off) :
    xb z pc j = if b.toUInt64 = 0
      then C.e114 (C.e112 [] 129 7 (xReg a).toUInt64 0) (C.e128 k)
        (bget z (pc.toUInt64 + iu off) - (bget z pc.toUInt64 + 13))
      else C.e114 (C.e106 [] 57 (xReg b).toUInt64 (xReg a).toUInt64) (C.e128 k)
        (bget z (pc.toUInt64 + iu off) - (bget z pc.toUInt64 + 9)) := by
  unfold xb; rw [hk', hA, hB, hC]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [C.e141, C.e129, xReg_toU]

/-- **a conditional branch** (cond `cd` of the J step = `condX c` of the jcc) -/
theorem step_br (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {a b : Nat} {off : Int} {j : J} {k : UInt64} (A : At S K C I s0 s pc st j) (hk' : jk j = k)
    (hk : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 15) (hA : jA j = a.toUInt64) (hB : jB j = b.toUInt64) (hC : jC j = iu off)
    (ha : a < 32) (hb : b < 32) (ho : 0 < off ∧ off < 8) {cd : Bool}
    (hcd : cd = condX (_root_.C.e128 k).toNat (st.x a) (st.x b)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (if cd then ((pc : Int) + off).toNat else pc + 1, st) s' := by
  obtain ⟨hI, hW, hE⟩ := img_facts A.hl
  obtain ⟨e1, e2, e3⟩ := xok_br (by rw [hk']; exact hk) hA hB hC A.ok
  have r1 := acc ha e1
  have hn := hW.small; have hsz := hW.size; have hpcl := A.hpcl
  have htg := e127_ok (by omega) (by omega) (by omega) (by omega) e3
  have hcc : _root_.C.e128 k = (_root_.C.e128 k).toNat.toUInt64 := by simp
  have hc4 : (_root_.C.e128 k).toNat = 2 ∨ (_root_.C.e128 k).toNat = 3 ∨ (_root_.C.e128 k).toNat = 4 ∨ (_root_.C.e128 k).toNat = 5 ∨
      (_root_.C.e128 k).toNat = 12 := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  have hblk := A.blk; rw [xb_br _ pc hk' hk hA hB hC, tgt_toU (by omega) (by omega) (by omega),
    ztab_get C htg (by omega), ztab_get C (by omega) (by omega)] at hblk
  have hpcN := A.pcN
  have hlt1 := xoffs_le C (show pc + 1 ≤ C.length by omega)
  have hlt2 := xoffs_le C htg
  have hR32 := A.ram; have hbh := A.hl.1.bhi; have hbr := S.ram
  have hle0 := xoffs_le C (show pc ≤ C.length by omega)
  have hpc64 : (M.observe s).programCounter = UInt64.ofNat (K.base + xoffs C pc) := by
    apply UInt64.toNat_inj.1; rw [hpcN]; simp; omega
  have hx0 : st.x 0 = 0 := A.hR.x0
  have fin : ∀ L : Nat, L = (xblk C pc).length → L < 64 →
      GoesK M X W s (jumpTo (M.observe s) (if cd then (M.observe s).programCounter + L.toUInt64 +
        sx ((xoffs C ((pc : Int) + off).toNat).toUInt64 - ((xoffs C pc).toUInt64 + L.toUInt64))
        else (M.observe s).programCounter + L.toUInt64)) →
      ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (if cd then ((pc : Int) + off).toNat else pc + 1, st) s' := by
    intro L hL hL64 g
    have hs := xoffs_succ C hpcl
    rw [hpc64] at g
    by_cases c : cd
    · rw [ite_eq_left c] at g ⊢
      rw [jrel _ _ _ _ (by rw [hs, ← hL] at hlt1; omega) (by omega) (by omega)] at g
      exact rel_jump A.hl A.hR g
    · rw [ite_eq_right c] at g ⊢
      have e : UInt64.ofNat (K.base + xoffs C pc) + L.toUInt64 = UInt64.ofNat (K.base + xoffs C (pc + 1)) := by
        rw [ofNat_addN, hs, ← hL, Nat.add_assoc]
      rw [e] at g
      exact rel_jump A.hl A.hR g
  by_cases z : b = 0
  · subst z
    rw [ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)] at hblk
    rw [hcc] at hblk
    have g := S.br0 s _ (xReg a) _ r1 hc4 hblk
    rw [A.reg r1 ha, ← hx0, ← hcd] at g
    exact fin 13 (by rw [xblk_some A.hc, xb_br _ pc hk' hk hA hB hC, ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)]; simp)
      (by decide) g
  · have hz : ¬ b.toUInt64 = 0 := fun e => z ((toU_eq0 hb).1 e)
    have r2 := acc hb (e2.resolve_left hz)
    rw [ite_eq_right hz, hcc] at hblk
    have g := S.br s _ (xReg a) (xReg b) _ r1 r2 hc4 hblk
    rw [A.reg r1 ha, A.reg r2 hb, ← hcd] at g
    exact fin 9 (by rw [xblk_some A.hc, xb_br _ pc hk' hk hA hB hC, ite_eq_right hz]; simp) (by decide) g

theorem xok_jal {N pc rd : Nat} {off : Int} (h : xok N pc (.jal rd off)) :
    (rd.toUInt64 = 0 ∨ _root_.C.e102 rd.toUInt64 = 1) := by
  unfold xok at h
  rcases e102_01 rd.toUInt64 with h1 | h1 <;> simp [_root_.C.e140, jk, jA, jB, jC, h1] at h <;> simp_all

theorem step_jal (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd : Nat} {off : Int} (A : At S K C I s0 s pc st (.jal rd off))
    (hS : rd < 32 ∧ -2 ^ 18 ≤ off ∧ off < 2 ^ 18 ∧ 0 ≤ (pc : Int) + off ∧ (pc : Int) + off < C.length) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0
      (((pc : Int) + off).toNat, CallProbe.wr st rd (UInt64.ofNat (st.b + st.lo (pc + 1)))) s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  obtain ⟨hI, hW, hE⟩ := img_facts A.hl
  have hn := hW.small; have hsz := hW.size; have hpcl := A.hpcl
  have htg : ((pc : Int) + off).toNat ≤ C.length := by omega
  have hblk := A.blk
  have hxb : ∀ z : Buf, xb z pc (.jal rd off) = if rd.toUInt64 = 0
      then _root_.C.e103 (bpush [] 233) (bget z (pc.toUInt64 + iu off) - (bget z pc.toUInt64 + 5))
      else _root_.C.e135 [] (xReg rd).toUInt64 (bget z (pc.toUInt64 + iu off) - (bget z pc.toUInt64 + 12)) := by
    intro z; simp [xb, _root_.C.e141, jk, jA, jB, jC, _root_.C.e129, xReg_toU]
  rw [hxb, tgt_toU (by omega) (by omega) (by omega), ztab_get C htg (by omega), ztab_get C (by omega) (by omega)] at hblk
  have hle0 := xoffs_le C (show pc ≤ C.length by omega)
  have hlt1 := xoffs_le C (show pc + 1 ≤ C.length by omega)
  have hlt2 := xoffs_le C htg
  have hR32 := A.ram; have hbr := S.ram
  have hpc64 : (M.observe s).programCounter = UInt64.ofNat (K.base + xoffs C pc) := by
    apply UInt64.toNat_inj.1; rw [A.pcN]; simp; omega
  have hs := xoffs_succ C hpcl
  by_cases z : rd = 0
  · subst z
    rw [ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)] at hblk
    have g := S.jmp s _ hblk
    have hL : (xblk C pc).length = 5 := by
      rw [xblk_some A.hc, hxb, ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)]; simp [bpush]
    rw [hpc64, show (5 : UInt64) = (5 : Nat).toUInt64 from rfl,
      jrel _ _ _ _ (by rw [hs, hL] at hlt1; omega) (by omega) (by omega)] at g
    rw [wr_zero]
    exact rel_jump A.hl A.hR g
  · have hz : ¬ rd.toUInt64 = 0 := fun e => z ((toU_eq0 h1).1 e)
    have r1 := acc h1 ((xok_jal A.ok).resolve_left hz)
    rw [ite_eq_right hz] at hblk
    have g := S.jal s (xReg rd) _ r1 hblk
    have hL : (xblk C pc).length = 12 := by rw [xblk_some A.hc, hxb, ite_eq_right hz]; simp
    rw [hpc64, show (12 : UInt64) = (12 : Nat).toUInt64 from rfl,
      jrel _ _ _ _ (by rw [hs, hL] at hlt1; omega) (by omega) (by omega), ofNat_addN, Nat.add_assoc, ← hL, ← hs] at g
    have hlink : UInt64.ofNat (st.b + st.lo (pc + 1)) = UInt64.ofNat (K.base + xoffs C (pc + 1)) := by
      have hb : st.b = K.base := A.hR.bb
      have hly : st.ly = I.ly := A.hR.lk
      subst hI; unfold St.lo; rw [hb, hly]; rfl
    rw [hlink]
    exact rel_jumpSet A.hl A.hR r1 h1 g

theorem xb_alu (z : Buf) (i op rd a b : Nat) :
    xb z i (.alu op rd a b) = _root_.C.e141 z [] i.toUInt64 8 rd.toUInt64 a.toUInt64 b.toUInt64 op.toUInt64 := rfl

theorem xok_alu {N i op rd a b : Nat} (h : xok N i (.alu op rd a b)) :
    _root_.C.e102 rd.toUInt64 = 1 ∧ _root_.C.e102 a.toUInt64 = 1 ∧ _root_.C.e102 b.toUInt64 = 1 := by
  unfold xok at h
  rcases e102_01 rd.toUInt64 with h1 | h1 <;> rcases e102_01 a.toUInt64 with h2 | h2 <;>
    rcases e102_01 b.toUInt64 with h3 | h3 <;> simp [_root_.C.e140, jk, jA, jB, jC, jop, h1, h2, h3] at h <;> simp_all

/-- the end of every ALU block: the register write with J's value -/
theorem fin_set (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {j : J} (A : At S K C I s0 s pc st j) {rd L : Nat} {vl w : UInt64} (hrd : xReg rd < 16) (h32 : rd < 32)
    (hL : (xblk C pc).length = L) (hv : vl = w) (g : GoesK M X W s (setRegX (M.observe s) L (xReg rd) vl)) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd w) s' := by
  rw [← hL, hv] at g
  exact rel_set A.hl A.hR A.hpcl hrd h32 g

theorem toU_inj {a b : Nat} (ha : a < 32) (hb : b < 32) : a.toUInt64 = b.toUInt64 ↔ a = b := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; simp at this; omega
  · intro e; rw [e]

/-- add / sub / and / or / xor (x86 opcode `p`) -/
theorem step_aluG (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {op rd a b p : Nat} (A : At S K C I s0 s pc st (.alu op rd a b)) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    (hp : _root_.C.e118 op.toUInt64 = p.toUInt64) (h19 : _root_.C.e119 op.toUInt64 = 1)
    (hp5 : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49)
    (hop : ∀ u w, opX p u w = aluf op u w) (hcomm : op ≠ 2 → ∀ u w, opX p w u = aluf op u w)
    (hsub : op = 2 ↔ op.toUInt64 = 2) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (aluf op (st.x a) (st.x b))) s' := by
  obtain ⟨e1, e2, e3⟩ := xok_alu A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2; have r3 := acc h3 e3
  have hblk := A.blk
  have hk : ∀ z : Buf, xb z pc (.alu op rd a b) =
      if rd = b then (if rd = a then _root_.C.e106 (_root_.C.e106 [] 137 (xReg a).toUInt64 (xReg rd).toUInt64) p.toUInt64 (xReg b).toUInt64 (xReg rd).toUInt64
        else if op = 2 then _root_.C.e106 (_root_.C.e111 [] 247 3 (xReg rd).toUInt64) 1 (xReg a).toUInt64 (xReg rd).toUInt64
        else _root_.C.e106 [] p.toUInt64 (xReg a).toUInt64 (xReg rd).toUInt64)
      else _root_.C.e106 (_root_.C.e106 [] 137 (xReg a).toUInt64 (xReg rd).toUInt64) p.toUInt64 (xReg b).toUInt64 (xReg rd).toUInt64 := by
    intro z
    rw [xb_alu]
    simp only [_root_.C.e141, h19, hp, xReg_toU]
    simp [toU_inj h1 h3, toU_inj h1 h2, hsub]
  rw [hk] at hblk
  by_cases hdb : rd = b
  · by_cases hda : rd = a
    · rw [ite_eq_left hdb, ite_eq_left hda] at hblk
      have g := S.alu2 s p (xReg a) (xReg b) (xReg rd) r2 r3 r1 hp5 hblk
      refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_left hdb, ite_eq_left hda]; simp) ?_ g
      subst hdb; subst hda; rw [ite_eq_left rfl, A.reg r2 h2]; exact hop _ _
    · rw [ite_eq_left hdb, ite_eq_right hda] at hblk
      by_cases h2' : op = 2
      · rw [ite_eq_left h2'] at hblk
        have g := S.negAdd s (xReg a) (xReg rd) r2 r1 (fun q => hda (xReg_inj a h2 rd h1 r2 q.symm)) hblk
        refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_left hdb, ite_eq_right hda, ite_eq_left h2']; simp) ?_ g
        subst h2'; rw [A.reg r2 h2, A.reg r1 h1, hdb]; simp [aluf]
      · rw [ite_eq_right h2'] at hblk
        have g := S.alu1 s p (xReg a) (xReg rd) r2 r1 hp5 hblk
        refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_left hdb, ite_eq_right hda, ite_eq_right h2']; simp) ?_ g
        rw [A.reg r2 h2, A.reg r1 h1, hdb]; exact hcomm h2' _ _
  · rw [ite_eq_right hdb] at hblk
    have g := S.alu2 s p (xReg a) (xReg b) (xReg rd) r2 r3 r1 hp5 hblk
    refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_right hdb]; simp) ?_ g
    rw [ite_eq_right (fun q => hdb (xReg_inj b h3 rd h1 r3 q.symm)), A.reg r2 h2, A.reg r3 h3]; exact hop _ _

theorem step_mul (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {rd a b : Nat} (A : At S K C I s0 s pc st (.alu 3 rd a b)) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (aluf 3 (st.x a) (st.x b))) s' := by
  obtain ⟨e1, e2, e3⟩ := xok_alu A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2; have r3 := acc h3 e3
  have hblk := A.blk
  have hk : ∀ z : Buf, xb z pc (.alu 3 rd a b) =
      if rd = b ∧ rd ≠ a then _root_.C.e130 [] (xReg rd).toUInt64 (xReg a).toUInt64
      else _root_.C.e130 (_root_.C.e106 [] 137 (xReg a).toUInt64 (xReg rd).toUInt64) (xReg rd).toUInt64 (xReg b).toUInt64 := by
    intro z
    rw [xb_alu]
    simp only [_root_.C.e141, xReg_toU]
    by_cases q1 : rd = b <;> by_cases q2 : rd = a <;> simp [toU_inj h1 h3, toU_inj h1 h2, q1, q2, _root_.C.e119] <;>
      (try subst q1) <;> (try subst q2) <;> simp_all
    all_goals (intro e; have := congrArg UInt64.toNat e; simp at this; omega)
  rw [hk] at hblk
  by_cases q : rd = b ∧ rd ≠ a
  · rw [ite_eq_left q] at hblk
    have g := S.mul1 s (xReg a) (xReg rd) r2 r1 hblk
    refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_left q]; simp) ?_ g
    rw [A.reg r2 h2, A.reg r1 h1, q.1]; simp [aluf, UInt64.mul_comm]
  · rw [ite_eq_right q] at hblk
    have g := S.mul2 s (xReg a) (xReg b) (xReg rd) r2 r3 r1 hblk
    refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk, ite_eq_right q]; simp) ?_ g
    by_cases q1 : rd = b
    · have q2 : rd = a := by omega
      subst q1; subst q2; rw [ite_eq_left rfl, A.reg r2 h2]; simp [aluf]
    · rw [ite_eq_right (fun e => q1 (xReg_inj b h3 rd h1 r3 e.symm)), A.reg r2 h2, A.reg r3 h3]; simp [aluf]

theorem step_shift (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {op rd a b : Nat} (A : At S K C I s0 s pc st (.alu op rd a b)) (hop : op = 6 ∨ op = 7) (h1 : rd < 32) (h2 : a < 32)
    (h3 : b < 32) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (aluf op (st.x a) (st.x b))) s' := by
  obtain ⟨e1, e2, e3⟩ := xok_alu A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2
  -- the translator's shape check: the count in t1 (rcx), and the move does not overwrite it
  have hsh : b = 6 ∧ (rd ≠ 6 ∨ a = 6) := by
    have h := A.ok; unfold xok at h
    have t6 : ∀ {u : Nat}, u < 32 → (UInt64.ofNat u = 6 ↔ u = 6) := fun hu => by
      constructor
      · intro e; have := congrArg UInt64.toNat e; simp at this; omega
      · intro e; rw [e]; rfl
    rcases hop with rfl | rfl <;>
    · simp [_root_.C.e140, jk, jA, jB, jC, jop, e1, e2, e3, _root_.C.e119] at h
      simp only [t6 h1, t6 h2, t6 h3] at h
      by_cases q1 : b = 6 <;> by_cases q2 : rd = 6 <;> by_cases q3 : a = 6 <;> simp_all
  obtain ⟨rfl, hsh⟩ := hsh
  have hx : (if op = 6 then 4 else 5) = 4 ∨ (if op = 6 then 4 else 5) = 5 := by split <;> simp
  have hblk := A.blk
  have hk : ∀ z : Buf, xb z pc (.alu op rd a 6) = _root_.C.e111 (_root_.C.e106 [] 137 (xReg a).toUInt64 (xReg rd).toUInt64) 211
      (if op = 6 then 4 else 5 : Nat).toUInt64 (xReg rd).toUInt64 := by
    intro z; rw [xb_alu]; rcases hop with rfl | rfl <;> simp [_root_.C.e141, xReg_toU, _root_.C.e119]
  rw [hk] at hblk
  have g := S.shC s _ (xReg a) (xReg rd) r2 r1 hx hblk
  refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk]; simp) ?_ g
  have hc : (if xReg rd = 1 then (M.observe s).register (xReg a) else (M.observe s).register 1) = st.x 6 := by
    split
    · rename_i e
      have : rd = 6 := xReg_inj 6 (by decide) rd h1 (by decide) (by rw [e]; decide)
      rcases hsh with h | h
      · exact absurd this h
      · subst h; exact A.reg r2 h2
    · exact A.reg (r := 6) (by decide) (by decide)
  rw [hc, A.reg r2 h2]
  rcases hop with rfl | rfl <;> simp [aluf]

theorem step_div (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {st : CallProbe.St}
    {op rd a b : Nat} (A : At S K C I s0 s pc st (.alu op rd a b)) (hop : op = 9 ∨ op = 10) (h1 : rd < 32) (h2 : a < 32)
    (h3 : b < 32) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (aluf op (st.x a) (st.x b))) s' := by
  obtain ⟨e1, e2, e3⟩ := xok_alu A.ok
  have r1 := acc h1 e1; have r2 := acc h2 e2; have r3 := acc h3 e3
  have hblk := A.blk
  have hk : ∀ z : Buf, xb z pc (.alu op rd a b) = _root_.C.e117 [] (if op = 9 then 1 else 0 : Nat).toUInt64
      (xReg rd).toUInt64 (xReg a).toUInt64 (xReg b).toUInt64 := by
    intro z; rw [xb_alu]; rcases hop with rfl | rfl <;> simp [_root_.C.e141, xReg_toU, _root_.C.e119]
  rw [hk] at hblk
  have hq : (if op = 9 then 1 else 0) = 0 ∨ (if op = 9 then 1 else 0) = 1 := by split <;> simp
  have g := S.div s _ (xReg rd) (xReg a) (xReg b) r1 r2 r3 hq hblk
  refine fin_set S A r1 h1 (by rw [xblk_some A.hc, hk]; simp) ?_ g
  rw [A.reg r2 h2, A.reg r3 h3]
  rcases hop with rfl | rfl <;> simp [aluf, divX]

end X86K
