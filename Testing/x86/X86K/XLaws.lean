/- The x86-64 target's laws (`GTarget.Laws`) from the abstract block facts: one J step is a machine run (`xSteps`: one field per
J kind, from X86K/XStep.lean; `stepX` is the generic dispatch `StepLawsR.step_ok` of Nano/Run/Target.lean), the segment law (every J pc is an anchor: a segment is one step), the
image facts (every pc an anchor, nothing dead), the error-status `addi`, the return to the host. -/
import X86K.XStep
set_option autoImplicit false
namespace X86K
open Proven.Top JT SimW CallProbe

variable {M : Machine} {X W : M.State → Nat → Prop}

theorem ite_dec {α : Type} (P : Prop) [Decidable P] (a b : α) : (if P then a else b) = if decide P = true then a else b := by
  simp

/-- the frame of the block proofs (`at_of`) gives the generic obligation for `j` -/
theorem x_at (S : X86Sem M X W) {j : J}
    (h : ∀ {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {pc : Nat} {b : Nat × CallProbe.St} (st : CallProbe.St),
      At S K C I s0 s pc st j → C[pc]? = some j → SafeX K C (pc, st) → CallProbe.step C (pc, st) = some b →
      ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 b s') :
    (x86Target M X W).StepAt j := by
  intro K C i pc st s b hl hR hc hS hs
  exact h st (at_of S hl hR hc) hc hS hs

/-- **x86-64, one J instruction kind at a time** (from `X86Sem`): each field is that kind's block run (X86K/XStep.lean) -/
theorem xSteps (S : X86Sem M X W) : (x86Target M X W).StepLaws where
  addi rd rs imm := x_at S fun _ A hc hS hs => by jcase; exact step_addi S A hS
  ld rd rs off := x_at S fun _ A hc hS hs => by jcase; exact step_ld S A hS
  sd r2 r1 off := x_at S fun _ A hc hS hs => by jcase; exact step_sd S A hS
  lbu rd rs off := x_at S fun _ A hc hS hs => by jcase; exact step_lbu S A hS
  sb r2 r1 off := x_at S fun _ A hc hS hs => by jcase; exact step_sb S A hS
  jal rd off := x_at S fun _ A hc hS hs => by jcase; exact step_jal S A hS
  jalr rd rs := x_at S fun _ A hc hS hs => by jcase; exact step_jalr S A hS
  slli rd rs sh := x_at S fun _ A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    obtain ⟨e1, e2⟩ := xok_slli A.ok
    have := step_sh S A (x := 4) (Or.inl rfl) (xb_slli _ _ _ _ _) e1 e2 h1 h2 h3
    simpa using this
  srli rd rs sh := x_at S fun _ A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    obtain ⟨e1, e2⟩ := xok_srli A.ok
    have := step_sh S A (x := 5) (Or.inr rfl) (xb_srli _ _ _ _ _) e1 e2 h1 h2 h3
    simpa using this
  beq a b o := x_at S fun st A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    rw [ite_dec]
    exact step_br S A (k := 9) rfl (Or.inl rfl) rfl rfl rfl h1 h2 (by omega) (by simp [condX, _root_.C.e128]; try (by_cases e : st.x a = st.x b <;> simp [e]))
  bne a b o := x_at S fun st A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    rw [ite_dec]
    exact step_br S A (k := 10) rfl (Or.inr (Or.inl rfl)) rfl rfl rfl h1 h2 (by omega) (by simp [condX, _root_.C.e128]; try (by_cases e : st.x a = st.x b <;> simp [e]))
  bltu a b o := x_at S fun st A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    rw [ite_dec]
    exact step_br S A (k := 11) rfl (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl h1 h2 (by omega) (by simp [condX, _root_.C.e128]; try (by_cases e : st.x a = st.x b <;> simp [e]))
  bgeu a b o := x_at S fun st A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    rw [ite_dec]
    exact step_br S A (k := 12) rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl h1 h2 (by omega) (by simp [condX, _root_.C.e128]; try (by_cases e : st.x a = st.x b <;> simp [e]))
  blt a b o := x_at S fun _ A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3⟩ := hS
    rw [ite_dec]
    exact step_br S A (k := 15) rfl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl rfl rfl h1 h2 (by omega) (by simp [condX, _root_.C.e128])
  alu op rd a b := x_at S fun _ A hc hS hs => by
    jcase
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS
    rcases (by omega : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_aluG S A h1 h2 h3 (p := 1) (by decide) (by decide) (by decide) (fun u w => by simp [opX, aluf])
        (fun _ u w => by simp [opX, aluf, UInt64.add_comm]) (by decide)
    · exact step_aluG S A h1 h2 h3 (p := 41) (by decide) (by decide) (by decide) (fun u w => by simp [opX, aluf])
        (fun h => absurd rfl h) (by decide)
    · exact step_mul S A h1 h2 h3
    · exact step_aluG S A h1 h2 h3 (p := 33) (by decide) (by decide) (by decide) (fun u w => by simp [opX, aluf])
        (fun _ u w => by simp [opX, aluf, UInt64.and_comm]) (by decide)
    · exact step_aluG S A h1 h2 h3 (p := 9) (by decide) (by decide) (by decide) (fun u w => by simp [opX, aluf])
        (fun _ u w => by simp [opX, aluf, UInt64.or_comm]) (by decide)
    · exact step_shift S A (Or.inl rfl) h1 h2 h3
    · exact step_shift S A (Or.inr rfl) h1 h2 h3
    · exact step_aluG S A h1 h2 h3 (p := 49) (by decide) (by decide) (by decide) (fun u w => by simp [opX, aluf])
        (fun _ u w => by simp [opX, aluf, UInt64.xor_comm]) (by decide)
    · exact step_div S A (Or.inl rfl) h1 h2 h3
    · exact step_div S A (Or.inr rfl) h1 h2 h3

/-- **one safe J step is a machine run** -/
theorem stepX (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 s : M.State} {a b : Nat × CallProbe.St}
    (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 a s) (hS : SafeX K C a)
    (hs : CallProbe.step C a = some b) : ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 b s' :=
  (xSteps S).step_ok hl hR hS hs

/-- the error-status `addi rd, x0, imm` (any `imm` in range, the machine's wrapping value) -/
theorem addiX (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 : M.State} {pc : Nat} {st : CallProbe.St}
    {s : M.State} {rd : Nat} {imm : Int} (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s)
    (hc : C[pc]? = some (.addi rd 0 imm)) (hrd : rd = 10 ∨ rd = 11) (h1 : -2048 ≤ imm) (h2 : imm < 2048) :
    ∃ s', Runs M s s' ∧ (x86Target M X W).Rel K C I s0 (pc + 1, CallProbe.wr st rd (st.x 0 + UInt64.ofInt imm)) s' := by
  have A := at_of S hl hR hc
  have h32 : rd < 32 := by omega
  have r1 : xReg rd < 16 := by rcases hrd with rfl | rfl <;> decide
  have hB := A.blk; rw [xb_addi, ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)] at hB
  have g := S.movI s (xReg rd) (iu imm) r1 hB
  have hx0 : st.x 0 = 0 := hR.x0
  refine fin_set S A r1 h32 (by rw [xblk_some A.hc, xb_addi, ite_eq_left (show (0 : Nat).toUInt64 = 0 from rfl)]; simp) ?_ g
  rw [hx0, sx_iu imm (by omega) (by omega)]; simp

/-- the return to the host -/
theorem retX (S : X86Sem M X W) {K : LayW} {C : List J} {I : Img} {s0 : M.State} {pc : Nat} {st : CallProbe.St}
    {s : M.State} (hl : (x86Target M X W).lay K C I) (hR : (x86Target M X W).Rel K C I s0 (pc, st) s)
    (hc : C[pc]? = some (.jalr 0 1)) :
    ∃ s', Runs M s s' ∧ (M.observe s').programCounter = st.x 1 ∧
      (∀ r, (M.observe s').register r = (M.observe s).register r) ∧
      (M.observe s').memory = (M.observe s).memory ∧ M.configured s' := by
  have A := at_of S hl hR hc
  have hB := A.blk; rw [xb_jalr] at hB
  obtain ⟨s', r, c, o, -⟩ := S.jmpR s (xReg 1) (by decide) hB
  refine ⟨s', r, ?_, fun q => by rw [o]; rfl, by rw [o]; rfl, c⟩
  rw [o]; exact A.reg (r := 1) (by decide) (by decide)

/-- **the x86-64 target's laws** -/
theorem xLaws (S : X86Sem M X W) : (x86Target M X W).Laws where
  reg_map := by
    have hm : (x86Target M X W).M.mapping = x86Mapping := S.map
    rw [hm]; exact ⟨(by decide : xReg 1 = 15), (by decide : xReg 2 = 4), (by decide : xReg 10 = 7), (by decide : xReg 11 = 6),
      (by decide : xReg 12 = 2), (by decide : xReg 13 = 8), (by decide : 7 = xReg 10), (by decide : 6 = xReg 11)⟩
  kept_map r hr := by
    have hr' : r ∈ x86Mapping.kept := by have := hr; show r ∈ x86Mapping.kept; rw [← S.map]; exact this
    simp only [x86Mapping, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact Or.inl ⟨8, by decide, by decide, (by decide : xReg 8 = 3), Or.inr rfl⟩
    · exact Or.inl ⟨2, by decide, by decide, (by decide : xReg 2 = 4), Or.inl (by decide)⟩
  ram := S.ram
  lay_init _ _ _ h hv := ⟨h, hv⟩
  m0_obs s a _ := perm_m0_obs s a
  inv_init _ _ _ _ _ _ sc hld _ hb _ hlo hhi hib hil hob hol := perm_inv_init sc hld hb hlo hhi hib hil hob hol
  entry C I h := by
    obtain ⟨rfl, -⟩ := h
    exact ⟨trivial, by show xoffs C 0 % 2 ^ 64 = 0; rfl⟩
  off_le C I n off h hc := by
    obtain ⟨rfl, -⟩ := h
    have hn := (List.getElem?_eq_some_iff.1 hc).1
    show xoffs C (n + 1) ≤ (bs (xcode C)).length
    simp only [bs, List.length_map, xcode_len]
    exact xoffs_le C (by omega)
  vis_link C I n off h _ := by obtain ⟨rfl, -⟩ := h; trivial
  vis_ret C I pc h _ := by obtain ⟨rfl, -⟩ := h; trivial
  live_ret C I pc h _ j hd := by obtain ⟨rfl, -⟩ := h; exact absurd hd (fun f => f)
  vis_err C I pc imm h _ _ := by obtain ⟨rfl, -⟩ := h; exact ⟨trivial, trivial, trivial⟩
  seg {K C I s0 a z s n} hl hR _ hrun _ := by
    cases hrun with
    | head hS hs hrest =>
      obtain ⟨s', r, R'⟩ := stepX S hl hR hS hs
      obtain ⟨hI, -, -⟩ := img_facts hl
      exact ⟨0, _, s', Nat.zero_le _, by simpa using hrest, by subst hI; trivial, r, R'⟩
  addi_ok hl hR _ _ hc hrd h1 h2 := addiX S hl hR hc hrd h1 h2
  ret_ok hl hR _ hc _ := retX S hl hR hc

end X86K
