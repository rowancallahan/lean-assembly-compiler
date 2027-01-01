/- Nano/Run/MaskedRv: the RISC-V target on the masked machine (Nano/Run/ReturnTo).  The Sail proofs are for the one model `riscv`; each law there is ONE machine step (`rvSteps1`, `rv_addi`, `rv_ret`),
and the state relation of the masked machine is that of the real one with another entry memory: the byte at the return address (`mk`). -/
import Nano.Run.ReturnTo
import Nano.Run.RvTarget
namespace JT
open Proven Proven.Top SimW CallProbe
variable {ret : UInt64} {b : Option UInt8}

noncomputable def rvMasked (ret : UInt64) (b : Option UInt8) : JTarget where
  M := masked riscv ret b
  blockLen := 1
  enc j := [BitVec.ofNat 32 (encJX j)]
  reg := id
  scratch := []
  lay K C := (rvLay K C).Ok
  m0 s a := if a = ret.toNat then none else (s : Proven.St).mem[a]?
  inv K _ s := ∀ a, 2 ^ 64 ≤ a → (s : Proven.St).mem[a]? = K.m0 a
  valid _ := True
  loader _ _ _ _ := True

/-- the layout with the byte `b` at the return address in the entry memory -/
def mk (ret : UInt64) (b : Option UInt8) (K : LayW) : LayW := { K with m0 := fun a => if a = ret.toNat then b.map UInt8.toBitVec else K.m0 a }

/-- the return address is no byte of the code or of the data -/
structure Off (ret : UInt64) (K : LayW) (C : List J) : Prop where
  w : ∀ a, wok K a → ∀ k < 8, UInt64.ofNat (a + k) ≠ ret
  io : ∀ a, io K a → UInt64.ofNat a ≠ ret
  code : ∀ i, i < C.length → ∀ k < 4, UInt64.ofNat (K.base + 4 * i + k) ≠ ret
  m0 : K.m0 ret.toNat = none

/-- the masked machine shows what the real one shows, but for the return address -/
theorem mm (s : Proven.St) {a : UInt64} (h : a ≠ ret) : ((rvMasked ret b).M.observe s).memory a = (rvTarget.M.observe s).memory a := masked_mem (machine := riscv) (b := b) s h
theorem lay_mk {K : LayW} {C : List J} (h : (rvMasked ret b).lay K C) : rvTarget.lay (mk ret b K) C := by
  have h' : (rvLay K C).Ok := h
  exact ⟨h'.b4, h'.blo, h'.bhi, h'.wlo, h'.whi, h'.cw, h'.ibl, h'.ibh, h'.obl, h'.obh, h'.oc⟩

theorem shown_ne {s : Proven.St} {a : UInt64} {y : UInt8} (h : ((masked riscv ret b).observe s).memory a = some y) : a ≠ ret ∧ (riscv.observe s).memory a = some y := by
  by_cases e : a = ret
  · cases (ite_eq_left e).symm.trans h
  · exact ⟨e, (masked_mem (machine := riscv) (b := b) s e).symm.trans h⟩

theorem ofNat_ne {a : Nat} (h : a < 2 ^ 64) : UInt64.ofNat a ≠ ret ↔ a ≠ ret.toNat := by
  refine not_congr ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e]; exact (UInt64.toNat_ofNat_of_lt' h).symm
  · rw [e]; exact UInt64.ofNat_toNat

theorem off_of {K : LayW} {C : List J} {s0 s : Proven.St} {p : Nat × CallProbe.St} (h : (rvMasked ret b).Rel K C s0 p s) : Off ret K C := by
  have hw : ∀ a, wok K a → ∀ k < 8, UInt64.ofNat (a + k) ≠ ret := fun a ha k hk => (shown_ne (h.w a ha k hk)).1
  have hi : ∀ a, io K a → UInt64.ofNat a ≠ ret := fun a ha => (shown_ne (h.bw a ha)).1
  refine ⟨hw, hi, fun i hi k hk => ?_, ?_⟩
  · have := (shown_ne (h.code i hi 0 (by simp [rvMasked]) k hk)).1
    simpa [JTarget.addr, rvMasked] using this
  · have e : UInt64.ofNat ret.toNat = ret := UInt64.ofNat_toNat
    have := h.fr ret.toNat ret.toNat_lt (fun q => hw _ q (ret.toNat % 8) (Nat.mod_lt _ (by decide)) (by rw [Nat.sub_add_cancel (Nat.mod_le _ _), e])) (fun q => hi _ (.inr q) e)
    rw [e] at this
    have n : ((rvMasked ret b).M.observe s).memory ret = none := ite_eq_left rfl
    rw [n] at this
    cases q : K.m0 ret.toNat with
    | none => rfl
    | some y => rw [q] at this; cases this

theorem to_real {K : LayW} {C : List J} {s0 s : Proven.St} {p : Nat × CallProbe.St} (h : (rvMasked ret b).Rel K C s0 p s) : rvTarget.Rel (mk ret b K) C s0 p s where
  w a ha k hk := (shown_ne (h.w a ha k hk)).2
  bw a ha := (shown_ne (h.bw a ha)).2
  fr a ha h1 h2 := by
    by_cases e : a = ret.toNat
    · have hb : (riscv.observe s).memory ret = b := h.cfg.2
      subst e
      show (riscv.observe s).memory (UInt64.ofNat ret.toNat) = _
      rw [UInt64.ofNat_toNat, hb]; simp only [mk, ite_true]; cases b <;> simp
    · have := h.fr a ha h1 h2
      rw [mm s ((ofNat_ne ha).2 e)] at this
      refine this.trans ?_; simp only [mk]; rw [ite_eq_right e]
  x0 := h.x0
  keep := h.keep
  cfg := h.cfg.1
  pc := h.pc
  code i hi k hk y hy := (shown_ne (h.code i hi k hk y hy)).2
  bb := h.bb
  ww := h.ww
  x := h.x
  inv a ha := by
    have := h.inv a ha
    refine this.trans ?_; simp only [mk]; rw [ite_eq_right]; have := ret.toNat_lt; omega

theorem to_masked {K : LayW} {C : List J} {s0 s : Proven.St} {p : Nat × CallProbe.St} (o : Off ret K C) (h : rvTarget.Rel (mk ret b K) C s0 p s) : (rvMasked ret b).Rel K C s0 p s where
  w a ha k hk := (mm s (o.w a ha k hk)).trans (h.w a ha k hk)
  bw a ha := (mm s (o.io a ha)).trans (h.bw a ha)
  fr a ha h1 h2 := by
    by_cases e : a = ret.toNat
    · subst e; rw [o.m0]; exact ite_eq_left UInt64.ofNat_toNat
    · refine (mm s ((ofNat_ne ha).2 e)).trans ((h.fr a ha h1 h2).trans ?_)
      simp only [mk]; rw [ite_eq_right e]
  x0 := h.x0
  keep := h.keep
  cfg := by
    refine ⟨h.cfg, ?_⟩
    have e : UInt64.ofNat ret.toNat = ret := UInt64.ofNat_toNat
    have := h.fr ret.toNat ret.toNat_lt (fun q => o.w _ q (ret.toNat % 8) (Nat.mod_lt _ (by decide)) (by rw [Nat.sub_add_cancel (Nat.mod_le _ _), e])) (fun q => o.io _ (.inr q) e)
    rw [e] at this; refine this.trans ?_; simp only [mk, ite_true]; cases b <;> simp
  pc := h.pc
  code i hi k hk y hy := by
    refine (mm s ?_).trans (h.code i hi k hk y hy)
    have k0 : k = 0 := by simp [rvMasked] at hk; exact hk
    subst k0; have := o.code i hi y hy; simpa [JTarget.addr, rvMasked] using this
  bb := h.bb
  ww := h.ww
  x := h.x
  inv a ha := by
    refine (h.inv a ha).trans ?_; simp only [mk]; rw [ite_eq_right]; have := ret.toNat_lt; omega

/-- a step of the real machine from a state that the masked relation knows is a step of the masked one -/
theorem step_masked {K : LayW} {C : List J} {s0 s t : Proven.St} {pc : Nat} {st : CallProbe.St} (hC : pc < C.length) (h : (rvMasked ret b).Rel K C s0 (pc, st) s)
    (hs : riscv.step s = some t) : Runs (rvMasked ret b).M s t := by
  refine .step (machine := masked riscv ret b) ((ite_eq_right fun e => ?_).trans hs) .stop
  have := (off_of h).code pc hC 0 (by decide)
  have p : (riscv.observe s).programCounter = UInt64.ofNat (K.base + 4 * pc) := h.pc.trans (by simp [JTarget.addr, rvMasked])
  exact this (by rw [Nat.add_zero, ← p, e])

theorem masked_at {j : J} (H : StepAtR (fun s t => riscv.step s = some t) (fun (_ : Proven.St) => rvTarget.lay) (fun s0 K C => rvTarget.Rel K C s0) j) : (rvMasked ret b).StepAt j := by
  intro K C s0 pc st s y hl hR hc hS hs
  obtain ⟨t, h1, h2⟩ := H (K := mk ret b K) (C := C) (i := s0) (pc := pc) (st := st) (s := s) (b := y) (lay_mk hl) (to_real hR) hc hS hs
  exact ⟨t, step_masked (List.getElem?_eq_some_iff.1 hc).1 hR h1, to_masked (off_of hR) h2⟩

/-- **the RISC-V laws on the masked machine** -/
theorem rvMaskedLaws (ret : UInt64) (b : Option UInt8) : (rvMasked ret b).Laws where
  blk_pos := by simp [rvMasked]
  enc_len _ := rfl
  reg_map := rvLaws.reg_map
  kept_map := rvLaws.kept_map
  ram := rvLaws.ram
  lay_init K C h _ := rvLaws.lay_init K C ⟨h.b4, h.blo, h.bhi, h.wlo, h.whi, h.cw, h.ibl, h.ibh, h.obl, h.obh, h.oc⟩ trivial
  m0_obs s a ha := by
    by_cases e : a = ret.toNat
    · subst e; exact (ite_eq_left UInt64.ofNat_toNat).trans (by simp [rvMasked])
    · exact (mm s ((ofNat_ne ha).2 e)).trans ((rvLaws.m0_obs s a ha).trans (congrArg _ (ite_eq_right e).symm))
  inv_init K _ s _ _ _ _ _ _ _ h _ _ _ _ _ _ a ha := by
    rw [h]; simp only [rvMasked]; rw [ite_eq_right]; have := ret.toNat_lt; omega
  steps := ⟨fun x y z => masked_at (rvSteps1.addi x y z), fun x y z => masked_at (rvSteps1.ld x y z), fun x y z => masked_at (rvSteps1.sd x y z), fun x y => masked_at (rvSteps1.jal x y),
    fun x y => masked_at (rvSteps1.jalr x y), fun x y z => masked_at (rvSteps1.bgeu x y z), fun x y z w => masked_at (rvSteps1.alu x y z w), fun x y z => masked_at (rvSteps1.slli x y z),
    fun x y z => masked_at (rvSteps1.lbu x y z), fun x y z => masked_at (rvSteps1.beq x y z), fun x y z => masked_at (rvSteps1.bltu x y z), fun x y z => masked_at (rvSteps1.srli x y z),
    fun x y z => masked_at (rvSteps1.bne x y z), fun x y z => masked_at (rvSteps1.sb x y z), fun x y z => masked_at (rvSteps1.blt x y z)⟩
  addi_ok := by
    intro K C s0 pc st s rd rs imm hl hR hC h1 h2 h3 h4
    obtain ⟨t, a1, a2⟩ := rv_addi (lay_mk hl) (to_real hR) hC h1 h2 h3 h4
    exact ⟨t, step_masked (List.getElem?_eq_some_iff.1 hC).1 hR a1, to_masked (off_of hR) a2⟩
  ret_ok := by
    intro K C s0 pc st s hl hR hC h4
    obtain ⟨t, a1, a2, a3, a4, a5⟩ := rv_ret (lay_mk hl) (to_real hR) hC h4
    have e : (riscv.observe t).memory = (riscv.observe s).memory := a4
    exact ⟨t, step_masked (List.getElem?_eq_some_iff.1 hC).1 hR a1, a2, a3, funext fun a => (congrArg (fun m : UInt64 → Option UInt8 => if a = ret then none else m a) e : _), a5, (congrFun e ret).trans hR.cfg.2⟩
end JT
