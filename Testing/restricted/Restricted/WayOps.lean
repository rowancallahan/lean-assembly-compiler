/- The other instructions of box.S in Machine mode. -/
import Restricted.Mret
import Restricted.WayCsr
import Restricted.WayMem
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)

theorem read_access (b : Bool) : csr_access_type .CSRRS b true = .CSRRead := by cases b <;> rfl

macro "op_eval" : tactic => `(tactic| (
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, read_access, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals rfl))

def reg (r : BitVec 5) : regidx := .Regidx r

theorem exec_lui {u : St} {m} (h : Mach u m) (i : BitVec 20) (rd : BitVec 5) :
    execute (.Make_instruction_U (.UTYPE (i, reg rd, .LUI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (sign_extend (m := 64) (i ++ 0#12)) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_auipc {u : St} {m} (h : Mach u m) (i : BitVec 20) (rd : BitVec 5) (pc : BitVec 64)
    (hpc : u.regs.get? .PC = some pc) :
    execute (.Make_instruction_U (.UTYPE (i, reg rd, .AUIPC))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (pc + sign_extend (m := 64) (i ++ 0#12)) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_addi {u : St} {m} (h : Mach u m) (i : BitVec 12) (r1 rd : BitVec 5) :
    execute (.Make_instruction_I (.ITYPE (i, reg r1, reg rd, .ADDI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin + sign_extend (m := 64) i) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_add {u : St} {m} (h : Mach u m) (r2 r1 rd : BitVec 5) :
    execute (.Make_instruction_R (.RTYPE (reg r2, reg r1, reg rd, .ADD))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin + xval u.regs r2.toFin) } := by
  have hx := h.xs
  unfold reg; op_eval

theorem exec_srli2 {u : St} {m} (h : Mach u m) (r1 rd : BitVec 5) :
    execute (.Make_instruction_S (.SHIFTIOP (2#6, reg r1, reg rd, .SRLI))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (xval u.regs r1.toFin >>> 2) } := by
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals rfl

theorem exec_csrr_mscratch {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mscratch = some v) :
    execute (.Make_instruction_C (.CSRReg (0x340#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_csrr_mepc {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mepc = some v) :
    execute (.Make_instruction_C (.CSRReg (0x341#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin (Sail.BitVec.update v 0 0#1) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_csrr_mcause {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mcause = some v) :
    execute (.Make_instruction_C (.CSRReg (0x342#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_csrr_mtval {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mtval = some v) :
    execute (.Make_instruction_C (.CSRReg (0x343#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

/-- `csrrw r, mscratch, r`: swap. -/
theorem exec_swap {u : St} {m} (h : Mach u m) (v : BitVec 64)
    (hv : u.regs.get? .mscratch = some v) :
    execute (.Make_instruction_C (.CSRReg (0x340#12, reg 31#5, reg 31#5, .CSRRW))) u =
      .ok (.Retire_Success ())
      { u with regs := xset (u.regs.insert .mscratch (xval u.regs 31)) 31 v } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have acc : csr_access_type .CSRRW ((reg 31#5) == zreg) ((reg 31#5) == zreg) = .CSRReadWrite := by rfl
  unfold reg at *
  op_eval

theorem nominal {t : St} {b : BitVec 2} (h : HasMisa t) :
    have_nominal_privLevel b t = .ok (b != 2#2) t := by
  have : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by revert b; decide
  rcases this with rfl | rfl | rfl | rfl <;>
    · unfold have_nominal_privLevel
      obtain ⟨_, is, c, m, s, u, x⟩ := h
      sail_eval [is, c, m, s, u, x, hartSupports, Functions.not]
      all_goals rfl

theorem exec_cli {u : St} {m} (h : Mach u m)
    (mpp : _get_Mstatus_MPP (m &&& 18446744073709551607#64) ≠ 2#2) :
    ∃ x, (_get_Mstatus_MIE x = 0#1 ∧ _get_Mstatus_MPRV x = 0#1 ∧ _get_Mstatus_SXL x = 2#2 ∧
        x &&& keptMask = m &&& keptMask) ∧
      execute (.Make_instruction_C (.CSRImm (0x300#12, 8#5, reg 0#5, .CSRRC))) u =
      .ok (.Retire_Success ()) { u with regs := u.regs.insert .mstatus x } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have priv := fun (b : BitVec 2) => nominal (b := b) h.misa
  have whole : ∀ x : BitVec 64, Sail.BitVec.extractLsb x (↑Functions.xlen - 1 : Int).toNat 0 = x :=
    fun x => by
      show x.extractLsb' 0 64 = x
      exact BitVec.extractLsb'_eq_self
  have mp : ¬ _get_Mstatus_MPP (Mk_Mstatus (m &&& 18446744073709551607#64)) = 2#2 := mpp
  have m1 := h.mprv; have m2 := h.sxl
  refine ⟨?x, ?z, ?run⟩
  case run =>
    unfold reg
    sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
        LeanRV64D.Functions.have_nominal_privLevel]
      [*, mp, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
    all_goals rfl
  case z =>
    have r1 : m.getLsbD 17 = false := by
      have := congrArg (fun z => z.getLsbD 0) m1
      simpa [_get_Mstatus_MPRV, Sail.BitVec.extractLsb] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    rotate_left 3
    · simp only [_update_Mstatus_SD, _update_Mstatus_SIE, _update_Mstatus_MIE,
        _update_Mstatus_SPIE, _update_Mstatus_MPIE, _update_Mstatus_SPP, _update_Mstatus_MPP,
        _update_Mstatus_VS, _update_Mstatus_FS, _update_Mstatus_XS, _update_Mstatus_MPRV,
        _update_Mstatus_SUM, _update_Mstatus_MXR, _update_Mstatus_TVM, _update_Mstatus_TW,
        _update_Mstatus_TSR, _update_Mstatus_SPELP, _update_Mstatus_MPELP, Mk_Mstatus, keptMask]
      simp (discharger := decide) only [upd_other]
    all_goals
      simp only [_get_Mstatus_MPP, _get_Mstatus_MPRV, _get_Mstatus_MIE, _get_Mstatus_FS, _get_Mstatus_VS,
        _get_Mstatus_SXL, _update_Mstatus_SD, _update_Mstatus_SIE, _update_Mstatus_MIE,
        _update_Mstatus_SPIE, _update_Mstatus_MPIE, _update_Mstatus_SPP, _update_Mstatus_MPP,
        _update_Mstatus_VS, _update_Mstatus_FS, _update_Mstatus_XS, _update_Mstatus_MPRV,
        _update_Mstatus_SUM, _update_Mstatus_MXR, _update_Mstatus_TVM, _update_Mstatus_TW,
        _update_Mstatus_TSR, _update_Mstatus_SPELP, _update_Mstatus_MPELP, Mk_Mstatus] at m2 ⊢
      try rw [← m2]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;>
        (simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange] at hi ⊢) <;>
        (try simp (discharger := decide) [upd_elem, upd_bit, r1]) <;>
        (try (rw [← BitVec.getLsbD_eq_getElem]; exact r1))

theorem exec_jalr {u : St} {m} (h : Mach u m) (rs1 : BitVec 5) (t : BitVec 64)
    (ht : xval u.regs rs1.toFin = t) (al : t.toNat % 4 = 0)
    (next : ∃ v, u.regs.get? .nextPC = some v) :
    execute (.Make_instruction_J (.JALR (0#12, reg rs1, reg 0#5))) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .nextPC t } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  have hx := h.xs
  obtain ⟨np, hnp⟩ := next
  have e : Sail.BitVec.update (t + 0#64) 0 0#1 = t := by
    rw [BitVec.add_zero]; exact Proven.update0_even t (by omega)
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals simp only [e, Proven.xset]

theorem bytes8 (x : BitVec 64) : ((x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++
    x.extractLsb' 32 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++
    x.extractLsb' 0 8 : BitVec 64)) = x := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 56 = 48 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 48 = 40 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 40 = 32 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 32 = 24 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 from rfl)]
  exact BitVec.extractLsb'_eq_self

theorem exec_ld {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r1 rd : BitVec 5) (a x : BitVec 64)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = a) (d : Data u a (.Load .Data))
    (b0 : u.mem[a.toNat]? = some (x.extractLsb' 0 8))
    (b1 : u.mem[a.toNat + 1]? = some (x.extractLsb' 8 8))
    (b2 : u.mem[a.toNat + 2]? = some (x.extractLsb' 16 8))
    (b3 : u.mem[a.toNat + 3]? = some (x.extractLsb' 24 8))
    (b4 : u.mem[a.toNat + 4]? = some (x.extractLsb' 32 8))
    (b5 : u.mem[a.toNat + 5]? = some (x.extractLsb' 40 8))
    (b6 : u.mem[a.toNat + 6]? = some (x.extractLsb' 48 8))
    (b7 : u.mem[a.toNat + 7]? = some (x.extractLsb' 56 8)) :
    execute (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin x } := by
  have rs : range_subset a 8#64 0#64 0x100000000#64 = true := in_low (by decide) d.top
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = a := ha
  have av := Proven.aligned_v8 d.align; have ap := Proven.aligned_p8 d.align
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0)) 8 u =
      .ok ((8 : Int), (0 : Int)) u := by
    rw [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk]; exact Proven.page8 u d.align
  have := d.align; have := d.low; have := d.top
  have pm : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0))))) 0)) 8 (.Load .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact d.pmp u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
      LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, rs, pm, ram, hartSupports,
      matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals (simp only [Proven.upd_full64, BitVec.setWidth_eq, bytes8, Proven.extend_false64]; rfl)

/- The timer: `mtime` and `mtimecmp` are registers of the model, reached by loads and stores. -/

theorem exec_ld_mtime {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r1 rd : BitVec 5) (t : BitVec 64)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = 0x200BFF8#64)
    (pm : PmpFree u 0x200BFF8#64 8 (.Load .Data)) (ht : u.regs.get? .mtime = some t) :
    execute (.Make_instruction_L (.LOAD (imm, reg r1, reg rd, false, 8))) u = .ok (.Retire_Success ())
      { u with regs := xset u.regs rd.toFin t } := by
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = 0x200BFF8#64 := ha
  have al : (0x200BFF8#64 : BitVec 64).toNat % 8 = 0 := by decide
  have av := Proven.aligned_v8 al; have ap := Proven.aligned_p8 al
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x200BFF8#64) 0)) 8 u =
      .ok ((8 : Int), (0 : Int)) u := by
    rw [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk]; exact Proven.page8 u al
  have pg' : split_on_page_boundary 0x200BFF8#64 8 u = .ok ((8 : Int), (0 : Int)) u := Proven.page8 u al
  have pm' : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x200BFF8#64) 0))))) 0)) 8 (.Load .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact pm u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
      LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, pg', pm', pm u rfl rfl, ram, hartSupports,
      matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals (simp only [Proven.upd_full64, BitVec.setWidth_eq, Proven.extend_false64]; rfl)

theorem mti_set (v : BitVec 64) (b : BitVec 1) :
    _get_Minterrupts_MTI (Sail.BitVec.updateSubrange v 7 7 b) = b := by
  unfold _get_Minterrupts_MTI Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    Sail.BitVec.extractLsb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']

theorem exec_sd_mtimecmp {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r2 r1 : BitVec 5)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = 0x2004000#64)
    (pm : PmpFree u 0x2004000#64 8 (.Store .Data))
    (old : ∃ v, u.regs.get? .mtimecmp = some v) (now : ∃ v, u.regs.get? .mtime = some v)
    (menv : u.regs.get? .menvcfg = some 0#64) :
    ∃ x, execute (.Make_instruction_S (.STORE (imm, reg r2, reg r1, 8))) u = .ok (.Retire_Success ())
      { u with regs := (u.regs.insert .mtimecmp (xval u.regs r2.toFin)).insert .mip x } ∧
      ∀ t, u.regs.get? .mtime = some t → _get_Minterrupts_MTI x
        = bool_to_bit (zopz0zIzJ_u (xval u.regs r2.toFin) t) ∧
        ∀ o, u.regs.get? .mip = some o → x = Sail.BitVec.updateSubrange o 7 7
          (bool_to_bit (zopz0zIzJ_u (xval u.regs r2.toFin) t)) := by
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = 0x2004000#64 := ha
  have al : (0x2004000#64 : BitVec 64).toNat % 8 = 0 := by decide
  have av := Proven.aligned_v8 al; have ap := Proven.aligned_p8 al
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x2004000#64) 0)) 8 u =
      .ok ((8 : Int), (0 : Int)) u := by
    rw [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk]; exact Proven.page8 u al
  have pg' : split_on_page_boundary 0x2004000#64 8 u = .ok ((8 : Int), (0 : Int)) u := Proven.page8 u al
  have pm' : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr 0x2004000#64) 0))))) 0)) 8 (.Store .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact pm u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  obtain ⟨v, hv⟩ := old; obtain ⟨t, ht⟩ := now
  obtain ⟨ip, hip⟩ := h.mip; obtain ⟨ie, hie⟩ := h.mie; obtain ⟨dl, hdl⟩ := h.mideleg
  have hx := h.xs
  have ext63 : ∀ v : BitVec 64, Sail.BitVec.extractLsb v 63 0 = v :=
    fun v => BitVec.extractLsb'_eq_self
  have g1 : ∀ y : BitVec 64, (u.regs.insert .mtimecmp y).get? .mip = some ip := fun y => by
    simp [Std.ExtDHashMap.get?_insert, hip]
  have g2 : ∀ y : BitVec 64, (u.regs.insert .mtimecmp y).get? .mtime = some t := fun y => by
    simp [Std.ExtDHashMap.get?_insert, ht]
  have g3 : ∀ y : BitVec 64, (u.regs.insert .mtimecmp y).get? .menvcfg = some 0#64 := fun y => by
    simp [Std.ExtDHashMap.get?_insert, menv]
  have g4 : ∀ y : BitVec 64, (u.regs.insert .mtimecmp y).get? .mie = some ie := fun y => by
    simp [Std.ExtDHashMap.get?_insert, hie]
  have g5 : ∀ y : BitVec 64, (u.regs.insert .mtimecmp y).get? .mideleg = some dl := fun y => by
    simp [Std.ExtDHashMap.get?_insert, hdl]
  have g6 : ∀ y : BitVec 64, HasMisa { u with regs := u.regs.insert .mtimecmp y } :=
    fun y => h.misa.of (by simp [Std.ExtDHashMap.get?_insert])
  obtain ⟨sm, hsm⟩ := h.sig_meip; obtain ⟨ss, hss⟩ := h.sig_seip
  have k1 : ∀ (y : BitVec 64) z, ((u.regs.insert .mtimecmp y).insert .mip z).get? .sig_meip = some sm :=
    fun y z => by simp [Std.ExtDHashMap.get?_insert, hsm]
  have k2 : ∀ (y : BitVec 64) z, ((u.regs.insert .mtimecmp y).insert .mip z).get? .sig_seip = some ss :=
    fun y z => by simp [Std.ExtDHashMap.get?_insert, hss]
  have k3 : ∀ (y : BitVec 64) z, ((u.regs.insert .mtimecmp y).insert .mip z).get? .mip = some z :=
    fun y z => by simp [Std.ExtDHashMap.get?_insert]
  by_cases same : ip = Sail.BitVec.updateSubrange ip 7 7
      (bool_to_bit (zopz0zIzJ_u (xval u.regs r2.toFin) t))
  · have c : (ip != Sail.BitVec.updateSubrange ip 7 7 (bool_to_bit (zopz0zIzJ_u (xval u.regs r2.toFin) t))) = false := bne_eq_false_iff_eq.mpr same
    clear same
    refine ⟨?x, ?run, ?mti⟩
    case run =>
      unfold reg
      sail_eval frozen[LeanRV64D.Functions.pmpCheck,
          LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
          LeanRV64D.Functions.split_on_page_boundary]
        [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, pg', pm', pm u rfl rfl, ram, hartSupports,
          matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not, ext63, g1, g2, g3, g4, g5, g6, k1, k2, k3, c]
      all_goals (simp only [BitVec.setWidth_eq, Proven.zero_extend_64]; rfl)
    case mti =>
      intro t' ht'
      cases ht.symm.trans ht'
      refine ⟨mti_set _ _, fun o ho => ?_⟩
      cases hip.symm.trans ho
      first | rfl | exact bne_eq_false_iff_eq.1 c
  · have c : (ip != Sail.BitVec.updateSubrange ip 7 7 (bool_to_bit (zopz0zIzJ_u (xval u.regs r2.toFin) t))) = true := bne_iff_ne.mpr same
    clear same
    refine ⟨?x2, ?run2, ?mti2⟩
    case run2 =>
      unfold reg
      sail_eval frozen[LeanRV64D.Functions.pmpCheck,
          LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
          LeanRV64D.Functions.split_on_page_boundary]
        [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, pg', pm', pm u rfl rfl, ram, hartSupports,
          matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not, ext63, g1, g2, g3, g4, g5, g6, k1, k2, k3, c]
      all_goals (simp only [BitVec.setWidth_eq, Proven.zero_extend_64]; rfl)
    case mti2 =>
      intro t' ht'
      cases ht.symm.trans ht'
      refine ⟨mti_set _ _, fun o ho => ?_⟩
      cases hip.symm.trans ho
      first | rfl | exact bne_eq_false_iff_eq.1 c

end Restricted
