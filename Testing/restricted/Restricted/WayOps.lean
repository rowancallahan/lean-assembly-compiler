/- The other instructions of box.S in Machine mode. -/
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

theorem exec_sfence {u : St} {m} (h : Mach u m)
    (tlb : u.regs.get? .tlb = some (Vector.replicate _ none)) :
    execute (.Make_instruction_S (.SFENCE_VMA (reg 0#5, reg 0#5))) u =
      .ok (.Retire_Success ()) u := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg
  sail_eval [*, Proven.rX_bits_ok, hartSupports, Functions.not, Vector.getElem_replicate]
  all_goals rfl

theorem exec_csrr_mscratch {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mscratch = some v) :
    execute (.Make_instruction_C (.CSRReg (0x340#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_csrr_mepc {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mepc = some v) (al : v.toNat % 4 = 0) :
    execute (.Make_instruction_C (.CSRReg (0x341#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  have e : BitVec.update v 0 0#1 = v := Proven.update0_even v (by omega)
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, read_access, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
  all_goals (try simp only [show Sail.BitVec.update v 0 0#1 = v from e, e]) <;> rfl

theorem exec_csrr_mcause {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mcause = some v) :
    execute (.Make_instruction_C (.CSRReg (0x342#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

theorem exec_csrr_mtval {u : St} {m} (h : Mach u m) (rd : BitVec 5) (v : BitVec 64)
    (hv : u.regs.get? .mtval = some v) :
    execute (.Make_instruction_C (.CSRReg (0x343#12, reg 0#5, reg rd, .CSRRS))) u =
      .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  unfold reg; op_eval

/-- `csrrw r, mscratch, r`: swap. -/
theorem exec_swap {u : St} {m} (h : Mach u m) (v : BitVec 64)
    (hv : u.regs.get? .mscratch = some v) :
    execute (.Make_instruction_C (.CSRReg (0x340#12, reg 31#5, reg 31#5, .CSRRW))) u =
      .ok (.Retire_Success ())
      { u with regs := xset (u.regs.insert .mscratch (xval u.regs 31)) 31 v } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  have acc : csr_access_type .CSRRW ((reg 31#5) == zreg) ((reg 31#5) == zreg) = .CSRReadWrite := by rfl
  unfold reg at *
  op_eval

theorem nominal {t : St} {b : BitVec 2} (h : t.regs.get? .misa = some 0x800000000014112F#64) :
    have_nominal_privLevel b t = .ok (b != 2#2) t := by
  have : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by revert b; decide
  rcases this with rfl | rfl | rfl | rfl <;>
    · unfold have_nominal_privLevel
      sail_eval [h, hartSupports, Functions.not]
      all_goals rfl

theorem exec_cli {u : St} {m} (h : Mach u m)
    (mpp : _get_Mstatus_MPP (m &&& 18446744073709551607#64) ≠ 2#2) :
    ∃ x, execute (.Make_instruction_C (.CSRImm (0x300#12, 8#5, reg 0#5, .CSRRC))) u =
      .ok (.Retire_Success ()) { u with regs := u.regs.insert .mstatus x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  have priv := fun (b : BitVec 2) => nominal (b := b) h.misa
  have whole : ∀ x : BitVec 64, Sail.BitVec.extractLsb x (↑Functions.xlen - 1 : Int).toNat 0 = x :=
    fun x => by
      show x.extractLsb' 0 64 = x
      exact BitVec.extractLsb'_eq_self
  have mp : ¬ _get_Mstatus_MPP (Mk_Mstatus (m &&& 18446744073709551607#64)) = 2#2 := mpp
  refine ⟨?x, ?run⟩
  case run =>
    unfold reg
    sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
        LeanRV64D.Functions.have_nominal_privLevel]
      [*, mp, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not]
    all_goals rfl

theorem exec_jalr {u : St} {m} (h : Mach u m) (rs1 : BitVec 5) (t : BitVec 64)
    (ht : xval u.regs rs1.toFin = t) (al : t.toNat % 4 = 0)
    (next : ∃ v, u.regs.get? .nextPC = some v) :
    execute (.Make_instruction_J (.JALR (0#12, reg rs1, reg 0#5))) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .nextPC t } := by
  have := h.priv; have := h.misa; have := h.mstatus; have := h.mseccfg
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
  have := h.priv; have := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  unfold reg
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits,
      LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, Proven.wX_bits_ok, av, ap, pg, rs, pm, ram, hartSupports,
      matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals (simp only [Proven.upd_full64, BitVec.setWidth_eq, bytes8, Proven.extend_false64]; rfl)

end Restricted
