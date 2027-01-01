/- `ld` and `sd` in Machine mode, general registers and memory. -/
import Restricted.WayStep
import Nano.Base.Riscv.Steps.MemStep
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval storeBytes le8)

/-- A data address of ours: aligned, in RAM, and PMP lets Machine mode through. -/
structure Data (s : St) (a : BitVec 64) (acc : MemoryAccessType mem_payload) : Prop where
  align : a.toNat % 8 = 0
  low : 0x80000000 ≤ a.toNat
  top : a.toNat + 8 ≤ 0x100000000
  pmp : PmpFree s a 8 acc

theorem exec_sd {u : St} {m} (h : Mach u m) (imm : BitVec 12) (r2 r1 : BitVec 5) (a : BitVec 64)
    (ha : xval u.regs r1.toFin + imm.signExtend 64 = a) (d : Data u a (.Store .Data)) :
    execute (.Make_instruction_S (.STORE (imm, .Regidx r2, .Regidx r1, 8))) u = .ok (.Retire_Success ())
      { u with mem := storeBytes u.mem a.toNat (le8 (xval u.regs r2.toFin)) } := by
  have rs : range_subset a 8#64 0#64 0x100000000#64 = true := in_low (by decide) d.top
  have addr : xval u.regs r1.toFin + sign_extend (m := 64) imm = a := ha
  have av := Proven.aligned_v8 d.align; have ap := Proven.aligned_p8 d.align
  have pg : split_on_page_boundary (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0)) 8 u =
      .ok ((8 : Int), (0 : Int)) u := by
    rw [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk]; exact Proven.page8 u d.align
  have := d.align; have := d.low; have := d.top
  have pm : pmpCheck (.Physaddr (BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (pm_transform_PA (.Virtaddr a) 0))))) 0)) 8 (.Store .Data) .Machine u =
      .ok none u := by
    simp only [Proven.pm_transform_PA_0, Proven.bits_of_virtaddr_mk, Proven.zero_extend_64,
      Proven.bits_of_physaddr_mk, Proven.addInt_zero]
    exact d.pmp u rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mprv; have := h.pma
  have := h.htif; have := h.mseccfg
  have hx := h.xs
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset,
      LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.split_on_page_boundary]
    [*, addr, Proven.rX_bits_ok, av, ap, pg, rs, pm, ram, hartSupports, matching_pma_region,
      matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals rfl

end Restricted
