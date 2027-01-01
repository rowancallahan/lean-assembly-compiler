/- Halting on the Sail RV64 model: at a configured state whose PC is 4-aligned, in the RAM PMA region and whose
byte is absent from Sail's memory map, the fetch's `readByte` throws `OutOfMemoryRange`, so `run_hart_active` fails
and `riscv.step = none`. Mirrors `fetch_ok`.  Result: `riscv_halts`, used by Nano/Main/RvTop.lean. -/
import Nano.Base.Riscv.Back.LinkL
import Nano.Main.HaltFrame
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Proven

theorem fetch_none {s : St} (h : Cfg s) {pc : BitVec 64} (hpc : s.regs.get? .PC = some pc) (hok : pcOK pc)
    (hn : s.mem[pc.toNat]? = none) : LeanRV64D.Functions.fetch () s = .error (.OutOfMemoryRange pc.toNat) s := by
  obtain ⟨a, b, hp, hx, -⟩ := h.pma
  obtain ⟨pa, hpa⟩ := h.get (r := .pmpaddr_n) (by simp)
  obtain ⟨hal, hlo, hhi⟩ := hok
  have := h.priv; obtain ⟨_, misaIs, misaFull⟩ := h.misa; cases (misaFull : _ = _); have := h.mstatus; have := h.pmpcfg; have := h.htif
  have := access0 hal; have := access1 hal; have := aligned_v hal; have := aligned_p hal
  have := in_ram (n := 4) (by decide) hlo hhi
  sail_eval [*, hartSupports, matching_pma_region, matching_pma_region_bits_range, override_PMA, Functions.not]
  all_goals simp only [bits_of_virtaddr_mk, bits_of_physaddr_mk, zero_extend_64, addInt_zero]

theorem run_none {s : St} (h : Cfg s) {pc : BitVec 64} (hpc : s.regs.get? .PC = some pc) (hok : pcOK pc)
    (hn : s.mem[pc.toNat]? = none) : ∃ e s', run_hart_active 0 s = .error e s' := by
  have hf := fetch_none h hpc hok hn
  have hd := dispatch_cfg h
  cfg_facts h
  obtain ⟨_, _, _, _, _, _⟩ := h.pma
  have := h.present .pmpaddr_n (by simp)
  exact ⟨_, _, by
    sail_eval frozen[LeanRV64D.Functions.fetch, LeanRV64D.Functions.dispatchInterrupt] [*]
    all_goals rfl⟩

end Proven

namespace Proven.Top

/-- **no step at an absent PC** -/
theorem riscv_step_none {s : St} (h : riscv.configured s) {pc : UInt64}
    (hpc : (riscv.observe s).programCounter = pc)
    (hr : 0x80000000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0x100000000) (hal : pc.toNat % 4 = 0)
    (hm : (riscv.observe s).memory pc = none) : riscv.step s = none := by
  have hs := isSome_of_cfg h (register := .PC) (by simp)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
  have hpn : p.toNat = pc.toNat := by
    rw [← hpc]; show p.toNat = (((s.regs.get? .PC).map UInt64.ofBitVec).getD 0).toNat; rw [hp]; rfl
  have hn : s.mem[p.toNat]? = none := by
    rw [hpn]; simpa [riscv, riscvObserve] using hm
  obtain ⟨e, s', he⟩ := Proven.run_none h hp ⟨hpn ▸ hal, hpn ▸ hr.1, hpn ▸ hr.2⟩ hn
  show riscvStep s = none
  unfold riscvStep; rw [he]

theorem riscv_halts : HaltsAbsent riscv := fun _ h hr hal hm => riscv_step_none h rfl hr hal hm

end Proven.Top
