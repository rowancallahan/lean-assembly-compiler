/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A TRIAL for MISA_PAGE.md: nano's `fetch_ok` and `dispatch_none` with only the needed bits of
`misa`, every other bit free. No change of Spec; nothing else imports this file. -/
import Nano.Base.Riscv.Steps.Step
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1
open Proven

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace MisaTrial

/-- `fetch_ok`, `misa` free but for C -/
theorem fetch_ok (s : St) (a : PMA) (b : Bool) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8)
    (misa : BitVec 64)
    (hpriv : s.regs.get? .cur_privilege = some .Machine) (hpc : s.regs.get? .PC = some pc)
    (hmisa : s.regs.get? .misa = some misa)
    (hC : _get_Misa_C misa = 1#1)
    (hmst : s.regs.get? .mstatus = some 0x0000000A00000000#64)
    (hpma : s.regs.get? .pma_regions = some [⟨0x80000000#64, 0x80000000#64, a, b⟩])
    (hx : a.executable = true)
    (hpmp : s.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8))
    {pa : _} (hpa : s.regs.get? .pmpaddr_n = some pa)
    (hhtif : s.regs.get? .htif_tohost_base = some none)
    (hal : pc.toNat % 4 = 0) (hlo : 0x80000000 ≤ pc.toNat) (hhi : pc.toNat + 4 ≤ 0x100000000)
    (m0 : s.mem[pc.toNat]? = some b0) (m1 : s.mem[pc.toNat + 1]? = some b1)
    (m2 : s.mem[pc.toNat + 2]? = some b2) (m3 : s.mem[pc.toNat + 3]? = some b3)
    (hrvc : isRVC (BitVec.setWidth 16 (b3 ++ b2 ++ b1 ++ b0)) = false) :
    fetch () s = .ok (.F_Base (b3 ++ b2 ++ b1 ++ b0)) s := by
  have := access0 hal; have := access1 hal; have := aligned_v hal; have := aligned_p hal
  have := in_ram (n := 4) (by decide) hlo hhi
  sail_eval [*, hartSupports, matching_pma_region, matching_pma_region_bits_range, override_PMA,
    Functions.not]
  all_goals rfl

/-- `dispatch_none`, `misa` free but for S -/
theorem dispatch_none (s : St) (hpriv : s.regs.get? .cur_privilege = some .Machine)
    (misa : BitVec 64) (hmisa : s.regs.get? .misa = some misa) (hS : _get_Misa_S misa = 1#1)
    (hmst : s.regs.get? .mstatus = some 0x0000000A00000000#64)
    {v1 v2 v3 v4 v5 : _} (h1 : s.regs.get? .mideleg = some v1) (h2 : s.regs.get? .mip = some v2)
    (h3 : s.regs.get? .mie = some v3) (h4 : s.regs.get? .sig_meip = some v4)
    (h5 : s.regs.get? .sig_seip = some v5) :
    dispatchInterrupt .Machine s = .ok none s := by
  sail_eval [*]

/-- the gate of `mul`, `mulhu`, `divu`, `remu`: bit M -/
theorem ext_m (s : St) (misa : BitVec 64) (hmisa : s.regs.get? .misa = some misa)
    (hM : _get_Misa_M misa = 1#1) :
    currentlyEnabled .Ext_M s = .ok true s := by
  sail_eval [*, hartSupports]
  all_goals rfl

/-! planted: without the bit the gate is shut -/
theorem ext_m_off (s : St) (hmisa : s.regs.get? .misa = some 0#64) :
    currentlyEnabled .Ext_M s = .ok false s := by
  sail_eval [*, hartSupports]
  all_goals rfl

#print axioms fetch_ok
#print axioms dispatch_none
#print axioms ext_m

end MisaTrial
