/- What each word of box.S decodes to. -/
import Restricted.WayMret
import Restricted.BoxCode
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

theorem dec_test {u : St} {m} (h : Mach u m) : ext_decode 0x10153023#32 u =
    .ok (.Make_instruction_S (.STORE (256#12, reg 1#5, reg 10#5, 8))) u := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mseccfg
  unfold reg
  sail_eval [*, hartSupports, Functions.not]
  all_goals rfl

end Restricted
