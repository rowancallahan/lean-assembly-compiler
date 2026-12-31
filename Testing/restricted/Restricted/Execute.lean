/- Every monadic function `execute` can reach. -/
import Restricted.Writes
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.execute_Make_instruction_F

/- Too big for the generator in one piece: one constructor at a time. -/
set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.execute_Make_instruction_F [Scope] [HooksOk] {s0 : St}
    (h0 : Start s0) (i : instruction_F) :
    K s0 (_root_.LeanRV64D.Functions.execute_Make_instruction_F i) := by
  unfold _root_.LeanRV64D.Functions.execute_Make_instruction_F
  cases i
  all_goals dsimp only
  all_goals keeps

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.execute

end Restricted
