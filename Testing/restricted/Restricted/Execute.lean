/- Every monadic function `execute` can reach. -/
import Restricted.Writes
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 0 in
keeps_closure LeanRV64D.Functions.execute

end Restricted
