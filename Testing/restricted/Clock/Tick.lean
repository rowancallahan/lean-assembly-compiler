/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The clock moves. Not `Step.time`'s `clocked`: that one also sets `mtimecmp`, which no clock does. -/
import Restricted.Kernel

namespace Restricted

def ticked (s : St) (mtime mcycle mip : BitVec 64) : St :=
  { s with regs := (((s.regs.insert .mtime mtime).insert .mcycle mcycle).insert .mip mip) }

end Restricted
