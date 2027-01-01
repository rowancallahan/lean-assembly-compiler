/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE PROGRAM LEARNS NOTHING (`LearnsNothing`, Restricted/AlikeStatement.lean), with nothing of
the kernel or of nano assumed. -/
import Link.NanoDoes
import Restricted.AlikeNext
import Restricted.AlikeKernel

namespace Link
open Restricted Restricted.Kernel

/-- the statement as `Goal` words it: it has `NanoDoes image` as its premise -/
theorem learns : Goal := Restricted.Kernel.learns next_start

/-- the same, that premise proved -/
theorem learns_nothing [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)] :
    LearnsNothing image (Step image) :=
  learns nanoDoes

end Link

#print axioms Link.learns_nothing
