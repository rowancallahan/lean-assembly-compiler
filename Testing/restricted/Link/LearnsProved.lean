/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Logged` holds of the linked kernel. So on the moving-clock machine only `Second` (the second
run exists) is still assumed. -/
import Clock.Induct
import Link.Learns
open LeanRV64D LeanRV64D.Functions Sail

namespace ClockReal
open Box Restricted Restricted.Kernel

variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]

theorem logged : Logged image :=
  ⟨fun _ _ _ boot => boot_noClock boot,
   fun v good u program x l y fit boot mcycle r =>
     logged_down v good u program x l y fit boot mcycle r,
   fun v good u program x l y fit boot r => logged_here v good u program x l y fit boot r⟩

/-- the program learns nothing on the moving-clock machine, GIVEN `Second` -/
theorem learns_nothing_of_second [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)]
    (second : Second image) : LearnsNothingReal image :=
  learns_real logged second Link.learns_nothing

end ClockReal
