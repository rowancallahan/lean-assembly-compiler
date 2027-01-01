/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The five promises and "learns nothing" for a processor that has only C, M, S, U (64-bit), such
as QEMU 8.2's, which has no B. `Link/Proved.lean` and `Link/Learns.lean` state them for the full
processor. -/
import Link.Proved
import Link.Learns

namespace Link.Qemu
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc reg)

variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]

theorem changes_nothing : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    BootFor MisaOk image u program x → Reach image v u.blocks x y →
    ∀ b, ¬ may u.write b → y.disk b = x.disk b :=
  fun v g u p x y f b r => (good_for_ever v g u p x y f nanoDoes b r).1

theorem no_panic : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    BootFor MisaOk image u program x → Reach image v u.blocks x y → ¬ atM y.s image.panic :=
  fun v g u p x y f b r => (good_for_ever v g u p x y f nanoDoes b r).2.1

theorem not_stuck : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    BootFor MisaOk image u program x → Reach image v u.blocks x y →
    y.s.regs.get? .cur_privilege = some .Machine → ∃ z, Step image v u.blocks y z :=
  fun v g u p x y f b r => (good_for_ever v g u p x y f nanoDoes b r).2.2.1

theorem serves_all : ∀ (v : Driver), v.Good → ∀ (u : Setup) program x y, Fits image u →
    BootFor MisaOk image u program x → Reach image v u.blocks x y → atM y.s 0x8000006c →
    ∀ q : List UInt64, q.length = 50 → Holds y.s image.P.toNat (Box.words q) →
    ∀ w : List UInt8, w.length = winSize → Holds y.s window w →
    First image v u.blocks (fun z => ∃ b,
      Shows image (if reg y.s 10 = 8 then image.stop else image.killed) y.round b z ∧
      Right v u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
        ⟨q, w, y.disk, y.out, false⟩ b) y := by
  exact fun v g u p x y f b => serves_weak v g u p x y f nanoDoes b

theorem learns_nothing [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)] :
    LearnsNothingFor MisaOk image (Step image) :=
  learnsFor next_start nanoDoes

/-- the premises can be met: a start of a processor without B -/
theorem met : ∃ u program x, Fits image u ∧ BootFor MisaOk image u program x := by
  obtain ⟨u, program, x, f, b⟩ := boot_meetable
  exact ⟨u, program, x, f, b.ok⟩

end Link.Qemu

#print axioms Link.Qemu.changes_nothing
#print axioms Link.Qemu.no_panic
#print axioms Link.Qemu.not_stuck
#print axioms Link.Qemu.serves_all
#print axioms Link.Qemu.learns_nothing
