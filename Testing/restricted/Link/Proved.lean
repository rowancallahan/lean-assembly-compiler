/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The main statements of Restricted/Headline.lean with `NanoDoes` no longer assumed. -/
import Link.NanoDoes
import Restricted.KernelSafe
import Restricted.KernelServes
import Restricted.KernelOneRound

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc reg)

variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]

theorem changes_nothing : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    Boot image u program x → Reach image v u.blocks x y → ∀ b, ¬ may u.write b → y.disk b = x.disk b :=
  fun v g u p x y f => safety.changes_nothing v g u p x y f nanoDoes

theorem no_panic : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    Boot image u program x → Reach image v u.blocks x y → ¬ atM y.s image.panic :=
  fun v g u p x y f => safety.no_panic v g u p x y f nanoDoes

theorem not_stuck : ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u →
    Boot image u program x → Reach image v u.blocks x y →
    y.s.regs.get? .cur_privilege = some .Machine → ∃ z, Step image v u.blocks y z :=
  fun v g u p x y f => safety.not_stuck v g u p x y f nanoDoes

theorem serves_all : ∀ (v : Driver), v.Good → ∀ (u : Setup) program x y, Fits image u →
    Boot image u program x → Reach image v u.blocks x y → atM y.s 0x8000006c →
    ∀ q : List UInt64, q.length = 50 → Holds y.s image.P.toNat (Box.words q) →
    ∀ w : List UInt8, w.length = winSize → Holds y.s window w →
    First image v u.blocks (fun z => ∃ b,
      Shows image (if reg y.s 10 = 8 then image.stop else image.killed) y.round b z ∧
      Right v u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
        ⟨q, w, y.disk, y.out, false⟩ b) y :=
  fun v g u p x y f => Kernel.serves.serves v g u p x y f nanoDoes

end Link

#print axioms Link.changes_nothing
#print axioms Link.no_panic
#print axioms Link.not_stuck
#print axioms Link.serves_all
