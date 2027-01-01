/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The biggest lemma that `Alike` needs. Proved in AlikeUser.lean (`userSame`). See ALIKE_PLAN.md. -/
import Restricted.Reading
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted

/-- The program's run is a function of what it can see. Two states that differ only in memory
outside the window: whenever each of them leaves User mode, the two end states differ only there
too, however many steps each took and whatever was chosen for `try_step`'s arguments. -/
def UserSame : Prop :=
  ∀ [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi] (s t : St),
    User s → s.regs.get? .hart_state = some (.HART_ACTIVE ()) →
    NoMPRV s → Confined lo hi s →
    (∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1) →
    Agree lo hi s t →
    ∀ (k k' : Nat) (u w u' w' : St),
      UserRun k s u → StepTo u w → ¬ User w →
      UserRun k' t u' → StepTo u' w' → ¬ User w' →
      Agree lo hi w w'

end Restricted
