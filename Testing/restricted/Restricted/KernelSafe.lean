/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE KERNEL IS SAFE: every state that can be reached from a start is good. -/
import Restricted.KernelDispatch
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- from a start, whatever happens, every state is good -/
theorem good_for_ever [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : Boot image u program x)
    (r : Reach image v u.blocks x y) : Good image v u.blocks u x.disk y := by
  have again : ∀ c, Safe_ u x.disk c → Good image v u.blocks u x.disk c ∧
      ∀ y, Step image v u.blocks c y →
        Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) y := by
    intro c h
    have user_ : ∀ c, InUser u x.disk c → Safe_ u x.disk c := fun _ h => .inl (.inr h)
    rcases h with (top | user) | spin
    · obtain ⟨m, mh⟩ := top.own.mach
      have start : Until image v u.blocks (Good image v u.blocks u x.disk) (InUser u x.disk) c :=
        to_down top fun s' d => into_box top fit d { c with round := c.round + 1 } top.disk
      cases start with
      | here _ p =>
        obtain ⟨t, k, run, _⟩ := p.way
        have e := mh.priv.symm.trans (UserRun.last run)
        cases e
      | step _ safe next => exact ⟨safe, fun y st => (next y st).then_ fun c h => .here _ (user_ c h)⟩
    · exact user_again user_ (fun z c' t dk => after_trap good rfl fit nano z c' t dk) c user
    · exact spin_again c spin
  have boot : Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) x := by
    refine (start_run b).then_ fun c h => ?_
    obtain ⟨⟨at_, bl⟩, dk, _, _⟩ := h
    exact .here _ (.inl (.inl (top_of_start b fit at_ bl dk)))
  refine safe_for_ever (C := Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk))
    (fun c h => ?_) boot r
  cases h with
  | here _ p => exact ⟨(again c p).1, fun y st => .here _ ((again c p).2 y st)⟩
  | step _ safe next => exact ⟨safe, fun y st => .here _ (next y st)⟩

/-- SAFETY of the linked system -/
theorem safety [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] : Safety image where
  changes_nothing v good u program x y fit nano b r :=
    (good_for_ever v good u program x y fit nano b r).1
  no_panic v good u program x y fit nano b r := (good_for_ever v good u program x y fit nano b r).2.1
  not_stuck v good u program x y fit nano b r := (good_for_ever v good u program x y fit nano b r).2.2.1
  boot_meetable := boot_meetable

end Restricted.Kernel
