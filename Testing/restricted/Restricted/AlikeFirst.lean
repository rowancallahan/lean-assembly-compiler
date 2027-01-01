/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Lemma A: from two starts, both first starts of the program agree (`first_start`).
Every way from a start goes through the top of the loop (`start_k`); from there it is lemma C. -/
import Restricted.AlikeKernel
import Restricted.AlikeNext
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- a path gets somewhere -/
theorem Path.ends {I : Image} {m : Mc → Mc → Prop} {Q : Mc → Prop} {s : Mc} (p : Path I m Q s) :
    ∃ c, Q c := by
  induction p with
  | here c h => exact ⟨c, h⟩
  | step _ _ _ some_ _ ih => obtain ⟨y, st⟩ := some_; exact ih y st

/-- a system path to a User state goes through where every way of the system goes -/
theorem Path.through {v : Driver} {blocks : UInt64} {Q : Mc → Prop} {s t : Mc}
    (p : Path image (Step image v blocks) Q s) (q : ∀ c, Q c → ¬ User c.s)
    (sys : Sys image v blocks s t) (user : User t.s) :
    ∃ c, Q c ∧ Sys image v blocks s c ∧ Sys image v blocks c t := by
  induction p with
  | here x h => exact ⟨x, h, .here, sys⟩
  | step x nu _ _ _ ih =>
    rcases sys.peel with e | ⟨_, w, st, rest⟩
    · subst e; exact absurd user nu
    obtain ⟨c, qc, upto, on⟩ := ih w st rest
    refine ⟨c, qc, ?_, on⟩
    clear on qc
    induction upto with
    | here => exact .step .here nu st
    | step _ n one ih => exact .step ih n one

theorem first_start [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] : FirstStart := by
  intro v good u program x x' t t' fit starts sys user sys' user'
  obtain ⟨Q, Q', p, p', both⟩ := start_k (v := v) fit starts
  /- the ends of the paths are at the top of the loop, so in Machine mode -/
  obtain ⟨c0, h0⟩ := p.ends
  obtain ⟨c0', h0'⟩ := p'.ends
  have top : ∀ c, Q c → ¬ User c.s := fun c h =>
    not_user_of_priv (both c c0' h h0').there.2
  have top' : ∀ c, Q' c → ¬ User c.s := fun c h =>
    not_user_of_priv (both c0 c h0 h).there'.2
  obtain ⟨c, qc, _, on⟩ := p.through top sys user
  obtain ⟨c', qc', _, on'⟩ := p'.through top' sys' user'
  have E := both c c' qc qc'
  obtain ⟨ready, tc, tc'⟩ := E.run rfl
  exact next_start v good u program x x' c c' t t' fit starts E.reach E.reach' ready tc tc'
    on user on' user'

end Restricted.Kernel
