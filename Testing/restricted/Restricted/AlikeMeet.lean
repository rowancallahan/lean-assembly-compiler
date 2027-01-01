/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `FirstStart` and `NextStart` are not about nothing: their premises hold for two starts whose disks
really differ (in block 8, which the program may not read). Takes `NanoDoes` and a good driver. NOT
shown: a pair where a SECOND round of a program is reached (that depends on the program). -/
import Restricted.AlikeKernel
import Restricted.KernelBoot
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

theorem starts_meetable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) (nano : NanoDoes image) :
    ∃ u program x x' z z' t t', Fits image u ∧ TwoStarts image u program x x' ∧
      x.disk 8 ≠ x'.disk 8 ∧ Reach image v u.blocks x z ∧ Reach image v u.blocks x' z' ∧
      Ready2 u z z' ∧ Sys image v u.blocks x t ∧ Sys image v u.blocks z t ∧ User t.s ∧
      Sys image v u.blocks x' t' ∧ Sys image v u.blocks z' t' ∧ User t'.s := by
  obtain ⟨u, program, x, fit, b, ku, blank⟩ : ∃ u program x, Fits image u ∧ Boot image u program x ∧
      u = kernelSetup ∧ x.disk 8 = Vector.replicate 512 0 :=
    have w := boot_witness (List.replicate winSize 0) List.length_replicate
    ⟨_, _, _, w.1, w.2, rfl, rfl⟩
  let other : Disk := fun n => if n = 8 then Vector.replicate 512 1 else x.disk n
  let x' : Mc := { x with disk := other }
  have b' : Boot image u program x' :=
    ⟨b.misa, b.menv, b.machine, b.hart0, b.at_start, b.code, b.input, b.window, b.devices, b.fresh, b.ram⟩
  have hidden : ¬ may u.read 8 := by
    rw [ku]
    rintro ⟨r, m, lo, hi⟩
    simp only [kernelSetup, List.mem_singleton] at m
    subst m
    exact absurd hi (by decide)
  have starts : TwoStarts image u program x x' :=
    ⟨b, b', rfl, fun n m => by
      show x.disk n = other n
      have : n ≠ 8 := fun e => hidden (e ▸ m)
      simp [other, this]⟩
  have differ : x.disk 8 ≠ x'.disk 8 := by
    show x.disk 8 ≠ other 8
    rw [blank]
    intro e
    have := congrArg (fun b : Block => b[0]) e
    simp [other] at this
  obtain ⟨Q, Q', P, P', both⟩ := start_k (v := v) fit starts.ok
  have trans : ∀ x z a, Sys image v u.blocks x z → Sys image v u.blocks z a →
      Sys image v u.blocks x a := fun x z a xz za => by
    induction za with
    | here => exact xz
    | step _ nu st ih => exact .step ih nu st
  have keep : ∀ x a b : Mc, Sys image v u.blocks x a → ¬ User a.s → Step image v u.blocks a b →
      Sys image v u.blocks x b := fun _ _ _ j nu st => .step j nu st
  obtain ⟨z, ⟨q, xz⟩, _⟩ :=
    (P.keeping (J := Sys image v u.blocks x) .here (keep x)).reached (m := Step image v u.blocks)
  obtain ⟨z', ⟨q', xz'⟩, _⟩ := (P'.keeping (J := Sys image v u.blocks x') .here
    (keep x')).reached (m := Step image v u.blocks)
  have E := both z z' q q'
  obtain ⟨ready2, top, top'⟩ := E.run rfl
  /- from the top of the loop the program is reached by steps of the system alone -/
  have go : ∀ (x z : Mc), Top u x.disk z → atM z.s image.run → Sys image v u.blocks x z → ∃ t, Sys image v u.blocks x t ∧ Sys image v u.blocks z t ∧
        User t.s := by
    intro x z top at_ xz
    have nu : ¬ User z.s := not_user_of_priv at_.2
    have down : ∀ s', AtDown z.s s' → Path image (Step image v u.blocks)
        (InUser u x.disk) { z with s := s', round := z.round + 1 } := fun s' d =>
      into_box_gen (v := v) (blocks := u.blocks) closed_path top fit d
        { z with s := s', round := z.round + 1 } top.disk (fun y h _ _ _ _ _ => .here y h)
    have h := to_down_gen (v := v) (blocks := u.blocks) closed_path top down
    obtain ⟨s, st⟩ := h.1
    have p := (h.2 s st).keeping (J := Sys image v u.blocks z) (.step .here nu st)
      (fun _ _ j ha st => .step j ha st)
    obtain ⟨t, ⟨iu, zt⟩, _⟩ := p.reached (m := Step image v u.blocks)
    obtain ⟨_, _, _, ran, _⟩ := iu.way
    exact ⟨t, trans x z t xz zt, zt, ran.user⟩
  obtain ⟨t, xt, zt, ut⟩ := go x z top E.there xz
  obtain ⟨t', xt', zt', ut'⟩ := go x' z' top' E.there' xz'
  exact ⟨u, program, x, x', z, z', t, t', fit, starts, differ, E.reach, E.reach', ready2, xt, zt,
    ut, xt', zt', ut'⟩

end Restricted.Kernel
