/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE KERNEL IS SAFE: every state that can be reached from a start is good. -/
import Restricted.Headline
import Restricted.KernelDispatch
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

local macro "W" k:num d:ident : term =>
  `((⟨by decide +kernel, $d, rfl, by decide⟩ : Word_ $k _ _))

/-- a run that ends, at `stop` or `killed`, leaves QEMU safely -/
theorem ending_safe {v blocks u d0 z0 c k} (e : Ending u d0 z0 c k) :
    Until image v blocks (Good image v blocks u d0) (Safe_ u d0) c := by
  obtain ⟨z, x, m, h, code, s0, ram⟩ := e.at_
  have which := e.which
  rcases which with rfl | rfl
  · have w : Word m 0x80100078 (wordAt m 0x80100078).toBitVec := fun i hi => by
      rw [wordAt_byte _ _ _ hi]
      have := ram (0x80100078 + i) (by omega) (by omega)
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 this
      unfold byteAt; rw [e]; rfl
    refine go h (by unfold Ours; omega) e.disk
      (i_ld h code (by decide) 10#5 8#5 80#12 (W 117 dec_05043503) 0x80100078#64 _
        (by show x 8 + _ = _; rw [s0]; decide +kernel) (by decide) (by decide) (by decide) w)
      (fun s1 h1 => ?_)
    refine go h1 (by unfold Ours; omega) e.disk
      (i_jal h1 code (by decide) 0#5 16#21 (W 118 dec_0100006f) 122 (by decide +kernel)
        (by decide +kernel)) (fun s2 h2 => ?_)
    exact finish h2 code e.disk
  · refine go h (by unfold Ours; omega) e.disk
      (i_addi h code (by decide) 10#5 10#5 100#12 (W 119 dec_06450513) _ rfl) (fun s1 h1 => ?_)
    refine go h1 (by unfold Ours; omega) e.disk
      (i_jal h1 code (by decide) 0#5 8#21 (W 120 dec_0080006f) 122 (by decide +kernel)
        (by decide +kernel)) (fun s2 h2 => ?_)
    exact finish h2 code e.disk

/-- an adapter that answers as kernel.S does (nothing is said of how it runs the program) -/
def answers : Adapter (List UInt64) Unit :=
  { enter := fun _ _ r m => (.fault, r, m), call := callIn, answer := answerP }

/-- the window as it is in memory -/
def windowOf (m : Bytes) : List UInt8 :=
  (List.range 65536).map fun i => UInt8.ofBitVec (byteAt m (0x80400000 + i))

theorem windowOf_holds {s : St} (ram : Present s 0x80000000 0x82000000) :
    Holds s 0x80400000 (windowOf s.mem) := fun i hi => by
  have il : i < 65536 := by simpa [windowOf] using hi
  have := ram (0x80400000 + i) (by omega) (by omega)
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 this
  rw [e]
  simp only [windowOf, List.getElem_map, List.getElem_range, byteAt, e]
  rfl

/-- from a start, whatever happens, every state is on a safe way to a checkpoint -/
theorem way_for_ever [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : BootFor MisaOk image u program x)
    (r : Reach image v u.blocks x y) :
    Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) y ∧
      (Safe_ u x.disk y → Good image v u.blocks u x.disk y) := by
  have again : ∀ c, Safe_ u x.disk c → Good image v u.blocks u x.disk c ∧
      ∀ y, Step image v u.blocks c y →
        Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) y := by
    intro c h
    have user_ : ∀ c, InUser u x.disk c → Safe_ u x.disk c := fun _ h => .inl (.inr h)
    rcases h with (top | user) | spin
    · obtain ⟨m, mh⟩ := top.own.mach
      have start : Until image v u.blocks (Good image v u.blocks u x.disk) (InUser u x.disk) c :=
        to_down top fun s' d => (into_box top fit d { c with round := c.round + 1 } top.disk).then_
          fun c h => .here _ h.1
      cases start with
      | here _ p =>
        obtain ⟨_, _, _, run, _⟩ := p.way
        have e := mh.priv.symm.trans run.user
        cases e
      | step _ safe _ next => exact ⟨safe, fun y st => (next y st).then_ fun c h => .here _ (user_ c h)⟩
    · refine user_again user_ (fun z c' t dk => ?_) c user
      obtain ⟨p, hp, input, even⟩ := t.input
      refine after_trap (G := Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk))
        (fun c g m _ _ n => .step c g m n) (ad := answers) (fun _ _ => rfl) good rfl fit nano z c' t dk
        p hp input even (windowOf z.mem) (by simp [windowOf]) (windowOf_holds t.ram)
        (fun c'' r => ?_)
      rcases r.phase with ⟨_, top⟩ | ⟨_, e⟩
      · exact .here _ (.inl (.inl top))
      · exact ending_safe e
    · exact spin_again c spin
  have boot : Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) x := by
    refine (start_run b).then_ fun c h => ?_
    obtain ⟨⟨at_, bl⟩, dk, _, _⟩ := h
    exact .here _ (.inl (.inl (top_of_start b fit at_ bl dk)))
  have key : Until image v u.blocks (Good image v u.blocks u x.disk) (Safe_ u x.disk) y := by
    induction r with
    | here => exact boot
    | more y z _ st ih =>
      cases ih with
      | here _ p => exact (again y p).2 z st
      | step _ _ _ next => exact next z st
  exact ⟨key, fun p => (again y p).1⟩

/-- from a start, whatever happens, every state is good -/
theorem good_for_ever [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : BootFor MisaOk image u program x)
    (r : Reach image v u.blocks x y) : Good image v u.blocks u x.disk y := by
  have way := way_for_ever v good u program x y fit nano b r
  cases way.1 with
  | step _ safe _ _ => exact safe
  | here _ p => exact way.2 p

/-- WHERE OUR CODE IS: every reachable state in Machine mode is at an address of our code
(`Known`), and outside `decide` and box.S its `Mach` holds (`Here`) -/
theorem here_of_reach [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : BootFor MisaOk image u program x)
    (r : Reach image v u.blocks x y)
    (machine : y.s.regs.get? .cur_privilege = some .Machine) : Here y.s := by
  cases (way_for_ever v good u program x y fit nano b r).1 with
  | step _ _ here _ => exact here
  | here _ p =>
    rcases p with (top | user) | spin
    · exact here_own top.own top.here.1 (by decide +kernel) (fun _ => known_at top.own
        (atk top.own top.loaded 16 top.here.1 0x0000100f#32 (by decide +kernel) _ dec_0000100f rfl
          (by decide)) (by kready))
    · obtain ⟨_, _, _, run, _⟩ := user.way
      exact absurd (machine.symm.trans run.user) (by simp)
    · obtain ⟨z, xs, m, h, code⟩ := spin.at_
      exact here_own h.own h.here (by decide +kernel) (fun _ => known_at h.own
        (h.at_ code (w := 0x0000006f#32) (⟨by decide +kernel, dec_0000006f, rfl, by decide⟩ :
          Word_ 131 _ _)) (rdy_jal 0#21 0#5 h.here (by decide +kernel)))

/-- SAFETY of the linked system -/
theorem safety [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] : Safety image where
  changes_nothing v good u program x y fit nano b r :=
    (good_for_ever v good u program x y fit nano b.ok r).1
  no_panic v good u program x y fit nano b r := (good_for_ever v good u program x y fit nano b.ok r).2.1
  not_stuck v good u program x y fit nano b r := (good_for_ever v good u program x y fit nano b.ok r).2.2.1
  boot_meetable := boot_meetable

end Restricted.Kernel
