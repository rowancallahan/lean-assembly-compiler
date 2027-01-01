/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE KERNEL HAS `Turns`, so the program learns nothing (`learns`). Taken as hypotheses, NOT shown
here: `FirstStart`, `NextStart` (AlikeLemmas.lean) and `ReadyStart` below. -/
import Restricted.AlikeHalt
import Restricted.AlikeLemmas
import Restricted.AlikeLog
import Restricted.AlikeUp
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

/-- NOT SHOWN: at a first instruction of the program, what `userSame` needs of the state -/
def ReadyStart : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x z t, Fits image u → Boot image u program x →
    Reach image v u.blocks x z → Sys image v u.blocks z t → User t.s →
    Ready Kernel.window (Kernel.window + winSize) t.s

/- Paths. -/

section
variable {I : Image} {m : Mc → Mc → Prop}

theorem Path.bind {Q R : Mc → Prop} {s : Mc} (p : Path I m Q s) (k : ∀ z, Q z → Path I m R z) :
    Path I m R s := by
  induction p with
  | here x q => exact k x q
  | step x nu na some_ _ ih => exact .step x nu na some_ ih

/-- what every step of the system keeps holds at the end of the path too -/
theorem Path.keeping {Q J : Mc → Prop} {s : Mc} (p : Path I m Q s) (j : J s)
    (next : ∀ a b, J a → ¬ User a.s → m a b → J b) : Path I m (fun z => Q z ∧ J z) s := by
  induction p with
  | here x q => exact .here x ⟨q, j⟩
  | step x nu na some_ _ ih => exact .step x nu na some_ (fun y st => ih y st (next x y j nu st))

end

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver} {blocks : UInt64}
  {u : Setup} {d0 : Disk}

theorem closed_path {Q : Mc → Prop} :
    Closed v blocks u d0 (Path image (Step image v blocks) Q) :=
  fun c _ priv na ex n => .step c (not_user_of_priv priv) na ex n

/-- two facts about the ends of the same paths: one from a `Path` whose ends are arrivals, one from
`First` -/
theorem path_first {P Q : Mc → Prop} {s : Mc} (p : Path image (Step image v blocks) P s)
    (arrived : ∀ z, P z → Arrived image z.s) (f : First image v blocks Q s) :
    Path image (Step image v blocks) (fun z => P z ∧ Q z) s := by
  induction p with
  | here x q =>
    cases f with
    | here _ _ r => exact .here x ⟨q, r⟩
    | step _ na => exact absurd (arrived x q) na
  | step x nu na some_ _ ih =>
    cases f with
    | here _ a => exact absurd a na
    | step _ _ _ next => exact .step x nu na some_ (fun y st => ih y st (next y st))

/-- as far as a path goes, the state is reachable -/
theorem Path.reach {Q : Mc → Prop} {x s : Mc} (p : Path image (Step image v blocks) Q s)
    (r : Reach image v blocks x s) :
    Path image (Step image v blocks) (fun z => Q z ∧ Reach image v blocks x z) s :=
  p.keeping r (fun _ _ r _ st => .more _ _ r st)

theorem reach_of_ran {x y z : Mc} {l : List (Option Tick)} (r : Reach image v blocks x y)
    (run : Ran (Step image v blocks) y l z) : Reach image v blocks x z := by
  obtain ⟨l0, r0⟩ := (reach_iff_ran image v blocks x y).1 r
  exact (reach_iff_ran image v blocks x z).2 ⟨_, r0.append run⟩

/-- where the path to the end of a round gets to, and what is there -/
structure Arrive (u : Setup) (d0 : Disk) (v : Driver) (blocks : UInt64) (z : Mc) : Prop where
  arrived : Arrived image z.s
  top : atM z.s image.run → Top u d0 z
  ended : ¬ atM z.s image.run → Leads u d0 v blocks z

/-- from box.S's way back, every run gets to the end of the round -/
theorem arrive_path (good : v.Good) (bl : blocks = u.blocks) (fit : Fits image u)
    (nano : NanoDoes image) (y : Mc) (t : Trapped u y.s)
    (disk : ∀ b, ¬ may u.write b → y.disk b = d0 b) :
    Path image (Step image v blocks) (Arrive u d0 v blocks) y := by
  obtain ⟨p, hp, input, even⟩ := t.input
  refine after_trap (G := Path image (Step image v blocks) (Arrive u d0 v blocks))
    closed_path (ad := answers) (fun _ _ => rfl) good bl fit nano y.s y t disk
    p hp input even (windowOf y.s.mem) (by simp [windowOf]) (windowOf_holds t.ram)
    (fun z done => .here z ?_)
  rcases done.phase with ⟨_, top⟩ | ⟨_, e⟩
  · exact ⟨.inl ⟨top.here.1, top.here.2⟩, fun _ => top, fun n => absurd top.here n⟩
  · obtain ⟨z0, xs, mm, h, _⟩ := e.at_
    obtain ⟨m', mh⟩ := h.own.mach
    have ends : image.stop = ip 117 ∧ image.killed = ip 119 ∧ image.run ≠ ip 117 ∧
        image.run ≠ ip 119 := by decide +kernel
    have there : (atM z.s image.stop ∨ atM z.s image.killed) ∧ ¬ atM z.s image.run := by
      have no : ∀ k, image.run ≠ ip k → z.s.regs.get? .PC = some (ip k) → ¬ atM z.s image.run :=
        fun k ne pc a => ne (Option.some.inj (a.1.symm.trans pc))
      rcases e.which with w | w <;> rw [w] at h
      · exact ⟨.inl ⟨by rw [ends.1]; exact h.here, mh.priv⟩, no _ ends.2.2.1 h.here⟩
      · exact ⟨.inr ⟨by rw [ends.2.1]; exact h.here, mh.priv⟩, no _ ends.2.2.2 h.here⟩
    exact ⟨.inr there.1, fun a => absurd a there.2, fun _ => leads_ending e⟩

/-- the program runs: a schedule goes from where it is to a trap, and the way up takes that -/
theorem sched_trap {t s w : St} {lo hi : Nat} {a : List (Option Tick)}
    (ran : Restricted.Ran lo hi t s) (r : Restricted.Sched a s w) :
    ∃ last, Restricted.Ran lo hi t last ∧ StepTo last w ∧ ¬ User w := by
  induction r with
  | now e out => exact ⟨_, ran, ⟨0, true, _, e⟩, out⟩
  | later e u1 _ ih => exact ih (ran.step ⟨0, true, _, e⟩ u1)
  | time k _ ih => exact ih (ran.time k.1 k.2.1 k.2.2)

end

/- Bytes and words. -/

theorem saved_eq {s : St} {p : List UInt64} (hp : p.length = 50)
    (h : Holds s 0x80100028 (words p)) : savedAt s.mem = p := by
  refine List.ext_getElem (by simp [savedAt, hp]) fun j _ h2 => ?_
  simp only [savedAt, List.getElem_map, List.getElem_range]
  exact UInt64.toBitVec_inj.1 (wordAt_word (holds_word h j h2))

/-- the first 32 words the same: the first 256 bytes the same -/
theorem same_saved {s s' : St} {a : Nat} {p q : List UInt64} (hp : p.length = 50)
    (hq : q.length = 50) (h : Holds s a (words p)) (h' : Holds s' a (words q))
    (e : p.take 32 = q.take 32) : ∀ i < 256, s.mem[a + i]? = s'.mem[a + i]? := by
  intro i hi
  have one : p[i / 8]'(by omega) = q[i / 8]'(by omega) := by
    have := congrArg (fun l => l[i / 8]?) e
    simpa [List.getElem?_take, show i / 8 < 32 by omega, List.getElem?_eq_getElem,
      show i / 8 < p.length by omega, show i / 8 < q.length by omega] using this
  have w := holds_word h (i / 8) (by omega) (i % 8) (by omega)
  have w' := holds_word h' (i / 8) (by omega) (i % 8) (by omega)
  rw [show a + 8 * (i / 8) + i % 8 = a + i by omega] at w w'
  rw [w, w', one]

theorem same_window {s s' : St} {a : Nat} {l : List UInt8} (h : Holds s a l) (h' : Holds s' a l) :
    ∀ i < l.length, s.mem[a + i]? = s'.mem[a + i]? := fun i hi =>
  (h i hi).trans (h' i hi).symm

/- The moments. -/

/-- a moment at which the program runs -/
structure Moment (u : Setup) (v : Driver) (x y : Mc) : Prop where
  reach : Reach image v u.blocks x y
  inuser : InUser u x.disk y
  ready : Ready Kernel.window (Kernel.window + winSize) y.s

def AtK (u : Setup) (v : Driver) (x x' y y' : Mc) : Prop :=
  Moment u v x y ∧ Moment u v x' y' ∧ Started u y y'

/-- two moments at which a round ends at `p` -/
structure EndK (u : Setup) (v : Driver) (x x' : Mc) (p : Place) (z z' : Mc) : Prop where
  reach : Reach image v u.blocks x z
  reach' : Reach image v u.blocks x' z'
  there : atM z.s (p.addr image)
  there' : atM z'.s (p.addr image)
  out : z.out = z'.out
  same : SameEnd image u p z z'
  run : p = .run → Ready2 u z z' ∧ Top u x.disk z ∧ Top u x'.disk z'
  ended : p ≠ .run → Leads u x.disk v u.blocks z ∧ Leads u x'.disk v u.blocks z'

theorem step_out {v : Driver} {blocks : UInt64} (a b : Mc) (h : Step image v blocks a b)
    (asked : atM a.s image.blkIo → Asked blocks a) : a.out <+: b.out := by
  cases h with
  | cpu => exact List.prefix_rfl
  | init _ _ d => rw [d.rest.2.1]; exact List.prefix_rfl
  | io _ at_ d => rw [(d (asked at_)).rest.1]; exact List.prefix_rfl
  | put _ _ d =>
    obtain ⟨l, _, _, e⟩ := d.out
    rw [e]; exact List.prefix_append _ _
  | time => exact List.prefix_rfl

end Restricted.Kernel
