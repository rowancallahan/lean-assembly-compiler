/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE KERNEL HAS `Turns`, so the program learns nothing (`learns`). It takes `NextStart`, which is
`next_start` (AlikeNext.lean); `Link/Learns.lean` puts the two together. -/
import Restricted.AlikeHalt
import Restricted.AlikeLemmas
import Restricted.AlikeLog
import Restricted.AlikeUp
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

/-- what the run of the program needs is all in the registers -/
theorem ready_regs {lo hi : Nat} {s t : St} (h : Ready lo hi s) (e : s.regs = t.regs) :
    Ready lo hi t := by
  refine ⟨?_, fun v hv => h.mprv v (by rw [e]; exact hv), h.region.move (by rw [e]) (by rw [e]),
    fun v hv => h.sse v (by rw [e]; exact hv)⟩
  show t.regs.get? .cur_privilege = some .User
  rw [← e]; exact h.user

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
  fun c _ priv na ex n => .step c (not_user_of_priv priv.priv) na ex n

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
  | time k _ ih => exact ih (ran.time k.1 k.2.1 k.2.2.1 k.2.2.2)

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

theorem apart {s : St} {p p' : Place} (h : atM s (p.addr image)) (h' : atM s (p'.addr image)) :
    p = p' := by
  have e : p.addr image = p'.addr image := Option.some.inj (h.1.symm.trans h'.1)
  have d : image.run ≠ image.stop ∧ image.run ≠ image.killed ∧ image.stop ≠ image.killed := by
    decide +kernel
  cases p <;> cases p'
  · rfl
  · exact absurd e d.1
  · exact absurd e d.2.1
  · exact absurd e.symm d.1
  · rfl
  · exact absurd e d.2.2
  · exact absurd e.symm d.2.1
  · exact absurd e.symm d.2.2
  · rfl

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

/-- a reachable call of the disk driver is a proper request: else the model lets it end anywhere,
also at `panic`, which `safety` excludes -/
theorem asked_of_reach [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {x a : Mc} (fit : Fits image u)
    (nano : NanoDoes image) (b : BootFor MisaOk image u program x) (r : Reach image v u.blocks x a)
    (at_ : atM a.s image.blkIo) : Asked u.blocks a := by
  refine Classical.byContradiction fun no => ?_
  let regs : Std.ExtDHashMap Register RegisterType :=
    (a.s.regs.insert .PC image.panic).insert .cur_privilege .Machine
  let bad : St := { a.s with regs := regs }
  have there : atM bad image.panic := by
    refine ⟨?_, ?_⟩
    · show regs.get? .PC = _
      simp [regs, Std.ExtDHashMap.get?_insert]
    · show regs.get? .cur_privilege = _
      simp [regs, Std.ExtDHashMap.get?_insert]
  have st : Step image v u.blocks a { a with s := bad } :=
    .io a _ at_ (fun asked => absurd asked no)
  exact (good_for_ever v good u program x _ fit nano b (.more _ _ r st)).2.1 there

/- The conditions of the induction. -/

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver} {u : Setup}
  {program : List UInt8} {x x' : Mc}

/-- the program leaves User mode: the system finishes the round, alike in both -/
theorem trap_k (good : v.Good) (fit : Fits image u) (nano : NanoDoes image)
    (starts : TwoStartsFor MisaOk image u program x x') {y y' : Mc} (at_ : AtK u v x x' y y')
    {a : List (Option Tick)} {ws ws' : St} (sc : Restricted.Sched a y.s ws)
    (sc' : Restricted.Sched a y'.s ws')
    (agw : Agree Kernel.window (Kernel.window + winSize) ws ws') :
    ∃ p Q Q', Path image (Step image v u.blocks) Q { y with s := ws } ∧
      Path image (Step image v u.blocks) Q' { y' with s := ws' } ∧
      ∀ c c', Q c → Q' c' → EndK u v x x' p c c' := by
  obtain ⟨my, my', started⟩ := at_
  /- each side: from the trap through box.S's way back -/
  have side : ∀ (x y : Mc) (ws : St), BootFor MisaOk image u program x → Moment u v x y →
      Restricted.Sched a y.s ws → ∃ z, Trapped u z ∧ (∀ r, r ∉ upWrites →
        z.regs.get? r = ws.regs.get? r) ∧ (∀ cause mepc mtval,
          ws.regs.get? .mcause = some cause → ws.regs.get? .mepc = some mepc →
          ws.regs.get? .mtval = some mtval →
          z.mem = saveProg ws.mem at_P (xval ws.regs) mepc cause mtval ∧ xval z.regs 10 = cause) ∧
        Reach image v u.blocks x { y with s := z } ∧
        (∀ b, ¬ may u.write b → y.disk b = x.disk b) ∧
        (∀ Q : Mc → Prop, Path image (Step image v u.blocks) Q { y with s := z } →
          Path image (Step image v u.blocks) Q { y with s := ws }) := by
    intro x y ws b m sc
    obtain ⟨t, lo, hi, ran, back⟩ := m.inuser.way
    obtain ⟨last, ran', st, out⟩ := sched_trap ran sc
    obtain ⟨z, via, trapped, kept, mem⟩ := back last ws ran' st out
    have disk := m.inuser.disk
    have graft : ∀ Q : Mc → Prop, Path image (Step image v u.blocks) Q { y with s := z } →
        Path image (Step image v u.blocks) Q { y with s := ws } := fun Q p =>
      via_gen (u := u) (d0 := x.disk) closed_path via y disk p
    have toW : Reach image v u.blocks x { y with s := ws } :=
      reach_of_ran m.reach (Ran.of_sched sc y rfl m.ready.user)
    obtain ⟨c, e, r⟩ := (graft (· = { y with s := z }) (.here _ rfl)).reached
    subst e
    exact ⟨z, trapped, kept, mem, reach_of_ran toW r, disk, graft⟩
  obtain ⟨z, tr, kept, mem, reach, disk, graft⟩ := side x y ws starts.boot my sc
  obtain ⟨z', tr', kept', mem', reach', disk', graft'⟩ := side x' y' ws' starts.boot' my' sc'
  /- the request is the same in both -/
  have regs : ∀ (z w : St), Trapped u z → (∀ r, r ∉ upWrites → z.regs.get? r = w.regs.get? r) →
      ∃ cause mepc mtval, w.regs.get? .mcause = some cause ∧ w.regs.get? .mepc = some mepc ∧
        w.regs.get? .mtval = some mtval := fun z w t k => by
    obtain ⟨a, r, _⟩ := t.rep
    exact ⟨_, _, _, (k _ (by decide)).symm.trans r.1.mcause, (k _ (by decide)).symm.trans r.1.mepc,
      (k _ (by decide)).symm.trans r.1.mtval⟩
  obtain ⟨cause, mepc, mtval, c1, e1, t1⟩ := regs z ws tr kept
  obtain ⟨cause', mepc', mtval', c2, e2, t2⟩ := regs z' ws' tr' kept'
  obtain ⟨zm, za⟩ := mem _ _ _ c1 e1 t1
  obtain ⟨zm', za'⟩ := mem' _ _ _ c2 e2 t2
  obtain ⟨a0, words32, wins⟩ := up_alike ws ws' z.mem z'.mem (xval z.regs 10) (xval z'.regs 10) agw
    cause mepc mtval c1 e1 t1 cause' mepc' mtval' c2 e2 t2 zm zm' za za'
  obtain ⟨q, hq, input, _⟩ := tr.input
  obtain ⟨q', hq', input', _⟩ := tr'.input
  have hold := holds_regs hq input
  have hold' := holds_regs hq' input'
  have own : q.take 32 = q'.take 32 := by
    rw [← saved_eq hq hold, ← saved_eq hq' hold']; exact words32
  have win := windowOf_holds tr.ram
  have win' : Holds z' Kernel.window (windowOf z.mem) := by
    have e : windowOf z.mem = windowOf z'.mem := by
      refine List.map_congr_left fun i hi => ?_
      have il : i < 65536 := List.mem_range.1 hi
      unfold byteAt
      rw [wins _ (by omega) (by omega)]
    rw [e]; exact windowOf_holds tr'.ram
  have dsame : ∀ n, may u.read n → y.disk n = y'.disk n := started.disk
  have at1 : atM z afterDown := by
    have e : afterDown = ip 27 := by decide +kernel
    rw [e]; exact tr.here
  have at2 : atM z' afterDown := by
    have e : afterDown = ip 27 := by decide +kernel
    rw [e]; exact tr'.here
  obtain ⟨R, R', seen, f, f'⟩ := round_alike v good u fit nano program program x { y with s := z }
    x' { y' with s := z' } starts.boot starts.boot' reach reach' at1 at2 q q' hq hq' own hold hold'
    (windowOf z.mem) (by simp [windowOf, winSize]) win win' a0 started.out started.round dsame
  let halt := if reg z 10 = 8 then image.stop else image.killed
  /- each side's end of the round -/
  have end_ : ∀ (x y : Mc) (z : St) (R : World (List UInt64)) (n : Nat), BootFor MisaOk image u program x → Trapped u z →
      Reach image v u.blocks x { y with s := z } → (∀ b, ¬ may u.write b → y.disk b = x.disk b) →
      First image v u.blocks (Shows image halt n R) { y with s := z } →
      Path image (Step image v u.blocks) (fun c => ((Arrive u x.disk v u.blocks c ∧
          Reach image v u.blocks x c) ∧ Shows image halt n R c) ∧
        (atM c.s image.run → (∀ q, q ∉ roundWrites → c.s.regs.get? q = z.regs.get? q) ∧
          c.s.regs.get? .mstatus = some 0x0000000A00000000#64)) { y with s := z } := by
    intro x y z R n b t reach disk f
    have p := (arrive_path (v := v) (blocks := u.blocks) (d0 := x.disk) good rfl fit nano
      { y with s := z } t disk).reach reach
    have p2 := path_first p (fun c h => h.1.arrived) f
    have at_ : atM z afterDown := by
      have e : afterDown = ip 27 := by decide +kernel
      rw [e]; exact t.here
    exact path_first p2 (fun c h => h.1.1.arrived)
      (round_regs v good u program x { y with s := z } fit nano b reach at_)
  have E := end_ x y z R y.round starts.boot tr reach disk f
  have E' := end_ x' y' z' R' y.round starts.boot' tr' reach' disk' f'
  refine ⟨if R.stopped then (if reg z 10 = 8 then .stop else .killed) else .run, _, _,
    graft _ E, graft' _ E', fun c c' h h' => ?_⟩
  obtain ⟨⟨⟨arr, rc⟩, shows⟩, sys⟩ := h
  obtain ⟨⟨⟨arr', rc'⟩, shows'⟩, sys'⟩ := h'
  obtain ⟨rl, sv, wl, sw, dk, ou, phase, rn⟩ := shows
  obtain ⟨rl', sv', wl', sw', dk', ou', phase', rn'⟩ := shows'
  have there : ∀ (c : Mc) (R0 : World (List UInt64)), R0.stopped = R.stopped →
      (R0.stopped = false ∧ atM c.s image.run ∨ R0.stopped = true ∧ atM c.s halt) →
      atM c.s ((if R.stopped then (if reg z 10 = 8 then Place.stop else .killed)
        else .run).addr image) := by
    intro c R0 e phase
    rcases phase with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [e] at s <;> rw [s]
    · exact h
    · show atM c.s ((if reg z 10 = 8 then Place.stop else .killed).addr image)
      by_cases k : reg z 10 = 8
      · simp only [halt, if_pos k] at h ⊢; exact h
      · simp only [halt, if_neg k] at h ⊢; exact h
  have at1c := there c R rfl phase
  have at2c := there c' R' seen.stopped.symm phase'
  have outs : c.out = c'.out := ou.trans (seen.out.trans ou'.symm)
  have same : SameEnd image u (if R.stopped then (if reg z 10 = 8 then Place.stop else .killed)
      else .run) c c' := by
    refine ⟨at2c, rn.trans rn'.symm, outs,
      same_saved rl rl' sv sv' seen.regs, fun i hi => ?_, fun b m => ?_⟩
    · exact same_window sw (seen.memory ▸ sw') i (by rw [wl]; exact hi)
    · rw [dk, dk']; exact seen.disk b m
  refine ⟨rc, rc', at1c, at2c, outs, same, fun isRun => ?_, fun notRun => ?_⟩
  · have running : atM c.s image.run ∧ atM c'.s image.run := by
      rw [isRun] at at1c at2c; exact ⟨at1c, at2c⟩
    refine ⟨⟨running.1, running.2, ?_, same.saved, same.window, outs, same.rounds, same.disk⟩,
      arr.top running.1, arr'.top running.2⟩
    exact top_regs agw kept kept' tr tr' (sys running.1).1 (sys' running.2).1 (sys running.1).2
      (sys' running.2).2
  · have not_run : ∀ c : Mc, atM c.s ((if R.stopped then (if reg z 10 = 8 then Place.stop
        else .killed) else .run).addr image) → ¬ atM c.s image.run := fun c h r => by
      have d : image.run ≠ image.stop ∧ image.run ≠ image.killed := by decide +kernel
      generalize (if R.stopped then (if reg z 10 = 8 then Place.stop else .killed) else .run) = p
        at h notRun
      cases p
      · exact notRun rfl
      · exact d.1 (Option.some.inj (r.1.symm.trans h.1))
      · exact d.2 (Option.some.inj (r.1.symm.trans h.1))
    exact ⟨arr.ended (not_run c at1c), arr'.ended (not_run c' at2c)⟩

/-- two program moments reached from two round ends are a pair of moments -/
theorem at_of (good : v.Good) (fit : Fits image u) (starts : TwoStartsFor MisaOk image u program x x')
    (next : NextStart) {c c' : Mc} (E : EndK u v x x' .run c c') {y y' : Mc}
    (h : InUser u x.disk y ∧ Reach image v u.blocks x y ∧ Sys image v u.blocks c y)
    (h' : InUser u x'.disk y' ∧ Reach image v u.blocks x' y' ∧ Sys image v u.blocks c' y') :
    AtK u v x x' y y' := by
  obtain ⟨ready2, top, top'⟩ := E.run rfl
  obtain ⟨iu, ry, sy⟩ := h
  obtain ⟨iu', ry', sy'⟩ := h'
  have user : ∀ (d : Disk) (y : Mc), InUser u d y → User y.s := fun d y h => by
    obtain ⟨_, _, _, ran, _⟩ := h.way
    exact ran.user
  have started := next v good u program x x' c c' y y' fit starts E.reach E.reach' ready2 top top'
    sy (user _ _ iu) sy' (user _ _ iu')
  exact ⟨⟨ry, iu, started.ready⟩,
    ⟨ry', iu', ready_regs started.ready started.agree.regs⟩, started⟩

/-- from the top of the loop to the program -/
theorem again_k (good : v.Good) (fit : Fits image u) (nano : NanoDoes image)
    (starts : TwoStartsFor MisaOk image u program x x') (next : NextStart) {c c' : Mc} (E : EndK u v x x' .run c c') :
    ¬ User c.s ∧ ¬ User c'.s ∧ (∃ s, Step image v u.blocks c s) ∧
      (∃ s, Step image v u.blocks c' s) ∧
      ∃ Q Q', (∀ s, Step image v u.blocks c s → Path image (Step image v u.blocks) Q s) ∧
        (∀ s, Step image v u.blocks c' s → Path image (Step image v u.blocks) Q' s) ∧
        ∀ y y', Q y → Q' y' → AtK u v x x' y y' := by
  obtain ⟨ready2, top, top'⟩ := E.run rfl
  have nu : ∀ c : Mc, atM c.s image.run → ¬ User c.s := fun c h => not_user_of_priv h.2
  /- one side: from every next state, every run gets to the program -/
  have side : ∀ (x c : Mc), BootFor MisaOk image u program x → Reach image v u.blocks x c →
      Top u x.disk c → atM c.s image.run →
      (∃ s, Step image v u.blocks c s) ∧ ∀ s, Step image v u.blocks c s →
        Path image (Step image v u.blocks) (fun y => InUser u x.disk y ∧
          Reach image v u.blocks x y ∧ Sys image v u.blocks c y) s := by
    intro x c b reach top at_
    have down : ∀ s', AtDown c.s s' → Path image (Step image v u.blocks)
        (InUser u x.disk) { c with s := s', round := c.round + 1 } := fun s' d =>
      into_box_gen (v := v) (blocks := u.blocks) closed_path top fit d
        { c with s := s', round := c.round + 1 } top.disk
        (fun y h _ _ _ _ _ => .here y h)
    have h := to_down_gen (v := v) (blocks := u.blocks) closed_path top down
    refine ⟨h.1, fun s st => ?_⟩
    have p := (h.2 s st).reach (.more _ _ reach st)
    have q := p.keeping (J := Sys image v u.blocks c) (.step .here (nu c at_) st)
      (fun _ _ j ha st => .step j ha st)
    have flat : ∀ {Q : Mc → Prop} {s : Mc}, Path image (Step image v u.blocks) Q s →
        (∀ z, Q z → InUser u x.disk z ∧ Reach image v u.blocks x z ∧ Sys image v u.blocks c z →
          True) → True := fun _ _ => trivial
    exact q.bind (fun z h => .here z ⟨h.1.1, h.1.2, h.2⟩)
  obtain ⟨some_, paths⟩ := side x c starts.boot E.reach top E.there
  obtain ⟨some_', paths'⟩ := side x' c' starts.boot' E.reach' top' E.there'
  exact ⟨nu c E.there, nu c' E.there', some_, some_', _, _, paths, paths',
    fun y y' h h' => at_of good fit starts next E h h'⟩

/-- `d` is where box.S is entered on the way down, and every way on gets to `Q` -/
def Door (v : Driver) (u : Setup) (Q : Mc → Prop) (d : Mc) : Prop :=
  (∃ a p w, MStart d.s a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 p w ∧
    (a.x 1).toNat % 4 = 0) ∧ Path image (Step image v u.blocks) Q d

/-- `again_k` for one side, by way of box.S's door -/
theorem door_k (fit : Fits image u) {x c : Mc} (b : BootFor MisaOk image u program x)
    (reach : Reach image v u.blocks x c) (top : Top u x.disk c) (at_ : atM c.s image.run) :
    (∃ s, Step image v u.blocks c s) ∧ ∀ s, Step image v u.blocks c s →
      Path image (Step image v u.blocks) (fun d => Door v u (fun y => InUser u x.disk y ∧
        Reach image v u.blocks x y ∧ Sys image v u.blocks c y) d ∧
        Reach image v u.blocks x d) s := by
  have nu : ¬ User c.s := not_user_of_priv at_.2
  have down : ∀ s', AtDown c.s s' → Path image (Step image v u.blocks)
      (fun d => (∃ a p w, MStart d.s a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 p w ∧
        (a.x 1).toNat % 4 = 0) ∧ Path image (Step image v u.blocks) (InUser u x.disk) d)
      { c with s := s', round := c.round + 1 } := fun s' d =>
    have door : ∃ a p w, MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 p w ∧
        (a.x 1).toNat % 4 = 0 := by
      obtain ⟨a, p, vals, -, -, start, ax, -⟩ := at_start_of_box top d
      exact ⟨a, _, vals, start, by rw [show a.x 1 = ip 27 by rw [ax]; exact d.ra]; decide +kernel⟩
    .here _ ⟨door, into_box_gen (v := v) (blocks := u.blocks) closed_path top fit d
      { c with s := s', round := c.round + 1 } top.disk (fun y h _ _ _ _ _ => .here y h)⟩
  have h := to_down_gen (v := v) (blocks := u.blocks) closed_path top down
  refine ⟨h.1, fun s st => ?_⟩
  have p := (h.2 s st).reach (.more _ _ reach st)
  have q := p.keeping (J := Sys image v u.blocks c) (.step .here nu st)
    (fun _ _ j ha st => .step j ha st)
  refine q.bind (fun d h => .here d ⟨⟨h.1.1.1, ?_⟩, h.1.2⟩)
  have inner := (h.1.1.2.reach h.1.2).keeping (J := Sys image v u.blocks c) h.2
    (fun _ _ j ha st => .step j ha st)
  exact inner.bind (fun y k => .here y ⟨k.1.1, k.1.2, k.2⟩)

/-- the first round end: the top of the loop, before the program has run -/
theorem start_k (fit : Fits image u) (starts : TwoStartsFor MisaOk image u program x x') :
    ∃ Q Q', Path image (Step image v u.blocks) Q x ∧ Path image (Step image v u.blocks) Q' x' ∧
      ∀ c c', Q c → Q' c' → EndK u v x x' .run c c' := by
  have side : ∀ x : Mc, BootFor MisaOk image u program x → Path image (Step image v u.blocks)
      (fun c => AtRun (noMenv x.s) c.s ∧ Top u x.disk c ∧ c.disk = x.disk ∧ c.out = x.out ∧
        c.round = x.round ∧ Reach image v u.blocks x c) x := by
    intro x b
    have p : Path image (Step image v u.blocks) (fun c => (AtRun (noMenv x.s) c.s ∧ Blocks u.blocks c.s) ∧
        c.disk = x.disk ∧ c.out = x.out ∧ c.round = x.round) x :=
      start_run_gen b closed_path (fun c h => .here c h)
    exact (p.reach .here).bind (fun c ⟨⟨⟨at_, bl⟩, dk, ou, rn⟩, r⟩ =>
      .here c ⟨at_, top_of_start b fit at_ bl dk, dk, ou, rn, r⟩)
  refine ⟨_, _, side x starts.boot, side x' starts.boot', fun c c' h h' => ?_⟩
  obtain ⟨at_, top, dk, ou, rn, r⟩ := h
  obtain ⟨at_', top', dk', ou', rn', r'⟩ := h'
  have outs : c.out = c'.out := by rw [ou, ou', starts.boot.fresh.1, starts.boot'.fresh.1]
  have rounds : c.round = c'.round := by rw [rn, rn', starts.boot.fresh.2, starts.boot'.fresh.2]
  /- the saved words and the window are as loaded -/
  have keep : ∀ (x c : Mc), AtRun (noMenv x.s) c.s → ∀ a, 0x80100028 ≤ a →
      (a < 0x80100200 ∨ 0x80400000 ≤ a) → c.s.mem[a]? = x.s.mem[a]? := by
    intro x c h a lo hi
    have q : at_queue.toNat = 0x80101420 ∧ at_queueEnd.toNat = 0x801014a5 := by decide +kernel
    exact h.mem a (by omega) (by omega)
  have saved : ∀ i < 256, c.s.mem[image.P.toNat + i]? = c'.s.mem[image.P.toNat + i]? := by
    have P : image.P.toNat = 0x80100028 := by decide +kernel
    have inb : image.inbuf.toNat = 0x80100000 := by decide +kernel
    have len : regs0.length = 50 := by decide +kernel
    have held : ∀ x : Mc, BootFor MisaOk image u program x → Holds x.s 0x80100028 (words regs0) :=
      fun x b => holds_regs (u := { u with blocks := 0 }) len (inb ▸ b.input)
    intro i hi
    rw [P, keep x c at_ _ (by omega) (by omega), keep x' c' at_' _ (by omega) (by omega)]
    exact same_saved len len (held x starts.boot) (held x' starts.boot') rfl i hi
  have window : ∀ i < winSize, c.s.mem[Kernel.window + i]? = c'.s.mem[Kernel.window + i]? := by
    intro i hi
    have w : Kernel.window = 0x80400000 := rfl
    rw [keep x c at_ _ (by omega) (by omega), keep x' c' at_' _ (by omega) (by omega)]
    exact same_window starts.boot.window.2 starts.boot'.window.2 i
      (by rw [starts.boot.window.1]; exact hi)
  have disk : ∀ b, may u.read b → c.disk b = c'.disk b := fun b m => by
    rw [dk, dk']; exact starts.disk b m
  have regs : ∀ q, q ∉ scratch → c.s.regs.get? q = c'.s.regs.get? q := by
    intro q h
    have same : ∀ (x c : Mc), AtRun (noMenv x.s) c.s →
        c.s.regs.get? q = (noMenv x.s).regs.get? q := by
      intro x c a
      have no : ∀ r ∈ [Register.PC, .nextPC, .minstret, .minstret_increment, .mtvec], q ≠ r :=
        fun r m e => h (List.mem_append_right _ (by
          subst e
          revert m
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      exact a.frame q (fun x => h (List.mem_append_left _ x)) (no _ (by simp)) (no _ (by simp))
        (no _ (by simp)) (no _ (by simp)) (no _ (by simp))
    rw [same x c at_, same x' c' at_']
    show (x.s.regs.insert .menvcfg 0#64).get? q = (x'.s.regs.insert .menvcfg 0#64).get? q
    rw [starts.regs]
  have same : SameEnd image u .run c c' :=
    ⟨at_'.here, rounds, outs, saved, window, disk⟩
  exact ⟨r, r', at_.here, at_'.here, outs, same,
    fun _ => ⟨⟨at_.here, at_'.here, regs, saved, window, outs, rounds, disk⟩, top, top'⟩,
    fun n => absurd rfl n⟩

end

/-- THE PROGRAM LEARNS NOTHING, from what the next start of the program looks like -/
theorem learnsFor (next : NextStart) [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Kernel.window (Kernel.window + winSize)] (nano : NanoDoes image) :
    LearnsNothingFor MisaOk image (Step image) := by
  refine learns_of_turns Kernel.window (Kernel.window + winSize)
    (fun v good u program x x' fit starts => ?_)
  obtain ⟨Q, Q', P, P', starting⟩ := start_k (v := v) fit starts
  refine ⟨fun a => Reach image v u.blocks x a ∨ Reach image v u.blocks x' a,
    AtK u v x x', EndK u v x x', .inl .here, .inr .here, ?_, Q, Q', P, P', starting⟩
  have reached : ∀ a, (Reach image v u.blocks x a ∨ Reach image v u.blocks x' a) →
      Good image v u.blocks u x.disk a ∨ Good image v u.blocks u x'.disk a := fun a h =>
    h.imp (good_for_ever v good u program x a fit nano starts.boot)
      (good_for_ever v good u program x' a fit nano starts.boot')
  refine
    { keeps := fun a l b j r => j.imp (reach_of_ran · r) (reach_of_ran · r)
      out := fun a b j st => step_out a b st (fun at_ => j.elim
        (fun r => asked_of_reach good fit nano starts.boot r at_)
        (fun r => asked_of_reach good fit nano starts.boot' r at_))
      at_ := fun y y' h => ⟨h.1.ready, h.2.2.agree, h.2.1.ready.user, h.2.2.out,
        .inl h.1.reach, .inr h.2.1.reach⟩
      trap := fun y y' a ws ws' h sc sc' agw => trap_k good fit nano starts h sc sc' agw
      ends := fun p c c' E => ⟨E.there, E.there', E.out, E.same, .inl E.reach, .inr E.reach'⟩
      again := fun c c' E => again_k good fit nano starts next E
      halted := fun p c c' E run w which l z r => ?_
      apart := fun s p p' h h' => ?_ }
  · have leads : Leads u x.disk v u.blocks w ∨ Leads u x'.disk v u.blocks w := by
      rcases which with rfl | rfl
      · exact .inl (E.ended run).1
      · exact .inr (E.ended run).2
    have there : atM w.s (p.addr image) := by
      rcases which with rfl | rfl
      · exact E.there
      · exact E.there'
    have both : z.out = w.out ∧ (Arrived image z.s → z = w ∧ l = []) := by
      rcases leads with h | h <;> exact ran_leads h l z r
    refine ⟨both.1, fun p' h => ?_⟩
    obtain ⟨rfl, e⟩ := both.2 (arrived_of p' h)
    exact ⟨apart h there, rfl, e⟩
  · exact apart h h'

theorem learns (next : NextStart) : Goal := by
  intro _ _ _ _ _ nano
  exact (learnsFor next nano).of

end Restricted.Kernel
