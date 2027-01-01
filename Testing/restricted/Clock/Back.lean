/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The other direction: a run of `Step` whose `time` steps keep `mtimecmp` is a run of `StepReal`
with the same clock values, but for a `time` step still waiting to be taken in with the next
instruction. So `StepReal` is not smaller than `Step` by accident. A `time` step that changes
`mtimecmp` (`Step` allows any value) has no counterpart: no clock does that. The three clock registers must be there (`Clocks`), or `clocked` would add
one; that they stay there along a run is a premise, not proved. -/
import Clock.Real

namespace ClockReal
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)

structure Clocks (s : St) : Prop where
  mtime : ∃ v, s.regs.get? .mtime = some v
  mcycle : ∃ v, s.regs.get? .mcycle = some v
  mip : ∃ v, s.regs.get? .mip = some v

theorem insert_same (m : Proven.Regs) (r : Register) (v : RegisterType r) (h : m.get? r = some v) :
    m.insert r v = m := by
  refine Std.ExtDHashMap.ext_get? (fun k => ?_)
  rw [Std.ExtDHashMap.get?_insert]
  split
  · next e =>
    have e' : r = k := by simpa using e
    subst e'
    exact h.symm
  · rfl

theorem still_clock {s : St} (c : Clocks s) : ∃ x y z, ticked s x y z = s := by
  obtain ⟨x, hx⟩ := c.mtime
  obtain ⟨y, hy⟩ := c.mcycle
  obtain ⟨z, hz⟩ := c.mip
  refine ⟨x, y, z, ?_⟩
  unfold ticked
  rw [insert_same _ .mtime x hx, insert_same _ .mcycle y hy, insert_same _ .mip z hz]

theorem ticked_twice (s : St) (x y z x' y' z' : BitVec 64) :
    ticked (ticked s x y z) x' y' z' = ticked s x' y' z' := by
  unfold ticked
  simp only
  congr 1
  refine Std.ExtDHashMap.ext_get? (fun k => ?_)
  simp only [Std.ExtDHashMap.get?_insert]
  repeat' split
  all_goals rfl

theorem atM_ticked (s : St) (x y z a : BitVec 64) : atM (ticked s x y z) a ↔ atM s a := by
  have g : ∀ q : Register, Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (ticked s x y z).regs.get? q = s.regs.get? q := fun q h1 h2 h3 => by
    show (((s.regs.insert .mtime x).insert .mcycle y).insert .mip z).get? q = _
    rw [get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  unfold atM Restricted.Kernel.pc
  rw [g .PC (by decide) (by decide) (by decide), g .cur_privilege (by decide) (by decide) (by decide)]

theorem init_weaker {I blocks x y} (d : InitDoes I blocks x y) : InitDoes2 I blocks x y :=
  ⟨d.ret, d.back, fun r h1 h2 h3 h4 h5 _ => d.csr r h1 h2 h3 h4 h5, d.there, d.bytes, d.blocks, d.mem,
    d.rest⟩

theorem returns_weaker {s t} (d : Returns s t) : Returns2 s t :=
  ⟨d.back, d.saved, fun r h1 h2 h3 h4 h5 _ => d.csr r h1 h2 h3 h4 h5, d.there, d.bytes⟩

theorem io_weaker {I v blocks x y} (d : IoDoes I v blocks x y) : IoDoes2 I v blocks x y := fun a =>
  have g := d a
  ⟨returns_weaker g.ret, g.read, g.write, g.rest⟩

theorem put_weaker {x y} (d : PutDoes x y) : PutDoes2 x y := ⟨returns_weaker d.ret, d.mem, d.out, d.rest⟩

/-- `Step`, but a step of the program that is only the clock keeps `mtimecmp` -/
def StepKeep (I : Image) (v : Driver) (blocks : UInt64) (y z : Mc) : Prop :=
  Step I v blocks y z ∧ (y.s.regs.get? .cur_privilege = some .User → ∀ a b c d,
    z = { y with s := Restricted.Kernel.clocked y.s a b c d } → y.s.regs.get? .mtimecmp = some d)

/-- `y` is `w`, or `w` with a `time` step waiting (then the program runs) -/
def Waiting (w y : Mc) : Prop :=
  y = w ∨ (y.s.regs.get? .cur_privilege = some .User ∧ ∃ a b c, y = { w with s := ticked w.s a b c })

theorem keep_reach {I v blocks x y} (r : Runs (StepKeep I v blocks) x y) : Reach I v blocks x y := by
  induction r with
  | here => exact .here
  | more y z _ one ih => exact .more y z ih one.1

theorem step_back {I v blocks x y} (clocks : ∀ z, Reach I v blocks x z → Clocks z.s)
    (r : Runs (StepKeep I v blocks) x y) :
    ∃ w, Runs (StepReal I v blocks) x w ∧ Reach I v blocks x w ∧ Waiting w y := by
  induction r with
  | here => exact ⟨x, .here, .here, .inl rfl⟩
  | more y z r step ih =>
    obtain ⟨w, run, rw_, wait⟩ := ih
    obtain ⟨one, keeps_cmp⟩ := step
    have reach := Reach.more y z (keep_reach r) one
    /- `y` as `w` after a tick -/
    have tick : ∃ a b c, y = { w with s := ticked w.s a b c } := by
      rcases wait with e | ⟨_, h⟩
      · obtain ⟨a, b, c, h⟩ := still_clock (clocks w rw_)
        exact ⟨a, b, c, by rw [e, h]⟩
      · exact h
    have machine : ∀ t, atM y.s t → y = w := fun t h => by
      rcases wait with e | ⟨u, _⟩
      · exact e
      · cases u.symm.trans h.2
    cases one with
    | cpu s' h not_driver round counts keeps =>
      obtain ⟨a, b, c, e⟩ := tick
      subst e
      refine ⟨_, .more w _ run (StepReal.cpu w a b c s' h
        (fun d m at_ => not_driver d m ((atM_ticked w.s a b c d).2 at_)) round
        (fun at_ => counts ((atM_ticked w.s a b c _).2 at_))
        (fun at_ => keeps (fun h => at_ ((atM_ticked w.s a b c _).1 h)))), reach, .inl rfl⟩
    | init _ at_ h =>
      have e := machine _ at_
      subst e
      exact ⟨_, .more _ _ run (.init _ _ at_ (init_weaker h)), reach, .inl rfl⟩
    | io _ at_ h =>
      have e := machine _ at_
      subst e
      exact ⟨_, .more _ _ run (.io _ _ at_ (io_weaker h)), reach, .inl rfl⟩
    | put _ at_ h =>
      have e := machine _ at_
      subst e
      exact ⟨_, .more _ _ run (.put _ _ at_ (put_weaker h)), reach, .inl rfl⟩
    | time user a b c d =>
      obtain ⟨a', b', c', e⟩ := tick
      have cmp := keeps_cmp user a b c d rfl
      have same : Restricted.Kernel.clocked y.s a b c d = ticked y.s a b c := by
        have q : (ticked y.s a b c).regs.get? .mtimecmp = some d := by
          show (((y.s.regs.insert .mtime a).insert .mcycle b).insert .mip c).get? _ = _
          rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
          exact cmp
        show { ticked y.s a b c with regs := (ticked y.s a b c).regs.insert .mtimecmp d } = _
        rw [insert_same _ .mtimecmp d q]
      rw [same]
      refine ⟨w, run, rw_, .inr ⟨?_, a, b, c, ?_⟩⟩
      · show (ticked y.s a b c).regs.get? .cur_privilege = some .User
        have g : (ticked y.s a b c).regs.get? .cur_privilege = y.s.regs.get? .cur_privilege := by
          show (((y.s.regs.insert .mtime a).insert .mcycle b).insert .mip c).get? _ = _
          rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
        exact g.trans user
      · subst e
        show ({ w with s := ticked (ticked w.s a' b' c') a b c } : Mc) = _
        rw [ticked_twice]

#print axioms step_back

end ClockReal
