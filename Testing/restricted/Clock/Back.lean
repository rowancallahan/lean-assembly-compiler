/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The other direction: a run of `Step` is a run of `StepReal` whose clock stands still, but for a
`time` step still waiting to be taken in with the next instruction. So `StepReal` is not smaller
than `Step` by accident. The three clock registers must be there (`Clocks`), or `clocked` would add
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

theorem still_clock {s : St} (c : Clocks s) : ∃ x y z, clocked s x y z = s := by
  obtain ⟨x, hx⟩ := c.mtime
  obtain ⟨y, hy⟩ := c.mcycle
  obtain ⟨z, hz⟩ := c.mip
  refine ⟨x, y, z, ?_⟩
  unfold clocked
  rw [insert_same _ .mtime x hx, insert_same _ .mcycle y hy, insert_same _ .mip z hz]

theorem clocked_twice (s : St) (x y z x' y' z' : BitVec 64) :
    clocked (clocked s x y z) x' y' z' = clocked s x' y' z' := by
  unfold clocked
  simp only
  congr 1
  refine Std.ExtDHashMap.ext_get? (fun k => ?_)
  simp only [Std.ExtDHashMap.get?_insert]
  repeat' split
  all_goals rfl

theorem atM_clocked (s : St) (x y z a : BitVec 64) : atM (clocked s x y z) a ↔ atM s a := by
  have g : ∀ q : Register, Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (clocked s x y z).regs.get? q = s.regs.get? q := fun q h1 h2 h3 => by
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

/-- `y` is `w`, or `w` with a `time` step waiting (then the program runs) -/
def Waiting (w y : Mc) : Prop :=
  y = w ∨ (y.s.regs.get? .cur_privilege = some .User ∧ ∃ a b c, y = { w with s := clocked w.s a b c })

theorem step_back {I v blocks x y} (clocks : ∀ z, Reach I v blocks x z → Clocks z.s)
    (r : Reach I v blocks x y) :
    ∃ w, Runs (StepReal I v blocks) x w ∧ Reach I v blocks x w ∧ Waiting w y := by
  induction r with
  | here => exact ⟨x, .here, .here, .inl rfl⟩
  | more y z r one ih =>
    obtain ⟨w, run, rw_, wait⟩ := ih
    have reach := Reach.more y z r one
    /- `y` as `w` after a tick -/
    have tick : ∃ a b c, y = { w with s := clocked w.s a b c } := by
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
        (fun d m at_ => not_driver d m ((atM_clocked w.s a b c d).2 at_)) round
        (fun at_ => counts ((atM_clocked w.s a b c _).2 at_))
        (fun at_ => keeps (fun h => at_ ((atM_clocked w.s a b c _).1 h)))), reach, .inl rfl⟩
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
    | time user a b c =>
      obtain ⟨a', b', c', e⟩ := tick
      refine ⟨w, run, rw_, .inr ⟨?_, a, b, c, ?_⟩⟩
      · show (clocked y.s a b c).regs.get? .cur_privilege = some .User
        have g : (clocked y.s a b c).regs.get? .cur_privilege = y.s.regs.get? .cur_privilege := by
          show (((y.s.regs.insert .mtime a).insert .mcycle b).insert .mip c).get? _ = _
          rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
        exact g.trans user
      · subst e
        show ({ w with s := clocked (clocked w.s a' b' c') a b c } : Mc) = _
        rw [clocked_twice]

#print axioms step_back

end ClockReal
