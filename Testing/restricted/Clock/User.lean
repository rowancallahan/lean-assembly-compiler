/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The third part of `Simulates`: a step of the program. Today's machine first lets time pass with
the real clock values AND the real `mtimecmp`; then the two states are equal. -/
import Clock.Sim

namespace ClockReal
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel

/-- `Step.time` as decided: `mtime`, `mcycle`, `mip` and `mtimecmp` take any values -/
def timed4 (s : St) (x y z cmp : BitVec 64) : St :=
  { clocked s x y z with regs := (clocked s x y z).regs.insert .mtimecmp cmp }

theorem synced {s t : St} (regs : ∀ r, r ∉ loose → r ≠ .x6 → t.regs.get? r = s.regs.get? r)
    (t1 : t.regs.get? .x6 = s.regs.get? .x6) (a b c cmp : BitVec 64)
    (has : t.regs.get? .mtimecmp = some cmp) : (timed4 s a b c cmp).regs = (clocked t a b c).regs := by
  refine Std.ExtDHashMap.ext_get? (fun k => ?_)
  show ((((s.regs.insert .mtime a).insert .mcycle b).insert .mip c).insert .mtimecmp cmp).get? k =
    (((t.regs.insert .mtime a).insert .mcycle b).insert .mip c).get? k
  have same : k ∉ loose → t.regs.get? k = s.regs.get? k := fun h => by
    by_cases e : k = .x6
    · subst e; exact t1
    · exact regs k h e
  by_cases h1 : Register.mtimecmp = k
  · subst h1
    rw [Std.ExtDHashMap.get?_insert_self, get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide),
      get_put _ _ _ _ (by decide)]
    exact has.symm
  rw [get_put _ _ _ _ h1]
  simp only [Std.ExtDHashMap.get?_insert]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  refine (same ?_).symm
  intro m
  simp only [loose, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> simp_all

/-- a step of the program on the real machine is a time step and a step of today's: after the time
step the two states are equal -/
theorem cpu_user {s t t' : St} {a b c cmp : BitVec 64}
    (regs : ∀ r, r ∉ loose → r ≠ .x6 → t.regs.get? r = s.regs.get? r)
    (t1 : t.regs.get? .x6 = s.regs.get? .x6) (mem : t.mem = s.mem)
    (rest : t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput)
    (has : t.regs.get? .mtimecmp = some cmp) (real : StepTo (clocked t a b c) t') :
    StepTo (timed4 s a b c cmp) t' := by
  have e : timed4 s a b c cmp = clocked t a b c := by
    have r := synced regs t1 a b c cmp has
    unfold timed4 clocked at r ⊢
    obtain ⟨sr, sc, sm, sg, sy, so⟩ := s
    obtain ⟨tr, tc, tm, tg, ty, to_⟩ := t
    simp only at r mem rest ⊢
    rw [r, mem, rest.1, rest.2, show (tc : Unit) = sc from rfl]
  rw [e]; exact real

#print axioms cpu_user

end ClockReal
