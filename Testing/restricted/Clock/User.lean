/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The third part of `Simulates`: a step of the program. Today's machine first lets time pass with
the real clock values AND the real `mtimecmp`; then the two machines have the same registers and
memory, and a User step is a function of these (`same_step`). -/
import Clock.Sim
import Restricted.Reading
import Restricted.Confined
import Restricted.Run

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

variable [QuietHooks] [QuietMemory] {lo hi : Nat} [LocalHooks lo hi]

/-- a step of the program on the real machine is a time step and a step of today's -/
theorem cpu_user {s t t' : St} {a b c cmp : BitVec 64}
    (regs : ∀ r, r ∉ loose → r ≠ .x6 → t.regs.get? r = s.regs.get? r)
    (t1 : t.regs.get? .x6 = s.regs.get? .x6) (mem : t.mem = s.mem)
    (has : t.regs.get? .mtimecmp = some cmp)
    (user : s.regs.get? .cur_privilege = some .User) (noMPRV : NoMPRV s)
    (region : Confined lo hi s) (noSSE : ∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1)
    (real : StepTo (clocked t a b c) t') :
    ∃ s', StepTo (timed4 s a b c cmp) s' ∧ s'.regs = t'.regs ∧ s'.mem = t'.mem := by
  have e := synced regs t1 a b c cmp has
  have keep : ∀ r : Register, Register.mtime ≠ r → Register.mcycle ≠ r → Register.mip ≠ r →
      Register.mtimecmp ≠ r → (timed4 s a b c cmp).regs.get? r = s.regs.get? r := fun r h1 h2 h3 h4 => by
    show ((((s.regs.insert .mtime a).insert .mcycle b).insert .mip c).insert .mtimecmp cmp).get? r = _
    rw [get_put _ _ _ _ h4, get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have u : (timed4 s a b c cmp).regs.get? .cur_privilege = some .User :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans user
  have mp : NoMPRV (timed4 s a b c cmp) := fun m h =>
    noMPRV m ((keep _ (by decide) (by decide) (by decide) (by decide)).symm.trans h)
  have reg_ : Confined lo hi (timed4 s a b c cmp) :=
    region.move (keep _ (by decide) (by decide) (by decide) (by decide))
      (keep _ (by decide) (by decide) (by decide) (by decide))
  have sse : ∀ v, (timed4 s a b c cmp).regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1 :=
    fun v h => noSSE v ((keep _ (by decide) (by decide) (by decide) (by decide)).symm.trans h)
  have ag : Restricted.Agree lo hi (timed4 s a b c cmp) (clocked t a b c) :=
    ⟨e, rfl, rfl, fun k _ _ => by show s.mem[k]? = t.mem[k]?; rw [mem]⟩
  have ag2 : Restricted.Agree lo hi (clocked t a b c) (timed4 s a b c cmp) :=
    ⟨e.symm, rfl, rfl, fun k _ _ => by show t.mem[k]? = s.mem[k]?; rw [mem]⟩
  obtain ⟨n, w, q, h⟩ := real
  have same := same_step lo hi _ _ u mp reg_ sse ag n w
  rw [h] at same
  cases one : try_step n w (timed4 s a b c cmp) with
  | error er s' => rw [one] at same; exact same.elim
  | ok q' s' =>
    rw [one] at same
    obtain ⟨-, after⟩ := same
    refine ⟨s', ⟨n, w, q', one⟩, after.regs, ?_⟩
    have u' : User (timed4 s a b c cmp) := u
    have ut : User (clocked t a b c) := by
      show (clocked t a b c).regs.get? .cur_privilege = some .User
      rw [← e]; exact u
    refine Std.ExtHashMap.ext_getElem? (fun k => ?_)
    by_cases inside : lo ≤ k ∧ k < hi
    · exact after.mem k inside.1 inside.2
    · have out : k < lo ∨ hi ≤ k := by omega
      have o1 := user_step_confined lo hi n w q' _ _ u mp reg_ one k out
      have ut : (clocked t a b c).regs.get? .cur_privilege = some .User := by rw [← e]; exact u
      have nm : ∀ m, (clocked t a b c).regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1 := by
        rw [← e]; exact mp
      have rg : Confined lo hi (clocked t a b c) :=
        reg_.move (by rw [e]) (by rw [e])
      have o2 := user_step_confined lo hi n w q _ _ ut nm rg h k out
      rw [o1, o2]
      show s.mem[k]? = t.mem[k]?
      rw [mem]

#print axioms cpu_user

end ClockReal
