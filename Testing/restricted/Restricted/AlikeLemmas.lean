/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The lemmas that the induction over the rounds takes from SAMESTART. B is here (`top_regs`).
A (`FirstStart`) is proved in AlikeFirst.lean, C (`NextStart`) in AlikeNext.lean. -/
import Restricted.AlikeStatement
import Restricted.SameStart
import Restricted.AlikeRounds
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- steps of the system only: none starts in User mode -/
inductive Sys (I : Image) (v : Driver) (blocks : UInt64) (x : Mc) : Mc → Prop where
  | here : Sys I v blocks x x
  | step {y z} : Sys I v blocks x y → ¬ User y.s → Step I v blocks y z → Sys I v blocks x z

/-- registers that may differ at the top of the loop: the way down sets them before they count.
Set by: PC, nextPC: mret (box.S) to word 0 of P. minstret: `csrw minstret, zero` in predown
(kernel.S), then a fixed count. minstret_increment: every step. mcounteren (zero), mscratch (P),
mtvec (up): csrw in box.S. x1..x31: the loads in box.S. -/
def scratch : List Register :=
  Proven.xregs ++ [.PC, .nextPC, .minstret, .minstret_increment, .mcounteren, .mscratch, .mtvec]

/-- both at the program's first instruction: all that the program can observe is equal -/
structure Started (u : Setup) (t t' : Mc) : Prop where
  ready : Ready Kernel.window (Kernel.window + winSize) t.s
  agree : Agree Kernel.window (Kernel.window + winSize) t.s t'.s
  out : t.out = t'.out
  round : t.round = t'.round
  disk : ∀ n, may u.read n → t.disk n = t'.disk n

/-- both at the top of the loop, ready for the next start -/
structure Ready2 (u : Setup) (z z' : Mc) : Prop where
  here : atM z.s image.run
  here' : atM z'.s image.run
  regs : ∀ r, r ∉ scratch → z.s.regs.get? r = z'.s.regs.get? r
  saved : ∀ i < 256, z.s.mem[image.P.toNat + i]? = z'.s.mem[image.P.toNat + i]?
  window : ∀ i < winSize, z.s.mem[Kernel.window + i]? = z'.s.mem[Kernel.window + i]?
  out : z.out = z'.out
  round : z.round = z'.round
  disk : ∀ n, may u.read n → z.disk n = z'.disk n

/-- A (proved in AlikeFirst.lean). From two starts, both first starts of the program agree. -/
def FirstStart : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' t t', Fits image u → TwoStartsFor MisaOk image u program x x' →
    Sys image v u.blocks x t → User t.s → Sys image v u.blocks x' t' → User t'.s →
    Started u t t'

/-- B, PROVED. `w`, `w'`: the two programs right after their traps, in states that agree.
`y`, `y'`: after the way up (`InUser.way` gives `Trapped` and `up`). `z`, `z'`: at the top of the
loop (`round_regs` gives `kept` and `status`). Then the two agree there but for `scratch`.
Memory, output and disk there are `up_alike` and `round_alike`. -/
theorem top_regs {u : Setup} {w w' y y' z z' : St}
    (seen : Agree Kernel.window (Kernel.window + winSize) w w')
    (up : ∀ r, r ∉ upWrites → y.regs.get? r = w.regs.get? r)
    (up' : ∀ r, r ∉ upWrites → y'.regs.get? r = w'.regs.get? r)
    (t : Trapped u y) (t' : Trapped u y')
    (kept : ∀ r, r ∉ roundWrites → z.regs.get? r = y.regs.get? r)
    (kept' : ∀ r, r ∉ roundWrites → z'.regs.get? r = y'.regs.get? r)
    (status : z.regs.get? .mstatus = some 0x0000000A00000000#64)
    (status' : z'.regs.get? .mstatus = some 0x0000000A00000000#64) :
    ∀ r, r ∉ scratch → z.regs.get? r = z'.regs.get? r := by
  intro r h
  by_cases m : r = .mstatus
  · subst m; rw [status, status']
  have nr : r ∉ roundWrites := fun x => by
    rcases List.mem_append.1 x with x | x
    · exact h (List.mem_append_left _ x)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at x
      rcases x with c | c | c | c | c | c
      all_goals first
        | exact m c
        | exact h (List.mem_append_right _ (by rw [c]; decide))
  rw [kept r nr, kept' r nr]
  by_cases p : r = .pmpcfg_n
  · subst p
    have off : ∀ y : St, Trapped u y →
        y.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8) := fun y t => by
      obtain ⟨a, r, zero, _⟩ := t.rep
      rw [r.1.cfg]
      congr 1
      refine Vector.ext fun i hi => ?_
      rw [Vector.getElem_replicate, ← getElem!_pos a.cfg i hi]
      exact zero i hi
    rw [off y t, off y' t']
  have nu : r ∉ upWrites := fun x => by
    rcases List.mem_append.1 x with x | x
    · exact h (List.mem_append_left _ x)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at x
      rcases x with c | c | c | c | c | c | c
      all_goals first
        | exact p c
        | exact h (List.mem_append_right _ (by rw [c]; decide))
  rw [up r nu, up' r nu, seen.regs]

/-- C (proved in AlikeNext.lean). From the top of the loop, ready, both next starts agree. -/
def NextStart : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' z z' t t', Fits image u →
    TwoStartsFor MisaOk image u program x x' →
    Reach image v u.blocks x z → Reach image v u.blocks x' z' → Ready2 u z z' →
    Top u x.disk z → Top u x'.disk z' →
    Sys image v u.blocks z t → User t.s → Sys image v u.blocks z' t' → User t'.s →
    Started u t t'

end Restricted.Kernel
