/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The lemmas that the induction over the rounds takes from SAMESTART. STATEMENTS ONLY: none of
the three is proved. Each takes the hook classes and `NanoDoes`, as `safety` does. -/
import Restricted.AlikeStatement
import Restricted.SameStart
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- steps of the system only: none starts in User mode -/
inductive Sys (I : Image) (v : Driver) (blocks : UInt64) (x : Mc) : Mc → Prop where
  | here : Sys I v blocks x x
  | step {y z} : Sys I v blocks x y → ¬ User y.s → Step I v blocks y z → Sys I v blocks x z

/-- registers that may differ at the top of the loop: the way down sets them before they count -/
def scratch : List Register :=
  Proven.xregs ++ [.nextPC, .minstret, .minstret_increment, .mcause, .mtval, .mepc, .mscratch,
    .mtvec]

/-- both at the program's first instruction: all that the program can observe is equal -/
structure Started (u : Setup) (t t' : Mc) : Prop where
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

/-- A. From two starts, both first starts of the program agree. -/
def FirstStart : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' t t', Fits image u → TwoStarts image u program x x' →
    Sys image v u.blocks x t → User t.s → Sys image v u.blocks x' t' → User t'.s →
    Started u t t'

/-- B. Two programs that stopped in states that agree (`w`, `w'`, right after the trap): at the
next top of the loop the registers agree but for `scratch`. Memory, output and disk there are
`up_alike` and `round_alike`. -/
def ExitRegs : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' y y' (w w' : St) z z', Fits image u →
    TwoStarts image u program x x' →
    Reach image v u.blocks x y → User y.s → StepTo y.s w → ¬ User w →
    Reach image v u.blocks x' y' → User y'.s → StepTo y'.s w' → ¬ User w' →
    Agree Kernel.window (Kernel.window + winSize) w w' →
    Sys image v u.blocks { y with s := w } z → atM z.s image.run →
    Sys image v u.blocks { y' with s := w' } z' → atM z'.s image.run →
    ∀ r, r ∉ scratch → z.s.regs.get? r = z'.s.regs.get? r

/-- C. From the top of the loop, ready, both next starts agree. -/
def NextStart : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' z z' t t', Fits image u →
    TwoStarts image u program x x' →
    Reach image v u.blocks x z → Reach image v u.blocks x' z' → Ready2 u z z' →
    Sys image v u.blocks z t → User t.s → Sys image v u.blocks z' t' → User t'.s →
    Started u t t'

end Restricted.Kernel
