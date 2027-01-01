/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A step of box.S, with why it is safe under a moving clock; and runs made of such steps. -/
import Restricted.Ready
import Restricted.BoxCode
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted
open ClockSteps

/-- The words of box.S are at `B`. -/
def CodeAt (m : Bytes) (B : Nat) : Prop :=
  ∀ (k : Nat) (h : k < boxCode.length), ∀ i < 4,
    m[B + 4 * k + i]? = some ((boxCode[k]).extractLsb' (8 * i) 8)

/-- not a jump, a branch or `mret`: the next instruction is the one after -/
def straight : instruction → Bool
  | .Make_instruction_J _ => false
  | .Make_instruction_B _ => false
  | .Make_instruction_M (.MRET _) => false
  | _ => true

/-- one step of box.S at `B`: the word, the instruction, and `Fine` for it -/
structure Did (B : Nat) (s t : St) : Prop where
  step : StepTo s t
  why : ∃ k, ∃ h : k < boxCode.length, ∃ i m, CodeAt s.mem B ∧
    s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * k)) ∧ Mach s m ∧
    Code s (BitVec.ofNat 64 (B + 4 * k)) boxCode[k] ∧
    (∀ u, Mach u m → ext_decode boxCode[k] u = .ok i u) ∧ is_lpad_instruction i = false ∧
    Fine i (next s (BitVec.ofNat 64 (B + 4 * k))) m ∧
    (straight i = true → t.regs.get? .PC = some (BitVec.addInt (BitVec.ofNat 64 (B + 4 * k)) 4) ∧
      t.regs.get? .cur_privilege = some .Machine) ∧
    (boxCode[k] = 0x0062b023#32 → Proven.xval s.regs 5 = 0x2004000#64)

/-- `Steps` that says of every state it leaves that it is in box.S, and of every step why
a moving clock does not change it (`Did`) -/
inductive Via (B : Nat) : Nat → St → St → Prop
  | nil (s) : Via B 0 s s
  | cons {k s t u} : InBox B s → Did B s t → Via B k t u → Via B (k + 1) s u

theorem Via.steps {B n s t} (h : Via B n s t) : Steps n s t := by
  induction h with
  | nil _ => exact .nil _
  | cons _ one _ ih => exact (.cons one.step ih)

theorem Via.append {B n m s t u} (h : Via B n s t) (g : Via B m t u) : Via B (n + m) s u := by
  induction h with
  | nil _ => rw [Nat.zero_add]; exact g
  | cons q one _ ih => rw [Nat.add_right_comm]; exact .cons q one (ih g)

end Restricted
