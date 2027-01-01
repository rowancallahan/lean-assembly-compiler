/- Many steps: User mode until the first trap, and that trap goes to the start's vector. -/
import Restricted.Theorem
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- One step that ends `.ok`, whatever its number and wait flag. -/
def StepTo (s t : St) : Prop := ∃ n w b, try_step n w s = .ok b t

inductive Steps : Nat → St → St → Prop
  | nil (s) : Steps 0 s s
  | cons {k s t u} : StepTo s t → Steps k t u → Steps (k + 1) s u

/-- a state on the way through box.S, whose first word is at `B`: Machine mode, at one of its
words. (The count is checked where the words are: `length_box`.) -/
def InBox (B : Nat) (s : St) : Prop :=
  (s.regs.get? .cur_privilege = some .Machine ∧ s.regs.get? .hart_state = some (.HART_ACTIVE ()) ∧
    s.regs.get? .mcountinhibit = some 0#32 ∧ s.regs.get? .minstretcfg = some 0#64) ∧
    ∃ k < 136, s.regs.get? .PC = some (BitVec.ofNat 64 (B + 4 * k))

/-- `Steps` that says of every state it leaves that it is in box.S -/
inductive Via (B : Nat) : Nat → St → St → Prop
  | nil (s) : Via B 0 s s
  | cons {k s t u} : InBox B s → StepTo s t → Via B k t u → Via B (k + 1) s u

theorem Via.steps {B n s t} (h : Via B n s t) : Steps n s t := by
  induction h with
  | nil _ => exact .nil _
  | cons _ one _ ih => exact .cons one ih

theorem Via.append {B n m s t u} (h : Via B n s t) (g : Via B m t u) : Via B (n + m) s u := by
  induction h with
  | nil _ => rw [Nat.zero_add]; exact g
  | cons q one _ ih => rw [Nat.add_right_comm]; exact .cons q one (ih g)

/-- Steps in which every state, first and last too, is in User mode. -/
inductive UserRun : Nat → St → St → Prop
  | nil {s} : User s → UserRun 0 s s
  | cons {k s t u} : User s → StepTo s t → UserRun k t u → UserRun (k + 1) s u

/-- `t` is where the vector registers of `s` send a trap: the program counter, the privilege. -/
def TrapOf (s t : St) : Prop := AtM s t (t.regs.get? .PC) ∨ AtS s t (t.regs.get? .PC)

theorem TrapOf.of_rights {a s t : St} (r : Rights a s) (h : TrapOf s t) : TrapOf a t := by
  rcases h with ⟨p, v, c, pc, h1, h2⟩ | ⟨p, v, c, pc, h1, h2⟩
  · exact Or.inl ⟨p, v, c, pc, (r.regs _ (by simp [rightsRegs])).symm.trans h1, h2⟩
  · exact Or.inr ⟨p, v, c, pc, (r.regs _ (by simp [rightsRegs])).symm.trans h1, h2⟩

/-- While the machine stays in User mode, every rights register is as at the start. -/
theorem UserRun.rights [QuietHooks] {n : Nat} {s t : St} (run : UserRun n s t) : Rights s t := by
  induction run with
  | nil _ => exact .refl _
  | cons u one _ ih =>
    obtain ⟨m, f, b, e⟩ := one
    exact (@step_spec Scope.all HooksOk.all m f b _ _ (Start.all u) e).1.trans ih

/-- Either all `n` steps stay in User mode, or there is a first step that leaves it: before it the
run is in User mode, and it lands where the START state's trap vector says. -/
theorem many_steps [QuietHooks] {n : Nat} {s s' : St} (u : User s) (h : Steps n s s') :
    (UserRun n s s' ∧ Rights s s') ∨ ∃ k j t v, k + 1 + j = n ∧ UserRun k s t ∧ Rights s v ∧
      StepTo t v ∧ TrapOf s v ∧ Steps j v s' := by
  induction h with
  | nil s => exact Or.inl ⟨.nil u, .refl _⟩
  | @cons k s t w one rest ih =>
    obtain ⟨m, f, b, e⟩ := one
    obtain ⟨r, _, out⟩ := @step_spec Scope.all HooksOk.all m f b s t (Start.all u) e
    rcases out with stay | trap
    · rcases ih stay.1 with ⟨all, ra⟩ | ⟨i, j, a, v, len, run, rv, last, to, after⟩
      · exact Or.inl ⟨.cons u ⟨m, f, b, e⟩ all, r.trans ra⟩
      · exact Or.inr ⟨i + 1, j, a, v, by omega, .cons u ⟨m, f, b, e⟩ run, r.trans rv, last,
          to.of_rights r, after⟩
    · exact Or.inr ⟨0, k, s, t, by omega, .nil u, r, ⟨m, f, b, e⟩, trap, rest⟩

end Restricted
