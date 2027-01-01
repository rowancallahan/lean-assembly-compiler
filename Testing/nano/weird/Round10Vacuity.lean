/- Round ten: minimal Lean witnesses that `compile := fun _ => none` (refuses every text) satisfies
`CompileCorrect`/`CompileRuns`/`nano_theorem`'s inner implication, for any machine. -/
import Spec.Alloc
import Joint

namespace Round10
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
  Joint
universe w

/-- a compiler that refuses every text -/
def refuseAll (_ : SrcC) : Option CompiledA := none

/-- `refuseAll` vacuously satisfies `CompileCorrect`, for ANY machine: its only foothold,
`compile program = some compiled`, is never true. -/
theorem refuseAll_compileCorrect (machine : Proven.Top.Machine) : CompileCorrect (P := SrcC) machine refuseAll := by
  intro α β program compiled f encodeInput encodeOutput argument startState call hcompile _ _ _
  exact absurd hcompile (by simp [refuseAll])

/-- same for `CompileRuns` -/
theorem refuseAll_compileRuns (machine : Proven.Top.Machine) : CompileRuns (P := SrcC) machine refuseAll := by
  intro α β program compiled f encodeInput encodeOutput argument startState call hcompile _ _
  exact absurd hcompile (by simp [refuseAll])

/-- `nano_theorem`'s full conclusion holds for `refuseAll`, for any src/o/pre/envPre meeting its outer hypothesis:
a model `S` exists (from `nano_correct`, unaffected by which `compile` is used), and the per-call guarantee holds
of EVERY call vacuously, because its own premise `refuseAll (SrcC.mk src) = some compiled` never holds. -/
theorem refuseAll_nano_theorem (V : Type w) [SetTheory V] (machine : Proven.Top.Machine)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((refuseAll (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) :=
  nano_theorem V machine refuseAll (refuseAll_compileCorrect machine) src o pre envPre h

end Round10
