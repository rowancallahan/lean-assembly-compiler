/- **The C compiler (C → RISC-V words → rv2arm) is correct on DeepMind's AArch64 model**, stated against
`Proven.Top.armDM` (Spec/ARM/DeepMind.lean) as `CompileCorrectLoaded` / `CompileRunsLoaded` (Spec/Loader.lean): for
start states whose loader maps the code executable and the data blocks readable+writable (DeepMind's W^X permissions
are not observable through `Spec`). Proved on the proof-side `armDM` (Blocks/ArmDM.lean) from E's
`C_correct_rv2arm` / `C_runs_rv2arm` (Nano/Main/ArmTop.lean) and `a64DM`, then moved to the Spec
machine (`obs_spec`: the observations agree). -/
import Nano.Main.ArmTop
import Blocks.A64Inst
import Spec.ARM.DeepMind
import Spec.Loader
import Nano.Run.MaskedArm
namespace Proven.Apc.Blocks
open Proven.Top Proven.Top.Alloc NanoMain

theorem obs_spec (t : Arm64.State) : obsDM t = armDMObserve t := by
  simp only [obsDM, armDMObserve, abs]
  congr 1; funext r; by_cases h : r < 31 <;> simp [h]

/-- `Proven.Top.armDM` is `armDM` with `armDMObserve` for `obsDM` (all other fields agree by definition) -/
abbrev armDMWith (o : Arm64.State → MachineState) : Machine := { armDM with observe := o }

/-- **the lift to the Spec machine**: a compiler that is correct on the proof-side machines that stop at the return address (`masked`, Nano/Run/ReturnTo) is `CompileCorrectLoaded` on
`Proven.Top.armDM` (the observation moved by `obs_spec`) -/
theorem armDM_lift {P : Type} [Program P] {compile : P → Option CompiledA}
    (h : ∀ ret b, CompileCorrectP (masked armDM ret b) (JT.PermLoader (M := masked armDM ret b) XD (JT.notAt ret WD)) compile) :
    CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compile :=
  Eq.subst (motive := fun o => CompileCorrectLoaded (armDMWith o) ArmDMExecutable ArmDMWritable compile) (funext obs_spec) (JT.loaded_of_masked (M := armDM) (X := XD) (W := WD) (by decide) h)

/-- `armDM_lift` for `CompileRunsP` / `CompileRunsLoaded` (any work block) -/
theorem armDM_lift_runs {P : Type} [Program P] {compile : P → Option CompiledA}
    (h : ∀ ret b, CompileRunsP (masked armDM ret b) (JT.PermLoader (M := masked armDM ret b) XD (JT.notAt ret WD)) compile) :
    CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compile :=
  Eq.subst (motive := fun o => CompileRunsLoaded (armDMWith o) ArmDMExecutable ArmDMWritable compile) (funext obs_spec) (JT.runs_loaded_of_masked (M := armDM) (X := XD) (W := WD) (by decide) h)

theorem C_correct_armDM : CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn ArmRA.rv2arm) :=
  armDM_lift fun _ _ => C_correct_rv2arm (JT.maskedA64 a64DMi) (Nat.le_refl (2 ^ 31))

theorem C_runs_armDM : CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn ArmRA.rv2arm) :=
  armDM_lift_runs fun _ _ => C_runs_rv2arm (JT.maskedA64 a64DMi) (Nat.le_refl (2 ^ 31))

end Proven.Apc.Blocks
