/- **The nano native AArch64 compiler on DeepMind's AArch64 model, with no premise left**: `C_correct_nano_armDM` /
`C_runs_nano_armDM` (ArmDMNanoTop.lean) with `JT.stepOK`.  Axioms: Blocks/AxiomsDMRelease.lean. -/
import Blocks.ArmDMNanoTop
import Nano.Main.NativeRelease
import Nano.Main.NeverFull
namespace Proven.Apc.Blocks
open Proven.Top Proven.Top.Alloc NanoMain

theorem C_correct_native_release_armDM :
    CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNano := C_correct_nano_armDM JT.stepOK

theorem C_runs_native_release_armDM :
    CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNano := C_runs_nano_armDM JT.stepOK

/-- **every run of the native code on DeepMind ARM** (the generic `C_outcome_g`): a clean stop with status −12 or −105, or
the output; proved on the proof-side machine and moved to the Spec machine by `obs_spec`, as `armDM_lift` -/
theorem C_outcome_native_release_armDM :
    CompileOutcome Proven.Top.armDM (fun s call code _ => LoaderMaps ArmDMExecutable ArmDMWritable s call code) compileNano :=
  Eq.subst (motive := fun o => CompileOutcome (armDMWith o)
      (fun s call code _ => LoaderMaps (machine := armDMWith o) ArmDMExecutable ArmDMWritable s call code) compileNano)
    (funext obs_spec)
    (outcome_of_masked (M := armDM) (ld := fun s call code _ => LoaderMaps (machine := armDM) XD WD s call code) (ldM := fun ret b => JT.PermLoader (M := masked armDM ret b) XD (JT.notAt ret WD)) (by decide)
      (fun sc hl _ => JT.loader_masked (M := armDM) sc hl) fun _ _ =>
      C_outcome_g (JT.natLaws (JT.maskedA64N a64DMNi) (JT.natLawsOK (JT.maskedA64N a64DMNi))) masked_stops genNano (genOKG_nano JT.stepOK) (Nat.le_refl (2 ^ 31)))

/-- **too little work memory, or output that does not fit its block: reported, and the block is left alone** (Spec's `CompileReportsLoaded`) -/
theorem C_reports_native_release_armDM : CompileReportsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNano := reports_loaded_of_outcome C_outcome_native_release_armDM

/-- **with enough work memory no list is ever full** (the generic `never_full_g`; moved to the Spec machine as above) -/
theorem never_full_armDM : NeverFull Proven.Top.armDM (fun s call code _ => LoaderMaps ArmDMExecutable ArmDMWritable s call code) compileNano :=
  Eq.subst (motive := fun o => NeverFull (armDMWith o)
      (fun s call code _ => LoaderMaps (machine := armDMWith o) ArmDMExecutable ArmDMWritable s call code) compileNano)
    (funext obs_spec)
    (never_full_g (JT.natLaws a64DMN (JT.natLawsOK a64DMN)) genNano (genOKG_nano JT.stepOK) (by decide))

end Proven.Apc.Blocks
