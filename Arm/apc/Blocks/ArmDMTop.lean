/- **The C compiler (C → RISC-V words → rv2arm) is correct on DeepMind's AArch64 model**, stated against
`Proven.Top.armDM` (Spec/ARM/DeepMind.lean) as `CompileCorrectLoaded` / `CompileRunsLoaded` (Spec/Loader.lean): for
start states whose loader maps the code executable and the data blocks readable+writable (DeepMind's W^X permissions
are not observable through `Spec`). Proved on the proof-side `armDM` (Blocks/ArmDM.lean) from E's
`C_correct_rv2arm` / `C_runs_rv2arm` (Nano/Main/ArmTop.lean) and `a64DM`, then moved to the Spec
machine (`obs_spec`: the observations agree). Interim target: the final theorem is on Sail. -/
import Nano.Main.ArmTop
import Blocks.A64Inst
import Spec.ARM.DeepMind
import Spec.Loader
import Blocks.HaltDM
namespace Proven.Apc.Blocks
open Proven.Top Proven.Top.Alloc NanoMain

theorem obs_spec (t : Arm64.State) : obsDM t = armDMObserve t := by
  simp only [obsDM, armDMObserve, abs]
  congr 1; funext r; by_cases h : r < 31 <;> simp [h]

/-- `Proven.Top.armDM` is `armDM` with `armDMObserve` for `obsDM` (all other fields agree by definition) -/
abbrev armDMWith (o : Arm64.State → MachineState) : Machine := { armDM with observe := o }

/-- `armDM_halts` on the proof-side observation -/
theorem armDM_haltsW : HaltsAbsent (armDMWith obsDM) :=
  (funext obs_spec).symm ▸ (armDM_halts : HaltsAbsent (armDMWith armDMObserve))

/-- **the lift to the Spec machine**: a proof-side `CompileCorrectP armDM (ArmLoader …)` (no `Halted`) gives
`CompileCorrectLoaded` on `Proven.Top.armDM` (`Halted` by `halted_of`, the observation moved by `obs_spec`) -/
theorem armDM_lift {P : Type} [Program P] {compile : P → Option CompiledA}
    (h : CompileCorrectP armDM (JT.ArmLoader ArmDMExecutable ArmDMWritable) compile) :
    CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compile :=
  Eq.subst (motive := fun o => CompileCorrectLoaded (armDMWith o) ArmDMExecutable ArmDMWritable compile)
    (funext obs_spec) (by
      intro α β program compiled f eI eO a s call h1 h2 h3 hl h4 h5
      obtain ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc⟩ := h program compiled f eI eO a s call h1 h2 h3 hl h4 h5
      exact ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc, halted_of armDM_haltsW h3 h4 hpc hfr hc⟩)

/-- `armDM_lift` for `CompileRunsP` / `CompileRunsLoaded` (any work block) -/
theorem armDM_lift_runs {P : Type} [Program P] {compile : P → Option CompiledA}
    (h : CompileRunsP armDM (JT.ArmLoader ArmDMExecutable ArmDMWritable) compile) :
    CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compile :=
  Eq.subst (motive := fun o => CompileRunsLoaded (armDMWith o) ArmDMExecutable ArmDMWritable compile)
    (funext obs_spec) (by
      intro α β program compiled f eI eO a s call h1 h2 h3 hl h4
      obtain ⟨fs, hr, hpc, hfr, hoom, hk, hc⟩ := h program compiled f eI eO a s call h1 h2 h3 hl h4
      exact ⟨fs, hr, hpc, hfr, hoom, hk, hc, halted_of armDM_haltsW h3 h4 hpc hfr hc⟩)

theorem C_correct_armDM : CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn ArmRA.rv2arm) :=
  armDM_lift (C_correct_rv2arm a64DM (by decide))

theorem C_runs_armDM : CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn ArmRA.rv2arm) :=
  armDM_lift_runs (C_runs_rv2arm a64DM (by decide))

end Proven.Apc.Blocks
