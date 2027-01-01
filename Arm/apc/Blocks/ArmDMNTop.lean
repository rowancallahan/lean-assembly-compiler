/- **The native AArch64 compile (`compileNative`: C's front end, then GenArm) on DeepMind's AArch64 model**, stated
against `Proven.Top.armDM` as `CompileCorrectLoaded` / `CompileRunsLoaded` like `C_correct_armDM` (ArmDMTop.lean), from
the generic `C_correct_native` / `C_runs_native` (Nano/Main/NativeTop.lean) and `a64DMN` (A64DMN.lean).  Still
parameterised by the bundle `NativeTemplatesOK armDM XD WD` (the template runs and the Gen/GenArm lockstep, M3). -/
import Nano.Main.NativeTop
import Blocks.A64DMN
import Blocks.ArmDMTop
namespace Proven.Apc.Blocks
open Proven.Top Proven.Top.Alloc NanoMain

theorem C_correct_native_armDM (H : ∀ ret b, NativeTemplatesOK (masked armDM ret b) XD (JT.notAt ret WD)) :
    CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNative :=
  armDM_lift fun ret b => C_correct_native (JT.maskedA64N a64DMNi) (H ret b) (Nat.le_refl (2 ^ 31))

theorem C_runs_native_armDM (H : ∀ ret b, NativeTemplatesOK (masked armDM ret b) XD (JT.notAt ret WD)) :
    CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable compileNative :=
  armDM_lift_runs fun ret b => C_runs_native (JT.maskedA64N a64DMNi) (H ret b) (Nat.le_refl (2 ^ 31))

end Proven.Apc.Blocks
