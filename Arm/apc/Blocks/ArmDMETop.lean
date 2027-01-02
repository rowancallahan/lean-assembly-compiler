/- **The native AArch64 compile, option E (`compileOn enc`: C, then a translator `enc` of Gen's bytes that meets
`EncOKN`, i.e. emits the specification encoder `natEncJ`'s bytes) on DeepMind's AArch64 model**, against
`Proven.Top.armDM` as `CompileCorrectLoaded` / `CompileRunsLoaded` like `C_correct_armDM` (ArmDMTop.lean), from the
generic `C_correct_nativeE` / `C_runs_nativeE` (Nano/Main/NativeEnc.lean) and `a64DMN`.  The only premise left is
`EncOKN enc` (the nano translator's program proof). -/
import Nano.Main.NativeEnc
import Blocks.A64DMN
import Blocks.ArmDMTop
namespace Proven.Apc.Blocks
open Proven.Top Proven.Top.Alloc NanoMain

theorem C_correct_nativeE_armDM (enc : List UInt8 → List UInt8) (hE : EncOKN enc) :
    CompileCorrectLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn enc) :=
  armDM_lift fun _ _ => C_correct_nativeE (JT.maskedA64N a64DMNi) enc hE (Nat.le_refl (2 ^ 31))

theorem C_runs_nativeE_armDM (enc : List UInt8 → List UInt8) (hE : EncOKN enc) :
    CompileRunsLoaded Proven.Top.armDM ArmDMExecutable ArmDMWritable (compileOn enc) :=
  armDM_lift_runs fun _ _ => C_runs_nativeE (JT.maskedA64N a64DMNi) enc hE (Nat.le_refl (2 ^ 31))

end Proven.Apc.Blocks
