/- Halting on DeepMind's AArch64 model: at a PC whose byte is unmapped (`observe` memory = none), `fetchMem` fails
(`canExec` needs the byte's permission), so the machine takes no step. -/
import Spec.ARM.DeepMind
import Nano.Main.HaltFrame

namespace Proven.Top

theorem armDM_perm_none {s : Arm64.State} {pc : UInt64} (hpc : (armDM.observe s).programCounter = pc)
    (h : (armDM.observe s).memory pc = none) : s.mem.perm s.pc = none := by
  subst hpc
  simp only [armDM, armDMObserve] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hn
    simpa using hn

/-- **no step at an unmapped PC** -/
theorem armDM_step_none {s : Arm64.State} {pc : UInt64} (hpc : (armDM.observe s).programCounter = pc)
    (h : (armDM.observe s).memory pc = none) : armDM.step s = none := by
  have hp := armDM_perm_none hpc h
  have hx : s.mem.canExec s.pc 4 = false := by
    simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, hp]
  show armDMStep s = none
  unfold armDMStep
  split
  · simp [Arm64.Program.fetchMem, hx]
  · rfl

theorem armDM_halts : HaltsAbsent armDM := fun _ _ _ _ hm => armDM_step_none rfl hm

end Proven.Top
