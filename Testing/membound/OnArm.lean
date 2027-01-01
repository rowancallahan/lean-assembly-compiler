/- Testing/membound/OnArm: the same for nano's AArch64 compiler `compileNano` on DeepMind's model.  No hypothesis. -/
import Serve
import Arm
import Blocks.ArmDMRelease

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem arm_bytes : ∀ q ∈ fronts, (C.e71 q.1 q.2).length ≠ 0 ∧ (C.e71 q.1 q.2).length ≤ 2 ^ 20 := by
  intro q hq
  simp only [fronts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem arm_gives : Gives genNano := gives_of C.e71 arm_bytes

theorem compileNano_serves : CompileServes compileNano SrcC.mk := serves_gen arm_gives

theorem compileNano_ends : Ends armDM ArmDMExecutable ArmDMWritable compileNano :=
  ends_gen Proven.Apc.Blocks.C_correct_native_release_armDM
    (fun code input ol wl small fit => StartWitness.arm_start_exists code input ol wl (by omega) fit) arm_gives

/-- PLANTED: the right output with an error number (-34, -12) or with the 1 of before 2027 is refused -/
theorem compileNano_right_must_say_0 : ¬ RightButSays armDM ArmDMExecutable ArmDMWritable compileNano outputFlag ∧ ¬ RightButSays armDM ArmDMExecutable ArmDMWritable compileNano oomFlag ∧ ¬ RightButSays armDM ArmDMExecutable ArmDMWritable compileNano 1 :=
  ⟨right_must_say_0 compileNano_ends (by decide), right_must_say_0 compileNano_ends (by decide), right_must_say_0 compileNano_ends (by decide)⟩

/-- **the two statements stand together**: correct, and it serves the listed programs -/
theorem compileNano_correct_serves : (CompileCorrectLoaded armDM ArmDMExecutable ArmDMWritable compileNano) ∧ (CompileServes compileNano SrcC.mk) := ⟨Proven.Apc.Blocks.C_correct_native_release_armDM, compileNano_serves⟩

theorem compileNano_long : EndsLong armDM ArmDMExecutable ArmDMWritable compileNano := ends_long_gen Proven.Apc.Blocks.C_reports_native_release_armDM
    (fun code input ol wl small fit => StartWitness.arm_start_exists code input ol wl (by omega) fit) arm_gives

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileNano_other_refused : ¬ SaysOther armDM ArmDMExecutable ArmDMWritable compileNano 0 ∧
    ¬ SaysOther armDM ArmDMExecutable ArmDMWritable compileNano oomFlag ∧ ¬ SaysOther armDM ArmDMExecutable ArmDMWritable compileNano 0xFFFFFFFFFFFFFFFD :=
  ⟨says_other_refused compileNano_long (by decide), says_other_refused compileNano_long (by decide), says_other_refused compileNano_long (by decide)⟩

theorem compileNano_small : EndsSmall armDM ArmDMExecutable ArmDMWritable compileNano := ends_small_gen Proven.Apc.Blocks.C_reports_native_release_armDM
    (fun code input ol wl small fit => StartWitness.arm_start_exists code input ol wl (by omega) fit) arm_gives

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileNano_small_other_refused : ¬ SmallSaysOther armDM ArmDMExecutable ArmDMWritable compileNano 0 ∧
    ¬ SmallSaysOther armDM ArmDMExecutable ArmDMWritable compileNano outputFlag ∧ ¬ SmallSaysOther armDM ArmDMExecutable ArmDMWritable compileNano 0xFFFFFFFFFFFFFFFF :=
  ⟨small_other_refused compileNano_small (by decide), small_other_refused compileNano_small (by decide), small_other_refused compileNano_small (by decide)⟩

theorem compileNano_wrong_refused : Refused compileNano := wrong_refused _

#print axioms compileNano_serves
#print axioms compileNano_ends
#print axioms compileNano_right_must_say_0
#print axioms compileNano_wrong_refused
#print axioms compileNano_correct_serves
#print axioms compileNano_long
#print axioms compileNano_other_refused
#print axioms compileNano_small
#print axioms compileNano_small_other_refused
end MemBound
