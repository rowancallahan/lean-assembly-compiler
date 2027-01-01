/- Sample values for the 74 functions that the Sail model leaves open. Only check.sh uses them. -/
import Link.Qemu
import Link.SameMeaning
import Restricted.KernelSafe
import Restricted.KernelOneRound
import Restricted.KernelTwo
import Restricted.KernelServes
import Restricted.AlikeUp
import Restricted.AlikeKernel
import Link.Proved
import Link.Learns
import Link.Witness2
import Link.LearnsProved
import Link.Second
import Link.Walk
import Clock.Stuck
import Clock.Induct
import Clock.Pair
import Link.LearnsReal
namespace OpenValues
noncomputable def v0 : type_of% @cancel_reservation := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v1 : type_of% @get_16_random_bits := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v2 : type_of% @load_reservation := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v3 : type_of% @match_reservation := by intros; first | exact pure () | exact pure 0 | exact default | exact false
def v4.{u} {α : Sort u} (_ : α) : LeanRV64D.SailM Unit := pure ()
noncomputable def v5 : type_of% @riscv_f16Add := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v6 : type_of% @riscv_f16Div := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v7 : type_of% @riscv_f16Eq := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v8 : type_of% @riscv_f16Le := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v9 : type_of% @riscv_f16Le_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v10 : type_of% @riscv_f16Lt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v11 : type_of% @riscv_f16Lt_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v12 : type_of% @riscv_f16Mul := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v13 : type_of% @riscv_f16MulAdd := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v14 : type_of% @riscv_f16Sqrt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v15 : type_of% @riscv_f16Sub := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v16 : type_of% @riscv_f16ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v17 : type_of% @riscv_f16ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v18 : type_of% @riscv_f16ToI32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v19 : type_of% @riscv_f16ToI64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v20 : type_of% @riscv_f16ToUi32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v21 : type_of% @riscv_f16ToUi64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v22 : type_of% @riscv_f16roundToInt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v23 : type_of% @riscv_f32Add := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v24 : type_of% @riscv_f32Div := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v25 : type_of% @riscv_f32Eq := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v26 : type_of% @riscv_f32Le := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v27 : type_of% @riscv_f32Le_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v28 : type_of% @riscv_f32Lt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v29 : type_of% @riscv_f32Lt_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v30 : type_of% @riscv_f32Mul := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v31 : type_of% @riscv_f32MulAdd := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v32 : type_of% @riscv_f32Sqrt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v33 : type_of% @riscv_f32Sub := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v34 : type_of% @riscv_f32ToBF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v35 : type_of% @riscv_f32ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v36 : type_of% @riscv_f32ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v37 : type_of% @riscv_f32ToI32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v38 : type_of% @riscv_f32ToI64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v39 : type_of% @riscv_f32ToUi32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v40 : type_of% @riscv_f32ToUi64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v41 : type_of% @riscv_f32roundToInt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v42 : type_of% @riscv_f64Add := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v43 : type_of% @riscv_f64Div := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v44 : type_of% @riscv_f64Eq := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v45 : type_of% @riscv_f64Le := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v46 : type_of% @riscv_f64Le_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v47 : type_of% @riscv_f64Lt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v48 : type_of% @riscv_f64Lt_quiet := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v49 : type_of% @riscv_f64Mul := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v50 : type_of% @riscv_f64MulAdd := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v51 : type_of% @riscv_f64Sqrt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v52 : type_of% @riscv_f64Sub := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v53 : type_of% @riscv_f64ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v54 : type_of% @riscv_f64ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v55 : type_of% @riscv_f64ToI32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v56 : type_of% @riscv_f64ToI64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v57 : type_of% @riscv_f64ToUi32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v58 : type_of% @riscv_f64ToUi64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v59 : type_of% @riscv_f64roundToInt := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v60 : type_of% @riscv_i32ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v61 : type_of% @riscv_i32ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v62 : type_of% @riscv_i32ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v63 : type_of% @riscv_i64ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v64 : type_of% @riscv_i64ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v65 : type_of% @riscv_i64ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v66 : type_of% @riscv_ui32ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v67 : type_of% @riscv_ui32ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v68 : type_of% @riscv_ui32ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v69 : type_of% @riscv_ui64ToF16 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v70 : type_of% @riscv_ui64ToF32 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v71 : type_of% @riscv_ui64ToF64 := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v72 : type_of% @sys_enable_experimental_extensions := by intros; first | exact pure () | exact pure 0 | exact default | exact false
noncomputable def v73 : type_of% @valid_reservation := by intros; first | exact pure () | exact pure 0 | exact default | exact false
end OpenValues
#print axioms OpenValues.v0
