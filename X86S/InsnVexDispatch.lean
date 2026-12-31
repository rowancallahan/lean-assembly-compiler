import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnXsave
import X86S.InsnVex
import X86S.InsnVexImm
import X86S.InsnVexFp
import X86S.InsnVexInt
import X86S.InsnVexFma
import X86S.InsnVexArith
import X86S.InsnAmx

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

noncomputable section
namespace X86S

open ArchSem

namespace Functions

open x86_barrier
open x86_access_type
open option
open exception
open XRM
open X87Class
open Widen32to64
open VexLaneBinImmOp
open Vendor
open SystemState
open StringOp
open SegAccess
open RotateDir
open RepPrefix
open Register
open RMForms
open RM
open ProcessorMode
open PackedWidenOp
open PackedUnaryOp
open PackedTernaryOp
open PackedShiftOp
open PackedNarrowOp
open PackedLaneImmOp
open PackedBinOp
open PTCKind
open PTAccess
open Narrow64to32
open MandatoryPrefix
open LoopVariant
open LegacyArea
open IOForm
open FPCompareResult
open FMAOrder
open ExceptionClass
open EvexVvvv
open EvexRounding
open EvexMasking
open EvexFpImm
open EvexExt
open EvexConversion
open EventKind
open CmpOp
open AesRound
open ALUOp

def dispatch_vex_0f (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | op =>
    (do
      if ((((16 ≤b op) && (op ≤b 23)) || (((40 ≤b op) && (op ≤b 47)) || (((80 ≤b op) && (op ≤b 95)) || ((op == 194) || (op == 198))))) : Bool)
      then (dispatch_vex_0f_fp op pfx)
      else
        (do
          if ((((65 ≤b op) && (op ≤b 66)) || (((68 ≤b op) && (op ≤b 71)) || (((74 ≤b op) && (op ≤b 75)) || (((96 ≤b op) && (op ≤b 119)) || (((124 ≤b op) && (op ≤b 127)) || (((144 ≤b op) && (op ≤b 147)) || (((152 ≤b op) && (op ≤b 153)) || (((196 ≤b op) && (op ≤b 197)) || ((208 ≤b op) && (op ≤b 254)))))))))) : Bool)
          then (dispatch_vex_0f_int op pfx)
          else
            (do
              match op with
              | 174 =>
                (do
                  if ((pfx.vex_l || (((pfx.vex_vvvv != 0) || (bne (get_mandatory_prefix pfx) MP_NONE)) : Bool)) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                  match (reg_field, dest) with
                  | (2, .RM_mem _) => (load_mxcsr (← (read_mem_rm (n := 32) dest)))
                  | (3, .RM_mem _) => (write_mem_rm (n := 32) dest (← readReg MXCSR))
                  | _ => (raise_UD ()))
              | _ => (raise_UD ()))))

def dispatch_vex_0f38 (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | op =>
    (do
      if (((op == 73) || ((op == 75) || ((op == 92) || (op == 94)))) : Bool)
      then (dispatch_amx op pfx)
      else
        (do
          if ((((0 ≤b op) && (op ≤b 15)) || ((op == 19) || (((22 ≤b op) && (op ≤b 26)) || (((28 ≤b op) && (op ≤b 30)) || (((32 ≤b op) && (op ≤b 37)) || (((40 ≤b op) && (op ≤b 65)) || (((69 ≤b op) && (op ≤b 71)) || (((80 ≤b op) && (op ≤b 83)) || (((88 ≤b op) && (op ≤b 90)) || (((120 ≤b op) && (op ≤b 121)) || ((op == 140) || ((op == 142) || (((144 ≤b op) && (op ≤b 147)) || ((op == 207) || (((219 ≤b op) && (op ≤b 223)) || (((242 ≤b op) && (op ≤b 243)) || ((245 ≤b op) && (op ≤b 247)))))))))))))))))) : Bool)
          then (dispatch_vex_0f38_arith op pfx)
          else
            (do
              if (((224 ≤b op) && (op ≤b 239)) : Bool)
              then
                (do
                  let (reg, dest) ← do (fetch_modrm pfx)
                  let m ← (( do
                    match dest with
                    | .RM_mem m => (pure m)
                    | .RM_reg _ => (raise_UD ()) ) : SailM MemRef )
                  let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
                  let addr ← do (seg_linear_write m (Int.tdiv os 8))
                  (check_operand_ac addr (to_bits (l := 4) ((Int.tdiv os 8) -i 1)))
                  let old ← do (read_mem_linear (n := os) addr PT_Write)
                  let cmp ← do (read_gpr_ref (os := os) reg)
                  let src : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                  let sum ← do (pure (old + (← (read_gpr (os := os) src))))
                  (update_flags_sub (old - cmp) old cmp)
                  let cc : cc_idx := (op -i 224)
                  (write_mem_linear (n := (Sail.BitVec.length sum)) addr
                    (blend old sum (← (eval_cc cc))))
                  (write_gpr_ref (os := (Sail.BitVec.length sum)) reg old))
              else
                (do
                  if ((((150 ≤b op) && (op ≤b 159)) || (((166 ≤b op) && (op ≤b 175)) || ((182 ≤b op) && (op ≤b 191)))) : Bool)
                  then (dispatch_vex_0f38_fma op pfx)
                  else (raise_UD ())))))

def VEX_L0 : (BitVec 16) := 0x00FF#16

def VEX_L1 : (BitVec 16) := 0xFF00#16

def VEX_LIG : (BitVec 16) := 0xFFFF#16

def VEX_W0 : (BitVec 16) := 0x0F0F#16

def VEX_W1 : (BitVec 16) := 0xF0F0#16

def VEX_WIG : (BitVec 16) := 0xFFFF#16

def VEX_VVVV : (BitVec 16) := 0xFFFF#16

def VEX_V1111 : (BitVec 16) := 0x3333#16

def VEX_RM : (BitVec 16) := 0xFFFF#16

def VEX_REG : (BitVec 16) := 0x5555#16

def VEX_MEM : (BitVec 16) := 0xAAAA#16

def vex_form (l : (BitVec 16)) (w : (BitVec 16)) (v : (BitVec 16)) (rm : (BitVec 16)) : (BitVec 16) :=
  (l &&& (w &&& (v &&& rm)))

def vex_forms_0f (op : (BitVec 8)) (mp : MandatoryPrefix) : (BitVec 16) :=
  match (op, mp) with
  | (0x10, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x10, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x10, .MP_F3) =>
    ((vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_REG) ||| (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_MEM))
  | (0x10, .MP_F2) =>
    ((vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_REG) ||| (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_MEM))
  | (0x11, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x11, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x11, .MP_F3) =>
    ((vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_REG) ||| (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_MEM))
  | (0x11, .MP_F2) =>
    ((vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_REG) ||| (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_MEM))
  | (0x12, .MP_NONE) =>
    ((vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_REG) ||| (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_MEM))
  | (0x12, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_MEM)
  | (0x12, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x12, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x13, .MP_NONE) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_MEM)
  | (0x13, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_MEM)
  | (0x14, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x14, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x15, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x15, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x16, .MP_NONE) =>
    ((vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_MEM) ||| (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_REG))
  | (0x16, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_MEM)
  | (0x16, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x17, .MP_NONE) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_MEM)
  | (0x17, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_MEM)
  | (0x28, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x28, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x29, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x29, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x2A, .MP_F3) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM)
  | (0x2A, .MP_F2) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM)
  | (0x2B, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_MEM)
  | (0x2B, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_MEM)
  | (0x2C, .MP_F3) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x2C, .MP_F2) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x2D, .MP_F3) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x2D, .MP_F2) => (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x2E, .MP_NONE) => (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_RM)
  | (0x2E, .MP_66) => (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_RM)
  | (0x2F, .MP_NONE) => (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_RM)
  | (0x2F, .MP_66) => (vex_form VEX_LIG VEX_WIG VEX_V1111 VEX_RM)
  | (0x41, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x41, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x42, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x42, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x44, .MP_NONE) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x44, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x45, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x45, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x46, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x46, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x47, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x47, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x4A, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x4A, .MP_66) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x4B, .MP_NONE) => (vex_form VEX_L1 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_REG)
  | (0x4B, .MP_66) => (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_REG)
  | (0x50, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_REG)
  | (0x50, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_REG)
  | (0x51, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x51, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x51, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x51, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x52, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x52, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x53, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x53, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x54, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x54, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x55, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x55, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x56, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x56, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x57, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x57, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x58, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x58, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x58, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x58, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x59, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x59, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x59, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x59, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5A, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x5A, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x5A, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5A, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5B, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x5B, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x5B, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x5C, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5C, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5C, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5C, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5D, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5D, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5D, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5D, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5E, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5E, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5E, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5E, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5F, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5F, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x5F, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x5F, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0x60, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x61, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x62, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x63, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x64, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x65, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x66, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x67, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x68, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x69, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x6A, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x6B, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x6C, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x6D, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x6E, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x6F, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x6F, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x70, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x70, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x70, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x71, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_REG)
  | (0x72, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_REG)
  | (0x73, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_REG)
  | (0x74, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x75, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x76, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x77, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_REG)
  | (0x7C, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x7C, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x7D, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x7D, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0x7E, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x7E, .MP_F3) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM)
  | (0x7F, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x7F, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0x90, .MP_NONE) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x90, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM)
  | (0x91, .MP_NONE) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_MEM)
  | (0x91, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_MEM)
  | (0x92, .MP_NONE) => (vex_form VEX_L0 VEX_W0 VEX_V1111 VEX_REG)
  | (0x92, .MP_66) => (vex_form VEX_L0 VEX_W0 VEX_V1111 VEX_REG)
  | (0x92, .MP_F2) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x93, .MP_NONE) => (vex_form VEX_L0 VEX_W0 VEX_V1111 VEX_REG)
  | (0x93, .MP_66) => (vex_form VEX_L0 VEX_W0 VEX_V1111 VEX_REG)
  | (0x93, .MP_F2) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x98, .MP_NONE) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x98, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x99, .MP_NONE) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0x99, .MP_66) => (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG)
  | (0xAE, .MP_NONE) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_MEM)
  | (0xC2, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xC2, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xC2, .MP_F3) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0xC2, .MP_F2) => (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM)
  | (0xC4, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_RM)
  | (0xC5, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_REG)
  | (0xC6, .MP_NONE) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xC6, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD0, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD0, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD1, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD2, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD3, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD4, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD5, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD6, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM)
  | (0xD7, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_REG)
  | (0xD8, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xD9, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDA, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDB, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDC, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDD, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDE, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xDF, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE0, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE1, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE2, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE3, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE4, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE5, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE6, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0xE6, .MP_F3) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0xE6, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM)
  | (0xE7, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_MEM)
  | (0xE8, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xE9, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xEA, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xEB, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xEC, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xED, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xEE, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xEF, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF0, .MP_F2) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_MEM)
  | (0xF1, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF2, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF3, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF4, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF5, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF6, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF7, .MP_66) => (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_REG)
  | (0xF8, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xF9, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xFA, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xFB, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xFC, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xFD, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | (0xFE, .MP_66) => (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM)
  | _ => (zeros (n := 16))

def vex_forms_0f38 (op : (BitVec 8)) (mp : MandatoryPrefix) : SailM (BitVec 16) := do
  match (op, mp) with
  | (0x00, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x01, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x02, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x03, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x04, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x05, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x06, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x07, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x08, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x09, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x0A, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x0B, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x0C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x0D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x0E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x0F, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x13, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x16, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
  | (0x17, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x18, .MP_66) =>
    (pure ((vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_MEM) ||| (vex_form (VEX_L0 ||| VEX_L1)
          VEX_W0 VEX_V1111 VEX_REG)))
  | (0x19, .MP_66) =>
    (pure ((vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_MEM) ||| (vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_REG)))
  | (0x1A, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_MEM))
  | (0x1C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x1D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x1E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x20, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x21, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x22, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x23, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x24, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x25, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x28, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x29, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x2A, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_MEM))
  | (0x2B, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x2C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_MEM))
  | (0x2D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_MEM))
  | (0x2E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_MEM))
  | (0x2F, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_MEM))
  | (0x30, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x31, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x32, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x33, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x34, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x35, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
  | (0x36, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
  | (0x37, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x38, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x39, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3A, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3B, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x3F, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x40, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0x41, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
  | (0x45, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x46, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x47, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x49, g__0) => (pure (ones (n := 16)))
  | (0x4B, g__1) => (pure (ones (n := 16)))
  | (0x50, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x51, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x52, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x53, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0x58, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x59, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x5A, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_MEM))
  | (0x5C, g__2) => (pure (ones (n := 16)))
  | (0x5E, g__3) => (pure (ones (n := 16)))
  | (0x78, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x79, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
  | (0x8C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x8E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x90, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x91, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x92, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x93, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
  | (0x96, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x97, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x98, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x99, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9A, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9B, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9D, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0x9F, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xA6, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xA7, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xA8, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xA9, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAA, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAB, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAC, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAD, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAE, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xAF, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xB6, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xB7, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xB8, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xB9, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBA, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBB, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBC, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBD, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBE, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xBF, .MP_66) => (pure (vex_form VEX_LIG (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xCF, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
  | (0xDB, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
  | (0xDC, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0xDD, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0xDE, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (0xDF, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
  | (o, .MP_66) =>
    (do
      if (((Sail.BitVec.extractLsb o 7 4) == 0xE#4) : Bool)
      then (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_MEM))
      else
        (do
          match (o, MP_66) with
          | (0xF7, .MP_66) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
          | _ => throw Error.Exit))
  | (0xF2, .MP_NONE) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF3, .MP_NONE) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF5, .MP_NONE) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF5, .MP_F3) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF5, .MP_F2) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF6, .MP_F2) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF7, .MP_NONE) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF7, .MP_F3) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | (0xF7, .MP_F2) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_VVVV VEX_RM))
  | _ => (pure (zeros (n := 16)))

def vex_forms_0f3a (op : (BitVec 8)) (mp : MandatoryPrefix) : SailM (BitVec 16) := do
  match (op, mp) with
  | (op, .MP_66) =>
    (do
      if (((op == 0x00#8) || (op == 0x01#8)) : Bool)
      then do
        (pure (vex_form VEX_L1
            (← do
              if (((← readReg vendor) == Vendor_AMD) : Bool)
              then (pure VEX_WIG)
              else (pure VEX_W1)) VEX_V1111 VEX_RM))
      else
        (do
          match (op, MP_66) with
          | (0x02, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
          | (0x04, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
          | (0x05, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
          | (0x06, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
          | (0x08, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
          | (0x09, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_V1111 VEX_RM))
          | (0x0A, .MP_66) => (pure (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM))
          | (0x0B, .MP_66) => (pure (vex_form VEX_LIG VEX_WIG VEX_VVVV VEX_RM))
          | (0x0C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x0D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x0E, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x0F, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x14, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x15, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x16, .MP_66) =>
            (pure (vex_form VEX_L0
                (← do
                  if ((((← readReg vendor) == Vendor_AMD) && (bne (← readReg cur_mode) LongMode)) : Bool)
                  then (pure VEX_W0)
                  else (pure VEX_WIG)) VEX_V1111 VEX_RM))
          | (0x17, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x18, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
          | (0x19, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_RM))
          | (0x1D, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_V1111 VEX_RM))
          | (0x20, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_RM))
          | (0x21, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_RM))
          | (0x22, .MP_66) =>
            (pure (vex_form VEX_L0
                (← do
                  if ((((← readReg vendor) == Vendor_AMD) && (bne (← readReg cur_mode) LongMode)) : Bool)
                  then (pure VEX_W0)
                  else (pure VEX_WIG)) VEX_VVVV VEX_RM))
          | (0x30, .MP_66) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG))
          | (0x31, .MP_66) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG))
          | (0x32, .MP_66) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG))
          | (0x33, .MP_66) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_REG))
          | (0x38, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
          | (0x39, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_V1111 VEX_RM))
          | (0x40, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x41, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_VVVV VEX_RM))
          | (0x42, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x44, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_WIG VEX_VVVV VEX_RM))
          | (0x46, .MP_66) => (pure (vex_form VEX_L1 VEX_W0 VEX_VVVV VEX_RM))
          | (0x4A, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
          | (0x4B, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
          | (0x4C, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W0 VEX_VVVV VEX_RM))
          | (0x60, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x61, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x62, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0x63, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | (0xCE, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W1 VEX_VVVV VEX_RM))
          | (0xCF, .MP_66) => (pure (vex_form (VEX_L0 ||| VEX_L1) VEX_W1 VEX_VVVV VEX_RM))
          | (0xDF, .MP_66) => (pure (vex_form VEX_L0 VEX_WIG VEX_V1111 VEX_RM))
          | _ => (pure (zeros (n := 16)))))
  | (0xF0, .MP_F2) => (pure (vex_form VEX_L0 (VEX_W0 ||| VEX_W1) VEX_V1111 VEX_RM))
  | _ => (pure (zeros (n := 16)))

def vex_peek_modrm (_ : Unit) : SailM (BitVec 8) := do
  let modrm ← do (fetch 1)
  writeReg decode_pos (BitVec.subInt (← readReg decode_pos) 1)
  (pure modrm)

/-- Type quantifiers: map : Nat, 0 ≤ map ∧ map ≤ 31 -/
def check_vector_fxsave (map : Nat) (opcode : (BitVec 8)) : SailM Unit := do
  if ((((← readReg vendor) == Vendor_Intel) && ((map == 1) && (opcode == 0xAE#8))) : Bool)
  then
    (do
      let modrm ← do (peek_modrm ())
      if ((((Sail.BitVec.extractLsb modrm 7 6) != 0b11#2) && ((Sail.BitVec.extractLsb modrm 5 4) == 0b00#2)) : Bool)
      then (check_cr0_x87 ())
      else (pure ()))
  else (pure ())

/-- Type quantifiers: map : Nat, 0 ≤ map ∧ map ≤ 31 -/
def vex_form_valid (map : Nat) (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Bool := do
  let mp := (get_mandatory_prefix pfx)
  let forms ← (( do
    match map with
    | 1 => (pure (vex_forms_0f opcode mp))
    | 2 => (vex_forms_0f38 opcode mp)
    | 3 => (vex_forms_0f3a opcode mp)
    | _ => (pure (zeros (n := 16))) ) : SailM (BitVec 16) )
  if ((forms == (zeros (n := 16))) : Bool)
  then (pure false)
  else
    (do
      let mem ← (( do
        if (((map == 1) && (opcode == 0x77#8)) : Bool)
        then (pure false)
        else (pure ((Sail.BitVec.extractLsb (← (vex_peek_modrm ())) 7 6) != 0b11#2)) ) : SailM
        Bool )
      let i : Nat :=
        ((((if (pfx.vex_l : Bool)
              then 8
              else 0) +i (if (pfx.vex_w : Bool)
              then 4
              else 0)) +i (if ((pfx.vex_vvvv != 0) : Bool)
            then 2
            else 0)) +i (if (mem : Bool)
          then 1
          else 0))
      (pure ((BitVec.access forms i) == 1#1)))

/-- Type quantifiers: digit : Nat, map : Nat, 0 ≤ map ∧ map ≤ 31, 0 ≤ digit ∧ digit ≤ 7 -/
def vex_digit_valid (map : Nat) (opcode : (BitVec 8)) (digit : Nat) : Bool :=
  match (map, opcode) with
  | (1, 0x71) => ((digit == 2) || ((digit == 4) || (digit == 6)))
  | (1, 0x72) => ((digit == 2) || ((digit == 4) || (digit == 6)))
  | (1, 0x73) => ((digit == 2) || ((digit == 3) || ((digit == 6) || (digit == 7))))
  | (1, 0xAE) => ((digit == 2) || (digit == 3))
  | _ => true

/-- Type quantifiers: op : Nat, map : Nat, 0 ≤ map ∧ map ≤ 31, 0 ≤ op ∧ op ≤ 255 -/
def vex_opmask_insn (map : Nat) (op : Nat) : Bool :=
  match map with
  | 1 =>
    (((65 ≤b op) && (op ≤b 75)) || (((144 ≤b op) && (op ≤b 147)) || ((op == 152) || (op == 153))))
  | 3 => ((48 ≤b op) && (op ≤b 51))
  | _ => false

/-- Type quantifiers: op : Nat, map : Nat, 0 ≤ map ∧ map ≤ 31, 0 ≤ op ∧ op ≤ 255 -/
def vex_opmask_feature_present (map : Nat) (op : Nat) (pfx : Prefixes) : SailM Bool := do
  let mp := (get_mandatory_prefix pfx)
  if ((map == 3) : Bool)
  then
    (do
      if (((op == 49) || (op == 51)) : Bool)
      then readReg has_avx512bw
      else
        (do
          if (pfx.vex_w : Bool)
          then readReg has_avx512f
          else readReg has_avx512dq))
  else
    (do
      if ((op == 75) : Bool)
      then
        (do
          if ((mp == MP_66) : Bool)
          then readReg has_avx512f
          else readReg has_avx512bw)
      else
        (do
          if (((mp == MP_F2) || pfx.vex_w) : Bool)
          then readReg has_avx512bw
          else
            (do
              if (((mp == MP_66) || ((op == 74) || (op == 153))) : Bool)
              then readReg has_avx512dq
              else readReg has_avx512f)))

/-- Type quantifiers: map : Nat, 0 ≤ map ∧ map ≤ 31 -/
def vex_feature_present (map : Nat) (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Bool := do
  let op : Nat := (BitVec.toNatInt opcode)
  if ((vex_opmask_insn map op) : Bool)
  then (vex_opmask_feature_present map op pfx)
  else
    (do
      match map with
      | 2 =>
        (do
          match op with
          | 19 => readReg has_f16c
          | op =>
            (do
              if (((80 ≤b op) && (op ≤b 83)) : Bool)
              then readReg has_avx_vnni
              else
                (do
                  if ((((150 ≤b op) && (op ≤b 159)) || (((166 ≤b op) && (op ≤b 175)) || ((182 ≤b op) && (op ≤b 191)))) : Bool)
                  then readReg has_fma
                  else
                    (do
                      match op with
                      | 207 => readReg has_gfni
                      | op =>
                        (do
                          if (((224 ≤b op) && (op ≤b 239)) : Bool)
                          then do
                            (pure ((← readReg has_cmpccxadd) && ((← readReg cur_mode) == LongMode)))
                          else
                            (do
                              match op with
                              | 219 => readReg has_aesni
                              | op =>
                                (do
                                  if (((220 ≤b op) && (op ≤b 223)) : Bool)
                                  then
                                    (do
                                      if (pfx.vex_l : Bool)
                                      then readReg has_vaes
                                      else readReg has_aesni)
                                  else (pure true))))))))
      | 3 =>
        (do
          match op with
          | 29 => readReg has_f16c
          | 68 =>
            (do
              if (pfx.vex_l : Bool)
              then readReg has_vpclmulqdq
              else readReg has_pclmulqdq)
          | op =>
            (do
              if (((op == 206) || (op == 207)) : Bool)
              then readReg has_gfni
              else
                (do
                  match op with
                  | 223 => readReg has_aesni
                  | _ => (pure true))))
      | _ => (pure true))

/-- Type quantifiers: map : Nat, 0 ≤ map ∧ map ≤ 31 -/
def vex_check_form (map : Nat) (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Prefixes := do
  if ((! (← (vex_form_valid map opcode pfx))) : Bool)
  then (raise_UD ())
  else (pure ())
  let pfx ← do
    if ((bne (← readReg cur_mode) LongMode) : Bool)
    then (pure { pfx with vex_vvvv := (Int.tmod pfx.vex_vvvv 8) })
    else (pure pfx)
  let op : Nat := (BitVec.toNatInt opcode)
  let pfx ← (( do
    if (((map != 1) || (op != 119)) : Bool)
    then
      (do
        let modrm ← do (vex_peek_modrm ())
        if ((! (vex_digit_valid map opcode (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3)))) : Bool)
        then (raise_UD ())
        else (pure ())
        if (((map == 2) && ((144 ≤b op) && (op ≤b 147))) : Bool)
        then
          (do
            if ((((Sail.BitVec.extractLsb modrm 2 0) != 0b100#3) || (← do
                   (pure ((← (get_address_size pfx)) == 16)))) : Bool)
            then (raise_UD ())
            else (pure ())
            let sib ← do (peek_sib ())
            let dst : simd_idx :=
              (BitVec.toNatInt (pfx.rex_r +++ (Sail.BitVec.extractLsb modrm 5 3)))
            let index : simd_idx :=
              (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
            let mask : simd_idx := pfx.vex_vvvv
            if (((dst == index) || ((dst == mask) || (index == mask))) : Bool)
            then (raise_UD ())
            else (pure ()))
        else (pure ())
        let k_reg : Bool :=
          match map with
          | 1 =>
            (((65 ≤b op) && ((op ≤b 71) && (op != 67))) || ((op == 74) || ((op == 75) || (((144 ≤b op) && (op ≤b 146)) || ((op == 152) || (op == 153))))))
          | 3 => ((48 ≤b op) && (op ≤b 51))
          | _ => false
        let k_vvvv : Bool := (k_reg && ((map == 1) && ((op != 68) && (op <b 144))))
        if (((k_reg && (pfx.rex_r == 1#1)) || (k_vvvv && ((pfx.vex_vvvv ≥b 8) : Bool))) : Bool)
        then
          (do
            if (((← readReg vendor) == Vendor_Intel) : Bool)
            then (raise_UD ())
            else (pure ())
            (pure { pfx with rex_r := 0#1, vex_vvvv := (Int.tmod pfx.vex_vvvv 8) }))
        else (pure pfx))
    else (pure pfx) ) : SailM Prefixes )
  if ((! (← (vex_feature_present map opcode pfx))) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((vex_opmask_insn map op) && (! (← (avx512_enabled ())))) : Bool)
  then (raise_UD ())
  else (pure ())
  (pure pfx)

def fetch_reserved_vex_0f (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op := (BitVec.toNatInt opcode)
  if ((((4 ≤b op) && (op ≤b 12)) || ((op == 14) || ((op == 15) || (((36 ≤b op) && (op ≤b 39)) || (((48 ≤b op) && (op ≤b 63)) || ((op == 119) || (((160 ≤b op) && (op ≤b 162)) || (((168 ≤b op) && (op ≤b 170)) || ((200 ≤b op) && (op ≤b 207)))))))))) : Bool)
  then (pure ())
  else
    (do
      if (((32 ≤b op) && (op ≤b 35)) : Bool)
      then
        (do
          let _ ← (( do (fetch 1) ) : SailM byte )
          (pure ()))
      else
        (do
          if (((128 ≤b op) && (op ≤b 143)) : Bool)
          then
            (do
              if (((bne (← readReg cur_mode) LongMode) && ((← (get_cs_db ())) == 0#1)) : Bool)
              then
                (do
                  let _ ← (( do (fetch 2) ) : SailM (BitVec 16) )
                  (pure ()))
              else
                (do
                  let _ ← (( do (fetch 4) ) : SailM (BitVec 32) )
                  (pure ())))
          else
            (do
              let _ ← do (fetch_modrm_raw pfx)
              if ((((112 ≤b op) && (op ≤b 115)) || ((op == 164) || ((op == 172) || ((op == 186) || ((op == 194) || ((196 ≤b op) && (op ≤b 198))))))) : Bool)
              then
                (do
                  let _ ← (( do (fetch 1) ) : SailM byte )
                  (pure ()))
              else (pure ()))))

def dispatch_vex_with_byte2 (first_byte : (BitVec 8)) (b1 : (BitVec 8)) (lpfx : Prefixes) : SailM Unit := do
  let unavailable :=
    ((first_byte == 0xC4#8) && (lpfx.has_rex || (((Sail.BitVec.extractLsb b1 4 0) == 0b00000#5) || ((Sail.BitVec.extractLsb
              b1 4 2) != 0b000#3))))
  if (((first_byte == 0xC4#8) && ((((← readReg vendor) == Vendor_AMD) && lpfx.has_rex) || (((← readReg vendor) == Vendor_Intel) && ((Sail.BitVec.extractLsb
               b1 1 0) == 0b00#2)))) : Bool)
  then
    (do
      let _ ← do (modrm_rm b1 lpfx)
      (raise_UD ()))
  else (pure ())
  if (((! unavailable) && ((vex_after_legacy_prefix lpfx) || (((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)))) : Bool)
  then (raise_UD ())
  else (pure ())
  let (pfx, map) ← (( do
    if ((first_byte == 0xC5#8) : Bool)
    then (pure (decode_vex2 b1))
    else
      (do
        let b2 ← do (fetch 1)
        (decode_vex3 b1 b2)) ) : SailM (Prefixes × Nat) )
  let pfx := { pfx with seg_override := lpfx.seg_override, has_adsize := lpfx.has_adsize }
  let opcode ← do (fetch 1)
  if (unavailable : Bool)
  then
    (do
      if ((((← readReg vendor) == Vendor_Intel) && ((Sail.BitVec.extractLsb b1 1 0) == 0b01#2)) : Bool)
      then (fetch_reserved_vex_0f opcode pfx)
      else
        (do
          let _ ← do (fetch_modrm_raw pfx)
          if ((((← readReg vendor) == Vendor_Intel) && ((Sail.BitVec.extractLsb b1 1 0) == 0b11#2)) : Bool)
          then
            (do
              let _ ← (( do (fetch 1) ) : SailM byte )
              (pure ()))
          else (pure ()))
      (raise_UD ()))
  else (pure ())
  (check_vector_fxsave map opcode)
  let pfx ← do (vex_check_form map opcode pfx)
  let op : Nat := (BitVec.toNatInt opcode)
  let gpr_or_amx : Bool :=
    match map with
    | 2 =>
      (((224 ≤b op) && (op ≤b 239)) || (((242 ≤b op) && (op ≤b 247)) || ((op == 73) || ((op == 75) || ((op == 92) || (op == 94))))))
    | 3 => (op == 240)
    | _ => false
  if ((! gpr_or_amx) : Bool)
  then
    (do
      if ((((← readReg vendor) == Vendor_AMD) && ((map == 1) && (opcode == 0xAE#8))) : Bool)
      then
        (do
          if ((((BitVec.access (← readReg XCR0_SUPPORTED) 2) == 0#1) || ((BitVec.access
                   (← readReg CR4) 18) == 0#1)) : Bool)
          then (raise_UD ())
          else (pure ())
          (check_cr0_sse ()))
      else
        (do
          if ((! (← (avx_enabled ()))) : Bool)
          then (raise_UD ())
          else (pure ())
          (check_cr0_em_vex ())
          (check_cr0_ts ())))
  else (pure ())
  match map with
  | 1 => (dispatch_vex_0f opcode pfx)
  | 2 => (dispatch_vex_0f38 opcode pfx)
  | 3 => (dispatch_vex_0f3a opcode pfx)
  | _ => (raise_UD ())

def dispatch_vex (first_byte : (BitVec 8)) (lpfx : Prefixes) : SailM Unit := do
  let b1 ← do (fetch 1)
  (dispatch_vex_with_byte2 first_byte b1 lpfx)

