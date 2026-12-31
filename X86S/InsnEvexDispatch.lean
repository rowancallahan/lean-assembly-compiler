import X86S.Flow
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnVexDispatch
import X86S.InsnEvexFp
import X86S.InsnEvexInt
import X86S.InsnEvexFma
import X86S.InsnEvexPerm
import X86S.InsnEvexArith
import X86S.InsnEvexFp16
import X86S.InsnEvexImm
import X86S.InsnEvexForms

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

def decode_evex_with_p0 (p0 : (BitVec 8)) : SailM (Prefixes × Nat) := do
  let p1 ← do (fetch 1)
  let p2 ← do (fetch 1)
  if ((((BitVec.access p0 3) == 1#1) || ((BitVec.access p1 2) == 0#1)) : Bool)
  then (raise_UD ())
  else (pure ())
  let legacy ← (( do (pure (bne (← readReg cur_mode) LongMode)) ) : SailM Bool )
  let mmm : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb p0 2 0))
  let pfx ← do
    (pure { (default_prefixes ()) with evex_present := true, has_rex := true, rex_r := (Complement.complement
          (BitVec.access p0 7)), rex_x := (Complement.complement (BitVec.access p0 6)), rex_b := if (legacy : Bool)
        then 0#1
        else (Complement.complement (BitVec.access p0 5)), evex_rr := if (legacy : Bool)
        then 0#1
        else (Complement.complement (BitVec.access p0 4)), rex_w := ((BitVec.access p1 7) == 1#1), vex_w := ((BitVec.access
            p1 7) == 1#1), evex_vvvvv := ← if ((legacy && ((← readReg vendor) == Vendor_AMD)) : Bool)
        then (pure (BitVec.toNatInt (Complement.complement (Sail.BitVec.extractLsb p1 6 3))))
        else
          (pure (BitVec.toNatInt
              (Complement.complement ((BitVec.access p2 3) +++ (Sail.BitVec.extractLsb p1 6 3))))), has_opsize := ((Sail.BitVec.extractLsb
            p1 1 0) == 0b01#2), has_rep := ((Sail.BitVec.extractLsb p1 1 0) == 0b10#2), has_repne := ((Sail.BitVec.extractLsb
            p1 1 0) == 0b11#2), evex_z := (BitVec.access p2 7), evex_ll := (BitVec.toNatInt
          (Sail.BitVec.extractLsb p2 6 5)), evex_b := ((BitVec.access p2 4) == 1#1), evex_aaa := (BitVec.toNatInt
          (Sail.BitVec.extractLsb p2 2 0)), vex_present := true })
  (pure (pfx, mmm))

def dispatch_evex_0f (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | op =>
    (do
      if ((((16 ≤b op) && (op ≤b 23)) || (((40 ≤b op) && (op ≤b 47)) || ((op == 81) || (((84 ≤b op) && (op ≤b 95)) || (((120 ≤b op) && (op ≤b 123)) || ((op == 194) || ((op == 198) || (op == 230)))))))) : Bool)
      then (dispatch_evex_fp op pfx)
      else
        (do
          if ((((96 ≤b op) && (op ≤b 118)) || (((126 ≤b op) && (op ≤b 127)) || (((196 ≤b op) && (op ≤b 197)) || (((209 ≤b op) && (op ≤b 214)) || (((216 ≤b op) && (op ≤b 229)) || (((231 ≤b op) && (op ≤b 239)) || (((241 ≤b op) && (op ≤b 246)) || ((248 ≤b op) && (op ≤b 254))))))))) : Bool)
          then (dispatch_evex_int op pfx)
          else (raise_UD ())))

def dispatch_evex_0f38 (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | op =>
    (do
      if ((((44 ≤b op) && (op ≤b 45)) || (((66 ≤b op) && (op ≤b 67)) || (((76 ≤b op) && (op ≤b 79)) || (((144 ≤b op) && (op ≤b 147)) || (((150 ≤b op) && (op ≤b 163)) || (((166 ≤b op) && (op ≤b 175)) || (((180 ≤b op) && (op ≤b 191)) || (((198 ≤b op) && (op ≤b 200)) || (((202 ≤b op) && (op ≤b 205)) || ((op == 207) || ((220 ≤b op) && (op ≤b 223)))))))))))) : Bool)
      then (dispatch_evex_fma op pfx)
      else
        (do
          if (((op == 0) || (((12 ≤b op) && (op ≤b 13)) || ((op == 22) || (((24 ≤b op) && (op ≤b 27)) || ((op == 42) || ((op == 54) || ((op == 58) || (((88 ≤b op) && (op ≤b 91)) || (((98 ≤b op) && (op ≤b 101)) || (((117 ≤b op) && (op ≤b 127)) || (((136 ≤b op) && (op ≤b 139)) || ((op == 141) || (op == 143))))))))))))) : Bool)
          then (dispatch_evex_perm op pfx)
          else
            (do
              if (((op == 4) || ((op == 11) || (((16 ≤b op) && (op ≤b 21)) || (((28 ≤b op) && (op ≤b 41)) || ((op == 43) || (((48 ≤b op) && (op ≤b 53)) || (((55 ≤b op) && (op ≤b 57)) || (((59 ≤b op) && (op ≤b 64)) || (((68 ≤b op) && (op ≤b 71)) || (((80 ≤b op) && (op ≤b 85)) || ((op == 104) || ((op == 102) || (((112 ≤b op) && (op ≤b 115)) || ((op == 131) || (op == 196))))))))))))))) : Bool)
              then (dispatch_evex_arith op pfx)
              else (raise_UD ()))))

def dispatch_evex_0f3a (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  (dispatch_evex_imm op pfx)

def dispatch_evex_with_p0 (p0 : (BitVec 8)) (lpfx : Prefixes) : SailM Unit := do
  if ((((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)) : Bool)
  then (raise_UD ())
  else (pure ())
  let (pfx, mmm) ← do (decode_evex_with_p0 p0)
  let pfx := { pfx with seg_override := lpfx.seg_override, has_adsize := lpfx.has_adsize }
  let opcode ← do (fetch 1)
  (check_vector_fxsave mmm opcode)
  if ((! (← (avx512_enabled ()))) : Bool)
  then (raise_UD ())
  else (pure ())
  let pfx ← do (evex_check_form mmm opcode pfx)
  (check_cr0_em_vex ())
  (check_cr0_ts ())
  match mmm with
  | 1 => (dispatch_evex_0f opcode pfx)
  | 2 => (dispatch_evex_0f38 opcode pfx)
  | 3 => (dispatch_evex_0f3a opcode pfx)
  | 5 => (dispatch_evex_map5 opcode pfx)
  | 6 => (dispatch_evex_map6 opcode pfx)
  | _ => (raise_UD ())

def dispatch_evex (lpfx : Prefixes) : SailM Unit := do
  let p0 ← do (fetch 1)
  (dispatch_evex_with_p0 p0 lpfx)

