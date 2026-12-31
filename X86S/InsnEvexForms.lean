import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnEvex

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

def undefined_EvexVvvv (_ : Unit) : SailM EvexVvvv := do
  (internal_pick [V_REG, V_NONE, V_VSIB])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def EvexVvvv_of_num (arg_ : Nat) : EvexVvvv :=
  match arg_ with
  | 0 => V_REG
  | 1 => V_NONE
  | _ => V_VSIB

def num_of_EvexVvvv (arg_ : EvexVvvv) : Int :=
  match arg_ with
  | .V_REG => 0
  | .V_NONE => 1
  | .V_VSIB => 2

def undefined_EvexMasking (_ : Unit) : SailM EvexMasking := do
  (internal_pick [K_NONE, K_NONE_RM, K_NONE_K, K_MERGE, K_ZERO, K_ZERO_RM])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 5 -/
def EvexMasking_of_num (arg_ : Nat) : EvexMasking :=
  match arg_ with
  | 0 => K_NONE
  | 1 => K_NONE_RM
  | 2 => K_NONE_K
  | 3 => K_MERGE
  | 4 => K_ZERO
  | _ => K_ZERO_RM

def num_of_EvexMasking (arg_ : EvexMasking) : Int :=
  match arg_ with
  | .K_NONE => 0
  | .K_NONE_RM => 1
  | .K_NONE_K => 2
  | .K_MERGE => 3
  | .K_ZERO => 4
  | .K_ZERO_RM => 5

def undefined_EvexRounding (_ : Unit) : SailM EvexRounding := do
  (internal_pick [RC_NONE, RC_ER, RC_SAE])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def EvexRounding_of_num (arg_ : Nat) : EvexRounding :=
  match arg_ with
  | 0 => RC_NONE
  | 1 => RC_ER
  | _ => RC_SAE

def num_of_EvexRounding (arg_ : EvexRounding) : Int :=
  match arg_ with
  | .RC_NONE => 0
  | .RC_ER => 1
  | .RC_SAE => 2

/-- Type quantifiers: bcst : Nat, List.elem bcst [0, 16, 32, 64] -/
def evex_form (lengths : (BitVec 3)) (vvvv : EvexVvvv) (masking : EvexMasking) (bcst : Nat) (rounding : EvexRounding) : (Option EvexForm) :=
  (some
    { lengths := lengths
      vvvv := vvvv
      masking := masking
      bcst := bcst
      rounding := rounding })

/-- Type quantifiers: k_ex1350575_ : Bool -/
def evex_form_0f (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) (is_reg : Bool) : (Option EvexForm) :=
  match (op, pp, w, digit, is_reg) with
  | (0x10, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x10, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x10, 0b10, 0, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x10, 0b10, 0, _, false) => (evex_form 0b000#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x10, 0b11, 1, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x10, 0b11, 1, _, false) => (evex_form 0b000#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x11, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x11, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x11, 0b10, 0, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x11, 0b10, 0, _, false) => (evex_form 0b000#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x11, 0b11, 1, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x11, 0b11, 1, _, false) => (evex_form 0b000#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x12, 0b00, 0, _, true) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x12, 0b00, 0, _, false) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x12, 0b01, 1, _, false) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x12, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x12, 0b11, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x13, 0b00, 0, _, false) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x13, 0b01, 1, _, false) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x14, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x14, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x15, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x15, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x16, 0b00, 0, _, true) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x16, 0b00, 0, _, false) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x16, 0b01, 1, _, false) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x16, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x17, 0b00, 0, _, false) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x17, 0b01, 1, _, false) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x28, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x28, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x29, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x29, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x2A, 0b10, _, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x2A, 0b11, 0, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x2A, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x2B, 0b00, 0, _, false) => (evex_form 0b111#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x2B, 0b01, 1, _, false) => (evex_form 0b111#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x2C, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2C, 0b11, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2D, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x2D, 0b11, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x2E, 0b00, 0, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2E, 0b01, 1, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2F, 0b00, 0, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2F, 0b01, 1, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x51, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x51, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x51, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x51, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x54, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x54, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x55, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x55, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x56, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x56, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x57, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x57, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x58, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x58, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x58, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x58, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x59, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x59, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x59, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x59, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5A, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x5A, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x5A, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5A, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5B, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x5B, 0b00, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x5B, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x5B, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x5C, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x5C, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x5C, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5C, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5D, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_SAE)
  | (0x5D, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_SAE)
  | (0x5D, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5D, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5E, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x5E, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x5E, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5E, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5F, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_SAE)
  | (0x5F, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_SAE)
  | (0x5F, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5F, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x60, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x61, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x62, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x63, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x64, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x65, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x66, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x67, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x68, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x69, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x6A, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x6B, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x6C, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x6D, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x6E, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE 0 RC_NONE)
  | (0x6F, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x6F, 0b10, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x6F, 0b11, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x70, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x70, 0b10, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x70, 0b11, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x71, 0b01, _, 0b010, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x71, 0b01, _, 0b100, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x71, 0b01, _, 0b110, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x72, 0b01, 0, 0b000, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x72, 0b01, 1, 0b000, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x72, 0b01, 0, 0b001, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x72, 0b01, 1, 0b001, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x72, 0b01, 0, 0b010, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x72, 0b01, 0, 0b100, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x72, 0b01, 1, 0b100, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x72, 0b01, 0, 0b110, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x73, 0b01, 1, 0b010, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x73, 0b01, _, 0b011, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0x73, 0b01, 1, 0b110, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x73, 0b01, _, 0b111, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0x74, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x75, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x76, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x78, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x78, 0b00, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x78, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x78, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x78, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x78, 0b11, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x79, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x79, 0b00, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x79, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x79, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x79, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x79, 0b11, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x7A, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x7A, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x7A, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x7A, 0b10, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x7A, 0b11, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x7A, 0b11, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x7B, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x7B, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x7B, 0b10, _, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x7B, 0b11, 0, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x7B, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x7E, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x7E, 0b10, 1, _, _) => (evex_form 0b001#3 V_NONE K_NONE 0 RC_NONE)
  | (0x7F, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x7F, 0b10, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x7F, 0b11, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0xC2, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_SAE)
  | (0xC2, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_SAE)
  | (0xC2, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_MERGE 0 RC_SAE)
  | (0xC2, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_MERGE 0 RC_SAE)
  | (0xC4, 0b01, _, _, _) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0xC5, 0b01, _, _, true) => (evex_form 0b001#3 V_NONE K_NONE 0 RC_NONE)
  | (0xC6, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xC6, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xD1, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xD2, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xD3, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xD4, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xD5, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xD6, 0b01, 1, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0xD8, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xD9, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDA, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDB, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xDB, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xDC, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDD, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDE, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDF, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xDF, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xE0, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE1, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE2, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE3, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE4, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE5, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE6, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0xE6, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0xE6, 0b10, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0xE6, 0b11, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0xE7, 0b01, 0, _, false) => (evex_form 0b111#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0xE8, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xE9, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xEA, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xEB, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xEB, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xEC, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xED, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xEE, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xEF, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xEF, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xF1, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xF2, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xF3, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xF4, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xF5, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xF6, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0xF8, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xF9, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xFA, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0xFB, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xFC, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xFD, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xFE, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | _ => none

/-- Type quantifiers: k_ex1350576_ : Bool -/
def evex_form_0f38 (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) (is_reg : Bool) : (Option EvexForm) :=
  match (op, pp, w, digit, is_reg) with
  | (0x00, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x04, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x0B, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x0C, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x0D, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x10, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x10, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x11, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x11, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x12, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x12, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x13, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_SAE)
  | (0x13, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x14, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x14, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x14, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x15, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x15, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x15, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x16, 0b01, 0, _, _) => (evex_form 0b110#3 V_REG K_ZERO 32 RC_NONE)
  | (0x16, 0b01, 1, _, _) => (evex_form 0b110#3 V_REG K_ZERO 64 RC_NONE)
  | (0x18, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x19, 0b01, _, _, _) => (evex_form 0b110#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x1A, 0b01, _, _, false) => (evex_form 0b110#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x1B, 0b01, _, _, false) => (evex_form 0b100#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x1C, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x1D, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x1E, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x1F, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x20, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x20, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x21, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x21, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x22, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x22, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x23, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x23, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x24, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x24, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x25, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x25, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x26, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x26, 0b10, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x27, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x27, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x27, 0b10, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x27, 0b10, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x28, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x28, 0b10, _, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x29, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x29, 0b10, _, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x2A, 0b01, 0, _, false) => (evex_form 0b111#3 V_NONE K_NONE 0 RC_NONE)
  | (0x2A, 0b10, 1, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x2B, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x2C, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x2C, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x2D, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x30, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x30, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x31, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x31, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x32, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x32, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x33, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x33, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x34, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x34, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x35, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x35, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x36, 0b01, 0, _, _) => (evex_form 0b110#3 V_REG K_ZERO 32 RC_NONE)
  | (0x36, 0b01, 1, _, _) => (evex_form 0b110#3 V_REG K_ZERO 64 RC_NONE)
  | (0x37, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x38, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x38, 0b10, _, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x39, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x39, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x39, 0b10, _, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x3A, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x3A, 0b10, 0, _, true) => (evex_form 0b111#3 V_NONE K_NONE_K 0 RC_NONE)
  | (0x3B, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x3B, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x3C, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x3D, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x3D, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x3E, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x3F, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x3F, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x40, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x40, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x42, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x42, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x43, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x44, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x44, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x45, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x45, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x46, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x46, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x47, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x47, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x4C, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x4C, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x4D, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x4E, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x4E, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x4F, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x50, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x51, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x52, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x52, 0b10, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x52, 0b11, 0, _, false) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0x53, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x53, 0b11, 0, _, false) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0x54, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x55, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x55, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x58, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x59, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x5A, 0b01, _, _, false) => (evex_form 0b110#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x5B, 0b01, _, _, false) => (evex_form 0b100#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x62, 0b01, _, _, true) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x62, 0b01, _, _, false) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x63, 0b01, _, _, true) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x63, 0b01, _, _, false) => (evex_form 0b111#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x64, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x64, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x65, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x65, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x66, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x68, 0b11, 0, _, _) => (evex_form 0b111#3 V_REG K_NONE_K 32 RC_NONE)
  | (0x68, 0b11, 1, _, _) => (evex_form 0b111#3 V_REG K_NONE_K 64 RC_NONE)
  | (0x70, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x71, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x71, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x72, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x72, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x72, 0b11, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x73, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x73, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x75, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x76, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x76, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x77, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x77, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x78, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x79, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x7A, 0b01, 0, _, true) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x7B, 0b01, 0, _, true) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x7C, 0b01, _, _, true) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x7D, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x7E, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x7E, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x7F, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x7F, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x83, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x88, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x89, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x8A, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x8B, 0b01, _, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x8D, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x8F, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x90, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0x91, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0x92, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0x93, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0x96, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x96, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x97, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x97, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x98, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x98, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x99, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9A, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x9A, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x9A, 0b11, 0, _, false) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0x9B, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9B, 0b11, 0, _, false) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x9C, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x9C, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x9D, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9E, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x9E, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0x9F, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xA0, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xA1, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xA2, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xA3, 0b01, _, _, false) => (evex_form 0b111#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xA6, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xA6, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xA7, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xA7, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xA8, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xA8, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xA9, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAA, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xAA, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xAA, 0b11, 0, _, false) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0xAB, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAB, 0b11, 0, _, false) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0xAC, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xAC, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xAD, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAE, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xAE, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xAF, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xB4, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xB5, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xB6, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xB6, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xB7, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xB7, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xB8, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xB8, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xB9, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBA, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xBA, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xBB, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBC, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xBC, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xBD, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBE, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xBE, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_ER)
  | (0xBF, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xC4, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0xC4, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0xC6, 0b01, _, 0b001, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC6, 0b01, _, 0b010, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC6, 0b01, _, 0b101, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC6, 0b01, _, 0b110, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC7, 0b01, _, 0b001, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC7, 0b01, _, 0b010, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC7, 0b01, _, 0b101, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC7, 0b01, _, 0b110, false) => (evex_form 0b100#3 V_VSIB K_MERGE 0 RC_NONE)
  | (0xC8, 0b01, 0, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 32 RC_SAE)
  | (0xC8, 0b01, 1, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 64 RC_SAE)
  | (0xCA, 0b01, 0, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 32 RC_SAE)
  | (0xCA, 0b01, 1, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 64 RC_SAE)
  | (0xCB, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0xCC, 0b01, 0, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 32 RC_SAE)
  | (0xCC, 0b01, 1, _, _) => (evex_form 0b100#3 V_NONE K_ZERO 64 RC_SAE)
  | (0xCD, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0xCF, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0xDC, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0xDD, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0xDE, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0xDF, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | _ => none

/-- Type quantifiers: k_ex1350577_ : Bool -/
def evex_form_0f3a (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) (is_reg : Bool) : (Option EvexForm) :=
  match (op, pp, w, digit, is_reg) with
  | (0x00, 0b01, 1, _, _) => (evex_form 0b110#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x01, 0b01, 1, _, _) => (evex_form 0b110#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x03, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x03, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x04, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_NONE)
  | (0x05, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_NONE)
  | (0x08, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x08, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x09, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x0A, 0b00, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x0A, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x0B, 0b01, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x0F, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x14, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x15, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x16, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x17, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | (0x18, 0b01, _, _, _) => (evex_form 0b110#3 V_REG K_ZERO 0 RC_NONE)
  | (0x19, 0b01, _, _, _) => (evex_form 0b110#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x1A, 0b01, _, _, _) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0x1B, 0b01, _, _, _) => (evex_form 0b100#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x1D, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO_RM 0 RC_SAE)
  | (0x1E, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x1E, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x1F, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 32 RC_NONE)
  | (0x1F, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_MERGE 64 RC_NONE)
  | (0x20, 0b01, _, _, _) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x21, 0b01, 0, _, _) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x22, 0b01, _, _, _) => (evex_form 0b001#3 V_REG K_NONE 0 RC_NONE)
  | (0x23, 0b01, 0, _, _) => (evex_form 0b110#3 V_REG K_ZERO 32 RC_NONE)
  | (0x23, 0b01, 1, _, _) => (evex_form 0b110#3 V_REG K_ZERO 64 RC_NONE)
  | (0x25, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x25, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x26, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x26, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x26, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x27, 0b00, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x27, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x38, 0b01, _, _, _) => (evex_form 0b110#3 V_REG K_ZERO 0 RC_NONE)
  | (0x39, 0b01, _, _, _) => (evex_form 0b110#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x3A, 0b01, _, _, _) => (evex_form 0b100#3 V_REG K_ZERO 0 RC_NONE)
  | (0x3B, 0b01, _, _, _) => (evex_form 0b100#3 V_NONE K_ZERO_RM 0 RC_NONE)
  | (0x3E, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x3F, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_MERGE 0 RC_NONE)
  | (0x42, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x43, 0b01, 0, _, _) => (evex_form 0b110#3 V_REG K_ZERO 32 RC_NONE)
  | (0x43, 0b01, 1, _, _) => (evex_form 0b110#3 V_REG K_ZERO 64 RC_NONE)
  | (0x44, 0b01, _, _, _) => (evex_form 0b111#3 V_REG K_NONE 0 RC_NONE)
  | (0x50, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_SAE)
  | (0x50, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_SAE)
  | (0x51, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x54, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_SAE)
  | (0x54, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_SAE)
  | (0x55, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x56, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x56, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_SAE)
  | (0x56, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_SAE)
  | (0x57, 0b00, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x57, 0b01, _, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x66, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_MERGE 16 RC_NONE)
  | (0x66, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_MERGE 32 RC_NONE)
  | (0x66, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_MERGE 64 RC_NONE)
  | (0x67, 0b00, 0, _, _) => (evex_form 0b000#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x67, 0b01, _, _, _) => (evex_form 0b000#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x70, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x71, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x71, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0x72, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 0 RC_NONE)
  | (0x73, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_NONE)
  | (0x73, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xC2, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_MERGE 16 RC_SAE)
  | (0xC2, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_MERGE 0 RC_SAE)
  | (0xCE, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | (0xCF, 0b01, 1, _, _) => (evex_form 0b111#3 V_REG K_ZERO 64 RC_NONE)
  | _ => none

/-- Type quantifiers: k_ex1350578_ : Bool -/
def evex_form_map5 (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) (is_reg : Bool) : (Option EvexForm) :=
  match (op, pp, w, digit, is_reg) with
  | (0x10, 0b10, 0, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x10, 0b10, 0, _, false) => (evex_form 0b000#3 V_NONE K_ZERO 0 RC_NONE)
  | (0x11, 0b10, 0, _, true) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x11, 0b10, 0, _, false) => (evex_form 0b000#3 V_NONE K_MERGE 0 RC_NONE)
  | (0x1D, 0b00, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x1D, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x2A, 0b10, _, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x2C, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2D, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x2E, 0b00, 0, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x2F, 0b00, 0, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x51, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x51, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x58, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x58, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x59, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x59, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5A, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x5A, 0b01, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x5A, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5A, 0b11, 1, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5B, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x5B, 0b00, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x5B, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x5B, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x5C, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x5C, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5D, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_SAE)
  | (0x5D, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x5E, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x5E, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x5F, 0b00, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_SAE)
  | (0x5F, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x6E, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE 0 RC_NONE)
  | (0x78, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x78, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x78, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_SAE)
  | (0x79, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x79, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x79, 0b10, _, _, _) => (evex_form 0b000#3 V_NONE K_NONE 0 RC_ER)
  | (0x7A, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x7A, 0b11, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 32 RC_ER)
  | (0x7A, 0b11, 1, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 64 RC_ER)
  | (0x7B, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x7B, 0b10, _, _, _) => (evex_form 0b000#3 V_REG K_NONE 0 RC_ER)
  | (0x7C, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x7C, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x7D, 0b00, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x7D, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x7D, 0b10, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x7D, 0b11, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_ER)
  | (0x7E, 0b01, _, _, _) => (evex_form 0b001#3 V_NONE K_NONE_RM 0 RC_NONE)
  | _ => none

/-- Type quantifiers: k_ex1350579_ : Bool -/
def evex_form_map6 (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) (is_reg : Bool) : (Option EvexForm) :=
  match (op, pp, w, digit, is_reg) with
  | (0x13, 0b00, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x13, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x2C, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x2D, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x42, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_SAE)
  | (0x43, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_SAE)
  | (0x4C, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_NONE)
  | (0x4D, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x4E, 0b01, 0, _, _) => (evex_form 0b111#3 V_NONE K_ZERO 16 RC_NONE)
  | (0x4F, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_NONE)
  | (0x56, 0b10, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x56, 0b11, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0x57, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x57, 0b11, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x96, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x97, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x98, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x99, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9A, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x9B, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9C, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x9D, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0x9E, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0x9F, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xA6, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xA7, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xA8, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xA9, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAA, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xAB, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAC, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xAD, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xAE, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xAF, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xB6, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xB7, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xB8, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xB9, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBA, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xBB, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBC, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xBD, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xBE, 0b01, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 16 RC_ER)
  | (0xBF, 0b01, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xD6, 0b10, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xD6, 0b11, 0, _, _) => (evex_form 0b111#3 V_REG K_ZERO 32 RC_ER)
  | (0xD7, 0b10, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | (0xD7, 0b11, 0, _, _) => (evex_form 0b000#3 V_REG K_ZERO 0 RC_ER)
  | _ => none

def undefined_EvexExt (_ : Unit) : SailM EvexExt := do
  (internal_pick
    [EXT_F, EXT_CD, EXT_ER, EXT_PF, EXT_BW, EXT_DQ, EXT_IFMA, EXT_VBMI, EXT_VBMI2, EXT_VNNI, EXT_BITALG, EXT_VPOPCNTDQ, EXT_VP2INTERSECT, EXT_BF16, EXT_FP16, EXT_GFNI, EXT_VAES, EXT_VPCLMULQDQ, EXT_NONE])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 18 -/
def EvexExt_of_num (arg_ : Nat) : EvexExt :=
  match arg_ with
  | 0 => EXT_F
  | 1 => EXT_CD
  | 2 => EXT_ER
  | 3 => EXT_PF
  | 4 => EXT_BW
  | 5 => EXT_DQ
  | 6 => EXT_IFMA
  | 7 => EXT_VBMI
  | 8 => EXT_VBMI2
  | 9 => EXT_VNNI
  | 10 => EXT_BITALG
  | 11 => EXT_VPOPCNTDQ
  | 12 => EXT_VP2INTERSECT
  | 13 => EXT_BF16
  | 14 => EXT_FP16
  | 15 => EXT_GFNI
  | 16 => EXT_VAES
  | 17 => EXT_VPCLMULQDQ
  | _ => EXT_NONE

def num_of_EvexExt (arg_ : EvexExt) : Int :=
  match arg_ with
  | .EXT_F => 0
  | .EXT_CD => 1
  | .EXT_ER => 2
  | .EXT_PF => 3
  | .EXT_BW => 4
  | .EXT_DQ => 5
  | .EXT_IFMA => 6
  | .EXT_VBMI => 7
  | .EXT_VBMI2 => 8
  | .EXT_VNNI => 9
  | .EXT_BITALG => 10
  | .EXT_VPOPCNTDQ => 11
  | .EXT_VP2INTERSECT => 12
  | .EXT_BF16 => 13
  | .EXT_FP16 => 14
  | .EXT_GFNI => 15
  | .EXT_VAES => 16
  | .EXT_VPCLMULQDQ => 17
  | .EXT_NONE => 18

def evex_extension_0f (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) : EvexExt :=
  match (op, pp, w) with
  | (0x54, _, _) => EXT_DQ
  | (0x55, _, _) => EXT_DQ
  | (0x56, _, _) => EXT_DQ
  | (0x57, _, _) => EXT_DQ
  | (0x5B, 0b00, 1) => EXT_DQ
  | (0x60, 0b01, _) => EXT_BW
  | (0x61, 0b01, _) => EXT_BW
  | (0x63, 0b01, _) => EXT_BW
  | (0x64, 0b01, _) => EXT_BW
  | (0x65, 0b01, _) => EXT_BW
  | (0x67, 0b01, _) => EXT_BW
  | (0x68, 0b01, _) => EXT_BW
  | (0x69, 0b01, _) => EXT_BW
  | (0x6B, 0b01, _) => EXT_BW
  | (0x6F, 0b11, _) => EXT_BW
  | (0x70, 0b10, _) => EXT_BW
  | (0x70, 0b11, _) => EXT_BW
  | (0x71, 0b01, _) => EXT_BW
  | (0x73, 0b01, _) =>
    (if (((digit == 0b011#3) || (digit == 0b111#3)) : Bool)
    then EXT_BW
    else EXT_F)
  | (0x74, 0b01, _) => EXT_BW
  | (0x75, 0b01, _) => EXT_BW
  | (0x78, 0b01, _) => EXT_DQ
  | (0x79, 0b01, _) => EXT_DQ
  | (0x7A, 0b01, _) => EXT_DQ
  | (0x7A, 0b10, 1) => EXT_DQ
  | (0x7A, 0b11, 1) => EXT_DQ
  | (0x7B, 0b01, _) => EXT_DQ
  | (0x7F, 0b11, _) => EXT_BW
  | (0xC4, 0b01, _) => EXT_BW
  | (0xC5, 0b01, _) => EXT_BW
  | (0xD1, 0b01, _) => EXT_BW
  | (0xD5, 0b01, _) => EXT_BW
  | (0xD8, 0b01, _) => EXT_BW
  | (0xD9, 0b01, _) => EXT_BW
  | (0xDA, 0b01, _) => EXT_BW
  | (0xDC, 0b01, _) => EXT_BW
  | (0xDD, 0b01, _) => EXT_BW
  | (0xDE, 0b01, _) => EXT_BW
  | (0xE0, 0b01, _) => EXT_BW
  | (0xE1, 0b01, _) => EXT_BW
  | (0xE3, 0b01, _) => EXT_BW
  | (0xE4, 0b01, _) => EXT_BW
  | (0xE5, 0b01, _) => EXT_BW
  | (0xE6, 0b10, 1) => EXT_DQ
  | (0xE8, 0b01, _) => EXT_BW
  | (0xE9, 0b01, _) => EXT_BW
  | (0xEA, 0b01, _) => EXT_BW
  | (0xEC, 0b01, _) => EXT_BW
  | (0xED, 0b01, _) => EXT_BW
  | (0xEE, 0b01, _) => EXT_BW
  | (0xF1, 0b01, _) => EXT_BW
  | (0xF5, 0b01, _) => EXT_BW
  | (0xF6, 0b01, _) => EXT_BW
  | (0xF8, 0b01, _) => EXT_BW
  | (0xF9, 0b01, _) => EXT_BW
  | (0xFC, 0b01, _) => EXT_BW
  | (0xFD, 0b01, _) => EXT_BW
  | _ => EXT_F

def evex_extension_0f38 (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) : EvexExt :=
  match (op, pp, w) with
  | (0x00, 0b01, _) => EXT_BW
  | (0x04, 0b01, _) => EXT_BW
  | (0x0B, 0b01, _) => EXT_BW
  | (0x10, 0b01, _) => EXT_BW
  | (0x10, 0b10, _) => EXT_BW
  | (0x11, 0b01, _) => EXT_BW
  | (0x12, 0b01, _) => EXT_BW
  | (0x19, 0b01, 0) => EXT_DQ
  | (0x1A, 0b01, 1) => EXT_DQ
  | (0x1B, 0b01, 0) => EXT_DQ
  | (0x1C, 0b01, _) => EXT_BW
  | (0x1D, 0b01, _) => EXT_BW
  | (0x20, 0b01, _) => EXT_BW
  | (0x20, 0b10, _) => EXT_BW
  | (0x26, _, _) => EXT_BW
  | (0x28, 0b10, _) => EXT_BW
  | (0x29, 0b10, _) => EXT_BW
  | (0x2A, 0b10, _) => EXT_CD
  | (0x2B, 0b01, _) => EXT_BW
  | (0x30, 0b01, _) => EXT_BW
  | (0x30, 0b10, _) => EXT_BW
  | (0x38, 0b01, _) => EXT_BW
  | (0x38, 0b10, _) => EXT_DQ
  | (0x39, 0b10, _) => EXT_DQ
  | (0x3A, 0b01, _) => EXT_BW
  | (0x3A, 0b10, _) => EXT_CD
  | (0x3C, 0b01, _) => EXT_BW
  | (0x3E, 0b01, _) => EXT_BW
  | (0x40, 0b01, 1) => EXT_DQ
  | (0x44, 0b01, _) => EXT_CD
  | (0x50, 0b01, _) => EXT_VNNI
  | (0x51, 0b01, _) => EXT_VNNI
  | (0x52, 0b01, _) => EXT_VNNI
  | (0x52, 0b10, _) => EXT_BF16
  | (0x52, 0b11, _) => EXT_NONE
  | (0x53, 0b01, _) => EXT_VNNI
  | (0x53, 0b11, _) => EXT_NONE
  | (0x54, 0b01, _) => EXT_BITALG
  | (0x55, 0b01, _) => EXT_VPOPCNTDQ
  | (0x59, 0b01, 0) => EXT_DQ
  | (0x5A, 0b01, 1) => EXT_DQ
  | (0x5B, 0b01, 0) => EXT_DQ
  | (0x62, 0b01, _) => EXT_VBMI2
  | (0x63, 0b01, _) => EXT_VBMI2
  | (0x66, 0b01, _) => EXT_BW
  | (0x68, 0b11, _) => EXT_VP2INTERSECT
  | (0x70, 0b01, _) => EXT_VBMI2
  | (0x71, 0b01, _) => EXT_VBMI2
  | (0x72, 0b01, _) => EXT_VBMI2
  | (0x72, 0b10, _) => EXT_BF16
  | (0x72, 0b11, _) => EXT_BF16
  | (0x73, 0b01, _) => EXT_VBMI2
  | (0x75, 0b01, 0) => EXT_VBMI
  | (0x75, 0b01, 1) => EXT_BW
  | (0x78, 0b01, _) => EXT_BW
  | (0x79, 0b01, _) => EXT_BW
  | (0x7A, 0b01, _) => EXT_BW
  | (0x7B, 0b01, _) => EXT_BW
  | (0x7D, 0b01, 0) => EXT_VBMI
  | (0x7D, 0b01, 1) => EXT_BW
  | (0x83, 0b01, _) => EXT_VBMI
  | (0x8D, 0b01, 0) => EXT_VBMI
  | (0x8D, 0b01, 1) => EXT_BW
  | (0x8F, 0b01, _) => EXT_BITALG
  | (0x9A, 0b11, _) => EXT_NONE
  | (0x9B, 0b11, _) => EXT_NONE
  | (0xAA, 0b11, _) => EXT_NONE
  | (0xAB, 0b11, _) => EXT_NONE
  | (0xB4, 0b01, _) => EXT_IFMA
  | (0xB5, 0b01, _) => EXT_IFMA
  | (0xC4, 0b01, _) => EXT_CD
  | (0xC6, 0b01, _) => EXT_PF
  | (0xC7, 0b01, _) => EXT_PF
  | (0xC8, 0b01, _) => EXT_ER
  | (0xCA, 0b01, _) => EXT_ER
  | (0xCB, 0b01, _) => EXT_ER
  | (0xCC, 0b01, _) => EXT_ER
  | (0xCD, 0b01, _) => EXT_ER
  | (0xCF, 0b01, _) => EXT_GFNI
  | (0xDC, 0b01, _) => EXT_VAES
  | (0xDD, 0b01, _) => EXT_VAES
  | (0xDE, 0b01, _) => EXT_VAES
  | (0xDF, 0b01, _) => EXT_VAES
  | _ => EXT_F

def evex_extension_0f3a (op : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) : EvexExt :=
  match (op, pp, w) with
  | (0x0F, 0b01, _) => EXT_BW
  | (0x14, 0b01, _) => EXT_BW
  | (0x15, 0b01, _) => EXT_BW
  | (0x16, 0b01, _) => EXT_DQ
  | (0x18, 0b01, 1) => EXT_DQ
  | (0x19, 0b01, 1) => EXT_DQ
  | (0x1A, 0b01, 0) => EXT_DQ
  | (0x1B, 0b01, 0) => EXT_DQ
  | (0x20, 0b01, _) => EXT_BW
  | (0x22, 0b01, _) => EXT_DQ
  | (0x38, 0b01, 1) => EXT_DQ
  | (0x39, 0b01, 1) => EXT_DQ
  | (0x3A, 0b01, 0) => EXT_DQ
  | (0x3B, 0b01, 0) => EXT_DQ
  | (0x3E, 0b01, _) => EXT_BW
  | (0x3F, 0b01, _) => EXT_BW
  | (0x42, 0b01, _) => EXT_BW
  | (0x44, 0b01, _) => EXT_VPCLMULQDQ
  | (0x50, 0b01, _) => EXT_DQ
  | (0x51, 0b01, _) => EXT_DQ
  | (0x56, 0b01, _) => EXT_DQ
  | (0x57, 0b01, _) => EXT_DQ
  | (0x66, 0b01, _) => EXT_DQ
  | (0x67, 0b01, _) => EXT_DQ
  | (0x70, 0b01, _) => EXT_VBMI2
  | (0x71, 0b01, _) => EXT_VBMI2
  | (0x72, 0b01, _) => EXT_VBMI2
  | (0x73, 0b01, _) => EXT_VBMI2
  | (0xCE, 0b01, _) => EXT_GFNI
  | (0xCF, 0b01, _) => EXT_GFNI
  | (_, 0b00, _) => EXT_FP16
  | (_, 0b10, _) => EXT_FP16
  | _ => EXT_F

/-- Type quantifiers: mmm : Nat, 0 ≤ mmm ∧ mmm ≤ 7 -/
def evex_extension (mmm : Nat) (opcode : (BitVec 8)) (pp : (BitVec 2)) (w : (BitVec 1)) (digit : (BitVec 3)) : EvexExt :=
  match mmm with
  | 1 => (evex_extension_0f opcode pp w digit)
  | 2 => (evex_extension_0f38 opcode pp w)
  | 3 => (evex_extension_0f3a opcode pp w)
  | _ => EXT_FP16

/-- Type quantifiers: k_ex1350581_ : Bool -/
def evex_extension_present (ext : EvexExt) (short : Bool) : SailM Bool := do
  let vl ← (( do (pure ((! short) || (← readReg has_avx512vl))) ) : SailM Bool )
  match ext with
  | .EXT_F => (pure ((← readReg has_avx512f) && vl))
  | .EXT_CD => (pure ((← readReg has_avx512cd) && vl))
  | .EXT_ER => (pure ((← readReg has_avx512er) && vl))
  | .EXT_PF => (pure ((← readReg has_avx512pf) && vl))
  | .EXT_BW => (pure ((← readReg has_avx512bw) && vl))
  | .EXT_DQ => (pure ((← readReg has_avx512dq) && vl))
  | .EXT_IFMA => (pure ((← readReg has_avx512_ifma) && vl))
  | .EXT_VBMI => (pure ((← readReg has_avx512_vbmi) && vl))
  | .EXT_VBMI2 => (pure ((← readReg has_avx512_vbmi2) && vl))
  | .EXT_VNNI => (pure ((← readReg has_avx512_vnni) && vl))
  | .EXT_BITALG => (pure ((← readReg has_avx512_bitalg) && vl))
  | .EXT_VPOPCNTDQ => (pure ((← readReg has_avx512_vpopcntdq) && vl))
  | .EXT_VP2INTERSECT => readReg has_avx512_vp2intersect
  | .EXT_BF16 =>
    (pure ((← readReg has_avx512_bf16) && (← do
          if (short : Bool)
          then readReg has_avx512vl
          else (pure ((← readReg has_avx512f) || (← readReg has_avx512vl))))))
  | .EXT_FP16 => (pure ((← readReg has_avx512_fp16) && vl))
  | .EXT_GFNI =>
    (pure ((← readReg has_gfni) && (← do
          if (short : Bool)
          then readReg has_avx512vl
          else readReg has_avx512f)))
  | .EXT_VAES =>
    (pure ((← readReg has_vaes) && (← do
          if (short : Bool)
          then readReg has_avx512vl
          else readReg has_avx512f)))
  | .EXT_VPCLMULQDQ =>
    (pure ((← readReg has_vpclmulqdq) && (← do
          if (short : Bool)
          then readReg has_avx512vl
          else readReg has_avx512f)))
  | .EXT_NONE => (pure false)

/-- Type quantifiers: mmm : Nat, 0 ≤ mmm ∧ mmm ≤ 7 -/
def evex_kreg_destination (mmm : Nat) (opcode : (BitVec 8)) (pp : (BitVec 2)) : Bool :=
  let op : Nat := (BitVec.toNatInt opcode)
  match mmm with
  | 1 => (((100 ≤b op) && (op ≤b 102)) || (((116 ≤b op) && (op ≤b 118)) || (op == 194)))
  | 2 =>
    ((op == 38) || ((op == 39) || ((op == 41) || ((op == 55) || (((op == 57) && (pp == 0b10#2)) || ((op == 104) || (op == 143)))))))
  | 3 =>
    ((op == 30) || ((op == 31) || ((op == 62) || ((op == 63) || ((op == 102) || ((op == 103) || (op == 194)))))))
  | _ => false

/-- Type quantifiers: mmm : Nat, 0 ≤ mmm ∧ mmm ≤ 7 -/
def evex_gpr_destination (mmm : Nat) (opcode : (BitVec 8)) (pp : (BitVec 2)) : Bool :=
  let op : Nat := (BitVec.toNatInt opcode)
  let to_gpr : Bool := ((op == 44) || ((op == 45) || ((op == 120) || (op == 121))))
  match mmm with
  | 1 => ((to_gpr && ((pp == 0b10#2) || (pp == 0b11#2))) || ((op == 197) && (pp == 0b01#2)))
  | 5 => (to_gpr && (pp == 0b10#2))
  | _ => false

/-- Type quantifiers: mmm : Nat, 0 ≤ mmm ∧ mmm ≤ 7 -/
def evex_check_form (mmm : Nat) (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Prefixes := do
  let modrm ← do (fetch 1)
  writeReg decode_pos (BitVec.subInt (← readReg decode_pos) 1)
  let is_reg := ((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2)
  let pp : (BitVec 2) :=
    if (pfx.has_opsize : Bool)
    then 0b01#2
    else
      (if (pfx.has_rep : Bool)
      then 0b10#2
      else
        (if (pfx.has_repne : Bool)
        then 0b11#2
        else 0b00#2))
  let w := (bool_to_bit pfx.rex_w)
  let form : (Option EvexForm) :=
    match mmm with
    | 1 => (evex_form_0f opcode pp w (Sail.BitVec.extractLsb modrm 5 3) is_reg)
    | 2 => (evex_form_0f38 opcode pp w (Sail.BitVec.extractLsb modrm 5 3) is_reg)
    | 3 => (evex_form_0f3a opcode pp w (Sail.BitVec.extractLsb modrm 5 3) is_reg)
    | 5 => (evex_form_map5 opcode pp w (Sail.BitVec.extractLsb modrm 5 3) is_reg)
    | 6 => (evex_form_map6 opcode pp w (Sail.BitVec.extractLsb modrm 5 3) is_reg)
    | _ => none
  let f ← (( do
    match form with
    | .some f => (pure f)
    | none => (raise_UD ()) ) : SailM EvexForm )
  let pfx ← do
    if ((((← readReg vendor) == Vendor_AMD) && (is_reg && (((f.bcst != 0) && (f.rounding == RC_NONE)) : Bool))) : Bool)
    then (pure { pfx with evex_b := false })
    else (pure pfx)
  if ((pfx.evex_b && (if (is_reg : Bool)
       then (f.rounding == RC_NONE)
       else (f.bcst == 0))) : Bool)
  then (raise_UD ())
  else (pure ())
  let rc_form : Bool := (pfx.evex_b && (is_reg && (bne f.rounding RC_NONE)))
  let len_ok : Bool :=
    match pfx.evex_ll with
    | 0 => ((f.lengths == 0b000#3) || ((BitVec.access f.lengths 0) == 1#1))
    | 1 => ((f.lengths == 0b000#3) || ((BitVec.access f.lengths 1) == 1#1))
    | 2 => ((f.lengths == 0b000#3) || ((BitVec.access f.lengths 2) == 1#1))
    | _ => false
  if (((! rc_form) && (! len_ok)) : Bool)
  then (raise_UD ())
  else (pure ())
  let short : Bool :=
    ((! rc_form) && (((BitVec.access f.lengths 2) == 1#1) && ((pfx.evex_ll <b 2) : Bool)))
  if ((! (← (evex_extension_present
           (evex_extension mmm opcode pp w (Sail.BitVec.extractLsb modrm 5 3)) short))) : Bool)
  then (raise_UD ())
  else (pure ())
  let legacy ← (( do (pure (bne (← readReg cur_mode) LongMode)) ) : SailM Bool )
  match f.vvvv with
  | .V_REG =>
    (do
      if ((legacy && ((pfx.evex_vvvvv ≥b 16) : Bool)) : Bool)
      then (raise_UD ())
      else (pure ()))
  | .V_NONE =>
    (do
      if ((pfx.evex_vvvvv != 0) : Bool)
      then (raise_UD ())
      else (pure ()))
  | .V_VSIB =>
    (do
      if ((((Int.tmod pfx.evex_vvvvv 16) != 0) || (legacy && ((pfx.evex_vvvvv ≥b 16) : Bool))) : Bool)
      then (raise_UD ())
      else (pure ()))
  let vvvvv : simd_idx :=
    if ((legacy && (f.vvvv == V_REG)) : Bool)
    then (Int.tmod pfx.evex_vvvvv 8)
    else pfx.evex_vvvvv
  let masked := (pfx.evex_aaa != 0)
  let unmasked_form : Bool :=
    match f.masking with
    | .K_NONE => true
    | .K_NONE_RM => true
    | .K_NONE_K => true
    | _ => false
  if ((unmasked_form && masked) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((f.vvvv == V_VSIB) && (! masked)) : Bool)
  then (raise_UD ())
  else (pure ())
  let pfx ← do
    if ((((← readReg vendor) == Vendor_AMD) && ((f.masking == K_NONE) || ((f.masking == K_NONE_RM) && is_reg))) : Bool)
    then (pure { pfx with evex_z := 0#1 })
    else (pure pfx)
  let zeroing_ok : Bool :=
    (masked && ((f.masking == K_ZERO) || ((f.masking == K_ZERO_RM) && is_reg)))
  if (((pfx.evex_z == 1#1) && (! zeroing_ok)) : Bool)
  then (raise_UD ())
  else (pure ())
  let op : Nat := (BitVec.toNatInt opcode)
  let dst := (evex_reg_idx modrm pfx)
  if ((f.vvvv == V_VSIB) : Bool)
  then
    (do
      if (((Sail.BitVec.extractLsb modrm 2 0) != 0b100#3) : Bool)
      then (raise_UD ())
      else (pure ())
      if ((((← (get_address_size pfx)) == 16) && (((← readReg vendor) == Vendor_AMD) || ((144 ≤b op) && (op ≤b 147)))) : Bool)
      then (raise_UD ())
      else (pure ())
      let sib ← do (peek_sib ())
      let index : simd_idx :=
        ((if ((pfx.evex_vvvvv ≥b 16) : Bool)
          then 16
          else 0) +i (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3))))
      if (((mmm == 2) && ((144 ≤b op) && ((op ≤b 147) && (dst == index)))) : Bool)
      then (raise_UD ())
      else (pure ()))
  else (pure ())
  if (((evex_kreg_destination mmm opcode pp) && ((pfx.rex_r == 1#1) || (pfx.evex_rr == 1#1))) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((evex_gpr_destination mmm opcode pp) && (pfx.evex_rr == 1#1)) : Bool)
  then (raise_UD ())
  else (pure ())
  let complex_fp16 : Bool :=
    ((mmm == 6) && ((op == 86) || ((op == 87) || ((op == 214) || (op == 215)))))
  if ((complex_fp16 && ((dst == vvvvv) || (is_reg && ((dst == (evex_rm_reg_idx modrm pfx)) : Bool)))) : Bool)
  then (raise_UD ())
  else (pure ())
  (pure { pfx with evex_vvvvv := vvvvv })

