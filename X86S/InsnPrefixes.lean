import X86S.CoreTypes
import X86S.Regs
import X86S.Operands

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

def scan_prefixes (_ : Unit) : SailM (Prefixes × (BitVec 8)) := do
  let pfx : Prefixes := (default_prefixes ())
  let last_seg : (Option segreg_idx) := none
  let opcode : byte := 0x00#8
  let done : Bool := false
  let (done, last_seg, opcode, pfx) ← (( do
    let mut loop_vars := (done, last_seg, opcode, pfx)
    while (λ (done, last_seg, opcode, pfx) => (! done)) loop_vars do
      let (done, last_seg, opcode, pfx) := loop_vars
      loop_vars ← do
        let b ← (( do (fetch 1) ) : SailM byte )
        let bv : Nat := (BitVec.toNatInt b)
        let (done, last_seg, opcode, pfx) ← (( do
          match bv with
          | 240 =>
            (let pfx : Prefixes :=
              { pfx with has_lock := true, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
            (pure (done, last_seg, opcode, pfx)))
          | 242 =>
            (let pfx : Prefixes :=
              { pfx with has_repne := true, has_rep := false, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
            (pure (done, last_seg, opcode, pfx)))
          | 243 =>
            (let pfx : Prefixes :=
              { pfx with has_rep := true, has_repne := false, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
            (pure (done, last_seg, opcode, pfx)))
          | n =>
            (do
              let (done, last_seg, opcode, pfx) ← (( do
                if (((n == 38) || ((n == 46) || ((n == 54) || ((n == 62) || ((n == 100) || (n == 101)))))) : Bool)
                then
                  (do
                    let seg : segreg_idx :=
                      match n with
                      | 38 => ES
                      | 46 => CS
                      | 54 => SS
                      | 62 => DS
                      | 100 => FS
                      | _ => GS
                    let last_seg : (Option segreg_idx) := (some seg)
                    let selected ← do
                      if ((((← readReg cur_mode) == LongMode) && (seg <b FS)) : Bool)
                      then (pure pfx.seg_override)
                      else (pure last_seg)
                    let pfx : Prefixes :=
                      { pfx with seg_override := selected, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
                    (pure (done, last_seg, opcode, pfx)))
                else
                  (do
                    let (done, opcode, pfx) ← (( do
                      match n with
                      | 102 =>
                        (let pfx : Prefixes :=
                          { pfx with has_opsize := true, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
                        (pure (done, opcode, pfx)))
                      | 103 =>
                        (let pfx : Prefixes :=
                          { pfx with has_adsize := 1#1, has_rex := false, rex_w := false, rex_r := 0#1, rex_x := 0#1, rex_b := 0#1 }
                        (pure (done, opcode, pfx)))
                      | bv =>
                        (do
                          let (done, opcode, pfx) ← (( do
                            if (((64 ≤b bv) && ((bv ≤b 79) && ((← readReg cur_mode) == LongMode))) : Bool)
                            then
                              (let pfx : Prefixes :=
                                { pfx with has_rex := true, rex_w := ((BitVec.access b 3) == 1#1), rex_r := (BitVec.access
                                    b 2), rex_x := (BitVec.access b 1), rex_b := (BitVec.access b 0) }
                              (pure (done, opcode, pfx)))
                            else
                              (let opcode : byte := b
                              let done : Bool := true
                              (pure (done, opcode, pfx))) ) : SailM (Bool × (BitVec 8) × Prefixes)
                            )
                          (pure (done, opcode, pfx))) ) : SailM (Bool × (BitVec 8) × Prefixes) )
                    (pure (done, last_seg, opcode, pfx))) ) : SailM
                (Bool × (Option Nat) × (BitVec 8) × Prefixes) )
              (pure (done, last_seg, opcode, pfx))) ) : SailM
          (Bool × (Option Nat) × (BitVec 8) × Prefixes) )
        (pure (done, last_seg, opcode, pfx))
    (pure loop_vars) ) : SailM (Bool × (Option Nat) × (BitVec 8) × Prefixes) )
  let pfx ← (( do
    if (((← readReg kvm_guest) && (((← readReg cur_mode) == LongMode) && ((opcode == 0x6E#8) || (opcode == 0x6F#8)))) : Bool)
    then (pure { pfx with seg_override := last_seg })
    else (pure pfx) ) : SailM Prefixes )
  (pure (pfx, opcode))

def get_mandatory_prefix (pfx : Prefixes) : MandatoryPrefix :=
  if (pfx.has_repne : Bool)
  then MP_F2
  else
    (if (pfx.has_rep : Bool)
    then MP_F3
    else
      (if (pfx.has_opsize : Bool)
      then MP_66
      else MP_NONE))

def vex_after_legacy_prefix (pfx : Prefixes) : Bool :=
  (pfx.has_lock || (pfx.has_opsize || (pfx.has_repne || (pfx.has_rep || pfx.has_rex))))

