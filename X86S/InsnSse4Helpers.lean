import X86S.X86S
import X86S.Prelude
import X86S.Regs
import X86S.Rflags
import X86S.Operands
import X86S.InsnModrm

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

/-- Type quantifiers: k_n : Nat, List.elem k_n [32, 64] -/
def gather_addr (vsib : VSIB) (idx : (BitVec k_n)) : MemRef :=
  let offset : qword := (sign_extend (m := 64) idx)
  let ea : qword :=
    match vsib.vsib_scale with
    | 0 => (vsib.vsib_base + offset)
    | 1 => (vsib.vsib_base + (shiftl offset 1))
    | 2 => (vsib.vsib_base + (shiftl offset 2))
    | _ => (vsib.vsib_base + (shiftl offset 3))
  { seg := vsib.vsib_seg
    addr := if (vsib.vsib_addr64 : Bool)
      then ea
      else (zero_extend (m := 64) (Sail.BitVec.extractLsb ea 31 0)) }

def vsib_trap_in_lieu (before : (BitVec 4)) (hits : (BitVec 4)) (old_cr2 : (BitVec 64)) : SailM Bool := do
  writeReg pending_dbp before
  if ((before == hits) : Bool)
  then (pure false)
  else
    (do
      writeReg CR2 old_cr2
      writeReg next_rip (some (← readReg insn_start))
      writeReg RF (bool_to_bit ((← readReg vendor) == Vendor_Intel))
      (pure true))

/-- Type quantifiers: n : Nat, List.elem n [32, 64] -/
def vsib_read {n : _} (m : MemRef) (hits : (BitVec 4)) : SailM (Option (BitVec n)) := do
  let before ← do readReg pending_dbp
  let old_cr2 ← do readReg CR2
  sailTryCatch ((pure (some
        (← do
          (read_mem_ref (n := n) m))))) (fun the_exception => 
    match the_exception with
      | .Fault (vec, err) =>
        (do
          if ((← (vsib_trap_in_lieu before hits old_cr2)) : Bool)
          then (pure none)
          else sailThrow ((Fault (vec, err))))
      | e => sailThrow (e))

/-- Type quantifiers: n : Nat, List.elem n [32, 64] -/
def vsib_write {n : _} (m : MemRef) (v : (BitVec n)) (hits : (BitVec 4)) : SailM Bool := do
  let before ← do readReg pending_dbp
  let old_cr2 ← do readReg CR2
  sailTryCatch ((do
      (write_mem_ref (n := n) m v)
      (pure true))) (fun the_exception => 
    match the_exception with
      | .Fault (vec, err) =>
        (do
          if ((← (vsib_trap_in_lieu before hits old_cr2)) : Bool)
          then (pure false)
          else sailThrow ((Fault (vec, err))))
      | e => sailThrow (e))

def decode_vsib_vex (modrm : (BitVec 8)) (pfx : Prefixes) : SailM VSIB := do
  let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
  let sib ← do (fetch 1)
  let scale : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb sib 7 6))
  let (seg, addr64) ← do (vsib_seg_asize sib modbits pfx)
  let base_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb sib 2 0)))
  let vidx : simd_idx := (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
  let base_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 0)) : Bool)
    then
      (do
        let b0 ← do (fetch 1)
        let b1 ← do (fetch 1)
        let b2 ← do (fetch 1)
        let b3 ← do (fetch 1)
        (pure (sign_extend (m := 64) (b3 +++ (b2 +++ (b1 +++ b0))))))
    else
      (do
        if ((modbits == 0) : Bool)
        then (read_gpr (os := 64) base_idx)
        else
          (do
            if ((modbits == 1) : Bool)
            then
              (do
                let d8 ← do (fetch 1)
                (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64) d8))))
            else
              (do
                let b0 ← do (fetch 1)
                let b1 ← do (fetch 1)
                let b2 ← do (fetch 1)
                let b3 ← do (fetch 1)
                (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64)
                      (b3 +++ (b2 +++ (b1 +++ b0))))))))) ) : SailM qword )
  (pure { vsib_base := base_val
          vsib_vidx := vidx
          vsib_scale := scale
          vsib_seg := seg
          vsib_addr64 := addr64 })

/-- Type quantifiers: mask_idx : Nat, dst : Nat, vl : Nat, iw : Nat, ew : Nat, List.elem vl
  [128, 256] ∧ List.elem iw [32, 64] ∧ List.elem ew [32, 64], 0 ≤ dst ∧ dst ≤ 31, 0 ≤
  mask_idx ∧ mask_idx ≤ 31 -/
def vex_gather {vl : Nat} (iw : Nat) (ew : Nat) (dst : Nat) (mask_idx : Nat) (vsib : VSIB) : SailM Unit := do
  let n :=
    (Int.tdiv vl
      (if ((iw ≥b ew) : Bool)
      then iw
      else ew))
  let indices ← (( do (pure (GetElem?.getElem! (← readReg ZMM) vsib.vsib_vidx)) ) : SailM
    (BitVec 512) )
  let elem : (BitVec 512) := (zero_extend (m := 512) ((ones (n := ew)) : (BitVec ew)))
  let dest_bits : zmmword := (shiftr (ones (n := 512)) (512 -i (n *i ew)))
  let partial_bits ← (( do
    if (((← readReg vendor) == Vendor_Intel) : Bool)
    then (pure dest_bits)
    else (pure (ones (n := 512))) ) : SailM zmmword )
  let mask : (BitVec 512) := (zeros (n := 512))
  let mask ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars := mask
    for i in [loop_i_lower:loop_i_upper:1]i do
      let mask := loop_vars
      loop_vars ← do
        let m ← (( do
          (pure (Sail.BitVec.extractLsb
              (shiftr (GetElem?.getElem! (← readReg ZMM) mask_idx) (i *i ew)) (ew -i 1) 0)) ) :
          SailM (BitVec ew) )
        if (((BitVec.access m (ew -i 1)) == 1#1) : Bool)
        then (pure (mask ||| (shiftl elem (i *i ew))))
        else (pure mask)
    (pure loop_vars) ) : SailM (BitVec 512) )
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then writeReg ZMM (vectorUpdate (← readReg ZMM) mask_idx mask)
  else (pure ())
  let hits ← do readReg pending_dbp
  let stopped : Bool := false
  let stopped ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars_1 := stopped
    for i in [loop_i_lower:loop_i_upper:1]i do
      let stopped := loop_vars_1
      loop_vars_1 ← do
        if ((! stopped) : Bool)
        then
          (do
            let olo := (i *i ew)
            let stopped ← (( do
              if (((BitVec.access (shiftr mask olo) 0) == 1#1) : Bool)
              then
                (do
                  let idx : (BitVec iw) :=
                    (Sail.BitVec.extractLsb (shiftr indices (i *i iw)) (iw -i 1) 0)
                  match (← (vsib_read (n := ew) (gather_addr vsib idx) hits)) with
                  | .some v =>
                    (do
                      writeReg ZMM (vectorUpdate (← readReg ZMM) dst
                        (((GetElem?.getElem! (← readReg ZMM) dst) &&& (partial_bits &&& (Complement.complement
                                (shiftl elem olo)))) ||| (shiftl (zero_extend (m := 512) v) olo)))
                      (pure stopped))
                  | none => (pure true))
              else (pure stopped) ) : SailM Bool )
            if ((! stopped) : Bool)
            then
              writeReg ZMM (vectorUpdate (← readReg ZMM) mask_idx
                ((GetElem?.getElem! (← readReg ZMM) mask_idx) &&& (Complement.complement
                    (shiftl elem olo))))
            else (pure ())
            (pure stopped))
        else (pure stopped)
    (pure loop_vars_1) ) : SailM Bool )
  if ((! stopped) : Bool)
  then
    (do
      writeReg ZMM (vectorUpdate (← readReg ZMM) dst
        ((GetElem?.getElem! (← readReg ZMM) dst) &&& dest_bits))
      writeReg ZMM (vectorUpdate (← readReg ZMM) mask_idx (zeros (n := 512))))
  else (pure ())

/-- Type quantifiers: iw : Nat, List.elem iw [32, 64] -/
def vex_exec_gather (iw : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let vsib ← do (decode_vsib_vex modrm pfx)
  let ew : Int :=
    if (pfx.vex_w : Bool)
    then 64
    else 32
  if (pfx.vex_l : Bool)
  then (vex_gather (vl := 256) iw ew dst pfx.vex_vvvv vsib)
  else (vex_gather (vl := 128) iw ew dst pfx.vex_vvvv vsib)

