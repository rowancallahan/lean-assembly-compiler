import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.SimdFpExceptions
import X86S.Mem
import X86S.Operands
import X86S.Branchless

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

/-- Type quantifiers: modbits : Nat, 0 ≤ modbits ∧ modbits ≤ 2 -/
def decode_sib (sib : (BitVec 8)) (modbits : Nat) (pfx : Prefixes) : SailM (BitVec 64) := do
  let scale : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb sib 7 6))
  let base_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb sib 2 0)))
  let index_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
  let base_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 0)) : Bool)
    then (pure (sign_extend (m := 64) (← (fetch 4))))
    else
      (do
        if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 1)) : Bool)
        then (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64) (← (fetch 1)))))
        else
          (do
            if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 2)) : Bool)
            then do
              (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64) (← (fetch 4)))))
            else
              (do
                if ((modbits == 0) : Bool)
                then (read_gpr (os := 64) base_idx)
                else
                  (do
                    if ((modbits == 1) : Bool)
                    then do
                      (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64)
                            (← (fetch 1)))))
                    else do
                      (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64)
                            (← (fetch 4))))))))) ) : SailM qword )
  let index_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 5 3) == 0b100#3) && (pfx.rex_x == 0#1)) : Bool)
    then (pure 0x0000000000000000#64)
    else
      (do
        let idx_reg ← do (read_gpr (os := 64) index_idx)
        match scale with
        | 0 => (pure idx_reg)
        | 1 => (pure (shiftl idx_reg 1))
        | 2 => (pure (shiftl idx_reg 2))
        | _ => (pure (shiftl idx_reg 3))) ) : SailM qword )
  (pure (base_val + index_val))

/-- Type quantifiers: default_seg : Nat, 0 ≤ default_seg ∧ default_seg ≤ 5 -/
def resolve_seg (pfx : Prefixes) (default_seg : Nat) : Nat :=
  match pfx.seg_override with
  | .some s => s
  | none => default_seg

/-- Type quantifiers: modbits : Nat, 0 ≤ modbits ∧ modbits ≤ 3 -/
def base_default_seg (base : (BitVec 3)) (modbits : Nat) (pfx : Prefixes) : Nat :=
  if (((pfx.rex_b == 0#1) && ((base == 0b100#3) || ((base == 0b101#3) && (modbits != 0)))) : Bool)
  then SS
  else DS

def evex_full_disp_n (pfx : Prefixes) : SailM Nat := do
  if (pfx.evex_b : Bool)
  then
    (if (pfx.vex_w : Bool)
    then (pure 8)
    else (pure 4))
  else
    (do
      match pfx.evex_ll with
      | 0 => (pure 16)
      | 1 => (pure 32)
      | 2 => (pure 64)
      | _ => (raise_UD ()))

def evex_half_disp_n (pfx : Prefixes) : SailM Nat := do
  if (pfx.evex_b : Bool)
  then (pure 4)
  else
    (do
      match pfx.evex_ll with
      | 0 => (pure 8)
      | 1 => (pure 16)
      | 2 => (pure 32)
      | _ => (raise_UD ()))

def evex_fp_disp_n (mp : MandatoryPrefix) (pfx : Prefixes) : SailM Nat := do
  match mp with
  | .MP_F3 => (pure 4)
  | .MP_F2 => (pure 8)
  | _ => (evex_full_disp_n pfx)

/-- Type quantifiers: disp_n : Nat, modbits : Nat, 0 ≤ modbits ∧ modbits ≤ 2, 1 ≤ disp_n ∧
  disp_n ≤ 64 -/
def decode_sib_evex (sib : (BitVec 8)) (modbits : Nat) (pfx : Prefixes) (disp_n : Nat) : SailM (BitVec 64) := do
  let scale : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb sib 7 6))
  let base_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb sib 2 0)))
  let index_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
  let base_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 0)) : Bool)
    then (pure (sign_extend (m := 64) (← (fetch 4))))
    else
      (do
        if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 1)) : Bool)
        then
          (do
            let d8 ← (( do (fetch 1) ) : SailM byte )
            let scaled_disp : qword := (get_slice_int 64 ((BitVec.toInt d8) *i disp_n) 0)
            (pure ((← (read_gpr (os := 64) base_idx)) + scaled_disp)))
        else
          (do
            if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 2)) : Bool)
            then do
              (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64) (← (fetch 4)))))
            else
              (do
                if ((modbits == 0) : Bool)
                then (read_gpr (os := 64) base_idx)
                else
                  (do
                    if ((modbits == 1) : Bool)
                    then
                      (do
                        let d8 ← (( do (fetch 1) ) : SailM byte )
                        let scaled_disp : qword :=
                          (get_slice_int 64 ((BitVec.toInt d8) *i disp_n) 0)
                        (pure ((← (read_gpr (os := 64) base_idx)) + scaled_disp)))
                    else do
                      (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64)
                            (← (fetch 4))))))))) ) : SailM qword )
  let index_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 5 3) == 0b100#3) && (pfx.rex_x == 0#1)) : Bool)
    then (pure 0x0000000000000000#64)
    else
      (do
        let idx_reg ← do (read_gpr (os := 64) index_idx)
        match scale with
        | 0 => (pure idx_reg)
        | 1 => (pure (shiftl idx_reg 1))
        | 2 => (pure (shiftl idx_reg 2))
        | _ => (pure (shiftl idx_reg 3))) ) : SailM qword )
  (pure (base_val + index_val))

/-- Type quantifiers: modbits : Nat, 0 ≤ modbits ∧ modbits ≤ 3 -/
def vsib_seg_asize (sib : (BitVec 8)) (modbits : Nat) (pfx : Prefixes) : SailM (Nat × Bool) := do
  let asz ← do (get_address_size pfx)
  if ((asz == 16) : Bool)
  then (raise_UD ())
  else (pure ())
  (pure ((resolve_seg pfx (base_default_seg (Sail.BitVec.extractLsb sib 2 0) modbits pfx)), (asz == 64)))

/-- Type quantifiers: disp_n : Nat, 1 ≤ disp_n ∧ disp_n ≤ 64 -/
def decode_vsib_evex (modrm : (BitVec 8)) (pfx : Prefixes) (disp_n : Nat) : SailM VSIB := do
  let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
  let sib ← (( do (fetch 1) ) : SailM byte )
  let scale : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb sib 7 6))
  let (seg, addr64) ← do (vsib_seg_asize sib modbits pfx)
  let base_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb sib 2 0)))
  let v_prime : (BitVec 1) :=
    if ((pfx.evex_vvvvv ≥b 16) : Bool)
    then 1#1
    else 0#1
  let vidx : simd_idx :=
    (BitVec.toNatInt (v_prime +++ (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3))))
  let base_val ← (( do
    if ((((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 0)) : Bool)
    then (pure (sign_extend (m := 64) (← (fetch 4))))
    else
      (do
        if ((modbits == 0) : Bool)
        then (read_gpr (os := 64) base_idx)
        else
          (do
            if ((modbits == 1) : Bool)
            then
              (do
                let d8 ← (( do (fetch 1) ) : SailM byte )
                let scaled_disp : qword := (get_slice_int 64 ((BitVec.toInt d8) *i disp_n) 0)
                (pure ((← (read_gpr (os := 64) base_idx)) + scaled_disp)))
            else do
              (pure ((← (read_gpr (os := 64) base_idx)) + (sign_extend (m := 64) (← (fetch 4)))))))
    ) : SailM qword )
  (pure { vsib_base := base_val
          vsib_vidx := vidx
          vsib_scale := scale
          vsib_seg := seg
          vsib_addr64 := addr64 })

def rip_relative_rm (pfx : Prefixes) (disp : (BitVec 64)) : SailM RM := do
  writeReg rip_rel_pending true
  writeReg rip_rel_disp disp
  writeReg rip_rel_mask ((sign_extend (m := 64) (Complement.complement pfx.has_adsize)) ||| 0x00000000FFFFFFFF#64)
  (pure (RM_mem
      { seg := (resolve_seg pfx DS)
        addr := ← (rip_relative_offset ()) }))

/-- Type quantifiers: disp_n : Nat, 1 ≤ disp_n ∧ disp_n ≤ 64 -/
def modrm_rm_16 (modrm : (BitVec 8)) (pfx : Prefixes) (disp_n : Nat) : SailM RM := do
  let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
  let rm_raw : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  if ((modbits == 3) : Bool)
  then do
    (pure (RM_reg
        { gpr_idx := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
          has_rex := false }))
  else
    (do
      let base ← (( do
        match rm_raw with
        | 0 => (pure ((← (read_gpr (os := 16) RBX)) + (← (read_gpr (os := 16) RSI))))
        | 1 => (pure ((← (read_gpr (os := 16) RBX)) + (← (read_gpr (os := 16) RDI))))
        | 2 => (pure ((← (read_gpr (os := 16) RBP)) + (← (read_gpr (os := 16) RSI))))
        | 3 => (pure ((← (read_gpr (os := 16) RBP)) + (← (read_gpr (os := 16) RDI))))
        | 4 => (read_gpr (os := 16) RSI)
        | 5 => (read_gpr (os := 16) RDI)
        | 6 =>
          (do
            if ((modbits == 0) : Bool)
            then (pure 0x0000#16)
            else (read_gpr (os := 16) RBP))
        | _ => (read_gpr (os := 16) RBX) ) : SailM word )
      let ea ← (( do
        if (((modbits == 0) && (rm_raw == 6)) : Bool)
        then (fetch 2)
        else
          (do
            if ((modbits == 0) : Bool)
            then (pure base)
            else
              (do
                if ((modbits == 1) : Bool)
                then
                  (do
                    let d8 ← (( do (fetch 1) ) : SailM byte )
                    (pure (base + (get_slice_int 16 ((BitVec.toInt d8) *i disp_n) 0))))
                else (pure (base + (← (fetch 2)))))) ) : SailM word )
      let default_seg : segreg_idx :=
        if (((rm_raw == 2) || (rm_raw == 3)) : Bool)
        then SS
        else
          (if (((rm_raw == 6) && (modbits != 0)) : Bool)
          then SS
          else DS)
      (pure (RM_mem
          { seg := (resolve_seg pfx default_seg)
            addr := (zero_extend (m := 64) ea) })))

/-- Type quantifiers: disp_n : Nat, 1 ≤ disp_n ∧ disp_n ≤ 64 -/
def modrm_rm_evex (modrm : (BitVec 8)) (pfx : Prefixes) (disp_n : Nat) : SailM RM := do
  if (((← (get_address_size pfx)) == 16) : Bool)
  then (modrm_rm_16 modrm pfx disp_n)
  else
    (do
      let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
      let rm_raw : (BitVec 3) := (Sail.BitVec.extractLsb modrm 2 0)
      if ((modbits == 3) : Bool)
      then
        (do
          if (pfx.evex_b : Bool)
          then writeReg simd_fp_sae true
          else (pure ())
          (pure (RM_reg
              { gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ rm_raw))
                has_rex := pfx.has_rex })))
      else
        (do
          if (((modbits == 0) && (rm_raw == 0b101#3)) : Bool)
          then
            (do
              let disp ← (( do (pure (sign_extend (m := 64) (← (fetch 4)))) ) : SailM qword )
              if (((← readReg cur_mode) == LongMode) : Bool)
              then (rip_relative_rm pfx disp)
              else
                (let ea : qword := (disp &&& 0x00000000FFFFFFFF#64)
                (pure (RM_mem
                    { seg := (resolve_seg pfx DS)
                      addr := ea }))))
          else
            (do
              let asz ← do (get_address_size pfx)
              let default_seg : segreg_idx := (base_default_seg rm_raw modbits pfx)
              let (addr, default_seg) ← (( do
                if ((rm_raw == 0b100#3) : Bool)
                then
                  (do
                    let sib ← (( do (fetch 1) ) : SailM byte )
                    let default_seg : segreg_idx :=
                      (base_default_seg (Sail.BitVec.extractLsb sib 2 0) modbits pfx)
                    (pure ((← (decode_sib_evex sib modbits pfx disp_n)), default_seg)))
                else do
                  (pure ((← do
                      if ((modbits == 0) : Bool)
                      then (read_gpr (os := 64) (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))
                      else
                        (do
                          if ((modbits == 1) : Bool)
                          then
                            (do
                              let d8 ← (( do (fetch 1) ) : SailM byte )
                              let scaled_disp : qword :=
                                (get_slice_int 64 ((BitVec.toInt d8) *i disp_n) 0)
                              (pure ((← (read_gpr (os := 64)
                                      (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))) + scaled_disp)))
                          else do
                            (pure ((← (read_gpr (os := 64)
                                    (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))) + (sign_extend
                                  (m := 64) (← (fetch 4))))))), default_seg)) ) : SailM
                ((BitVec 64) × Nat) )
              let addr : qword :=
                match asz with
                | 16 => (addr &&& 0x000000000000FFFF#64)
                | 32 => (addr &&& 0x00000000FFFFFFFF#64)
                | _ => addr
              (pure (RM_mem
                  { seg := (resolve_seg pfx default_seg)
                    addr := addr })))))

def modrm_rm_adjust_sp (modrm : (BitVec 8)) (pfx : Prefixes) (sp_delta : (BitVec 64)) : SailM RM := do
  if (((← (get_address_size pfx)) == 16) : Bool)
  then (modrm_rm_16 modrm pfx 1)
  else
    (do
      let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
      let rm_raw : (BitVec 3) := (Sail.BitVec.extractLsb modrm 2 0)
      if ((modbits == 3) : Bool)
      then do
        (pure (RM_reg
            { gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ rm_raw))
              has_rex := pfx.has_rex }))
      else
        (do
          if (((modbits == 0) && (rm_raw == 0b101#3)) : Bool)
          then
            (do
              let disp ← (( do (pure (sign_extend (m := 64) (← (fetch 4)))) ) : SailM qword )
              if (((← readReg cur_mode) == LongMode) : Bool)
              then (rip_relative_rm pfx disp)
              else
                (let ea : qword := (disp &&& 0x00000000FFFFFFFF#64)
                (pure (RM_mem
                    { seg := (resolve_seg pfx DS)
                      addr := ea }))))
          else
            (do
              let asz ← do (get_address_size pfx)
              let default_seg : segreg_idx := (base_default_seg rm_raw modbits pfx)
              let (addr, default_seg) ← (( do
                if ((rm_raw == 0b100#3) : Bool)
                then
                  (do
                    let sib ← (( do (fetch 1) ) : SailM byte )
                    let default_seg : segreg_idx :=
                      (base_default_seg (Sail.BitVec.extractLsb sib 2 0) modbits pfx)
                    let base_sp :=
                      (((Sail.BitVec.extractLsb sib 2 0) == 0b100#3) && (pfx.rex_b == 0#1))
                    (pure (((← (decode_sib sib modbits pfx)) + (if (base_sp : Bool)
                        then sp_delta
                        else (zeros (n := 64)))), default_seg)))
                else do
                  (pure ((← do
                      if ((modbits == 0) : Bool)
                      then (read_gpr (os := 64) (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))
                      else
                        (do
                          if ((modbits == 1) : Bool)
                          then do
                            (pure ((← (read_gpr (os := 64)
                                    (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))) + (sign_extend
                                  (m := 64) (← (fetch 1)))))
                          else do
                            (pure ((← (read_gpr (os := 64)
                                    (BitVec.toNatInt (pfx.rex_b +++ rm_raw)))) + (sign_extend
                                  (m := 64) (← (fetch 4))))))), default_seg)) ) : SailM
                ((BitVec 64) × Nat) )
              let addr : qword :=
                match asz with
                | 16 => (addr &&& 0x000000000000FFFF#64)
                | 32 => (addr &&& 0x00000000FFFFFFFF#64)
                | _ => addr
              (pure (RM_mem
                  { seg := (resolve_seg pfx default_seg)
                    addr := addr })))))

def modrm_rm (modrm : (BitVec 8)) (pfx : Prefixes) : SailM RM := do
  (modrm_rm_adjust_sp modrm pfx (zeros (n := 64)))

def modrm_xrm (modrm : (BitVec 8)) (pfx : Prefixes) : SailM XRM := do
  match (← (modrm_rm modrm pfx)) with
  | .RM_reg _ =>
    (pure (XRM_reg (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))))
  | .RM_mem m => (pure (XRM_mem m))

def fetch_modrm (pfx : Prefixes) : SailM (GPRRef × RM) := do
  let modrm ← (( do (fetch 1) ) : SailM byte )
  (pure ((modrm_reg modrm pfx), (← (modrm_rm modrm pfx))))

def fetch_modrm_raw (pfx : Prefixes) : SailM (Nat × RM) := do
  let modrm ← (( do (fetch 1) ) : SailM byte )
  let reg_field : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  (pure (reg_field, (← (modrm_rm modrm pfx))))

def check_sse_src_alignment (m : MemRef) : SailM Unit := do
  if (((BitVec.access (← readReg MXCSR) 17) == 0#1) : Bool)
  then (check_memref_alignment m 16)
  else (pure ())

def decode_xmm_src (src : XRM) : SailM (BitVec 128) := do
  match src with
  | .XRM_reg xi => (read_simd (vl := 128) xi)
  | .XRM_mem m =>
    (do
      (check_sse_src_alignment m)
      (read_mem_ref (n := 128) m))

def decode_xmm_src_aligned (src : XRM) : SailM (BitVec 128) := do
  match src with
  | .XRM_reg xi => (read_simd (vl := 128) xi)
  | .XRM_mem m =>
    (do
      (check_memref_alignment m 16)
      (read_mem_ref (n := 128) m))

def decode_xmm_src_u (src : XRM) : SailM (BitVec 128) := do
  match src with
  | .XRM_reg xi => (read_simd (vl := 128) xi)
  | .XRM_mem m => (read_mem_ref (n := 128) m)

def decode_sse_fp_src (src : XRM) (mp : MandatoryPrefix) : SailM (BitVec 128) := do
  match src with
  | .XRM_reg xi => (read_simd (vl := 128) xi)
  | .XRM_mem m =>
    (do
      match mp with
      | .MP_F3 => (pure (zero_extend (m := 128) (← (read_mem_ref (n := 32) m))))
      | .MP_F2 => (pure (zero_extend (m := 128) (← (read_mem_ref (n := 64) m))))
      | _ =>
        (do
          (check_sse_src_alignment m)
          (read_mem_ref (n := 128) m)))

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def decode_scalar_src {eb : _} (src : XRM) : SailM (BitVec eb) := do
  match src with
  | .XRM_reg xi =>
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (eb -i 1) 0))
  | .XRM_mem m => (read_mem_ref (n := eb) m)

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def decode_xmm_partial_src {n : _} (src : XRM) : SailM (BitVec n) := do
  match src with
  | .XRM_reg xi =>
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (n -i 1) 0))
  | .XRM_mem m => (read_mem_ref (n := n) m)

def check_operand_ac (addr : (BitVec 64)) (mask : (BitVec 4)) : SailM Unit := do
  let ac ← do
    (pure ((bool_to_bit ((← readReg cur_cpl) == 3)) &&& ((BitVec.access (← readReg CR0) 18) &&& (← readReg AC_flag))))
  if (((ac &&& (is_nonzero ((Sail.BitVec.extractLsb addr 3 0) &&& mask))) == 1#1) : Bool)
  then sailThrow ((Fault (EXN_AC, 0x00000000#32)))
  else (pure ())

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def read_mov_mem {n : _} (m : MemRef) : SailM (BitVec n) := do
  let addr ← do (seg_linear m (Int.tdiv n 8))
  (check_operand_ac addr (to_bits (l := 4) ((Int.tdiv n 8) -i 1)))
  (read_mem_data (n := n) addr)

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def write_mov_mem {n : _} (m : MemRef) (data : (BitVec n)) : SailM Unit := do
  let addr ← do (seg_linear_write m (Int.tdiv n 8))
  (check_operand_ac addr (to_bits (l := 4) ((Int.tdiv n 8) -i 1)))
  (write_mem_linear (n := n) addr data)

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def read_mov_rm {n : _} (src : RM) : SailM (BitVec n) := do
  match src with
  | .RM_reg r => (read_gpr_ref (os := n) r)
  | .RM_mem m => (read_mov_mem (n := n) m)

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def write_mov_rm {n : _} (dst : RM) (data : (BitVec n)) : SailM Unit := do
  match dst with
  | .RM_reg r => (write_gpr_ref (os := n) r data)
  | .RM_mem m => (write_mov_mem (n := n) m data)

