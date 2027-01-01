import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.SimdFpExceptions
import X86S.Mem
import X86S.Operands
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnXsave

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

def amx_check (pfx : Prefixes) : SailM Unit := do
  if ((! (← readReg has_amx_tile)) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((BitVec.access (← readReg CR4) 18) == 0#1) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((Sail.BitVec.extractLsb (← readReg XCR0) 18 17) != 0b11#2) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((bne (← readReg cur_mode) LongMode) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((pfx.vex_l || pfx.vex_w) : Bool)
  then (raise_UD ())
  else (pure ())

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 31 -/
def amx_tile_operand (t : Nat) : SailM Nat := do
  if ((t >b 7) : Bool)
  then (raise_UD ())
  else (pure ())
  sail_assert (t ≤b 7) "insn_amx.sail:32.15-32.16"
  (pure t)

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def amx_tile_valid (t : Nat) : SailM Bool := do
  (pure (((GetElem?.getElem! (← readReg tilecfg_rows) t) != 0x00#8) && ((GetElem?.getElem!
          (← readReg tilecfg_colsb) t) != 0x0000#16)))

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def amx_rows (t : Nat) : SailM Nat := do
  let rows ← do (pure (BitVec.toNatInt (GetElem?.getElem! (← readReg tilecfg_rows) t)))
  sail_assert (rows ≤b 16) "insn_amx.sail:46.19-46.20"
  (pure rows)

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def amx_colsb (t : Nat) : SailM Nat := do
  let colsb ← do (pure (BitVec.toNatInt (GetElem?.getElem! (← readReg tilecfg_colsb) t)))
  sail_assert (colsb ≤b 64) "insn_amx.sail:53.20-53.21"
  (pure colsb)

def amx_check_xfd (_ : Unit) : SailM Unit := do
  if ((← (xfd_enabled 18)) : Bool)
  then (raise_xfd_nm 18)
  else (pure ())

/-- Type quantifiers: colsb : Nat, 0 ≤ colsb ∧ colsb ≤ 64 -/
def amx_row_keep (colsb : Nat) : (BitVec 512) :=
  (shiftr ((ones (n := 512)) : zmmword) (512 -i (8 *i colsb)))

def exec_ldtilecfg (m : MemRef) : SailM Unit := do
  let buf ← (( do (read_mem_ref (n := 512) m) ) : SailM (BitVec 512) )
  let palette : byte := (Sail.BitVec.extractLsb buf 7 0)
  let error : Bool := (zopz0zK_u palette 0x01#8)
  let error ← (( do
    if ((palette != 0x00#8) : Bool)
    then
      (do
        let error : Bool :=
          if (((Sail.BitVec.extractLsb buf 127 16) != (zeros (n := ((127 -i 16) +i 1)))) : Bool)
          then true
          else error
        let error ← (( do
          let loop_n_lower := 0
          let loop_n_upper := 7
          let mut loop_vars := error
          for n in [loop_n_lower:loop_n_upper:1]i do
            let error := loop_vars
            loop_vars :=
              let colsb : word := (velem_nat 16 buf (8 +i n))
              if ((zopz0zK_u colsb 0x0040#16) : Bool)
              then true
              else error
          (pure loop_vars) ) : SailM Bool )
        let error : Bool :=
          if (((Sail.BitVec.extractLsb buf 383 256) != (zeros (n := ((383 -i 256) +i 1)))) : Bool)
          then true
          else error
        let error ← (( do
          let loop_n_lower := 0
          let loop_n_upper := 7
          let mut loop_vars_1 := error
          for n in [loop_n_lower:loop_n_upper:1]i do
            let error := loop_vars_1
            loop_vars_1 :=
              let rows : byte := (velem_nat 8 buf (48 +i n))
              if ((zopz0zK_u rows 0x10#8) : Bool)
              then true
              else error
          (pure loop_vars_1) ) : SailM Bool )
        let error : Bool :=
          if (((Sail.BitVec.extractLsb buf 511 448) != (zeros (n := ((511 -i 448) +i 1)))) : Bool)
          then true
          else error
        let loop_n_lower := 0
        let loop_n_upper := 7
        let mut loop_vars_2 := error
        for n in [loop_n_lower:loop_n_upper:1]i do
          let error := loop_vars_2
          loop_vars_2 :=
            let colsb : word := (velem_nat 16 buf (8 +i n))
            let rows : byte := (velem_nat 8 buf (48 +i n))
            if ((neq_bool (rows == 0x00#8) (colsb == 0x0000#16)) : Bool)
            then true
            else error
        (pure loop_vars_2))
    else (pure error) ) : SailM Bool )
  if (error : Bool)
  then (raise_GP0 ())
  else (pure ())
  if ((palette == 0x00#8) : Bool)
  then (amx_init_tilecfg ())
  else
    (do
      writeReg tilecfg_palette palette
      writeReg tilecfg_start_row (Sail.BitVec.extractLsb buf 15 8)
      let loop_n_lower := 0
      let loop_n_upper := 7
      let mut loop_vars_3 := ()
      for n in [loop_n_lower:loop_n_upper:1]i do
        let () := loop_vars_3
        loop_vars_3 ← do
          writeReg tilecfg_colsb (vectorUpdate (← readReg tilecfg_colsb) n
            (velem_nat 16 buf (8 +i n)))
          writeReg tilecfg_rows (vectorUpdate (← readReg tilecfg_rows) n
            (velem_nat 8 buf (48 +i n)))
      (pure loop_vars_3))
  (amx_zero_all_tiles ())

def exec_sttilecfg (m : MemRef) : SailM Unit := do
  let buf : (BitVec 512) := (zeros (n := 512))
  let buf ← (( do
    if (((← readReg tilecfg_palette) != 0x00#8) : Bool)
    then
      (do
        let buf ← (pure (Sail.BitVec.updateSubrange buf 7 0 (← readReg tilecfg_palette)))
        let buf ← (pure (Sail.BitVec.updateSubrange buf 15 8 (← readReg tilecfg_start_row)))
        let loop_n_lower := 0
        let loop_n_upper := 7
        let mut loop_vars := buf
        for n in [loop_n_lower:loop_n_upper:1]i do
          let buf := loop_vars
          loop_vars ← do
            let buf ←
              (pure (Sail.BitVec.updateSubrange buf ((16 *i n) +i 143) ((16 *i n) +i 128)
                  (GetElem?.getElem! (← readReg tilecfg_colsb) n)))
            (pure (Sail.BitVec.updateSubrange buf ((8 *i n) +i 391) ((8 *i n) +i 384)
                (GetElem?.getElem! (← readReg tilecfg_rows) n)))
        (pure loop_vars))
    else (pure buf) ) : SailM (BitVec 512) )
  (write_mem_ref (n := 512) m buf)

def exec_tilerelease (_ : Unit) : SailM Unit := do
  (amx_zero_all_tiles ())
  (amx_init_tilecfg ())

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def exec_tilezero (t : Nat) : SailM Unit := do
  if (((← readReg tilecfg_palette) == 0x00#8) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((! (← (amx_tile_valid t))) : Bool)
  then (raise_UD ())
  else (pure ())
  (amx_check_xfd ())
  let loop_r_lower := 0
  let loop_r_upper := 15
  let mut loop_vars := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i t) +i r) (zeros (n := 512)))
  (pure loop_vars)
  writeReg tilecfg_start_row 0x00#8

def amx_decode_sibmem (modrm : (BitVec 8)) (pfx : Prefixes) : SailM (MemRef × (BitVec 64)) := do
  let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
  if (((modbits == 3) || ((Sail.BitVec.extractLsb modrm 2 0) != 0b100#3)) : Bool)
  then (raise_UD ())
  else (pure ())
  let sib ← (( do (fetch 1) ) : SailM byte )
  let scale : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb sib 7 6))
  let base_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb sib 2 0)))
  let index_idx : gpr_idx := (BitVec.toNatInt (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
  let no_base : Bool := (((Sail.BitVec.extractLsb sib 2 0) == 0b101#3) && (modbits == 0))
  let base_val ← (( do
    if (no_base : Bool)
    then (pure (zeros (n := 64)))
    else (read_gpr (os := 64) base_idx) ) : SailM qword )
  let disp ← (( do
    match modbits with
    | 0 =>
      (do
        if (no_base : Bool)
        then (pure (sign_extend (m := 64) (← (fetch 4))))
        else (pure (zeros (n := 64))))
    | 1 => (pure (sign_extend (m := 64) (← (fetch 1))))
    | _ => (pure (sign_extend (m := 64) (← (fetch 4)))) ) : SailM qword )
  let stride ← (( do
    if ((((Sail.BitVec.extractLsb sib 5 3) == 0b100#3) && (pfx.rex_x == 0#1)) : Bool)
    then (pure (zeros (n := 64)))
    else (pure (shiftl (← (read_gpr (os := 64) index_idx)) scale)) ) : SailM qword )
  (pure ({ seg := (resolve_seg pfx (base_default_seg (Sail.BitVec.extractLsb sib 2 0) modbits pfx))
           addr := (base_val + disp) }, stride))

/-- Type quantifiers: r : Nat, 0 ≤ r ∧ r ≤ 15 -/
def amx_row_addr (m : MemRef) (stride : (BitVec 64)) (r : Nat) (pfx : Prefixes) : MemRef :=
  let ea : qword :=
    (get_slice_int 64 ((BitVec.toNatInt m.addr) +i (r *i (BitVec.toNatInt stride))) 0)
  let ad_keep : qword := (sign_extend (m := 64) (Complement.complement pfx.has_adsize))
  { seg := m.seg
    addr := (ea &&& (ad_keep ||| 0x00000000FFFFFFFF#64)) }

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def amx_check_load_store (t : Nat) : SailM (Nat × Nat × Nat) := do
  if (((← readReg tilecfg_palette) == 0x00#8) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((! (← (amx_tile_valid t))) : Bool)
  then (raise_UD ())
  else (pure ())
  let rows ← do (amx_rows t)
  let colsb ← do (amx_colsb t)
  if (((Int.tmod colsb 4) != 0) : Bool)
  then (raise_UD ())
  else (pure ())
  let start ← do (pure (BitVec.toNatInt (← readReg tilecfg_start_row)))
  if ((start ≥b rows) : Bool)
  then (raise_UD ())
  else (pure ())
  (amx_check_xfd ())
  sail_assert ((1 ≤b rows) && ((4 ≤b colsb) && (start ≤b 15))) "insn_amx.sail:202.45-202.46"
  (pure (start, rows, (Int.tdiv colsb 4)))

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def exec_tileloadd (t : Nat) (m : MemRef) (stride : (BitVec 64)) (pfx : Prefixes) : SailM Unit := do
  let (start, rows, ndw) ← do (amx_check_load_store t)
  let loop_r_lower := start
  let loop_r_upper := 15
  let mut loop_vars := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i t) +i r) (zeros (n := 512)))
  (pure loop_vars)
  let loop_r_lower := start
  let loop_r_upper := (rows -i 1)
  let mut loop_vars_1 := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      writeReg tilecfg_start_row (to_bits (l := 8) r)
      let addr ← do (seg_linear (amx_row_addr m stride r pfx) (4 *i ndw))
      let row : zmmword := (zeros (n := 512))
      let row ← (( do
        let loop_j_lower := 0
        let loop_j_upper := (ndw -i 1)
        let mut loop_vars_2 := row
        for j in [loop_j_lower:loop_j_upper:1]i do
          let row := loop_vars_2
          loop_vars_2 ← do
            (pure (Sail.BitVec.updateSubrange row ((32 *i j) +i 31) (32 *i j)
                (← (read_mem_data (n := 32) (BitVec.addInt addr (4 *i j))))))
        (pure loop_vars_2) ) : SailM (BitVec 512) )
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i t) +i r) row)
  (pure loop_vars_1)
  writeReg tilecfg_start_row 0x00#8

/-- Type quantifiers: t : Nat, 0 ≤ t ∧ t ≤ 7 -/
def exec_tilestored (t : Nat) (m : MemRef) (stride : (BitVec 64)) (pfx : Prefixes) : SailM Unit := do
  let (start, rows, ndw) ← do (amx_check_load_store t)
  let loop_r_lower := start
  let loop_r_upper := (rows -i 1)
  let mut loop_vars := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg tilecfg_start_row (to_bits (l := 8) r)
      let addr ← do (seg_linear_write (amx_row_addr m stride r pfx) (4 *i ndw))
      (check_crossing_pages addr (4 *i ndw) PT_Write)
      let row ← (( do (pure (GetElem?.getElem! (← readReg TMM) ((16 *i t) +i r))) ) : SailM
        zmmword )
      let loop_j_lower := 0
      let loop_j_upper := (ndw -i 1)
      let mut loop_vars_1 := ()
      for j in [loop_j_lower:loop_j_upper:1]i do
        let () := loop_vars_1
        loop_vars_1 ← do
          (write_mem_linear (n := 32) (BitVec.addInt addr (4 *i j)) (velem_nat 32 row j))
      (pure loop_vars_1)
  (pure loop_vars)
  writeReg tilecfg_start_row 0x00#8

/-- Type quantifiers: src2 : Nat, src1 : Nat, dst : Nat, 0 ≤ dst ∧ dst ≤ 7, 0 ≤ src1 ∧
  src1 ≤ 7, 0 ≤ src2 ∧ src2 ≤ 7 -/
def amx_check_tmul (dst : Nat) (src1 : Nat) (src2 : Nat) : SailM (Nat × Nat × Nat) := do
  if (((dst == src1) || ((src1 == src2) || (dst == src2))) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((← readReg tilecfg_palette) == 0x00#8) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((! (← (amx_tile_valid dst))) || ((! (← (amx_tile_valid src1))) || (! (← (amx_tile_valid
               src2))))) : Bool)
  then (raise_UD ())
  else (pure ())
  let dst_colsb ← do (amx_colsb dst)
  let src1_colsb ← do (amx_colsb src1)
  let src2_colsb ← do (amx_colsb src2)
  if ((((Int.tmod dst_colsb 4) != 0) || (((Int.tmod src1_colsb 4) != 0) || ((Int.tmod src2_colsb 4) != 0))) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((dst_colsb != src2_colsb) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((← (amx_rows dst)) != (← (amx_rows src1))) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((Int.tdiv src1_colsb 4) != (← (amx_rows src2))) : Bool)
  then (raise_UD ())
  else (pure ())
  (amx_check_xfd ())
  let m_rows ← do (amx_rows dst)
  sail_assert ((1 ≤b m_rows) && ((4 ≤b src1_colsb) && (4 ≤b dst_colsb))) "insn_amx.sail:274.55-274.56"
  (pure (m_rows, (Int.tdiv src1_colsb 4), (Int.tdiv dst_colsb 4)))

/-- Type quantifiers: k_ex1350429_ : Bool, k_ex1350428_ : Bool -/
def amx_dpbd (x_signed : Bool) (y_signed : Bool) (c : (BitVec 32)) (x : (BitVec 32)) (y : (BitVec 32)) : (BitVec 32) := Id.run do
  let sum : Int := (BitVec.toNatInt c)
  let sum ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 3
    let mut loop_vars := sum
    for i in [loop_i_lower:loop_i_upper:1]i do
      let sum := loop_vars
      loop_vars :=
        let xb : byte := (velem_nat 8 x i)
        let yb : byte := (velem_nat 8 y i)
        let xv : Int :=
          if (x_signed : Bool)
          then (BitVec.toInt xb)
          else (BitVec.toNatInt xb)
        let yv : Int :=
          if (y_signed : Bool)
          then (BitVec.toInt yb)
          else (BitVec.toNatInt yb)
        (sum +i (xv *i yv))
    (pure loop_vars) ) : Id Int )
  (pure (get_slice_int 32 sum 0))

/-- Type quantifiers: src2 : Nat, src1 : Nat, dst : Nat, k_ex1350431_ : Bool, k_ex1350430_ : Bool, 0
  ≤ dst ∧ dst ≤ 7, 0 ≤ src1 ∧ src1 ≤ 7, 0 ≤ src2 ∧ src2 ≤ 7 -/
def exec_tdpbd (a_signed : Bool) (b_signed : Bool) (dst : Nat) (src1 : Nat) (src2 : Nat) : SailM Unit := do
  let (m_rows, k, n) ← do (amx_check_tmul dst src1 src2)
  let loop_m_lower := 0
  let loop_m_upper := (m_rows -i 1)
  let mut loop_vars := ()
  for m in [loop_m_lower:loop_m_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let acc ← (( do (pure (GetElem?.getElem! (← readReg TMM) ((16 *i dst) +i m))) ) : SailM
        zmmword )
      let acc ← (( do
        let loop_kk_lower := 0
        let loop_kk_upper := (k -i 1)
        let mut loop_vars_1 := acc
        for kk in [loop_kk_lower:loop_kk_upper:1]i do
          let acc := loop_vars_1
          loop_vars_1 ← do
            let a ← (( do
              (pure (velem_nat 32 (GetElem?.getElem! (← readReg TMM) ((16 *i src1) +i m)) kk)) ) :
              SailM dword )
            let b_row ← (( do (pure (GetElem?.getElem! (← readReg TMM) ((16 *i src2) +i kk))) )
              : SailM zmmword )
            let loop_nn_lower := 0
            let loop_nn_upper := (n -i 1)
            let mut loop_vars_2 := acc
            for nn in [loop_nn_lower:loop_nn_upper:1]i do
              let acc := loop_vars_2
              loop_vars_2 :=
                let lo := (32 *i nn)
                (Sail.BitVec.updateSubrange acc (lo +i 31) lo
                  (amx_dpbd a_signed b_signed (Sail.BitVec.extractLsb acc (lo +i 31) lo) a
                    (velem_nat 32 b_row nn)))
            (pure loop_vars_2)
        (pure loop_vars_1) ) : SailM (BitVec 512) )
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i dst) +i m)
        (acc &&& (amx_row_keep (4 *i n))))
  (pure loop_vars)
  let loop_r_lower := m_rows
  let loop_r_upper := 15
  let mut loop_vars_3 := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars_3
    loop_vars_3 ← do
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i dst) +i r) (zeros (n := 512)))
  (pure loop_vars_3)
  writeReg tilecfg_start_row 0x00#8

def amx_bf16_to_fp32 (x : (BitVec 16)) : (BitVec 32) :=
  (x +++ 0x0000#16)

/-- Type quantifiers: src2 : Nat, src1 : Nat, dst : Nat, 0 ≤ dst ∧ dst ≤ 7, 0 ≤ src1 ∧
  src1 ≤ 7, 0 ≤ src2 ∧ src2 ≤ 7 -/
def exec_tdpbf16ps (dst : Nat) (src1 : Nat) (src2 : Nat) : SailM Unit := do
  let (m_rows, k, n) ← do (amx_check_tmul dst src1 src2)
  let saved_mxcsr ← do readReg MXCSR
  writeReg MXCSR 0x00009FC0#32
  let loop_m_lower := 0
  let loop_m_upper := (m_rows -i 1)
  let mut loop_vars := ()
  for m in [loop_m_lower:loop_m_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let even : zmmword := (zeros (n := 512))
      let odd : zmmword := (zeros (n := 512))
      let (even, odd) ← (( do
        let loop_kk_lower := 0
        let loop_kk_upper := (k -i 1)
        let mut loop_vars_1 := (even, odd)
        for kk in [loop_kk_lower:loop_kk_upper:1]i do
          let (even, odd) := loop_vars_1
          loop_vars_1 ← do
            let a ← (( do
              (pure (velem_nat 32 (GetElem?.getElem! (← readReg TMM) ((16 *i src1) +i m)) kk)) ) :
              SailM dword )
            let a0 : dword := (amx_bf16_to_fp32 (Sail.BitVec.extractLsb a 15 0))
            let a1 : dword := (amx_bf16_to_fp32 (Sail.BitVec.extractLsb a 31 16))
            let b_row ← (( do (pure (GetElem?.getElem! (← readReg TMM) ((16 *i src2) +i kk))) )
              : SailM zmmword )
            let (even, odd) ← (( do
              let loop_nn_lower := 0
              let loop_nn_upper := (n -i 1)
              let mut loop_vars_2 := (even, odd)
              for nn in [loop_nn_lower:loop_nn_upper:1]i do
                let (even, odd) := loop_vars_2
                loop_vars_2 ← do
                  let lo := (32 *i nn)
                  let b : dword := (velem_nat 32 b_row nn)
                  let even ←
                    (pure (Sail.BitVec.updateSubrange even (lo +i 31) lo
                        (← (fp_fmadd a0 (amx_bf16_to_fp32 (Sail.BitVec.extractLsb b 15 0))
                            (Sail.BitVec.extractLsb even (lo +i 31) lo)))))
                  let odd ←
                    (pure (Sail.BitVec.updateSubrange odd (lo +i 31) lo
                        (← (fp_fmadd a1 (amx_bf16_to_fp32 (Sail.BitVec.extractLsb b 31 16))
                            (Sail.BitVec.extractLsb odd (lo +i 31) lo)))))
                  (pure (even, odd))
              (pure loop_vars_2) ) : SailM ((BitVec 512) × (BitVec 512)) )
            (pure (even, odd))
        (pure loop_vars_1) ) : SailM ((BitVec 512) × (BitVec 512)) )
      let acc ← (( do (pure (GetElem?.getElem! (← readReg TMM) ((16 *i dst) +i m))) ) : SailM
        zmmword )
      let acc ← (( do
        let loop_nn_lower := 0
        let loop_nn_upper := (n -i 1)
        let mut loop_vars_3 := acc
        for nn in [loop_nn_lower:loop_nn_upper:1]i do
          let acc := loop_vars_3
          loop_vars_3 ← do
            let lo := (32 *i nn)
            let pair ← (( do
              (fp_add (Sail.BitVec.extractLsb even (lo +i 31) lo)
                (Sail.BitVec.extractLsb odd (lo +i 31) lo)) ) : SailM dword )
            (pure (Sail.BitVec.updateSubrange acc (lo +i 31) lo
                (← (fp_add (Sail.BitVec.extractLsb acc (lo +i 31) lo) pair))))
        (pure loop_vars_3) ) : SailM (BitVec 512) )
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i dst) +i m)
        (acc &&& (amx_row_keep (4 *i n))))
  (pure loop_vars)
  let loop_r_lower := m_rows
  let loop_r_upper := 15
  let mut loop_vars_4 := ()
  for r in [loop_r_lower:loop_r_upper:1]i do
    let () := loop_vars_4
    loop_vars_4 ← do
      writeReg TMM (vectorUpdate (← readReg TMM) ((16 *i dst) +i r) (zeros (n := 512)))
  (pure loop_vars_4)
  (simd_fp_discard ())
  writeReg MXCSR saved_mxcsr
  writeReg tilecfg_start_row 0x00#8

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_amx (op : Nat) (pfx : Prefixes) : SailM Unit := do
  (amx_check pfx)
  let mp := (get_mandatory_prefix pfx)
  let modrm ← do (fetch 1)
  let modbits : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
  let reg : Nat := (BitVec.toNatInt (pfx.rex_r +++ (Sail.BitVec.extractLsb modrm 5 3)))
  match op with
  | 73 =>
    (do
      if ((pfx.vex_vvvv != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      match (mp, modbits) with
      | (.MP_NONE, 3) =>
        (do
          if ((modrm != 0xC0#8) : Bool)
          then (raise_UD ())
          else (pure ())
          (exec_tilerelease ()))
      | (.MP_NONE, _) =>
        (do
          if (((Sail.BitVec.extractLsb modrm 5 3) != 0b000#3) : Bool)
          then (raise_UD ())
          else (pure ())
          match (← (modrm_rm modrm pfx)) with
          | .RM_mem m => (exec_ldtilecfg m)
          | .RM_reg _ => (raise_UD ()))
      | (.MP_66, 3) => (raise_UD ())
      | (.MP_66, _) =>
        (do
          if (((Sail.BitVec.extractLsb modrm 5 3) != 0b000#3) : Bool)
          then (raise_UD ())
          else (pure ())
          match (← (modrm_rm modrm pfx)) with
          | .RM_mem m => (exec_sttilecfg m)
          | .RM_reg _ => (raise_UD ()))
      | (.MP_F2, 3) =>
        (do
          if (((Sail.BitVec.extractLsb modrm 2 0) != 0b000#3) : Bool)
          then (raise_UD ())
          else (pure ())
          (exec_tilezero (← (amx_tile_operand reg))))
      | _ => (raise_UD ()))
  | 75 =>
    (do
      if ((pfx.vex_vvvv != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      let (m, stride) ← do (amx_decode_sibmem modrm pfx)
      let t ← do (amx_tile_operand reg)
      match mp with
      | .MP_NONE => (raise_UD ())
      | .MP_66 => (exec_tileloadd t m stride pfx)
      | .MP_F2 => (exec_tileloadd t m stride pfx)
      | .MP_F3 => (exec_tilestored t m stride pfx))
  | 92 =>
    (do
      if (((bne mp MP_F3) || (modbits != 3)) : Bool)
      then (raise_UD ())
      else (pure ())
      if ((! (← readReg has_amx_bf16)) : Bool)
      then (raise_UD ())
      else (pure ())
      let dst ← do (amx_tile_operand reg)
      let src1 ← do
        (amx_tile_operand (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0))))
      let src2 ← do (amx_tile_operand pfx.vex_vvvv)
      (exec_tdpbf16ps dst src1 src2))
  | 94 =>
    (do
      if ((modbits != 3) : Bool)
      then (raise_UD ())
      else (pure ())
      if ((! (← readReg has_amx_int8)) : Bool)
      then (raise_UD ())
      else (pure ())
      let dst ← do (amx_tile_operand reg)
      let src1 ← do
        (amx_tile_operand (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0))))
      let src2 ← do (amx_tile_operand pfx.vex_vvvv)
      match mp with
      | .MP_NONE => (exec_tdpbd false false dst src1 src2)
      | .MP_66 => (exec_tdpbd false true dst src1 src2)
      | .MP_F2 => (exec_tdpbd true true dst src1 src2)
      | .MP_F3 => (exec_tdpbd true false dst src1 src2))
  | _ => (raise_UD ())

