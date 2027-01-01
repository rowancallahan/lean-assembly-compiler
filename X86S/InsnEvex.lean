import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.SimdFpExceptions
import X86S.Operands
import X86S.Branchless
import X86S.InsnSimd
import X86S.InsnModrm
import X86S.InsnSseFp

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

def evex_reg_idx (modrm : (BitVec 8)) (pfx : Prefixes) : Nat :=
  let base : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let r_ext : Nat := (BitVec.toNatInt ((zero_extend (m := 1) pfx.rex_r) : (BitVec 1)))
  let rr_ext : Nat := (BitVec.toNatInt ((zero_extend (m := 1) pfx.evex_rr) : (BitVec 1)))
  (((rr_ext *i 16) +i (r_ext *i 8)) +i base)

def evex_kreg_dest (modrm : (BitVec 8)) : Nat :=
  (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))

def evex_rm_reg_idx (modrm : (BitVec 8)) (pfx : Prefixes) : Nat :=
  let base : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  let b_ext : Nat := (BitVec.toNatInt ((zero_extend (m := 1) pfx.rex_b) : (BitVec 1)))
  let x_ext : Nat := (BitVec.toNatInt ((zero_extend (m := 1) pfx.rex_x) : (BitVec 1)))
  (((x_ext *i 16) +i (b_ext *i 8)) +i base)

/-- Type quantifiers: disp_n : Nat, 1 ≤ disp_n ∧ disp_n ≤ 64 -/
def modrm_xrm_evex (modrm : (BitVec 8)) (pfx : Prefixes) (disp_n : Nat) : SailM XRM := do
  match (← (modrm_rm_evex modrm pfx disp_n)) with
  | .RM_reg _ => (pure (XRM_reg (evex_rm_reg_idx modrm pfx)))
  | .RM_mem m => (pure (XRM_mem m))

/-- Type quantifiers: disp_n : Nat, 1 ≤ disp_n ∧ disp_n ≤ 64 -/
def fetch_modrm_evex (pfx : Prefixes) (disp_n : Nat) : SailM (Nat × XRM) := do
  let modrm ← do (fetch 1)
  (pure ((evex_reg_idx modrm pfx), (← (modrm_xrm_evex modrm pfx disp_n))))

/-- Type quantifiers: elem_bytes : Int, nbytes : Int, aaa : Nat, 0 ≤ aaa ∧ aaa ≤ 7 -/
def evex_masked_mem_store (m : MemRef) (data : (BitVec 512)) (aaa : Nat) (nbytes : Int) (elem_bytes : Int) : SailM Unit := do
  if ((aaa == 0) : Bool)
  then
    (do
      match nbytes with
      | 64 => (write_mem_ref (n := 512) m data)
      | 32 => (write_mem_ref (n := 256) m (Sail.BitVec.extractLsb data 255 0))
      | 16 => (write_mem_ref (n := 128) m (Sail.BitVec.extractLsb data 127 0))
      | 8 => (write_mem_ref (n := 64) m (Sail.BitVec.extractLsb data 63 0))
      | 4 => (write_mem_ref (n := 32) m (Sail.BitVec.extractLsb data 31 0))
      | _ => (write_mem_ref (n := 16) m (Sail.BitVec.extractLsb data 15 0)))
  else (simd_masked_store m data (← (read_kreg aaa)) nbytes elem_bytes)

/-- Type quantifiers: ll : Nat, 0 ≤ ll ∧ ll ≤ 3 -/
def ll_to_vl (ll : Nat) : SailM Int := do
  match ll with
  | 0 => (pure 128)
  | 1 => (pure 256)
  | 2 => (pure 512)
  | _ =>
    (do
      (raise_UD ())
      (pure 128))

def evex_vl (pfx : Prefixes) : SailM Int := do
  (ll_to_vl pfx.evex_ll)

def evex_sae_ll (pfx : Prefixes) (xm : XRM) : Nat :=
  match xm with
  | .XRM_reg _ =>
    (if (pfx.evex_b : Bool)
    then 2
    else pfx.evex_ll)
  | .XRM_mem _ => pfx.evex_ll

def evex_elem (pfx : Prefixes) : Int :=
  if (pfx.rex_w : Bool)
  then 64
  else 32

def evex_elem_bw (pfx : Prefixes) : Int :=
  if (pfx.rex_w : Bool)
  then 16
  else 8

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def evex_src {vl : _} (xm : XRM) : SailM (BitVec vl) := do
  match xm with
  | .XRM_reg xi => (read_simd (vl := vl) xi)
  | .XRM_mem m => (read_mem_ref (n := vl) m)

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def evex_scalar_xsrc (xm : XRM) (eb : Nat) : SailM (BitVec 128) := do
  match xm with
  | .XRM_reg xi => (read_simd (vl := 128) xi)
  | .XRM_mem m =>
    (pure (zero_extend (m := 128)
        (← do
          (read_mem_ref (n := eb) m))))

def evex_kmask64 (pfx : Prefixes) : SailM (BitVec 64) := do
  (pure ((sign_extend (m := 64) (is_zero (to_bits (l := 3) pfx.evex_aaa))) ||| (← (read_kreg
          pfx.evex_aaa))))

/-- Type quantifiers: vl : Nat, eb : Nat, List.elem vl [16, 32, 64, 128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] ∧ eb ≤ vl -/
def evex_masked_src {vl : _} (src : XRM) (pfx : Prefixes) (eb : Nat) : SailM (BitVec vl) := do
  match src with
  | .XRM_mem m =>
    (do
      if (pfx.evex_b : Bool)
      then
        (do
          let mask ← do
            (pure (Sail.BitVec.extractLsb (← (evex_kmask64 pfx)) ((Int.tdiv vl eb) -i 1) 0))
          if (((BitVec.toNatInt mask) == 0) : Bool)
          then (pure (zeros (n := vl)))
          else (pure (broadcast (vl := vl) (← (read_mem_ref (n := eb) m)))))
      else
        (do
          if ((pfx.evex_aaa != 0) : Bool)
          then (simd_masked_load (vl := vl) m (← (read_kreg pfx.evex_aaa)) eb)
          else (read_mem_ref (n := vl) m)))
  | .XRM_reg xi =>
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (vl -i 1) 0))

/-- Type quantifiers: atom_n : Nat, atom_n > 0 -/
def undefined_Writemask (atom_n : Nat) : SailM (Writemask atom_n) := do
  (pure { bits := ← (undefined_bitvector atom_n)
          zeroing := ← (undefined_bitvector 1) })

/-- Type quantifiers: k_vl : Nat, k_nm : Nat, k_vl > 0 ∧
  k_nm > 0 ∧ k_vl ≥ k_nm ∧ (k_vl % k_nm) = 0 -/
def apply_writemask (wm : (Writemask k_nm)) (result : (BitVec k_vl)) (old_dst : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let mask := wm.bits
  let base : (BitVec k_vl) :=
    (old_dst &&& (sign_extend (m := (Sail.BitVec.length result)) (Complement.complement wm.zeroing)))
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length result)))
  let loop_i_lower := 0
  let loop_i_upper := ((Sail.BitVec.length mask) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i (Int.tdiv (Sail.BitVec.length result) (Sail.BitVec.length mask)))
      let hi := ((lo +i (Int.tdiv (Sail.BitVec.length result) (Sail.BitVec.length mask))) -i 1)
      (Sail.BitVec.updateSubrange r hi lo
        (blend (Sail.BitVec.extractLsb base hi lo) (Sail.BitVec.extractLsb result hi lo)
          (BitVec.access mask i)))
  (pure loop_vars)

/-- Type quantifiers: dst : Nat, k_vl : Nat, k_nm : Nat, k_vl > 0 ∧
  k_nm > 0 ∧ k_vl ≥ k_nm ∧ (k_vl % k_nm) = 0 ∧ k_vl ≤ 512, 0 ≤ dst ∧ dst ≤ 31 -/
def evex_write (dst : Nat) (wm : (Writemask k_nm)) (result : (BitVec k_vl)) : SailM Unit := do
  let old ← (( do
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) dst)
        ((Sail.BitVec.length result) -i 1) 0)) ) : SailM (BitVec k_vl) )
  writeReg ZMM (vectorUpdate (← readReg ZMM) dst
    (zero_extend (m := 512) (apply_writemask wm result old)))

/-- Type quantifiers: k_vl : Nat, k_nm : Nat, k_vl > 0 ∧
  k_nm > 0 ∧ k_vl ≥ k_nm ∧ (k_vl % k_nm) = 0 ∧ k_vl ≤ 512 -/
def evex_write_rm (dst : XRM) (pfx : Prefixes) (wm : (Writemask k_nm)) (result : (BitVec k_vl)) : SailM Unit := do
  match dst with
  | .XRM_reg xi => (evex_write xi wm result)
  | .XRM_mem m =>
    (do
      let nbytes := (Int.tdiv (Sail.BitVec.length result) 8)
      let num_elems := (Sail.BitVec.length wm.bits)
      (evex_masked_mem_store m (zero_extend (m := 512) result) pfx.evex_aaa nbytes
        (Int.tdiv nbytes num_elems)))

/-- Type quantifiers: n : Nat, List.elem n [1, 2, 4, 8, 16, 32, 64] -/
def evex_wmask (pfx : Prefixes) (n : Nat) : SailM (Writemask n) := do
  (pure { bits := ← (pure (Sail.BitVec.extractLsb (← (evex_kmask64 pfx)) (n -i 1) 0))
          zeroing := pfx.evex_z })

/-- Type quantifiers: k_ex1350525_ : Bool, k_ex1350524_ : Bool, eb : Nat, List.elem eb
  [8, 16, 32, 64] -/
def evex_move_packed (pfx : Prefixes) (eb : Nat) (aligned : Bool) (store : Bool) : SailM Unit := do
  let (r, rm) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let wm ← do (evex_wmask pfx (Int.tdiv vl eb))
  match rm with
  | .XRM_mem m =>
    (do
      if ((aligned && (wm.bits != (zeros (n := (Int.ediv vl eb))))) : Bool)
      then (check_memref_alignment m (Int.tdiv vl 8))
      else (pure ()))
  | _ => (pure ())
  if (store : Bool)
  then (evex_write_rm rm pfx wm (← (read_simd (vl := vl) r)))
  else (evex_write r wm (← (evex_masked_src (vl := vl) rm pfx eb)))

/-- Type quantifiers: n : Nat, List.elem n [1, 2, 4, 8, 16, 32, 64] -/
def evex_compress_wmask (pfx : Prefixes) (n : Nat) : SailM (Writemask n) := do
  let count ← do (popcount_mask (← (evex_kmask64 pfx)) n)
  sail_assert ((0 ≤b count) && (count ≤b n)) "insn_evex.sail:225.32-225.33"
  (pure { bits := (shiftr (ones (n := n)) (n -i count))
          zeroing := pfx.evex_z })

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def evex_scalar_src {eb : _} (src : XRM) (pfx : Prefixes) : SailM (BitVec eb) := do
  match src with
  | .XRM_mem m =>
    (do
      if (((BitVec.access (← (evex_kmask64 pfx)) 0) == 1#1) : Bool)
      then (read_mem_ref (n := eb) m)
      else (pure (zeros (n := eb))))
  | .XRM_reg xi =>
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (eb -i 1) 0))

/-- Type quantifiers: dst : Nat, eb : Nat, List.elem eb [16, 32, 64], 0 ≤ dst ∧ dst ≤ 31 -/
def evex_write_scalar (dst : Nat) (result : (BitVec 128)) (pfx : Prefixes) (eb : Nat) : SailM Unit := do
  let mask_bit ← (( do (pure (BitVec.access (← (evex_kmask64 pfx)) 0)) ) : SailM (BitVec 1) )
  if ((mask_bit == 0#1) : Bool)
  then (simd_fp_discard ())
  else (pure ())
  let merge ← (( do
    (pure (blend (Sail.BitVec.extractLsb (← (read_simd (vl := 128) dst)) (eb -i 1) 0)
        (zeros (n := eb)) pfx.evex_z)) ) : SailM (BitVec eb) )
  let lo : (BitVec eb) := (blend merge (Sail.BitVec.extractLsb result (eb -i 1) 0) mask_bit)
  (write_simd (vl := 128) dst ((Sail.BitVec.extractLsb result 127 eb) +++ lo))

/-- Type quantifiers: dst : Nat, eb : Nat, List.elem eb [16, 32, 64], 0 ≤ dst ∧ dst ≤ 31 -/
def evex_mov_scalar (dst : Nat) (src : XRM) (pfx : Prefixes) (eb : Nat) : SailM Unit := do
  let result ← (( do
    match src with
    | .XRM_mem m =>
      (do
        if (((BitVec.access (← (evex_kmask64 pfx)) 0) == 1#1) : Bool)
        then (pure (zero_extend (m := 128) (← (read_mem_ref (n := eb) m))))
        else (pure (zeros (n := 128))))
    | .XRM_reg xi =>
      (pure ((Sail.BitVec.extractLsb (← (read_simd (vl := 128) pfx.evex_vvvvv)) 127 eb) +++ (Sail.BitVec.extractLsb
            (← (read_simd (vl := 128) xi)) (eb -i 1) 0))) ) : SailM xmmword )
  (evex_write_scalar dst result pfx eb)

/-- Type quantifiers: vl : Nat, eb : Nat, List.elem vl [128, 256, 512] ∧ List.elem eb [16, 32, 64] -/
def evex_bcast_src {vl : _} (xm : XRM) (pfx : Prefixes) (eb : Nat) : SailM (BitVec vl) := do
  match xm with
  | .XRM_mem m =>
    (do
      if (pfx.evex_b : Bool)
      then (pure (broadcast (vl := vl) (← (read_mem_ref (n := eb) m))))
      else (read_mem_ref (n := vl) m))
  | .XRM_reg xi =>
    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (vl -i 1) 0))

/-- Type quantifiers: src_eb : Nat, dst_eb : Nat, List.elem src_eb [8, 16, 32] ∧
  List.elem dst_eb [16, 32, 64] ∧ dst_eb > src_eb -/
def evex_exec_widen_load (op : PackedWidenOp) (src_eb : Nat) (dst_eb : Nat) (modrm : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let dst := (evex_reg_idx modrm pfx)
  let vl ← do (evex_vl pfx)
  let n := (Int.tdiv vl (Int.tdiv dst_eb src_eb))
  let src ← do
    (evex_masked_src (vl := n) (← (modrm_xrm_evex modrm pfx (Int.tdiv n 8))) pfx src_eb)
  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl dst_eb)))
    (packed_widen_unop (vl := vl) op src_eb dst_eb src))

/-- Type quantifiers: src_eb : Nat, dst_eb : Nat, List.elem src_eb [16, 32, 64] ∧
  List.elem dst_eb [8, 16, 32] ∧ src_eb > dst_eb -/
def evex_exec_narrow_store (op : PackedNarrowOp) (src_eb : Nat) (dst_eb : Nat) (modrm : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let src := (evex_reg_idx modrm pfx)
  let vl ← do (evex_vl pfx)
  let res ← do (packed_narrow_unop op src_eb dst_eb (← (read_simd (vl := vl) src)))
  let dest ← do (modrm_xrm_evex modrm pfx ((Int.tdiv vl src_eb) *i (Int.tdiv dst_eb 8)))
  (evex_write_rm dest pfx (← (evex_wmask pfx (Int.tdiv vl src_eb))) res)

/-- Type quantifiers: k_ex1350528_ : Bool -/
def evex_begin_rc (pfx : Prefixes) (is_reg : Bool) : SailM (Nat × (Option (BitVec 32))) := do
  let _ ← do (__take_fp_flags ())
  if ((pfx.evex_b && is_reg) : Bool)
  then
    (do
      let saved ← do (__stmxcsr ())
      writeReg simd_fp_sae true
      (__ldmxcsr
        ((saved &&& 0xFFFF9FFF#32) ||| (0x00001F80#32 ||| (to_bits (l := 32) (pfx.evex_ll *i 8192)))))
      (pure (2, (some saved))))
  else (pure (pfx.evex_ll, none))

def evex_begin_rc_xrm (pfx : Prefixes) (src : XRM) : SailM (Nat × (Option (BitVec 32))) := do
  let is_reg : Bool :=
    match src with
    | .XRM_reg _ => true
    | .XRM_mem _ => false
  (evex_begin_rc pfx is_reg)

def evex_begin_sae (pfx : Prefixes) (src : XRM) : SailM (Option (BitVec 32)) := do
  let _ ← do (__take_fp_flags ())
  match src with
  | .XRM_reg _ =>
    (do
      if (pfx.evex_b : Bool)
      then
        (do
          let saved ← do (__stmxcsr ())
          writeReg simd_fp_sae true
          (__ldmxcsr (saved ||| 0x00001F80#32))
          (pure (some saved)))
      else (pure none))
  | .XRM_mem _ => (pure none)

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def evex_fp_result (saved : (Option (BitVec 32))) (result : (BitVec k_n)) : SailM (BitVec k_n) := do
  match saved with
  | .some mxcsr =>
    (do
      let _ ← do (__take_fp_flags ())
      (__ldmxcsr mxcsr)
      (pure result))
  | none => (sse_fp_result result)

/-- Type quantifiers: dst : Nat, k_vl : Nat, k_nm : Nat, k_vl > 0 ∧
  k_nm > 0 ∧ k_vl ≥ k_nm ∧ (k_vl % k_nm) = 0 ∧ k_vl ≤ 512, 0 ≤ dst ∧ dst ≤ 31 -/
def evex_write_fp (saved : (Option (BitVec 32))) (dst : Nat) (wm : (Writemask k_nm)) (result : (BitVec k_vl)) : SailM Unit := do
  (evex_write dst wm (← (evex_fp_result saved result)))

def evex_lane_flags (active : (BitVec 1)) : SailM (BitVec 6) := do
  (pure ((← (__take_fp_flags ())) &&& (sign_extend (m := 6) active)))

/-- Type quantifiers: dst : Nat, eb : Nat, List.elem eb [16, 32, 64], 0 ≤ dst ∧ dst ≤ 31 -/
def evex_write_scalar_fp (saved : (Option (BitVec 32))) (dst : Nat) (result : (BitVec 128)) (pfx : Prefixes) (eb : Nat) : SailM Unit := do
  (__put_fp_flags (← (evex_lane_flags (BitVec.access (← (evex_kmask64 pfx)) 0))))
  (evex_write_scalar dst (← (evex_fp_result saved result)) pfx eb)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def evex_packed_binop (op : PackedBinOp) (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (pfx : Prefixes) : SailM (BitVec k_vl) := do
  let mask ← do (evex_kmask64 pfx)
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i eb)
        let r ←
          (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
              (← (packed_elem_op op (velem_nat eb a i) (velem_nat eb b i)))))
        let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access mask i)))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec k_vl)) )
  (__put_fp_flags flags)
  (pure r)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def evex_packed_unop (op : PackedUnaryOp) (eb : Nat) (a : (BitVec k_vl)) (pfx : Prefixes) : SailM (BitVec k_vl) := do
  let mask ← do (evex_kmask64 pfx)
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length a)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i eb)
        let r ←
          (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
              (← (packed_unary_elem op (velem_nat eb a i)))))
        let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access mask i)))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec k_vl)) )
  (__put_fp_flags flags)
  (pure r)

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def evex_exec_binop (op : PackedBinOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
  let b ← (( do
    match op with
    | .PB_Pmaddubsw => (evex_src (vl := vl) src)
    | .PB_Pmaddwd => (evex_src (vl := vl) src)
    | _ => (evex_masked_src (vl := vl) src pfx eb) ) : SailM (BitVec vl) )
  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb))) (← (packed_binop op eb a b)))

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def evex_exec_unop (op : PackedUnaryOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let a ← do (evex_masked_src (vl := vl) src pfx eb)
  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb))) (← (packed_unop op eb a)))

/-- Type quantifiers: eb : Nat, List.elem eb [32, 64] -/
def evex_exec_ternop_bcast (op : PackedTernaryOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let a ← do (read_simd (vl := vl) dst)
  let b ← do (read_simd (vl := vl) pfx.evex_vvvvv)
  let c ← do (evex_masked_src (vl := vl) src pfx eb)
  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb))) (← (packed_ternop op eb a b c)))

