import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSse4Helpers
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

/-- Type quantifiers: k_idx : Nat, dst : Nat, vl : Nat, iw : Nat, ew : Nat, List.elem vl
  [128, 256, 512] ∧ List.elem iw [32, 64] ∧ List.elem ew [32, 64], 0 ≤ dst ∧ dst ≤ 31, 0
  ≤ k_idx ∧ k_idx ≤ 7 -/
def exec_gather {vl : Nat} (iw : Nat) (ew : Nat) (dst : Nat) (vsib : VSIB) (k_idx : Nat) : SailM Unit := do
  let indices ← (( do (pure (GetElem?.getElem! (← readReg ZMM) vsib.vsib_vidx)) ) : SailM
    (BitVec 512) )
  let n :=
    (Int.tdiv vl
      (if ((iw ≥b ew) : Bool)
      then iw
      else ew))
  let elem : (BitVec 512) := (zero_extend (m := 512) ((ones (n := ew)) : (BitVec ew)))
  let dest_bits : zmmword := (shiftr (ones (n := 512)) (512 -i (n *i ew)))
  let hits ← do readReg pending_dbp
  let k ← (( do (read_kreg k_idx) ) : SailM qword )
  let stopped : Bool := false
  let (k, stopped) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars := (k, stopped)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (k, stopped) := loop_vars
      loop_vars ← do
        let (k, stopped) ← (( do
          if (((! stopped) && ((BitVec.access k i) == 1#1)) : Bool)
          then
            (do
              let idx : (BitVec iw) :=
                (Sail.BitVec.extractLsb (shiftr indices (i *i iw)) (iw -i 1) 0)
              let (k, stopped) ← (( do
                match (← (vsib_read (n := ew) (gather_addr vsib idx) hits)) with
                | .some v =>
                  (do
                    let olo := (i *i ew)
                    writeReg ZMM (vectorUpdate (← readReg ZMM) dst
                      (((GetElem?.getElem! (← readReg ZMM) dst) &&& (dest_bits &&& (Complement.complement
                              (shiftl elem olo)))) ||| (shiftl (zero_extend (m := 512) v) olo)))
                    let k : qword := (BitVec.update k i 0#1)
                    (write_kreg k_idx k)
                    (pure (k, stopped)))
                | none =>
                  (let stopped : Bool := true
                  (pure (k, stopped))) ) : SailM ((BitVec 64) × Bool) )
              (pure (k, stopped)))
          else (pure (k, stopped)) ) : SailM ((BitVec 64) × Bool) )
        (pure (k, stopped))
    (pure loop_vars) ) : SailM ((BitVec 64) × Bool) )
  if ((! stopped) : Bool)
  then
    (do
      writeReg ZMM (vectorUpdate (← readReg ZMM) dst
        ((GetElem?.getElem! (← readReg ZMM) dst) &&& dest_bits))
      (write_kreg k_idx (zeros (n := 64))))
  else (pure ())

/-- Type quantifiers: k_idx : Nat, src : Nat, vl : Nat, iw : Nat, ew : Nat, List.elem vl
  [128, 256, 512] ∧ List.elem iw [32, 64] ∧ List.elem ew [32, 64], 0 ≤ src ∧ src ≤ 31, 0
  ≤ k_idx ∧ k_idx ≤ 7 -/
def exec_scatter {vl : Nat} (iw : Nat) (ew : Nat) (src : Nat) (vsib : VSIB) (k_idx : Nat) : SailM Unit := do
  let data ← (( do (pure (GetElem?.getElem! (← readReg ZMM) src)) ) : SailM (BitVec 512) )
  let indices ← (( do (pure (GetElem?.getElem! (← readReg ZMM) vsib.vsib_vidx)) ) : SailM
    (BitVec 512) )
  let n :=
    (Int.tdiv vl
      (if ((iw ≥b ew) : Bool)
      then iw
      else ew))
  let hits ← do readReg pending_dbp
  let k ← (( do (read_kreg k_idx) ) : SailM qword )
  let stopped : Bool := false
  let (k, stopped) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars := (k, stopped)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (k, stopped) := loop_vars
      loop_vars ← do
        let (k, stopped) ← (( do
          if (((! stopped) && ((BitVec.access k i) == 1#1)) : Bool)
          then
            (do
              let idx : (BitVec iw) :=
                (Sail.BitVec.extractLsb (shiftr indices (i *i iw)) (iw -i 1) 0)
              let v : (BitVec ew) := (Sail.BitVec.extractLsb (shiftr data (i *i ew)) (ew -i 1) 0)
              let (k, stopped) ← (( do
                if ((← (vsib_write (n := ew) (gather_addr vsib idx) v hits)) : Bool)
                then
                  (do
                    let k : qword := (BitVec.update k i 0#1)
                    (write_kreg k_idx k)
                    (pure (k, stopped)))
                else
                  (let stopped : Bool := true
                  (pure (k, stopped))) ) : SailM ((BitVec 64) × Bool) )
              (pure (k, stopped)))
          else (pure (k, stopped)) ) : SailM ((BitVec 64) × Bool) )
        (pure (k, stopped))
    (pure loop_vars) ) : SailM ((BitVec 64) × Bool) )
  if ((! stopped) : Bool)
  then (write_kreg k_idx (zeros (n := 64)))
  else (pure ())

/-- Type quantifiers: shift : Int, vl : Nat, List.elem vl [128, 256, 512] -/
def avx_vpmadd52 {vl : _} (shift : Int) (dst : (BitVec vl)) (src1 : (BitVec vl)) (src2 : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 64) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 64)
      let a : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb (velem_nat 64 src1 i) 51 0))
      let b : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb (velem_nat 64 src2 i) 51 0))
      let extracted : qword := (get_slice_int 64 (a *i b) shift)
      let sum : Int :=
        ((BitVec.toNatInt (velem_nat 64 dst i)) +i (BitVec.toNatInt
            ((Sail.BitVec.extractLsb extracted 51 0) : (BitVec 52))))
      (Sail.BitVec.updateSubrange r (lo +i 63) lo (get_slice_int 64 sum 0))
  (pure loop_vars)

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [16, 32, 64] -/
def evex_fma_elem (op : PackedTernaryOp) (order : FMAOrder) (d : (BitVec k_eb)) (src2 : (BitVec k_eb)) (src3 : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  match order with
  | .FMA_132 => (packed_ternary_elem op d src3 src2)
  | .FMA_213 => (packed_ternary_elem op src2 d src3)
  | .FMA_231 => (packed_ternary_elem op src2 src3 d)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def evex_packed_fma (eb : Nat) (active : (BitVec 64)) (even_op : PackedTernaryOp) (odd_op : PackedTernaryOp) (order : FMAOrder) (d : (BitVec k_vl)) (v : (BitVec k_vl)) (r : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let result : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length v)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, result) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length v) eb) -i 1)
    let mut loop_vars := (flags, result)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, result) := loop_vars
      loop_vars ← do
        let lo := (i *i eb)
        let op :=
          if (((Int.tmod i 2) == 0) : Bool)
          then even_op
          else odd_op
        let result ←
          (pure (Sail.BitVec.updateSubrange result ((lo +i eb) -i 1) lo
              (← (evex_fma_elem op order (velem_nat eb d i) (velem_nat eb v i) (velem_nat eb r i)))))
        let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access active i)))))
        (pure (flags, result))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec k_vl)) )
  (__put_fp_flags flags)
  (pure result)

def evex_exec_fma_scalar (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (evex_reg_idx modrm pfx)
  let src ← do
    (modrm_xrm_evex modrm pfx
      (if (pfx.rex_w : Bool)
      then 8
      else 4))
  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
  let src2 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
  let d ← (( do (read_simd (vl := 128) dst) ) : SailM xmmword )
  let eb := (evex_elem pfx)
  let lo ← (( do
    (evex_fma_elem op order (Sail.BitVec.extractLsb d (eb -i 1) 0)
      (Sail.BitVec.extractLsb src2 (eb -i 1) 0) (← (evex_scalar_src (eb := eb) src pfx))) ) :
    SailM (BitVec eb) )
  (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb d 127 eb) +++ lo) pfx eb)

def evex_exec_fma_lanes (even_op : PackedTernaryOp) (odd_op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (evex_reg_idx modrm pfx)
  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
  let vl ← do (ll_to_vl eff_ll)
  let eb := (evex_elem pfx)
  let d ← do (read_simd (vl := vl) dst)
  let v ← do (read_simd (vl := vl) pfx.evex_vvvvv)
  let r ← do (evex_masked_src (vl := vl) src pfx eb)
  let mask ← do (evex_wmask pfx (Int.tdiv vl eb))
  (evex_write_fp saved dst mask
    (← (evex_packed_fma eb (← (evex_kmask64 pfx)) even_op odd_op order d v r)))

def evex_exec_fma_packed (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  (evex_exec_fma_lanes op op order pfx)

/-- Type quantifiers: k_ex1350553_ : Bool -/
def evex_exec_fmaddsub_packed (is_addsub : Bool) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  if (is_addsub : Bool)
  then (evex_exec_fma_lanes PT_FMSub PT_FMAdd order pfx)
  else (evex_exec_fma_lanes PT_FMAdd PT_FMSub order pfx)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_fma (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if (((144 ≤b op) && (op ≤b 147)) : Bool)
      then
        (do
          if ((bne mp MP_66) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let dst := (evex_reg_idx modrm pfx)
          let vl ← do (evex_vl pfx)
          let vsib ← do
            (decode_vsib_evex modrm pfx
              (if (pfx.rex_w : Bool)
              then 8
              else 4))
          let idx_eb : Int :=
            if (((op == 144) || (op == 146)) : Bool)
            then 32
            else 64
          let eb := (evex_elem pfx)
          (exec_gather (vl := vl) idx_eb eb dst vsib pfx.evex_aaa))
      else
        (do
          match op with
          | 150 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fmaddsub_packed true FMA_132 pfx))
          | 151 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fmaddsub_packed false FMA_132 pfx))
          | 152 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FMAdd FMA_132 pfx))
          | 153 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FMAdd FMA_132 pfx))
          | 154 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FMSub FMA_132 pfx))
          | 155 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FMSub FMA_132 pfx))
          | 156 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FNMAdd FMA_132 pfx))
          | 157 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FNMAdd FMA_132 pfx))
          | 158 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FNMSub FMA_132 pfx))
          | 159 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FNMSub FMA_132 pfx))
          | 160 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let vl ← do (evex_vl pfx)
              let vsib ← do
                (decode_vsib_evex modrm pfx
                  (if (pfx.rex_w : Bool)
                  then 8
                  else 4))
              if (pfx.rex_w : Bool)
              then (exec_scatter (vl := vl) 32 64 src vsib pfx.evex_aaa)
              else (exec_scatter (vl := vl) 32 32 src vsib pfx.evex_aaa))
          | 161 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let vl ← do (evex_vl pfx)
              let vsib ← do
                (decode_vsib_evex modrm pfx
                  (if (pfx.rex_w : Bool)
                  then 8
                  else 4))
              if (pfx.rex_w : Bool)
              then (exec_scatter (vl := vl) 64 64 src vsib pfx.evex_aaa)
              else (exec_scatter (vl := vl) 64 32 src vsib pfx.evex_aaa))
          | 162 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let vl ← do (evex_vl pfx)
              let vsib ← do
                (decode_vsib_evex modrm pfx
                  (if (pfx.rex_w : Bool)
                  then 8
                  else 4))
              if (pfx.rex_w : Bool)
              then (exec_scatter (vl := vl) 32 64 src vsib pfx.evex_aaa)
              else (exec_scatter (vl := vl) 32 32 src vsib pfx.evex_aaa))
          | 163 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let vl ← do (evex_vl pfx)
              let vsib ← do
                (decode_vsib_evex modrm pfx
                  (if (pfx.rex_w : Bool)
                  then 8
                  else 4))
              if (pfx.rex_w : Bool)
              then (exec_scatter (vl := vl) 64 64 src vsib pfx.evex_aaa)
              else (exec_scatter (vl := vl) 64 32 src vsib pfx.evex_aaa))
          | 166 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fmaddsub_packed true FMA_213 pfx))
          | 167 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fmaddsub_packed false FMA_213 pfx))
          | 168 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FMAdd FMA_213 pfx))
          | 169 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FMAdd FMA_213 pfx))
          | 170 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FMSub FMA_213 pfx))
          | 171 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FMSub FMA_213 pfx))
          | 172 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FNMAdd FMA_213 pfx))
          | 173 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FNMAdd FMA_213 pfx))
          | 174 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_packed PT_FNMSub FMA_213 pfx))
          | 175 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_fma_scalar PT_FNMSub FMA_213 pfx))
          | op =>
            (do
              if (((op == 180) || (op == 181)) : Bool)
              then
                (do
                  if (((bne mp MP_66) || (! pfx.rex_w)) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
                  let vl ← do (evex_vl pfx)
                  let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                  let b ← do (evex_masked_src (vl := vl) src pfx 64)
                  let shift : Int :=
                    if ((op == 180) : Bool)
                    then 0
                    else 52
                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 64)))
                    (avx_vpmadd52 (vl := vl) shift (← (read_simd (vl := vl) dst)) a b)))
              else
                (do
                  match op with
                  | 182 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fmaddsub_packed true FMA_231 pfx))
                  | 183 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fmaddsub_packed false FMA_231 pfx))
                  | 184 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_packed PT_FMAdd FMA_231 pfx))
                  | 185 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_scalar PT_FMAdd FMA_231 pfx))
                  | 186 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_packed PT_FMSub FMA_231 pfx))
                  | 187 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_scalar PT_FMSub FMA_231 pfx))
                  | 188 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_packed PT_FNMAdd FMA_231 pfx))
                  | 189 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_scalar PT_FNMAdd FMA_231 pfx))
                  | 190 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_packed PT_FNMSub FMA_231 pfx))
                  | 191 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_fma_scalar PT_FNMSub FMA_231 pfx))
                  | 44 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                      let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                      let vl ← do (ll_to_vl eff_ll)
                      let eb := (evex_elem pfx)
                      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                        (← (evex_packed_binop PB_FPScalef eb
                            (← (read_simd (vl := vl) pfx.evex_vvvvv))
                            (← (evex_masked_src (vl := vl) src pfx eb)) pfx))))
                  | 45 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do
                        (modrm_xrm_evex modrm pfx
                          (if (pfx.rex_w : Bool)
                          then 8
                          else 4))
                      let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                      let eb := (evex_elem pfx)
                      let lo ← (( do
                        (fp_scalef (Sail.BitVec.extractLsb src1 (eb -i 1) 0)
                          (← (evex_scalar_src (eb := eb) src pfx))) ) : SailM (BitVec eb) )
                      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 eb) +++ lo)
                        pfx eb))
                  | 66 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                      let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                      let vl ← do (ll_to_vl eff_ll)
                      let eb := (evex_elem pfx)
                      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                        (← (evex_packed_unop PU_FPGetexp eb
                            (← (evex_masked_src (vl := vl) src pfx eb)) pfx))))
                  | 67 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do
                        (modrm_xrm_evex modrm pfx
                          (if (pfx.rex_w : Bool)
                          then 8
                          else 4))
                      let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                      let eb := (evex_elem pfx)
                      let lo ← (( do (fp_getexp (← (evex_scalar_src (eb := eb) src pfx))) ) :
                        SailM (BitVec eb) )
                      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 eb) +++ lo)
                        pfx eb))
                  | 76 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_unop PU_FPRcp14 (evex_elem pfx) pfx))
                  | 77 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do
                        (modrm_xrm_evex modrm pfx
                          (if (pfx.rex_w : Bool)
                          then 8
                          else 4))
                      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                      let eb := (evex_elem pfx)
                      let lo ← (( do (fp_rcp14 (← (evex_scalar_src (eb := eb) src pfx))) ) :
                        SailM (BitVec eb) )
                      (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 eb) +++ lo) pfx eb))
                  | 78 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (evex_exec_unop PU_FPRsqrt14 (evex_elem pfx) pfx))
                  | 79 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do
                        (modrm_xrm_evex modrm pfx
                          (if (pfx.rex_w : Bool)
                          then 8
                          else 4))
                      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                      let eb := (evex_elem pfx)
                      let lo ← (( do (fp_rsqrt14 (← (evex_scalar_src (eb := eb) src pfx))) ) :
                        SailM (BitVec eb) )
                      (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 eb) +++ lo) pfx eb))
                  | 198 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let reg_field : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      if (((reg_field != 1) && ((reg_field != 2) && ((reg_field != 5) && (reg_field != 6)))) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let disp_n : Nat :=
                        if (pfx.rex_w : Bool)
                        then 8
                        else 4
                      let _ ← do (decode_vsib_evex modrm pfx disp_n)
                      (pure ()))
                  | 199 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let reg_field : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      if (((reg_field != 1) && ((reg_field != 2) && ((reg_field != 5) && (reg_field != 6)))) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let disp_n : Nat :=
                        if (pfx.rex_w : Bool)
                        then 8
                        else 4
                      let _ ← do (decode_vsib_evex modrm pfx disp_n)
                      (pure ()))
                  | op =>
                    (do
                      if (((op == 200) || ((op == 202) || (op == 204))) : Bool)
                      then
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let modrm ← do (fetch 1)
                          let dst := (evex_reg_idx modrm pfx)
                          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                          let saved ← do (evex_begin_sae pfx src)
                          let eb := (evex_elem pfx)
                          let unary :=
                            if ((op == 200) : Bool)
                            then PU_FPExp2
                            else
                              (if ((op == 202) : Bool)
                              then PU_FPRcp28
                              else PU_FPRsqrt28)
                          let data ← (( do (evex_masked_src (vl := 512) src pfx eb) ) : SailM
                            zmmword )
                          (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv 512 eb)))
                            (← (evex_packed_unop unary eb data pfx))))
                      else
                        (do
                          if (((op == 203) || (op == 205)) : Bool)
                          then
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (evex_reg_idx modrm pfx)
                              let src ← do
                                (modrm_xrm_evex modrm pfx
                                  (if (pfx.rex_w : Bool)
                                  then 8
                                  else 4))
                              let saved ← do (evex_begin_sae pfx src)
                              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                                xmmword )
                              let eb := (evex_elem pfx)
                              let x ← (( do (evex_scalar_src (eb := eb) src pfx) ) : SailM
                                (BitVec eb) )
                              let lo ← (( do
                                if ((op == 203) : Bool)
                                then (fp_rcp28 x)
                                else (fp_rsqrt28 x) ) : SailM (BitVec eb) )
                              (evex_write_scalar_fp saved dst
                                ((Sail.BitVec.extractLsb src1 127 eb) +++ lo) pfx eb))
                          else
                            (do
                              match op with
                              | 207 =>
                                (do
                                  if (((bne mp MP_66) || pfx.rex_w) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let vl ← do (evex_vl pfx)
                                  let mask ← do (evex_wmask pfx (Int.tdiv vl 8))
                                  let b ← do (evex_masked_src (vl := vl) src pfx 8)
                                  (evex_write dst mask
                                    (avx_gf2p8mulb (← (read_simd (vl := vl) pfx.evex_vvvvv)) b)))
                              | op =>
                                (do
                                  if (((220 ≤b op) && (op ≤b 223)) : Bool)
                                  then
                                    (do
                                      if ((bne mp MP_66) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let modrm ← do (fetch 1)
                                      let dst := (evex_reg_idx modrm pfx)
                                      let src ← do
                                        (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                      let vl ← do (evex_vl pfx)
                                      (write_simd (vl := vl) dst
                                        (avx_aes_round (aes_round_of_opcode op)
                                          (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                          (← (evex_src (vl := vl) src)))))
                                  else (raise_UD ())))))))))

