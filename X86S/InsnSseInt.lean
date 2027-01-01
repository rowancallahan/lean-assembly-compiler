import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
import X86S.Crypto
import X86S.InsnSimd
import X86S.InsnPrefixes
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

/-- Type quantifiers: k_n : Nat, List.elem k_n [64, 128] -/
def maskmov_store (src : (BitVec k_n)) (mask : (BitVec k_n)) (pfx : Prefixes) : SailM Unit := do
  let off ← (( do
    (pure (zero_extend (m := 64) (← (read_gpr (os := (← (get_address_size pfx))) RDI)))) ) :
    SailM qword )
  let m : MemRef :=
    { seg := (resolve_seg pfx DS)
      addr := off }
  let addr ← do (seg_linear_write m (Int.tdiv (Sail.BitVec.length src) 8))
  if ((((Sail.BitVec.length src) == 128) && ((← readReg vendor) == Vendor_Intel)) : Bool)
  then
    (do
      (check_crossing_pages (BitVec.addInt addr 8) 8 PT_Write)
      (check_crossing_pages addr 8 PT_Write))
  else (check_crossing_pages addr (Int.tdiv (Sail.BitVec.length src) 8) PT_Write)
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) 8) -i 1)
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      if (((BitVec.access mask ((i *i 8) +i 7)) == 1#1) : Bool)
      then
        (write_mem_linear (n := 8) (BitVec.addInt addr i)
          (Sail.BitVec.extractLsb src ((i *i 8) +i 7) (i *i 8)))
      else (pure ())
  (pure loop_vars)

def mmx_begin_store (_ : Unit) : SailM Unit := do
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then (x87_set_top 0)
  else (pure ())

def mmx_read_rm (modrm : (BitVec 8)) (src : RM) : SailM (BitVec 64) := do
  match src with
  | .RM_reg _ =>
    (pure (Sail.BitVec.extractLsb
        (GetElem?.getElem! (← readReg x87_ST) (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0)))
        63 0))
  | .RM_mem m => (read_memref_val (os := 64) m)

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def mmx_exec_binop (op : PackedBinOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let src ← do (modrm_rm modrm pfx)
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
    ((ones (n := 16)) +++ (← (packed_binop op eb
          (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)
          (← (mmx_read_rm modrm src))))))

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def mmx_exec_shift (op : PackedShiftOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let src ← do (modrm_rm modrm pfx)
  let c ← do (pure (BitVec.toNatInt (Sail.BitVec.extractLsb (← (mmx_read_rm modrm src)) 63 0)))
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
    ((ones (n := 16)) +++ (packed_uniform_shift op eb
        (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0) c)))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_mmx (op : Nat) (pfx : Prefixes) : SailM Unit := do
  (check_pending_x87 ())
  match op with
  | op =>
    (do
      if (((96 ≤b op) && (op ≤b 98)) : Bool)
      then
        (do
          let modrm ← do (fetch 1)
          let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
          let s ← (( do
            match (← (modrm_rm modrm pfx)) with
            | .RM_reg _ =>
              (pure (Sail.BitVec.extractLsb
                  (GetElem?.getElem! (← readReg x87_ST)
                    (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))) 31 0))
            | .RM_mem m => (read_memref_val (os := 32) m) ) : SailM dword )
          let d ← (( do
            (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 31 0)) ) :
            SailM dword )
          let eb : Int :=
            match op with
            | 96 => 8
            | 97 => 16
            | _ => 32
          let n := (Int.tdiv 32 eb)
          let r : qword := (zeros (n := 64))
          let r ← (( do
            let loop_i_lower := 0
            let loop_i_upper := (n -i 1)
            let mut loop_vars_4 := r
            for i in [loop_i_lower:loop_i_upper:1]i do
              let r := loop_vars_4
              loop_vars_4 :=
                let src_lo := (i *i eb)
                let dst_lo := ((i *i 2) *i eb)
                let r : qword :=
                  (Sail.BitVec.updateSubrange r ((dst_lo +i eb) -i 1) dst_lo
                    (Sail.BitVec.extractLsb d ((src_lo +i eb) -i 1) src_lo))
                (Sail.BitVec.updateSubrange r ((dst_lo +i (2 *i eb)) -i 1) (dst_lo +i eb)
                  (Sail.BitVec.extractLsb s ((src_lo +i eb) -i 1) src_lo))
            (pure loop_vars_4) ) : SailM (BitVec 64) )
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst ((ones (n := 16)) +++ r)))
      else
        (do
          match op with
          | 99 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
              let s ← (( do (mmx_read_rm modrm (← (modrm_rm modrm pfx))) ) : SailM qword )
              let d ← (( do
                (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)) )
                : SailM qword )
              let r : qword := (zeros (n := 64))
              let r ← (( do
                let loop_i_lower := 0
                let loop_i_upper := 3
                let mut loop_vars := r
                for i in [loop_i_lower:loop_i_upper:1]i do
                  let r := loop_vars
                  loop_vars :=
                    let r : qword :=
                      (Sail.BitVec.updateSubrange r ((i *i 8) +i 7) (i *i 8)
                        (sat_s (dst := 8) (Sail.BitVec.extractLsb d ((i *i 16) +i 15) (i *i 16))))
                    (Sail.BitVec.updateSubrange r ((i *i 8) +i 39) ((i *i 8) +i 32)
                      (sat_s (dst := 8) (Sail.BitVec.extractLsb s ((i *i 16) +i 15) (i *i 16))))
                (pure loop_vars) ) : SailM (BitVec 64) )
              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst ((ones (n := 16)) +++ r)))
          | 100 => (mmx_exec_binop PB_CmpGt 8 pfx)
          | 101 => (mmx_exec_binop PB_CmpGt 16 pfx)
          | 102 => (mmx_exec_binop PB_CmpGt 32 pfx)
          | 103 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
              let s ← (( do (mmx_read_rm modrm (← (modrm_rm modrm pfx))) ) : SailM qword )
              let d ← (( do
                (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)) )
                : SailM qword )
              let r : qword := (zeros (n := 64))
              let r ← (( do
                let loop_i_lower := 0
                let loop_i_upper := 3
                let mut loop_vars_1 := r
                for i in [loop_i_lower:loop_i_upper:1]i do
                  let r := loop_vars_1
                  loop_vars_1 :=
                    let r : qword :=
                      (Sail.BitVec.updateSubrange r ((i *i 8) +i 7) (i *i 8)
                        (sat_su (dst := 8) (Sail.BitVec.extractLsb d ((i *i 16) +i 15) (i *i 16))))
                    (Sail.BitVec.updateSubrange r ((i *i 8) +i 39) ((i *i 8) +i 32)
                      (sat_su (dst := 8) (Sail.BitVec.extractLsb s ((i *i 16) +i 15) (i *i 16))))
                (pure loop_vars_1) ) : SailM (BitVec 64) )
              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst ((ones (n := 16)) +++ r)))
          | op =>
            (do
              if (((104 ≤b op) && (op ≤b 106)) : Bool)
              then
                (do
                  let modrm ← do (fetch 1)
                  let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                  let s ← (( do (mmx_read_rm modrm (← (modrm_rm modrm pfx))) ) : SailM qword )
                  let d ← (( do
                    (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0))
                    ) : SailM qword )
                  let eb : Int :=
                    match op with
                    | 104 => 8
                    | 105 => 16
                    | _ => 32
                  let n := (Int.tdiv 32 eb)
                  let r : qword := (zeros (n := 64))
                  let r ← (( do
                    let loop_i_lower := 0
                    let loop_i_upper := (n -i 1)
                    let mut loop_vars_3 := r
                    for i in [loop_i_lower:loop_i_upper:1]i do
                      let r := loop_vars_3
                      loop_vars_3 :=
                        let src_lo := (32 +i (i *i eb))
                        let dst_lo := ((i *i 2) *i eb)
                        let r : qword :=
                          (Sail.BitVec.updateSubrange r ((dst_lo +i eb) -i 1) dst_lo
                            (Sail.BitVec.extractLsb d ((src_lo +i eb) -i 1) src_lo))
                        (Sail.BitVec.updateSubrange r ((dst_lo +i (2 *i eb)) -i 1) (dst_lo +i eb)
                          (Sail.BitVec.extractLsb s ((src_lo +i eb) -i 1) src_lo))
                    (pure loop_vars_3) ) : SailM (BitVec 64) )
                  writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst ((ones (n := 16)) +++ r)))
              else
                (do
                  match op with
                  | 107 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      let s ← (( do (mmx_read_rm modrm (← (modrm_rm modrm pfx))) ) : SailM qword
                        )
                      let d ← (( do
                        (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst)
                            63 0)) ) : SailM qword )
                      writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                        ((ones (n := 16)) +++ ((sat_s (dst := 16) (Sail.BitVec.extractLsb s 63 32)) +++ ((sat_s
                                (dst := 16) (Sail.BitVec.extractLsb s 31 0)) +++ ((sat_s (dst := 16)
                                  (Sail.BitVec.extractLsb d 63 32)) +++ (sat_s (dst := 16)
                                  (Sail.BitVec.extractLsb d 31 0))))))))
                  | 110 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      let src ← do (modrm_rm modrm pfx)
                      let os : Int :=
                        if (pfx.rex_w : Bool)
                        then 64
                        else 32
                      writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                        ((ones (n := 16)) +++ (← do
                            (pure (zero_extend (m := 64) (← (read_rm_val (os := os) src))))))))
                  | 111 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      let src ← do (modrm_rm modrm pfx)
                      writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                        ((ones (n := 16)) +++ (← (mmx_read_rm modrm src)))))
                  | 112 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                      let src ← do (modrm_rm modrm pfx)
                      let imm ← do (fetch 1)
                      let src ← (( do (mmx_read_rm modrm src) ) : SailM qword )
                      let w0 : word := (velem_bits 16 src (Sail.BitVec.extractLsb imm 1 0))
                      let w1 : word := (velem_bits 16 src (Sail.BitVec.extractLsb imm 3 2))
                      let w2 : word := (velem_bits 16 src (Sail.BitVec.extractLsb imm 5 4))
                      let w3 : word := (velem_bits 16 src (Sail.BitVec.extractLsb imm 7 6))
                      writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                        ((ones (n := 16)) +++ (w3 +++ (w2 +++ (w1 +++ w0))))))
                  | op =>
                    (do
                      if (((113 ≤b op) && (op ≤b 115)) : Bool)
                      then
                        (do
                          let modrm ← do (fetch 1)
                          let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                          let c ← do (pure (BitVec.toNatInt (← (fetch 1))))
                          let d ← (( do
                            (pure (Sail.BitVec.extractLsb
                                (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)) ) : SailM qword
                            )
                          match (op, (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))) with
                          | (113, 2) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Srl 16 d c)))
                          | (113, 4) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Sra 16 d c)))
                          | (113, 6) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Sll 16 d c)))
                          | (114, 2) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Srl 32 d c)))
                          | (114, 4) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Sra 32 d c)))
                          | (114, 6) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Sll 32 d c)))
                          | (_, 2) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Srl 64 d c)))
                          | (_, 6) =>
                            writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                              ((ones (n := 16)) +++ (packed_uniform_shift PS_Sll 64 d c)))
                          | _ => (raise_UD ()))
                      else
                        (do
                          match op with
                          | 116 => (mmx_exec_binop PB_CmpEq 8 pfx)
                          | 117 => (mmx_exec_binop PB_CmpEq 16 pfx)
                          | 118 => (mmx_exec_binop PB_CmpEq 32 pfx)
                          | 126 =>
                            (do
                              let modrm ← do (fetch 1)
                              let src := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              let dest ← do (modrm_rm modrm pfx)
                              let x ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (GetElem?.getElem! (← readReg x87_ST) src) 63 0)) ) : SailM
                                qword )
                              let os : Int :=
                                if (pfx.rex_w : Bool)
                                then 64
                                else 32
                              (mmx_begin_store ())
                              (write_rm_val (os := (((os -i 1) -i 0) +i 1)) dest
                                (Sail.BitVec.extractLsb x (os -i 1) 0)))
                          | 127 =>
                            (do
                              let modrm ← do (fetch 1)
                              let src := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              let dest ← do (modrm_rm modrm pfx)
                              let x ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (GetElem?.getElem! (← readReg x87_ST) src) 63 0)) ) : SailM
                                qword )
                              match dest with
                              | .RM_reg _ =>
                                writeReg x87_ST (vectorUpdate (← readReg x87_ST)
                                  (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                                  ((ones (n := 16)) +++ x))
                              | .RM_mem m =>
                                (do
                                  (mmx_begin_store ())
                                  (write_memref_val (os := 64) m x)))
                          | 196 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              let src ← do (modrm_rm modrm pfx)
                              let imm ← do (fetch 1)
                              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                              let d ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)) ) : SailM
                                qword )
                              let lo := (sel *i 16)
                              let d ←
                                (pure (Sail.BitVec.updateSubrange d (lo +i 15) lo
                                    (← (read_rm_val
                                        (os := ((((sel *i 16) +i 15) -i (sel *i 16)) +i 1)) src))))
                              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                                ((ones (n := 16)) +++ d)))
                          | 197 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst_gpr := (modrm_reg modrm pfx)
                              let src := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                              let imm ← do (fetch 1)
                              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                              let x ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (GetElem?.getElem! (← readReg x87_ST) src) 63 0)) ) : SailM
                                qword )
                              let lo := (sel *i 16)
                              let w : word := (Sail.BitVec.extractLsb x (lo +i 15) lo)
                              (write_gpr_ref (os := 32) dst_gpr (zero_extend (m := 32) w)))
                          | 209 => (mmx_exec_shift PS_Srl 16 pfx)
                          | 210 => (mmx_exec_shift PS_Srl 32 pfx)
                          | 211 => (mmx_exec_shift PS_Srl 64 pfx)
                          | 212 => (mmx_exec_binop PB_Add 64 pfx)
                          | 213 => (mmx_exec_binop PB_MulLow 16 pfx)
                          | 215 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst_gpr := (modrm_reg modrm pfx)
                              let x ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (GetElem?.getElem! (← readReg x87_ST)
                                      (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))) 63 0)) )
                                : SailM qword )
                              let mask : byte := (zeros (n := 8))
                              let mask ← (( do
                                let loop_i_lower := 0
                                let loop_i_upper := 7
                                let mut loop_vars_2 := mask
                                for i in [loop_i_lower:loop_i_upper:1]i do
                                  let mask := loop_vars_2
                                  loop_vars_2 :=
                                    (BitVec.update mask i (BitVec.access x ((i *i 8) +i 7)))
                                (pure loop_vars_2) ) : SailM (BitVec 8) )
                              (write_gpr_ref (os := 32) dst_gpr (zero_extend (m := 32) mask)))
                          | 216 => (mmx_exec_binop PB_SatSubU 8 pfx)
                          | 217 => (mmx_exec_binop PB_SatSubU 16 pfx)
                          | 218 => (mmx_exec_binop PB_MinU 8 pfx)
                          | 219 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                                ((ones (n := 16)) +++ ((Sail.BitVec.extractLsb
                                      (GetElem?.getElem! (← readReg x87_ST) dst) 63 0) &&& (← (mmx_read_rm
                                        modrm (← (modrm_rm modrm pfx))))))))
                          | 220 => (mmx_exec_binop PB_SatAddU 8 pfx)
                          | 221 => (mmx_exec_binop PB_SatAddU 16 pfx)
                          | 222 => (mmx_exec_binop PB_MaxU 8 pfx)
                          | 223 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                                ((ones (n := 16)) +++ ((Complement.complement
                                      (Sail.BitVec.extractLsb
                                        (GetElem?.getElem! (← readReg x87_ST) dst) 63 0)) &&& (← (mmx_read_rm
                                        modrm (← (modrm_rm modrm pfx))))))))
                          | 224 => (mmx_exec_binop PB_Avg 8 pfx)
                          | 225 => (mmx_exec_shift PS_Sra 16 pfx)
                          | 226 => (mmx_exec_shift PS_Sra 32 pfx)
                          | 227 => (mmx_exec_binop PB_Avg 16 pfx)
                          | 228 => (mmx_exec_binop PB_MulHighU 16 pfx)
                          | 229 => (mmx_exec_binop PB_MulHighS 16 pfx)
                          | 231 =>
                            (do
                              let modrm ← do (fetch 1)
                              let src := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              let dest ← do (modrm_rm modrm pfx)
                              (mmx_begin_store ())
                              (write_mem_rm (n := ((63 -i 0) +i 1)) dest
                                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) src)
                                  63 0)))
                          | 232 => (mmx_exec_binop PB_SatSubS 8 pfx)
                          | 233 => (mmx_exec_binop PB_SatSubS 16 pfx)
                          | 234 => (mmx_exec_binop PB_MinS 16 pfx)
                          | 235 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                                ((ones (n := 16)) +++ ((Sail.BitVec.extractLsb
                                      (GetElem?.getElem! (← readReg x87_ST) dst) 63 0) ||| (← (mmx_read_rm
                                        modrm (← (modrm_rm modrm pfx))))))))
                          | 236 => (mmx_exec_binop PB_SatAddS 8 pfx)
                          | 237 => (mmx_exec_binop PB_SatAddS 16 pfx)
                          | 238 => (mmx_exec_binop PB_MaxS 16 pfx)
                          | 239 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
                                ((ones (n := 16)) +++ ((Sail.BitVec.extractLsb
                                      (GetElem?.getElem! (← readReg x87_ST) dst) 63 0) ^^^ (← (mmx_read_rm
                                        modrm (← (modrm_rm modrm pfx))))))))
                          | 241 => (mmx_exec_shift PS_Sll 16 pfx)
                          | 242 => (mmx_exec_shift PS_Sll 32 pfx)
                          | 243 => (mmx_exec_shift PS_Sll 64 pfx)
                          | 244 => (mmx_exec_binop PB_Pmuludq 64 pfx)
                          | 245 => (mmx_exec_binop PB_Pmaddwd 32 pfx)
                          | 246 => (mmx_exec_binop PB_Psadbw 64 pfx)
                          | 247 =>
                            (do
                              let modrm ← do (fetch 1)
                              let src := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                              let mask_reg := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                              let src2 ← do (modrm_rm modrm pfx)
                              match src2 with
                              | .RM_reg _ =>
                                (do
                                  let data ← (( do
                                    (pure (Sail.BitVec.extractLsb
                                        (GetElem?.getElem! (← readReg x87_ST) src) 63 0)) ) :
                                    SailM qword )
                                  let mask ← (( do
                                    (pure (Sail.BitVec.extractLsb
                                        (GetElem?.getElem! (← readReg x87_ST) mask_reg) 63 0)) ) :
                                    SailM qword )
                                  (mmx_touch ())
                                  (maskmov_store data mask pfx))
                              | .RM_mem _ => (raise_UD ()))
                          | 248 => (mmx_exec_binop PB_Sub 8 pfx)
                          | 249 => (mmx_exec_binop PB_Sub 16 pfx)
                          | 250 => (mmx_exec_binop PB_Sub 32 pfx)
                          | 251 => (mmx_exec_binop PB_Sub 64 pfx)
                          | 252 => (mmx_exec_binop PB_Add 8 pfx)
                          | 253 => (mmx_exec_binop PB_Add 16 pfx)
                          | 254 => (mmx_exec_binop PB_Add 32 pfx)
                          | _ => (raise_UD ())))))))
  if ((op != 247) : Bool)
  then (mmx_touch ())
  else (pure ())

/-- Type quantifiers: eb : Nat, op : Nat, 0 ≤ op ∧ op ≤ 255, List.elem eb [8, 16, 32, 64, 128] -/
def sse_exec_binop (op : Nat) (binop_op : PackedBinOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  if ((bne mp MP_66) : Bool)
  then (dispatch_mmx op pfx)
  else
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (packed_binop binop_op eb (← (read_simd (vl := 128) xreg)) src_xmm)))))

/-- Type quantifiers: eb : Nat, op : Nat, 0 ≤ op ∧ op ≤ 255, List.elem eb [16, 32, 64] -/
def sse_exec_shift (op : Nat) (shift_op : PackedShiftOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  if ((bne mp MP_66) : Bool)
  then (dispatch_mmx op pfx)
  else
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
      let c := (BitVec.toNatInt (Sail.BitVec.extractLsb src_xmm 63 0))
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (packed_uniform_shift shift_op eb (← (read_simd (vl := 128) xreg)) c))))

/-- Type quantifiers: n : Nat, n > 0 -/
def crc32c {n : _} (crc : (BitVec 32)) (data : (BitVec (8 * n))) : (BitVec 32) := Id.run do
  let c : (BitVec 32) := crc
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := c
  for i in [loop_i_lower:loop_i_upper:1]i do
    let c := loop_vars
    loop_vars ← do
      let byte_lo := (8 *i i)
      let c : (BitVec 32) :=
        (c ^^^ (zero_extend (m := 32) (Sail.BitVec.extractLsb data (byte_lo +i 7) byte_lo)))
      let loop_j_lower := 0
      let loop_j_upper := 7
      let mut loop_vars_1 := c
      for j in [loop_j_lower:loop_j_upper:1]i do
        let c := loop_vars_1
        loop_vars_1 :=
          ((shiftr c 1) ^^^ ((sign_extend (m := 32) (BitVec.access c 0)) &&& 0x82F63B78#32))
      (pure loop_vars_1)
  (pure loop_vars)

/-- Type quantifiers: sel : Nat, 0 ≤ sel ∧ sel ≤ 15 -/
def pinsrb_result (v0 : (BitVec 128)) (src : RM) (sel : Nat) : SailM (BitVec 128) := do
  let b ← (( do
    match src with
    | .RM_reg r => (pure (Sail.BitVec.extractLsb (← (read_gpr_ref (os := 32) r)) 7 0))
    | .RM_mem m => (read_memref_val (os := 8) m) ) : SailM byte )
  let shift : Nat := (sel *i 8)
  let mask : xmmword := (Complement.complement (shiftl (zero_extend (m := 128) 0xFF#8) shift))
  (pure ((v0 &&& mask) ||| (shiftl (zero_extend (m := 128) b) shift)))

/-- Type quantifiers: sel : Nat, 0 ≤ sel ∧ sel ≤ 3 -/
def insert_dword (v : (BitVec 128)) (d : (BitVec 32)) (sel : Nat) : (BitVec 128) :=
  let shift : Nat := (sel *i 32)
  let mask : xmmword :=
    (Complement.complement (shiftl (zero_extend (m := 128) 0xFFFFFFFF#32) shift))
  ((v &&& mask) ||| (shiftl (zero_extend (m := 128) d) shift))

def pclmulqdq (x : (BitVec 64)) (y : (BitVec 64)) : (BitVec 128) := Id.run do
  let result : (BitVec 128) := (zeros (n := 128))
  let loop_i_lower := 0
  let loop_i_upper := 63
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars :=
      (result ^^^ ((shiftl (zero_extend (m := 128) y) i) &&& (sign_extend (m := 128)
            (BitVec.access x i))))
  (pure loop_vars)

def pclmulqdq_lane (src1 : (BitVec 128)) (src2 : (BitVec 128)) (imm8 : (BitVec 8)) : (BitVec 128) :=
  (pclmulqdq
    (blend (Sail.BitVec.extractLsb src1 63 0) (Sail.BitVec.extractLsb src1 127 64)
      (BitVec.access imm8 0))
    (blend (Sail.BitVec.extractLsb src2 63 0) (Sail.BitVec.extractLsb src2 127 64)
      (BitVec.access imm8 4)))

def mpsadbw (dst : (BitVec 128)) (src : (BitVec 128)) (imm8 : (BitVec 8)) : (BitVec 128) := Id.run do
  let src_off : Nat := ((BitVec.toNatInt (Sail.BitVec.extractLsb imm8 1 0)) *i 32)
  let dst_off : Nat := ((BitVec.toNatInt (Sail.BitVec.extractLsb imm8 2 2)) *i 32)
  let s0 : byte := (Sail.BitVec.extractLsb src (src_off +i 7) src_off)
  let s1 : byte := (Sail.BitVec.extractLsb src (src_off +i 15) (src_off +i 8))
  let s2 : byte := (Sail.BitVec.extractLsb src (src_off +i 23) (src_off +i 16))
  let s3 : byte := (Sail.BitVec.extractLsb src (src_off +i 31) (src_off +i 24))
  let result : xmmword := (zeros (n := 128))
  let loop_j_lower := 0
  let loop_j_upper := 7
  let mut loop_vars := result
  for j in [loop_j_lower:loop_j_upper:1]i do
    let result := loop_vars
    loop_vars :=
      let base : Nat := (dst_off +i (j *i 8))
      let d0 : byte := (Sail.BitVec.extractLsb dst (base +i 7) base)
      let d1 : byte := (Sail.BitVec.extractLsb dst (base +i 15) (base +i 8))
      let d2 : byte := (Sail.BitVec.extractLsb dst (base +i 23) (base +i 16))
      let d3 : byte := (Sail.BitVec.extractLsb dst (base +i 31) (base +i 24))
      let sad : Int :=
        ((((abs_diff d0 s0) +i (abs_diff d1 s1)) +i (abs_diff d2 s2)) +i (abs_diff d3 s3))
      let lo : Nat := (j *i 16)
      (Sail.BitVec.updateSubrange result (lo +i 15) lo (to_bits_truncate (l := 16) sad))
  (pure loop_vars)

/-- Type quantifiers: ub : Nat, 0 ≤ ub ∧ ub ≤ 15 -/
def pcmp_implicit_len (x : (BitVec 128)) (ub : Nat) : SailM Nat := do
  let null_mask : (BitVec 16) := (zeros (n := 16))
  let null_mask ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 15
    let mut loop_vars := null_mask
    for i in [loop_i_lower:loop_i_upper:1]i do
      let null_mask := loop_vars
      loop_vars :=
        if ((i ≤b ub) : Bool)
        then
          (let lo :=
            if ((ub == 7) : Bool)
            then (i *i 16)
            else (i *i 8)
          let hi :=
            if ((ub == 7) : Bool)
            then (lo +i 15)
            else (lo +i 7)
          (BitVec.update null_mask i (is_zero (Sail.BitVec.extractLsb x hi lo))))
        else null_mask
    (pure loop_vars) ) : SailM (BitVec 16) )
  (ctz (null_mask ||| (shiftl 0x0001#16 (ub +i 1))))

/-- Type quantifiers: lb : Nat, la : Nat, 0 ≤ la ∧ la ≤ 16, 0 ≤ lb ∧ lb ≤ 16 -/
def pcmpxstrx_core (a : (BitVec 128)) (la : Nat) (b : (BitVec 128)) (lb : Nat) (imm8 : (BitVec 8)) : ((BitVec 16) × (BitVec 1) × (BitVec 1) × (BitVec 1) × (BitVec 1)) := Id.run do
  let ub : Nat :=
    if (((BitVec.access imm8 0) == 1#1) : Bool)
    then 7
    else 15
  let bool_res : (BitVec 256) := (zeros (n := 256))
  let bool_res ← (( do
    let loop_j_lower := 0
    let loop_j_upper := 15
    let mut loop_vars := bool_res
    for j in [loop_j_lower:loop_j_upper:1]i do
      let bool_res := loop_vars
      loop_vars ← do
        let loop_i_lower := 0
        let loop_i_upper := 15
        let mut loop_vars_1 := bool_res
        for i in [loop_i_lower:loop_i_upper:1]i do
          let bool_res := loop_vars_1
          loop_vars_1 :=
            if (((i ≤b ub) && (j ≤b ub)) : Bool)
            then
              (let elem_bits :=
                if ((ub == 7) : Bool)
                then 16
                else 8
              let a_lo := (i *i elem_bits)
              let b_lo := (j *i elem_bits)
              let eq : (BitVec 1) :=
                if ((ub == 7) : Bool)
                then
                  (is_eq (Sail.BitVec.extractLsb a (a_lo +i 15) a_lo)
                    (Sail.BitVec.extractLsb b (b_lo +i 15) b_lo))
                else
                  (is_eq (Sail.BitVec.extractLsb a (a_lo +i 7) a_lo)
                    (Sail.BitVec.extractLsb b (b_lo +i 7) b_lo))
              (BitVec.update bool_res ((j *i 16) +i i) eq))
            else bool_res
        (pure loop_vars_1)
    (pure loop_vars) ) : Id (BitVec 256) )
  let int_res1 : (BitVec 16) := (zeros (n := 16))
  let int_res1 ← (( do
    match (Sail.BitVec.extractLsb imm8 3 2) with
    | 0b00 =>
      (do
        let va : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 la))
        let vb : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 lb))
        let loop_j_lower := 0
        let loop_j_upper := 15
        let mut loop_vars_2 := int_res1
        for j in [loop_j_lower:loop_j_upper:1]i do
          let int_res1 := loop_vars_2
          loop_vars_2 ← do
            if ((j ≤b ub) : Bool)
            then
              (do
                let any_match : (BitVec 1) := 0#1
                let any_match ← (( do
                  let loop_i_lower := 0
                  let loop_i_upper := 15
                  let mut loop_vars_3 := any_match
                  for i in [loop_i_lower:loop_i_upper:1]i do
                    let any_match := loop_vars_3
                    loop_vars_3 :=
                      if ((i ≤b ub) : Bool)
                      then
                        (let valid : (BitVec 1) := ((BitVec.access va i) &&& (BitVec.access vb j))
                        (any_match ||| ((BitVec.access bool_res ((j *i 16) +i i)) &&& valid)))
                      else any_match
                  (pure loop_vars_3) ) : Id (BitVec 1) )
                (pure (BitVec.update int_res1 j any_match)))
            else (pure int_res1)
        (pure loop_vars_2))
    | 0b01 =>
      (do
        let va : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 la))
        let vb : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 lb))
        let loop_j_lower := 0
        let loop_j_upper := 15
        let mut loop_vars_4 := int_res1
        for j in [loop_j_lower:loop_j_upper:1]i do
          let int_res1 := loop_vars_4
          loop_vars_4 ← do
            if ((j ≤b ub) : Bool)
            then
              (do
                let in_range : (BitVec 1) := 0#1
                let in_range ← (( do
                  let loop_i_half_lower := 0
                  let loop_i_half_upper := 7
                  let mut loop_vars_5 := in_range
                  for i_half in [loop_i_half_lower:loop_i_half_upper:1]i do
                    let in_range := loop_vars_5
                    loop_vars_5 :=
                      let i := (i_half *i 2)
                      if (((i +i 1) ≤b ub) : Bool)
                      then
                        (let elem_bits :=
                          if ((ub == 7) : Bool)
                          then 16
                          else 8
                        let a_lo_lo := (i *i elem_bits)
                        let a_hi_lo := ((i +i 1) *i elem_bits)
                        let b_lo := (j *i elem_bits)
                        let ge_lo : (BitVec 1) :=
                          if ((ub == 7) : Bool)
                          then
                            (let bw : word := (Sail.BitVec.extractLsb b (b_lo +i 15) b_lo)
                            let aw : word := (Sail.BitVec.extractLsb a (a_lo_lo +i 15) a_lo_lo)
                            (blend (Complement.complement (is_gt_u aw bw))
                              (Complement.complement (is_gt aw bw)) (BitVec.access imm8 1)))
                          else
                            (let bb : byte := (Sail.BitVec.extractLsb b (b_lo +i 7) b_lo)
                            let ab : byte := (Sail.BitVec.extractLsb a (a_lo_lo +i 7) a_lo_lo)
                            (blend (Complement.complement (is_gt_u ab bb))
                              (Complement.complement (is_gt ab bb)) (BitVec.access imm8 1)))
                        let le_hi : (BitVec 1) :=
                          if ((ub == 7) : Bool)
                          then
                            (let bw : word := (Sail.BitVec.extractLsb b (b_lo +i 15) b_lo)
                            let aw : word := (Sail.BitVec.extractLsb a (a_hi_lo +i 15) a_hi_lo)
                            (blend (Complement.complement (is_gt_u bw aw))
                              (Complement.complement (is_gt bw aw)) (BitVec.access imm8 1)))
                          else
                            (let bb : byte := (Sail.BitVec.extractLsb b (b_lo +i 7) b_lo)
                            let ab : byte := (Sail.BitVec.extractLsb a (a_hi_lo +i 7) a_hi_lo)
                            (blend (Complement.complement (is_gt_u bb ab))
                              (Complement.complement (is_gt bb ab)) (BitVec.access imm8 1)))
                        let valid : (BitVec 1) :=
                          ((BitVec.access va i) &&& ((BitVec.access va (i +i 1)) &&& (BitVec.access
                                vb j)))
                        (in_range ||| (ge_lo &&& (le_hi &&& valid))))
                      else in_range
                  (pure loop_vars_5) ) : Id (BitVec 1) )
                (pure (BitVec.update int_res1 j in_range)))
            else (pure int_res1)
        (pure loop_vars_4))
    | 0b10 =>
      (do
        let va : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 la))
        let vb : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 lb))
        let loop_i_lower := 0
        let loop_i_upper := 15
        let mut loop_vars_6 := int_res1
        for i in [loop_i_lower:loop_i_upper:1]i do
          let int_res1 := loop_vars_6
          loop_vars_6 :=
            if ((i ≤b ub) : Bool)
            then
              (BitVec.update int_res1 i
                (((BitVec.access bool_res ((i *i 16) +i i)) &&& ((BitVec.access va i) &&& (BitVec.access
                        vb i))) ||| ((Complement.complement (BitVec.access va i)) &&& (Complement.complement
                      (BitVec.access vb i)))))
            else int_res1
        (pure loop_vars_6))
    | _ =>
      (do
        let va : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 la))
        let vb : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 lb))
        let loop_j_lower := 0
        let loop_j_upper := 15
        let mut loop_vars_7 := int_res1
        for j in [loop_j_lower:loop_j_upper:1]i do
          let int_res1 := loop_vars_7
          loop_vars_7 ← do
            if ((j ≤b ub) : Bool)
            then
              (do
                let all_match : (BitVec 1) := 1#1
                let all_match ← (( do
                  let loop_k_off_lower := 0
                  let loop_k_off_upper := 15
                  let mut loop_vars_8 := all_match
                  for k_off in [loop_k_off_lower:loop_k_off_upper:1]i do
                    let all_match := loop_vars_8
                    loop_vars_8 :=
                      let k := (j +i k_off)
                      if (((k_off ≤b ub) && (k ≤b ub)) : Bool)
                      then
                        (all_match &&& ((Complement.complement (BitVec.access va k_off)) ||| ((BitVec.access
                                bool_res ((k *i 16) +i k_off)) &&& (BitVec.access vb k))))
                      else all_match
                  (pure loop_vars_8) ) : Id (BitVec 1) )
                (pure (BitVec.update int_res1 j all_match)))
            else (pure int_res1)
        (pure loop_vars_7)) ) : Id (BitVec 16) )
  let int_res1 : (BitVec 16) :=
    if ((ub == 7) : Bool)
    then (int_res1 &&& 0x00FF#16)
    else int_res1
  let ub_mask : (BitVec 16) :=
    if ((ub == 7) : Bool)
    then 0x00FF#16
    else 0xFFFF#16
  let int_res2 : (BitVec 16) :=
    match (Sail.BitVec.extractLsb imm8 5 4) with
    | 0b00 => int_res1
    | 0b01 => (int_res1 ^^^ ub_mask)
    | 0b10 => int_res1
    | _ =>
      (let vb : (BitVec 16) := (Complement.complement (shiftl 0xFFFF#16 lb))
      (int_res1 ^^^ (vb &&& ub_mask)))
  let cf : (BitVec 1) := (is_nonzero int_res2)
  let ub1 : (BitVec 5) := (to_bits (l := 5) (ub +i 1))
  let zf : (BitVec 1) := (is_gt_u ub1 (to_bits (l := 5) lb))
  let sf : (BitVec 1) := (is_gt_u ub1 (to_bits (l := 5) la))
  let of : (BitVec 1) := (BitVec.access int_res2 0)
  (pure (int_res2, cf, zf, sf, of))

/-- Type quantifiers: r : Nat, 0 ≤ r ∧ r ≤ 15 -/
def pcmp_length_reg (pfx : Prefixes) (r : Nat) : SailM (BitVec 64) := do
  if ((pfx.rex_w && ((← readReg cur_mode) == LongMode)) : Bool)
  then (read_gpr (os := 64) r)
  else (pure (sign_extend (m := 64) (← (read_gpr (os := 32) r))))

/-- Type quantifiers: max_len : Nat, 0 ≤ max_len ∧ max_len ≤ 16 -/
def pcmp_clamp_len (raw : (BitVec 64)) (max_len : Nat) : SailM Nat := do
  let clamped : qword := (min_u (abs raw) (to_bits (l := 64) max_len))
  let result := (BitVec.toNatInt clamped)
  sail_assert (result ≤b 16) "insn_sse_int.sail:362.21-362.22"
  (pure result)

/-- Type quantifiers: ub : Nat, 0 ≤ ub ∧ ub ≤ 15 -/
def pcmp_bit_index (int_res2 : (BitVec 16)) (ub : Nat) (msb_mode : (BitVec 1)) : SailM Nat := do
  let zf : (BitVec 1) := (is_zero int_res2)
  let idx ← (( do
    if ((msb_mode == 1#1) : Bool)
    then
      (do
        let r ← do (bsr ((zero_extend (m := 64) int_res2) ||| 0x0000000000000001#64))
        sail_assert (r ≤b 15) "insn_sse_int.sail:375.75-375.76"
        (pure r))
    else (ctz int_res2) ) : SailM Nat )
  let out_of_range : (BitVec 1) := (zf ||| (is_gt_u (to_bits (l := 5) idx) (to_bits (l := 5) ub)))
  let result :=
    (BitVec.toNatInt (blend (to_bits (l := 5) idx) (to_bits (l := 5) (ub +i 1)) out_of_range))
  sail_assert (result ≤b 16) "insn_sse_int.sail:382.21-382.22"
  (pure result)

/-- Type quantifiers: ub : Nat, 0 ≤ ub ∧ ub ≤ 15 -/
def pcmp_expand_mask (int_res2 : (BitVec 16)) (ub : Nat) (expand_mode : (BitVec 1)) : (BitVec 128) := Id.run do
  if ((expand_mode == 1#1) : Bool)
  then
    (do
      let m : xmmword := (zeros (n := 128))
      let loop_i_lower := 0
      let loop_i_upper := 15
      let mut loop_vars := m
      for i in [loop_i_lower:loop_i_upper:1]i do
        let m := loop_vars
        loop_vars :=
          if ((i ≤b ub) : Bool)
          then
            (if ((ub == 7) : Bool)
            then
              (Sail.BitVec.updateSubrange m ((i *i 16) +i 15) (i *i 16)
                (sign_extend (m := ((((i *i 16) +i 15) -i (i *i 16)) +i 1))
                  (BitVec.access int_res2 i)))
            else
              (Sail.BitVec.updateSubrange m ((i *i 8) +i 7) (i *i 8)
                (sign_extend (m := ((((i *i 8) +i 7) -i (i *i 8)) +i 1)) (BitVec.access int_res2 i))))
          else m
      (pure loop_vars))
  else (pure (zero_extend (m := 128) int_res2))

def pcmpistri (a : (BitVec 128)) (b : (BitVec 128)) (imm8 : (BitVec 8)) : SailM ((BitVec 32) × (BitVec 1) × (BitVec 1) × (BitVec 1) × (BitVec 1)) := do
  let ub : Nat :=
    if (((BitVec.access imm8 0) == 1#1) : Bool)
    then 7
    else 15
  let la ← do (pcmp_implicit_len a ub)
  let lb ← do (pcmp_implicit_len b ub)
  let (int_res2, cf, zf, sf, of) := (pcmpxstrx_core a la b lb imm8)
  let idx ← do (pcmp_bit_index int_res2 ub (BitVec.access imm8 6))
  (pure ((to_bits (l := 32) idx), cf, zf, sf, of))

def pcmpistrm (a : (BitVec 128)) (b : (BitVec 128)) (imm8 : (BitVec 8)) : SailM ((BitVec 128) × (BitVec 1) × (BitVec 1) × (BitVec 1) × (BitVec 1)) := do
  let ub : Nat :=
    if (((BitVec.access imm8 0) == 1#1) : Bool)
    then 7
    else 15
  let la ← do (pcmp_implicit_len a ub)
  let lb ← do (pcmp_implicit_len b ub)
  let (int_res2, cf, zf, sf, of) := (pcmpxstrx_core a la b lb imm8)
  (pure ((pcmp_expand_mask int_res2 ub (BitVec.access imm8 6)), cf, zf, sf, of))

def pcmpestri (a : (BitVec 128)) (raw_la : (BitVec 64)) (b : (BitVec 128)) (raw_lb : (BitVec 64)) (imm8 : (BitVec 8)) : SailM ((BitVec 32) × (BitVec 1) × (BitVec 1) × (BitVec 1) × (BitVec 1)) := do
  let ub : Nat :=
    if (((BitVec.access imm8 0) == 1#1) : Bool)
    then 7
    else 15
  let la ← do (pcmp_clamp_len raw_la (ub +i 1))
  let lb ← do (pcmp_clamp_len raw_lb (ub +i 1))
  let (int_res2, cf, zf, sf, of) := (pcmpxstrx_core a la b lb imm8)
  let idx ← do (pcmp_bit_index int_res2 ub (BitVec.access imm8 6))
  (pure ((to_bits (l := 32) idx), cf, zf, sf, of))

def pcmpestrm (a : (BitVec 128)) (raw_la : (BitVec 64)) (b : (BitVec 128)) (raw_lb : (BitVec 64)) (imm8 : (BitVec 8)) : SailM ((BitVec 128) × (BitVec 1) × (BitVec 1) × (BitVec 1) × (BitVec 1)) := do
  let ub : Nat :=
    if (((BitVec.access imm8 0) == 1#1) : Bool)
    then 7
    else 15
  let la ← do (pcmp_clamp_len raw_la (ub +i 1))
  let lb ← do (pcmp_clamp_len raw_lb (ub +i 1))
  let (int_res2, cf, zf, sf, of) := (pcmpxstrx_core a la b lb imm8)
  (pure ((pcmp_expand_mask int_res2 ub (BitVec.access imm8 6)), cf, zf, sf, of))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_2byte_sse_int (op : Nat) (pfx : Prefixes) : SailM Unit := do
  match op with
  | op =>
    (do
      if (((96 ≤b op) && (op ≤b 107)) : Bool)
      then
        (do
          let mp := (get_mandatory_prefix pfx)
          if ((bne mp MP_66) : Bool)
          then (dispatch_mmx op pfx)
          else
            (do
              let modrm ← do (fetch 1)
              let xreg := (modrm_xreg modrm pfx)
              let src ← do (modrm_xrm modrm pfx)
              let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
              let d ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
              match (op -i 96) with
              | 0 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 8 0 d src_xmm)))
              | 1 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 16 0 d src_xmm)))
              | 2 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 32 0 d src_xmm)))
              | 3 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_pack PN_SatS 16 8 d src_xmm))))
              | 4 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_binop PB_CmpGt 8 d src_xmm))))
              | 5 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_binop PB_CmpGt 16 d src_xmm))))
              | 6 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_binop PB_CmpGt 32 d src_xmm))))
              | 7 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_pack PN_SatSU 16 8 d src_xmm))))
              | 8 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 8 64 d src_xmm)))
              | 9 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 16 64 d src_xmm)))
              | 10 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (packed_unpack 32 64 d src_xmm)))
              | 11 =>
                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                  (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                    (← (packed_pack PN_SatS 32 16 d src_xmm))))
              | _ => (raise_UD ())))
      else
        (do
          match op with
          | 108 =>
            (do
              let modrm ← do (fetch 1)
              let xreg := (modrm_xreg modrm pfx)
              let src ← do (modrm_xrm modrm pfx)
              let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                  (packed_unpack 64 0 (← (read_simd (vl := 128) xreg)) src_xmm))))
          | 109 =>
            (do
              let modrm ← do (fetch 1)
              let xreg := (modrm_xreg modrm pfx)
              let src ← do (modrm_xrm modrm pfx)
              let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                  (packed_unpack 64 64 (← (read_simd (vl := 128) xreg)) src_xmm))))
          | 110 =>
            (do
              let mp := (get_mandatory_prefix pfx)
              if ((bne mp MP_66) : Bool)
              then (dispatch_mmx op pfx)
              else
                (do
                  let modrm ← do (fetch 1)
                  let xreg := (modrm_xreg modrm pfx)
                  let src ← do (modrm_rm modrm pfx)
                  let os : Int :=
                    if (pfx.rex_w : Bool)
                    then 64
                    else 32
                  writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                    (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                      (zero_extend (m := 128) (← (read_rm_val (os := os) src)))))))
          | 111 =>
            (do
              let mp := (get_mandatory_prefix pfx)
              if ((mp == MP_NONE) : Bool)
              then (dispatch_mmx op pfx)
              else
                (do
                  let modrm ← do (fetch 1)
                  let xreg := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  if ((mp == MP_66) : Bool)
                  then
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        (← (decode_xmm_src_aligned src))))
                  else
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        (← (decode_xmm_src_u src))))))
          | 112 =>
            (do
              let mp := (get_mandatory_prefix pfx)
              if ((mp == MP_NONE) : Bool)
              then (dispatch_mmx op pfx)
              else
                (do
                  let modrm ← do (fetch 1)
                  let xreg := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  let imm ← do (fetch 1)
                  let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
                  match mp with
                  | .MP_66 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        (packed_lane_imm_op PLI_Pshufd src_xmm imm)))
                  | .MP_F3 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        (packed_lane_imm_op PLI_Pshufhw src_xmm imm)))
                  | .MP_F2 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        (packed_lane_imm_op PLI_Pshuflw src_xmm imm)))
                  | _ => (raise_UD ())))
          | op =>
            (do
              if (((113 ≤b op) && (op ≤b 115)) : Bool)
              then
                (do
                  let mp := (get_mandatory_prefix pfx)
                  if ((mp == MP_NONE) : Bool)
                  then (dispatch_mmx op pfx)
                  else
                    (do
                      let modrm ← do (fetch 1)
                      let xreg ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                      let c ← do (pure (BitVec.toNatInt (← (fetch 1))))
                      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
                      match (op, (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))) with
                      | (113, 2) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Srl 16 a c)))
                      | (113, 4) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Sra 16 a c)))
                      | (113, 6) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Sll 16 a c)))
                      | (114, 2) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Srl 32 a c)))
                      | (114, 4) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Sra 32 a c)))
                      | (114, 6) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Sll 32 a c)))
                      | (_, 2) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Srl 64 a c)))
                      | (_, 6) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (packed_uniform_shift PS_Sll 64 a c)))
                      | (_, 3) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (shiftr a (c *i 8))))
                      | (_, 7) =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (shiftl a (c *i 8))))
                      | _ => (raise_UD ())))
              else
                (do
                  match op with
                  | 116 => (sse_exec_binop op PB_CmpEq 8 pfx)
                  | 117 => (sse_exec_binop op PB_CmpEq 16 pfx)
                  | 118 => (sse_exec_binop op PB_CmpEq 32 pfx)
                  | 126 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((mp == MP_NONE) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let src ← do (modrm_rm modrm pfx)
                          match mp with
                          | .MP_66 =>
                            (do
                              let src_xmm := (modrm_xreg modrm pfx)
                              let x ← (( do (read_simd (vl := 128) src_xmm) ) : SailM xmmword )
                              let os : Int :=
                                if (pfx.rex_w : Bool)
                                then 64
                                else 32
                              (write_rm_val (os := (((os -i 1) -i 0) +i 1)) src
                                (Sail.BitVec.extractLsb x (os -i 1) 0)))
                          | .MP_F3 =>
                            (do
                              let xreg := (modrm_xreg modrm pfx)
                              match src with
                              | .RM_reg _ =>
                                (do
                                  let xi :=
                                    (BitVec.toNatInt
                                      (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))
                                  writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                    (Sail.BitVec.updateSubrange
                                      (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                                      (zero_extend (m := 128)
                                        (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xi)) 63
                                          0)))))
                              | .RM_mem m =>
                                (do
                                  let x ← (( do
                                    (pure (zero_extend (m := 128) (← (read_mem_ref (n := 64) m))))
                                    ) : SailM xmmword )
                                  writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                    (Sail.BitVec.updateSubrange
                                      (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 x))))
                          | _ => (raise_UD ())))
                  | 127 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((mp == MP_NONE) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let dest ← do (modrm_xrm modrm pfx)
                          match dest with
                          | .XRM_reg xi =>
                            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
                              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi)
                                127 0 (← (read_simd (vl := 128) xreg))))
                          | .XRM_mem m =>
                            (do
                              if ((mp == MP_66) : Bool)
                              then (check_memref_alignment m 16)
                              else (pure ())
                              (write_mem_ref (n := 128) m (← (read_simd (vl := 128) xreg))))))
                  | 215 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((bne mp MP_66) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let reg := (modrm_reg modrm pfx)
                          let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                          let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                          let mask : word := (zeros (n := 16))
                          let mask ← (( do
                            let loop_i_lower := 0
                            let loop_i_upper := 15
                            let mut loop_vars := mask
                            for i in [loop_i_lower:loop_i_upper:1]i do
                              let mask := loop_vars
                              loop_vars :=
                                (BitVec.update mask i (BitVec.access src_xmm ((i *i 8) +i 7)))
                            (pure loop_vars) ) : SailM (BitVec 16) )
                          (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask))))
                  | 219 => (sse_exec_binop op PB_And 32 pfx)
                  | 223 => (sse_exec_binop op PB_Andn 32 pfx)
                  | 229 => (sse_exec_binop op PB_MulHighS 16 pfx)
                  | 235 => (sse_exec_binop op PB_Or 32 pfx)
                  | 239 => (sse_exec_binop op PB_Xor 32 pfx)
                  | 212 => (sse_exec_binop op PB_Add 64 pfx)
                  | 244 => (sse_exec_binop op PB_Pmuludq 64 pfx)
                  | 248 => (sse_exec_binop op PB_Sub 8 pfx)
                  | 249 => (sse_exec_binop op PB_Sub 16 pfx)
                  | 250 => (sse_exec_binop op PB_Sub 32 pfx)
                  | 251 => (sse_exec_binop op PB_Sub 64 pfx)
                  | 252 => (sse_exec_binop op PB_Add 8 pfx)
                  | 253 => (sse_exec_binop op PB_Add 16 pfx)
                  | 254 => (sse_exec_binop op PB_Add 32 pfx)
                  | 224 => (sse_exec_binop op PB_Avg 8 pfx)
                  | 218 => (sse_exec_binop op PB_MinU 8 pfx)
                  | 222 => (sse_exec_binop op PB_MaxU 8 pfx)
                  | 246 => (sse_exec_binop op PB_Psadbw 64 pfx)
                  | 231 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((mp == MP_NONE) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let dest ← do (modrm_rm modrm pfx)
                          (check_rm_alignment dest 16)
                          (write_mem_rm (n := 128) dest (← (read_simd (vl := 128) xreg)))))
                  | 196 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((bne mp MP_66) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let src ← do (modrm_rm modrm pfx)
                          let imm ← do (fetch 1)
                          let x ← (( do (read_rm_val (os := 16) src) ) : SailM word )
                          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
                          let mask : xmmword :=
                            (Complement.complement
                              (shiftl (zero_extend (m := 128) 0xFFFF#16) (sel *i 16)))
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0
                              (((← (read_simd (vl := 128) xreg)) &&& mask) ||| (shiftl
                                  (zero_extend (m := 128) x) (sel *i 16)))))))
                  | 197 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((bne mp MP_66) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let reg := (modrm_reg modrm pfx)
                          let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                          let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                          let imm ← do (fetch 1)
                          (write_gpr_ref (os := 32) reg
                            (zero_extend (m := 32)
                              (velem_bits 16 src_xmm (Sail.BitVec.extractLsb imm 2 0))))))
                  | 209 => (sse_exec_shift op PS_Srl 16 pfx)
                  | 210 => (sse_exec_shift op PS_Srl 32 pfx)
                  | 211 => (sse_exec_shift op PS_Srl 64 pfx)
                  | 213 => (sse_exec_binop op PB_MulLow 16 pfx)
                  | 216 => (sse_exec_binop op PB_SatSubU 8 pfx)
                  | 217 => (sse_exec_binop op PB_SatSubU 16 pfx)
                  | 220 => (sse_exec_binop op PB_SatAddU 8 pfx)
                  | 221 => (sse_exec_binop op PB_SatAddU 16 pfx)
                  | 225 => (sse_exec_shift op PS_Sra 16 pfx)
                  | 226 => (sse_exec_shift op PS_Sra 32 pfx)
                  | 227 => (sse_exec_binop op PB_Avg 16 pfx)
                  | 228 => (sse_exec_binop op PB_MulHighU 16 pfx)
                  | 232 => (sse_exec_binop op PB_SatSubS 8 pfx)
                  | 233 => (sse_exec_binop op PB_SatSubS 16 pfx)
                  | 236 => (sse_exec_binop op PB_SatAddS 8 pfx)
                  | 237 => (sse_exec_binop op PB_SatAddS 16 pfx)
                  | 240 =>
                    (do
                      let modrm ← do (fetch 1)
                      let xreg := (modrm_xreg modrm pfx)
                      let src ← do (modrm_rm modrm pfx)
                      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                          (← (read_mem_rm (n := 128) src)))))
                  | 241 => (sse_exec_shift op PS_Sll 16 pfx)
                  | 242 => (sse_exec_shift op PS_Sll 32 pfx)
                  | 243 => (sse_exec_shift op PS_Sll 64 pfx)
                  | 245 => (sse_exec_binop op PB_Pmaddwd 32 pfx)
                  | 247 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      if ((bne mp MP_66) : Bool)
                      then (dispatch_mmx op pfx)
                      else
                        (do
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                          let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                          (maskmov_store (← (read_simd (vl := 128) xreg)) src_xmm pfx)))
                  | 238 => (sse_exec_binop op PB_MaxS 16 pfx)
                  | 234 => (sse_exec_binop op PB_MinS 16 pfx)
                  | _ => (raise_UD ())))))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def exec_sse4a (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let is_insertq : Bool := ((get_mandatory_prefix pfx) == MP_F2)
  let modrm ← do (fetch 1)
  if ((((Sail.BitVec.extractLsb modrm 7 6) != 0b11#2) || ((op == 120) && ((! is_insertq) && ((Sail.BitVec.extractLsb
               modrm 5 3) != 0b000#3)))) : Bool)
  then (raise_UD ())
  else (pure ())
  (check_legacy_sse ())
  let xreg := (modrm_xreg modrm pfx)
  let xrm : simd_idx := (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))
  let (len, idx) ← (( do
    if ((op == 120) : Bool)
    then
      (do
        let l ← do (fetch 1)
        let i ← do (fetch 1)
        (pure ((Sail.BitVec.extractLsb l 5 0), (Sail.BitVec.extractLsb i 5 0))))
    else
      (do
        if (is_insertq : Bool)
        then
          (do
            let s ← (( do (read_simd (vl := 128) xrm) ) : SailM xmmword )
            (pure ((Sail.BitVec.extractLsb s 69 64), (Sail.BitVec.extractLsb s 77 72))))
        else
          (do
            let s ← (( do (read_simd (vl := 128) xrm) ) : SailM xmmword )
            (pure ((Sail.BitVec.extractLsb s 5 0), (Sail.BitVec.extractLsb s 13 8))))) ) : SailM
    ((BitVec 6) × (BitVec 6)) )
  let last_idx : (BitVec 6) := (0b000000#6 - len)
  let mask : qword := (shiftr (ones (n := 64)) (BitVec.toNatInt last_idx))
  let sh : Nat := (BitVec.toNatInt idx)
  let invalid : (BitVec 1) := (is_gt_u idx last_idx)
  if (is_insertq : Bool)
  then
    (do
      let d ← (( do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 63 0)) ) :
        SailM qword )
      let s ← (( do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xrm)) 63 0)) ) :
        SailM qword )
      let lo ← (( do
        (pure (blend ((d &&& (Complement.complement (shiftl mask sh))) ||| (shiftl (s &&& mask) sh))
            (← (undefined_bitvector 64)) invalid)) ) : SailM qword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          ((← do
              (undefined_bitvector 64)) +++ lo))))
  else
    (do
      let dst : simd_idx :=
        if ((op == 120) : Bool)
        then xrm
        else xreg
      let d ← (( do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) dst)) 63 0)) ) :
        SailM qword )
      let lo ← (( do
        (pure (blend ((shiftr d sh) &&& mask) (← (undefined_bitvector 64)) invalid)) ) : SailM
        qword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) dst
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) dst) 127 0
          ((← do
              (undefined_bitvector 64)) +++ lo))))

def avx_phminposuw_128 (src : (BitVec 128)) : (BitVec 128) := Id.run do
  let mv : word := (Sail.BitVec.extractLsb src 15 0)
  let mi : (BitVec 3) := 0b000#3
  let (mi, mv) ← (( do
    let loop_i_lower := 1
    let loop_i_upper := 7
    let mut loop_vars := (mi, mv)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (mi, mv) := loop_vars
      loop_vars :=
        let vi : word := (Sail.BitVec.extractLsb src ((i *i 16) +i 15) (i *i 16))
        let d : (BitVec 17) := ((0#1 +++ vi) - (0#1 +++ mv))
        let u : word := (sign_extend (m := 16) (BitVec.access d 16))
        let mv : word := ((vi &&& u) ||| (mv &&& (Complement.complement u)))
        let mi : (BitVec 3) :=
          (((to_bits (l := 3) i) &&& (Sail.BitVec.extractLsb u 2 0)) ||| (mi &&& (Complement.complement
                (Sail.BitVec.extractLsb u 2 0))))
        (mi, mv)
    (pure loop_vars) ) : Id ((BitVec 3) × (BitVec 16)) )
  (pure ((zeros (n := 109)) +++ (mi +++ mv)))

def mmx_pshufb (src : (BitVec 64)) (ctrl : (BitVec 64)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      let mask : byte := (velem_nat 8 ctrl i)
      let selected : byte := (velem_bits 8 src (Sail.BitVec.extractLsb mask 2 0))
      (Sail.BitVec.updateSubrange r (lo +i 7) lo
        (selected &&& (sign_extend (m := 8) (Complement.complement (BitVec.access mask 7)))))
  (pure loop_vars)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_mmx_38 (op : Nat) (pfx : Prefixes) : SailM Unit := do
  (check_pending_x87 ())
  let modrm ← do (fetch 1)
  let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let s ← (( do (mmx_read_rm modrm (← (modrm_rm modrm pfx))) ) : SailM qword )
  let d ← (( do (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0))
    ) : SailM qword )
  let r ← (( do
    match op with
    | 0 => (pure (mmx_pshufb d s))
    | 1 => (packed_horiz PB_Add 16 (s +++ d))
    | 2 => (packed_horiz PB_Add 32 (s +++ d))
    | 3 => (packed_horiz PB_SatAddS 16 (s +++ d))
    | 4 => (packed_binop PB_Pmaddubsw 16 d s)
    | 5 => (packed_horiz PB_Sub 16 (s +++ d))
    | 6 => (packed_horiz PB_Sub 32 (s +++ d))
    | 7 => (packed_horiz PB_SatSubS 16 (s +++ d))
    | 8 => (packed_binop PB_PSign 8 d s)
    | 9 => (packed_binop PB_PSign 16 d s)
    | 10 => (packed_binop PB_PSign 32 d s)
    | 11 => (packed_binop PB_MulHRS 16 d s)
    | 28 => (packed_unop PU_Abs 8 s)
    | 29 => (packed_unop PU_Abs 16 s)
    | 30 => (packed_unop PU_Abs 32 s)
    | _ => (raise_UD ()) ) : SailM qword )
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst ((ones (n := 16)) +++ r))
  (mmx_touch ())

def dispatch_3byte_38_sse_int (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  let mp := (get_mandatory_prefix pfx)
  if (((mp == MP_NONE) && ((op ≤b 11) || ((28 ≤b op) && (op ≤b 30)))) : Bool)
  then
    (do
      (dispatch_mmx_38 op pfx))
  else
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let src_xmm ← (( do
        if (((op == 32) || ((op == 35) || ((op == 37) || ((op == 48) || ((op == 51) || (op == 53)))))) : Bool)
        then (pure (zero_extend (m := 128) (← (decode_xmm_partial_src (n := 64) src))))
        else
          (do
            if (((op == 33) || ((op == 36) || ((op == 49) || (op == 52)))) : Bool)
            then (pure (zero_extend (m := 128) (← (decode_xmm_partial_src (n := 32) src))))
            else
              (do
                if (((op == 34) || (op == 50)) : Bool)
                then (pure (zero_extend (m := 128) (← (decode_xmm_partial_src (n := 16) src))))
                else
                  (do
                    if ((op == 42) : Bool)
                    then (decode_xmm_src_aligned src)
                    else (decode_xmm_src src)))) ) : SailM xmmword )
      match op with
      | 0 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (pshufb (← (read_simd (vl := 128) xreg)) src_xmm)))
      | 1 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizAddW 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 2 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizAddD 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 3 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizSatAddW 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 4 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_Pmaddubsw 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 5 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizSubW 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 6 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizSubD 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 7 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_HorizSatSubW 128 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 8 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_PSign 8 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 9 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_PSign 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 10 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_PSign 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 11 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MulHRS 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 16 =>
        (do
          let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
          let m ← (( do (read_simd (vl := 128) 0) ) : SailM xmmword )
          let r : xmmword := (zeros (n := 128))
          let r ← (( do
            let loop_i_lower := 0
            let loop_i_upper := 15
            let mut loop_vars := r
            for i in [loop_i_lower:loop_i_upper:1]i do
              let r := loop_vars
              loop_vars :=
                let lo := (i *i 8)
                (Sail.BitVec.updateSubrange r (lo +i 7) lo
                  (blend (velem_nat 8 a i) (velem_nat 8 src_xmm i) (BitVec.access m (lo +i 7))))
            (pure loop_vars) ) : SailM (BitVec 128) )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
      | 23 =>
        (do
          let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
          let b : xmmword := src_xmm
          writeReg ZF (is_zero (a &&& b))
          writeReg CF (is_zero ((Complement.complement a) &&& b))
          writeReg OF 0#1
          writeReg AF 0#1
          writeReg PF 0#1
          writeReg SF 0#1)
      | 28 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_unop PU_Abs 8 src_xmm))))
      | 29 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_unop PU_Abs 16 src_xmm))))
      | 30 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_unop PU_Abs 32 src_xmm))))
      | 32 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 8 16 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 33 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 8 32 (Sail.BitVec.extractLsb src_xmm 31 0))))
      | 34 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 8 64 (Sail.BitVec.extractLsb src_xmm 15 0))))
      | 35 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 16 32 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 36 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 16 64 (Sail.BitVec.extractLsb src_xmm 31 0))))
      | 37 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_SignExtend 32 64 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 40 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_Pmuldq 64 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 41 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_CmpEq 64 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 42 =>
        (do
          match src with
          | .XRM_reg _ => (raise_UD ())
          | .XRM_mem _ =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 src_xmm)))
      | 43 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_pack PN_SatSU 32 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 48 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 8 16 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 49 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 8 32 (Sail.BitVec.extractLsb src_xmm 31 0))))
      | 50 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 8 64 (Sail.BitVec.extractLsb src_xmm 15 0))))
      | 51 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 16 32 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 52 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 16 64 (Sail.BitVec.extractLsb src_xmm 31 0))))
      | 53 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_widen_unop (vl := 128) PW_ZeroExtend 32 64 (Sail.BitVec.extractLsb src_xmm 63 0))))
      | 55 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_CmpGt 64 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 56 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MinS 8 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 57 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MinS 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 58 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MinU 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 59 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MinU 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 60 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MaxS 8 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 61 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MaxS 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 62 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MaxU 16 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 63 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MaxU 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 64 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (packed_binop PB_MulLow 32 (← (read_simd (vl := 128) xreg)) src_xmm))))
      | 65 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (avx_phminposuw_128 src_xmm)))
      | 219 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aesimc src_xmm)))
      | 220 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aesenc (← (read_simd (vl := 128) xreg)) src_xmm)))
      | 221 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aesenclast (← (read_simd (vl := 128) xreg)) src_xmm)))
      | 222 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aesdec (← (read_simd (vl := 128) xreg)) src_xmm)))
      | 223 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aesdeclast (← (read_simd (vl := 128) xreg)) src_xmm)))
      | 207 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (avx_gf2p8mulb (← (read_simd (vl := 128) xreg)) src_xmm)))
      | _ => (raise_UD ()))

def mmx_palignr (pfx : Prefixes) : SailM Unit := do
  (check_pending_x87 ())
  let modrm ← do (fetch 1)
  let dst := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let src ← do (modrm_rm modrm pfx)
  let imm ← do (fetch 1)
  let s ← (( do (mmx_read_rm modrm src) ) : SailM qword )
  let concat ← (( do
    (pure ((Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg x87_ST) dst) 63 0) +++ s)) ) :
    SailM xmmword )
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) dst
    ((ones (n := 16)) +++ (Sail.BitVec.extractLsb (shiftr concat ((BitVec.toNatInt imm) *i 8)) 63 0)))
  (mmx_touch ())

def dispatch_3byte_3a_sse_int (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  let mp := (get_mandatory_prefix pfx)
  if (((mp == MP_NONE) && (op == 15)) : Bool)
  then
    (do
      (mmx_palignr pfx))
  else
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_rm modrm pfx)
      let xsrc : XRM :=
        match src with
        | .RM_reg _ =>
          (XRM_reg (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0))))
        | .RM_mem m => (XRM_mem m)
      let imm ← do (fetch 1)
      match op with
      | 14 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
          let r : xmmword := (zeros (n := 128))
          let r ← (( do
            let loop_i_lower := 0
            let loop_i_upper := 7
            let mut loop_vars := r
            for i in [loop_i_lower:loop_i_upper:1]i do
              let r := loop_vars
              loop_vars :=
                let lo := (i *i 16)
                (Sail.BitVec.updateSubrange r (lo +i 15) lo
                  (blend (velem_nat 16 a i) (velem_nat 16 src_xmm i) (BitVec.access imm i)))
            (pure loop_vars) ) : SailM (BitVec 128) )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
      | 15 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          let concat ← (( do (pure ((← (read_simd (vl := (256 -i 128)) xreg)) +++ src_xmm)) ) :
            SailM ymmword )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (Sail.BitVec.extractLsb (shiftr concat ((BitVec.toNatInt imm) *i 8)) 127 0))))
      | 20 =>
        (do
          let x ← do
            (pure (velem_bits 8 (GetElem?.getElem! (← readReg ZMM) xreg)
                (Sail.BitVec.extractLsb imm 3 0)))
          match src with
          | .RM_reg _ =>
            (do
              let dst_reg := (modrm_rm_reg modrm pfx)
              (write_gpr (os := 32) dst_reg (zero_extend (m := 32) x)))
          | .RM_mem m => (write_mem_ref (n := 8) m x))
      | 22 =>
        (do
          let xmm_src ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
          if (pfx.rex_w : Bool)
          then (write_rm_val (os := 64) src (velem_bits 64 xmm_src (BitVec.access imm 0)))
          else
            (write_rm_val (os := 32) src (velem_bits 32 xmm_src (Sail.BitVec.extractLsb imm 1 0))))
      | 32 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (pinsrb_result (← (read_simd (vl := 128) xreg)) src
                (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 0))))))
      | 34 =>
        (do
          if (pfx.rex_w : Bool)
          then
            (do
              let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
              let v_0 ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
              let sel : Nat := (BitVec.toNatInt (BitVec.access imm 0))
              let r : xmmword :=
                match sel with
                | 0 => ((Sail.BitVec.extractLsb v_0 127 64) +++ x)
                | _ => (x +++ (Sail.BitVec.extractLsb v_0 63 0))
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
          else
            (do
              let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
              let v_0 ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
              let r : xmmword := (insert_dword v_0 x sel)
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r))))
      | 66 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (mpsadbw (← (read_simd (vl := 128) xreg)) src_xmm imm))))
      | 68 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (pclmulqdq_lane (← (read_simd (vl := 128) xreg)) src_xmm imm))))
      | 96 =>
        (do
          let src_xmm ← do (decode_xmm_src_u xsrc)
          let la ← do (pcmp_length_reg pfx RAX)
          let lb ← do (pcmp_length_reg pfx RDX)
          let (mask, cf_val, zf_val, sf_val, of_val) ← do
            (pcmpestrm (← (read_simd (vl := 128) xreg)) la src_xmm lb imm)
          writeReg ZMM (vectorUpdate (← readReg ZMM) 0
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) 0) 127 0 mask))
          writeReg CF cf_val
          writeReg ZF zf_val
          writeReg SF sf_val
          writeReg OF of_val
          writeReg AF 0#1
          writeReg PF 0#1)
      | 97 =>
        (do
          let src_xmm ← do (decode_xmm_src_u xsrc)
          let la ← do (pcmp_length_reg pfx RAX)
          let lb ← do (pcmp_length_reg pfx RDX)
          let (idx, cf_val, zf_val, sf_val, of_val) ← do
            (pcmpestri (← (read_simd (vl := 128) xreg)) la src_xmm lb imm)
          (write_gpr (os := 32) RCX idx)
          writeReg CF cf_val
          writeReg ZF zf_val
          writeReg SF sf_val
          writeReg OF of_val
          writeReg AF 0#1
          writeReg PF 0#1)
      | 98 =>
        (do
          let src_xmm ← do (decode_xmm_src_u xsrc)
          let (mask, cf_val, zf_val, sf_val, of_val) ← do
            (pcmpistrm (← (read_simd (vl := 128) xreg)) src_xmm imm)
          writeReg ZMM (vectorUpdate (← readReg ZMM) 0
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) 0) 127 0 mask))
          writeReg CF cf_val
          writeReg ZF zf_val
          writeReg SF sf_val
          writeReg OF of_val
          writeReg AF 0#1
          writeReg PF 0#1)
      | 99 =>
        (do
          let src_xmm ← do (decode_xmm_src_u xsrc)
          let (idx, cf_val, zf_val, sf_val, of_val) ← do
            (pcmpistri (← (read_simd (vl := 128) xreg)) src_xmm imm)
          (write_gpr (os := 32) RCX idx)
          writeReg CF cf_val
          writeReg ZF zf_val
          writeReg SF sf_val
          writeReg OF of_val
          writeReg AF 0#1
          writeReg PF 0#1)
      | 223 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (aeskeygenassist (← (decode_xmm_src xsrc)) imm)))
      | 206 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (avx_gf2p8affineqb (← (read_simd (vl := 128) xreg)) src_xmm imm))))
      | 207 =>
        (do
          let src_xmm ← do (decode_xmm_src xsrc)
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (avx_gf2p8affineinvqb (← (read_simd (vl := 128) xreg)) src_xmm imm))))
      | _ => (raise_UD ()))

