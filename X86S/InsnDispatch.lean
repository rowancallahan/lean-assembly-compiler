import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Mem
import X86S.Interrupts
import X86S.Vm86
import X86S.Operands
import X86S.Branchless
import X86S.Crypto
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.Vmx
import X86S.InsnVmx
import X86S.InsnAlu
import X86S.InsnX87
import X86S.InsnSseFp
import X86S.InsnSseInt
import X86S.InsnBaseline
import X86S.InsnGroups
import X86S.InsnVexDispatch
import X86S.InsnEvexDispatch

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

/-- Type quantifiers: os : Nat, b : Nat, a : Nat, 0 ≤ a ∧ a ≤ 15, 0 ≤ b ∧ b ≤ 15, List.elem
  os [8, 16, 32, 64] -/
def exec_xchg_reg_reg (a : Nat) (b : Nat) (os : Nat) : SailM Unit := do
  let temp ← do (read_gpr (os := os) a)
  (write_gpr (os := (Sail.BitVec.length temp)) a (← (read_gpr (os := os) b)))
  (write_gpr (os := (Sail.BitVec.length temp)) b temp)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_in (port : (BitVec 16)) (os : Nat) : SailM Unit := do
  (note_io_access port
    (if ((os == 64) : Bool)
    then 4
    else (Int.tdiv os 8)))
  match os with
  | 8 => (write_gpr (os := 8) RAX (← (__port_in8 port)))
  | 16 => (write_gpr (os := 16) RAX (← (__port_in16 port)))
  | 32 => (write_gpr (os := 32) RAX (← (__port_in32 port)))
  | _ => (write_gpr (os := 32) RAX (← (__port_in32 port)))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_out (port : (BitVec 16)) (os : Nat) : SailM Unit := do
  (note_io_access port
    (if ((os == 64) : Bool)
    then 4
    else (Int.tdiv os 8)))
  match os with
  | 8 => (pure (__port_out8 port (← (read_gpr (os := 8) RAX))))
  | 16 => (pure (__port_out16 port (← (read_gpr (os := 16) RAX))))
  | 32 => (pure (__port_out32 port (← (read_gpr (os := 32) RAX))))
  | _ => (pure (__port_out32 port (← (read_gpr (os := 32) RAX))))

/-- Type quantifiers: os : Nat, List.elem os [16, 32] -/
def exec_pusha (os : Nat) : SailM Unit := do
  let sas ← do (stack_addr_size ())
  let sp ← do (read_gpr (os := sas) RSP)
  let sp ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 7
    let mut loop_vars := sp
    for i in [loop_i_lower:loop_i_upper:1]i do
      let sp := loop_vars
      loop_vars ← do
        let sp : (BitVec sas) := (BitVec.subInt sp (Int.tdiv os 8))
        (write_mem_linear (n := os) (← (stack_linear (zero_extend (m := 64) sp) (Int.tdiv os 8)))
          (← (read_gpr (os := os) i)))
        (pure sp)
    (pure loop_vars) ) : SailM (BitVec sas) )
  (write_gpr (os := sas) RSP sp)

/-- Type quantifiers: os : Nat, dst : Nat, 0 ≤ dst ∧ dst ≤ 15, List.elem os [16, 32, 64] -/
def exec_pop_reg (dst : Nat) (os : Nat) : SailM Unit := do
  match os with
  | 16 => (write_gpr (os := 16) dst (← (pop (n := 16))))
  | 32 =>
    (write_gpr (os := ((31 -i 0) +i 1)) dst
      (← do
        if (((← readReg cur_mode) == LongMode) : Bool)
        then (pure (Sail.BitVec.extractLsb (← (pop (n := 64))) 31 0))
        else (pop (n := 32))))
  | _ => (write_gpr (os := 64) dst (← (pop (n := 64))))

def undefined_LoopVariant (_ : Unit) : SailM LoopVariant := do
  (internal_pick [LOOP_always, LOOP_e, LOOP_ne])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def LoopVariant_of_num (arg_ : Nat) : LoopVariant :=
  match arg_ with
  | 0 => LOOP_always
  | 1 => LOOP_e
  | _ => LOOP_ne

def num_of_LoopVariant (arg_ : LoopVariant) : Int :=
  match arg_ with
  | .LOOP_always => 0
  | .LOOP_e => 1
  | .LOOP_ne => 2

/-- Type quantifiers: os : Nat, asz : Nat, List.elem asz [16, 32, 64], List.elem os [16, 32, 64] -/
def exec_loop (rel8 : (BitVec 8)) (variant : LoopVariant) (asz : Nat) (os : Nat) : SailM Unit := do
  let count ← do (pure (BitVec.subInt (← (read_gpr (os := asz) RCX)) 1))
  let count_nonzero : Bool := (count != (zeros (n := (Sail.BitVec.length count))))
  let take_branch ← (( do
    match variant with
    | .LOOP_always => (pure count_nonzero)
    | .LOOP_e =>
      (do
        if (count_nonzero : Bool)
        then (pure ((← readReg ZF) == 1#1))
        else (pure false))
    | .LOOP_ne =>
      (do
        if (count_nonzero : Bool)
        then (pure ((← readReg ZF) == 0#1))
        else (pure false)) ) : SailM Bool )
  if (take_branch : Bool)
  then (branch_near (← (relative_target os (sign_extend (m := 64) rel8))))
  else (pure ())
  (write_gpr (os := (Sail.BitVec.length count)) RCX count)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 63 -/
def opcode_to_alu (op : Nat) : ALUOp :=
  let row : Nat := (BitVec.toNatInt (to_bits_truncate (l := 3) (Int.tdiv op 8)))
  match row with
  | 0 => ALU_ADD
  | 1 => ALU_OR
  | 2 => ALU_ADC
  | 3 => ALU_SBB
  | 4 => ALU_AND
  | 5 => ALU_SUB
  | 6 => ALU_XOR
  | _ => ALU_CMP

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 63 -/
def dispatch_alu_opcode (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let alu_op := (opcode_to_alu op)
  let col : Nat := (Int.tmod op 8)
  match col with
  | 0 =>
    (do
      let (reg, dest) ← do (fetch_modrm pfx)
      (check_lock_rm pfx dest (alu_op == ALU_CMP))
      (exec_alu_rm_reg alu_op dest reg 8))
  | 1 =>
    (do
      let os ← do (opsize pfx)
      let (reg, dest) ← do (fetch_modrm pfx)
      (check_lock_rm pfx dest (alu_op == ALU_CMP))
      (exec_alu_rm_reg alu_op dest reg os))
  | 2 =>
    (do
      let (reg, src) ← do (fetch_modrm pfx)
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (exec_alu_reg_rm alu_op reg src 8))
  | 3 =>
    (do
      let os ← do (opsize pfx)
      let (reg, src) ← do (fetch_modrm pfx)
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (exec_alu_reg_rm alu_op reg src os))
  | 4 =>
    (do
      let imm ← (( do (fetch 1) ) : SailM byte )
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (exec_alu_acc_imm alu_op imm 8 pfx))
  | 5 =>
    (do
      let os ← do (opsize pfx)
      let imm ← (( do
        (pure (sign_extend (m := 64)
            (← (fetch
                (if ((os == 16) : Bool)
                then 2
                else 4))))) ) : SailM qword )
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (exec_alu_acc_imm alu_op (Sail.BitVec.extractLsb imm (os -i 1) 0) os pfx))
  | _ => (raise_UD ())

/-- Type quantifiers: asz : Nat, os_in : Nat, List.elem os_in [8, 16, 32, 64], List.elem asz
  [16, 32, 64] -/
def exec_ins (os_in : Nat) (asz : Nat) : SailM Unit := do
  let os : Int :=
    if ((os_in == 64) : Bool)
    then 32
    else os_in
  let port ← (( do (read_gpr (os := 16) RDX) ) : SailM word )
  let off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RDI)))) ) : SailM qword
    )
  let dst : MemRef :=
    { seg := ES
      addr := off }
  (note_io_access port (Int.tdiv os 8))
  let data ← (( do
    match os with
    | 8 => (pure (zero_extend (m := 32) (← (__port_in8 port))))
    | 16 => (pure (zero_extend (m := 32) (← (__port_in16 port))))
    | _ => (__port_in32 port) ) : SailM dword )
  let addr ← do (seg_linear_write dst (Int.tdiv os 8))
  (check_operand_ac addr (to_bits (l := 4) ((Int.tdiv os 8) -i 1)))
  (write_mem_linear (n := (((os -i 1) -i 0) +i 1)) addr (Sail.BitVec.extractLsb data (os -i 1) 0))
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RDI
    (Sail.BitVec.extractLsb (BitVec.addInt off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os_in : Nat, List.elem os_in [8, 16, 32, 64], List.elem asz
  [16, 32, 64] -/
def exec_outs (os_in : Nat) (asz : Nat) (pfx : Prefixes) : SailM Unit := do
  let os : Int :=
    if ((os_in == 64) : Bool)
    then 32
    else os_in
  let port ← (( do (read_gpr (os := 16) RDX) ) : SailM word )
  let off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RSI)))) ) : SailM qword
    )
  let src_seg : segreg_idx :=
    match pfx.seg_override with
    | .some s => s
    | none => DS
  let src : MemRef :=
    { seg := src_seg
      addr := off }
  (note_io_access port (Int.tdiv os 8))
  let addr ← do (seg_linear src (Int.tdiv os 8))
  (check_operand_ac addr (to_bits (l := 4) ((Int.tdiv os 8) -i 1)))
  match os with
  | 8 => (pure (__port_out8 port (← (read_mem_data (n := 8) addr))))
  | 16 => (pure (__port_out16 port (← (read_mem_data (n := 16) addr))))
  | _ => (pure (__port_out32 port (← (read_mem_data (n := 32) addr))))
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RSI
    (Sail.BitVec.extractLsb (BitVec.addInt off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_movs (os : Nat) (asz : Nat) (pfx : Prefixes) : SailM Unit := do
  let src_off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RSI)))) ) : SailM
    qword )
  let dst_off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RDI)))) ) : SailM
    qword )
  let src_seg : segreg_idx :=
    match pfx.seg_override with
    | .some s => s
    | none => DS
  let src : MemRef :=
    { seg := src_seg
      addr := src_off }
  let dst : MemRef :=
    { seg := ES
      addr := dst_off }
  (write_memref_val (os := os) dst (← (read_memref_val (os := os) src)))
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RSI
    (Sail.BitVec.extractLsb (BitVec.addInt src_off step) (asz -i 1) 0))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RDI
    (Sail.BitVec.extractLsb (BitVec.addInt dst_off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_stos (os : Nat) (asz : Nat) : SailM Unit := do
  let off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RDI)))) ) : SailM qword
    )
  let dst : MemRef :=
    { seg := ES
      addr := off }
  (write_memref_val (os := os) dst (← (read_gpr (os := os) RAX)))
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RDI
    (Sail.BitVec.extractLsb (BitVec.addInt off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_lods (os : Nat) (asz : Nat) (pfx : Prefixes) : SailM Unit := do
  let off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RSI)))) ) : SailM qword
    )
  let src_seg : segreg_idx :=
    match pfx.seg_override with
    | .some s => s
    | none => DS
  let src : MemRef :=
    { seg := src_seg
      addr := off }
  (write_gpr (os := os) RAX (← (read_memref_val (os := os) src)))
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RSI
    (Sail.BitVec.extractLsb (BitVec.addInt off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_scas (os : Nat) (asz : Nat) : SailM Unit := do
  let off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RDI)))) ) : SailM qword
    )
  let dst : MemRef :=
    { seg := ES
      addr := off }
  let a ← do (read_gpr (os := os) RAX)
  let b ← do (read_memref_val (os := os) dst)
  (update_flags_sub (a - b) a b)
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RDI
    (Sail.BitVec.extractLsb (BitVec.addInt off step) (asz -i 1) 0))

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_cmps (os : Nat) (asz : Nat) (pfx : Prefixes) : SailM Unit := do
  let src_off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RSI)))) ) : SailM
    qword )
  let dst_off ← (( do (pure (zero_extend (m := 64) (← (read_gpr (os := asz) RDI)))) ) : SailM
    qword )
  let src_seg : segreg_idx :=
    match pfx.seg_override with
    | .some s => s
    | none => DS
  let src : MemRef :=
    { seg := src_seg
      addr := src_off }
  let dst : MemRef :=
    { seg := ES
      addr := dst_off }
  let (a, b) ← do
    if ((((← readReg vendor) == Vendor_AMD) && (pfx.has_rep && ((os == 8) && (← readReg repe_cmpsb_source_first)))) : Bool)
    then
      (do
        let a ← do (read_memref_val (os := os) src)
        (pure (a, (← (read_memref_val (os := os) dst)))))
    else
      (do
        let b ← do (read_memref_val (os := os) dst)
        (pure ((← (read_memref_val (os := os) src)), b)))
  (update_flags_sub (a - b) a b)
  let step ← do (pure ((1 -i (2 *i (BitVec.toNatInt (← readReg DF)))) *i (Int.tdiv os 8)))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RSI
    (Sail.BitVec.extractLsb (BitVec.addInt src_off step) (asz -i 1) 0))
  (write_gpr (os := (((asz -i 1) -i 0) +i 1)) RDI
    (Sail.BitVec.extractLsb (BitVec.addInt dst_off step) (asz -i 1) 0))

def undefined_RepPrefix (_ : Unit) : SailM RepPrefix := do
  (internal_pick [REP_none, REP_rep, REP_repe, REP_repne])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def RepPrefix_of_num (arg_ : Nat) : RepPrefix :=
  match arg_ with
  | 0 => REP_none
  | 1 => REP_rep
  | 2 => REP_repe
  | _ => REP_repne

def num_of_RepPrefix (arg_ : RepPrefix) : Int :=
  match arg_ with
  | .REP_none => 0
  | .REP_rep => 1
  | .REP_repe => 2
  | .REP_repne => 3

def undefined_StringOp (_ : Unit) : SailM StringOp := do
  (internal_pick [STR_movs, STR_stos, STR_lods, STR_cmps, STR_scas, STR_ins, STR_outs])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 6 -/
def StringOp_of_num (arg_ : Nat) : StringOp :=
  match arg_ with
  | 0 => STR_movs
  | 1 => STR_stos
  | 2 => STR_lods
  | 3 => STR_cmps
  | 4 => STR_scas
  | 5 => STR_ins
  | _ => STR_outs

def num_of_StringOp (arg_ : StringOp) : Int :=
  match arg_ with
  | .STR_movs => 0
  | .STR_stos => 1
  | .STR_lods => 2
  | .STR_cmps => 3
  | .STR_scas => 4
  | .STR_ins => 5
  | .STR_outs => 6

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [8, 16, 32, 64], List.elem asz [16, 32, 64] -/
def exec_rep (rep : RepPrefix) (op : StringOp) (os : Nat) (asz : Nat) (pfx : Prefixes) : SailM Unit := SailME.run do
  writeReg rep_keep_flags (((← readReg vendor) == Vendor_AMD) && ((op == STR_cmps) || (op == STR_scas)))
  let clear_high ← do
    (pure (((← readReg vendor) == Vendor_Intel) && (((← readReg cur_mode) == LongMode) && (asz == 32))))
  let port_io := ((op == STR_ins) || (op == STR_outs))
  if ((clear_high && (! port_io)) : Bool)
  then
    (do
      (write_gpr (os := 32) RCX (← (read_gpr (os := 32) RCX)))
      if ((op == STR_movs) : Bool)
      then (write_gpr (os := 32) RSI (← (read_gpr (os := 32) RSI)))
      else (pure ())
      if (((op == STR_movs) || (op == STR_stos)) : Bool)
      then (write_gpr (os := 32) RDI (← (read_gpr (os := 32) RDI)))
      else (pure ()))
  else (pure ())
  let first : Bool := true
  let first ← (( do
    let mut loop_vars := first
    while (← (λ first => do (pure ((← (read_gpr (os := asz) RCX)) != (zeros (n := asz)))))
        loop_vars)
      do
      let first := loop_vars
      loop_vars ← do
        if ((port_io && (! first)) : Bool)
        then
          (check_io_permission (← (read_gpr (os := 16) RDX))
            (if ((os == 64) : Bool)
            then 4
            else (Int.tdiv os 8)))
        else (pure ())
        let first : Bool := false
        match op with
        | .STR_movs => (exec_movs os asz pfx)
        | .STR_stos => (exec_stos os asz)
        | .STR_lods => (exec_lods os asz pfx)
        | .STR_cmps => (exec_cmps os asz pfx)
        | .STR_scas => (exec_scas os asz)
        | .STR_ins => (exec_ins os asz)
        | .STR_outs => (exec_outs os asz pfx)
        (write_gpr (os := asz) RCX (BitVec.subInt (← (read_gpr (os := asz) RCX)) 1))
        if (((rep == REP_repe) && ((← readReg ZF) == 0#1)) : Bool)
        then SailME.throw (() : Unit)
        else
          (do
            if (((rep == REP_repne) && ((← readReg ZF) == 1#1)) : Bool)
            then SailME.throw (() : Unit)
            else
              (do
                let group_continues ← (( do (undefined_bool ()) ) : SailME Unit Bool )
                let mtf ← (( do
                  (pure ((← readReg in_vmx_non_root) && ((BitVec.access
                          (← readReg vmcs).primary_proc_controls 27) == 1#1))) ) : SailME Unit
                  Bool )
                if ((((((← readReg pending_dbp) != 0x0#4) && (! group_continues)) || (((← readReg TF) == 1#1) || mtf)) && ((← (read_gpr
                           (os := asz) RCX)) != (zeros (n := asz)))) : Bool)
                then
                  SailME.throw (← do
                      writeReg next_rip (some (← readReg insn_start))
                      writeReg rep_trap_rf true)
                else (pure ())))
        (pure first)
    (pure loop_vars) ) : SailME Unit Bool )
  if ((clear_high && port_io) : Bool)
  then (write_gpr (os := 32) RCX (← (read_gpr (os := 32) RCX)))
  else (pure ())

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def defer_lock_2byte (op : Nat) : SailM Bool := do
  match op with
  | 0 => (pure true)
  | 2 => (pure true)
  | 3 => (pure true)
  | 32 => (altmovcr8_enabled ())
  | 34 => (altmovcr8_enabled ())
  | 171 => (pure true)
  | 176 => (pure true)
  | 177 => (pure true)
  | 179 => (pure true)
  | 184 => (pure true)
  | 186 => (pure true)
  | 187 => (pure true)
  | 188 => (pure true)
  | 189 => (pure true)
  | 192 => (pure true)
  | 193 => (pure true)
  | 199 => (pure true)
  | _ => (pure false)

def undefined_RMForms (_ : Unit) : SailM RMForms := do
  (internal_pick [RMF_None, RMF_Reg, RMF_Mem, RMF_Any])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def RMForms_of_num (arg_ : Nat) : RMForms :=
  match arg_ with
  | 0 => RMF_None
  | 1 => RMF_Reg
  | 2 => RMF_Mem
  | _ => RMF_Any

def num_of_RMForms (arg_ : RMForms) : Int :=
  match arg_ with
  | .RMF_None => 0
  | .RMF_Reg => 1
  | .RMF_Mem => 2
  | .RMF_Any => 3

def rm_forms (mp : MandatoryPrefix) (np : RMForms) (p66 : RMForms) (f3 : RMForms) (f2 : RMForms) : RMForms :=
  match mp with
  | .MP_NONE => np
  | .MP_66 => p66
  | .MP_F3 => f3
  | .MP_F2 => f2

/-- Type quantifiers: k_ex1350613_ : Bool -/
def with_feature (present : Bool) (forms : RMForms) : RMForms :=
  if (present : Bool)
  then forms
  else RMF_None

/-- Type quantifiers: reg : Nat, op : Nat, 0 ≤ op ∧ op ≤ 255, 0 ≤ reg ∧ reg ≤ 7 -/
def simd_0f_forms (op : Nat) (mp : MandatoryPrefix) (reg : Nat) : SailM RMForms := do
  match op with
  | op =>
    (do
      if (((op == 16) || (op == 17)) : Bool)
      then (pure (rm_forms mp RMF_Any RMF_Any RMF_Any RMF_Any))
      else
        (do
          match op with
          | 18 =>
            (pure (rm_forms mp RMF_Any RMF_Mem (with_feature (← readReg has_sse3) RMF_Any)
                (with_feature (← readReg has_sse3) RMF_Any)))
          | 19 => (pure (rm_forms mp RMF_Mem RMF_Mem RMF_None RMF_None))
          | op =>
            (do
              if (((op == 20) || (op == 21)) : Bool)
              then (pure (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None))
              else
                (do
                  match op with
                  | 22 =>
                    (pure (rm_forms mp RMF_Any RMF_Mem (with_feature (← readReg has_sse3) RMF_Any)
                        RMF_None))
                  | 23 => (pure (rm_forms mp RMF_Mem RMF_Mem RMF_None RMF_None))
                  | op =>
                    (do
                      if (((op == 40) || (op == 41)) : Bool)
                      then (pure (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None))
                      else
                        (do
                          match op with
                          | 42 => (pure (rm_forms mp RMF_Any RMF_Any RMF_Any RMF_Any))
                          | 43 =>
                            (pure (rm_forms mp RMF_Mem RMF_Mem
                                (with_feature (← readReg has_sse4a) RMF_Mem)
                                (with_feature (← readReg has_sse4a) RMF_Mem)))
                          | op =>
                            (do
                              if (((op == 44) || (op == 45)) : Bool)
                              then (pure (rm_forms mp RMF_Any RMF_Any RMF_Any RMF_Any))
                              else
                                (do
                                  if (((op == 46) || (op == 47)) : Bool)
                                  then (pure (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None))
                                  else
                                    (do
                                      match op with
                                      | 80 => (pure (rm_forms mp RMF_Reg RMF_Reg RMF_None RMF_None))
                                      | 81 => (pure (rm_forms mp RMF_Any RMF_Any RMF_Any RMF_Any))
                                      | op =>
                                        (do
                                          if (((op == 82) || (op == 83)) : Bool)
                                          then do
                                            (pure (rm_forms mp RMF_Any RMF_None RMF_Any RMF_None))
                                          else
                                            (do
                                              if (((84 ≤b op) && (op ≤b 87)) : Bool)
                                              then do
                                                (pure (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None))
                                              else
                                                (do
                                                  if (((88 ≤b op) && (op ≤b 90)) : Bool)
                                                  then do
                                                    (pure (rm_forms mp RMF_Any RMF_Any RMF_Any
                                                        RMF_Any))
                                                  else
                                                    (do
                                                      match op with
                                                      | 91 =>
                                                        (pure (rm_forms mp RMF_Any RMF_Any RMF_Any
                                                            RMF_None))
                                                      | op =>
                                                        (do
                                                          if (((92 ≤b op) && (op ≤b 95)) : Bool)
                                                          then do
                                                            (pure (rm_forms mp RMF_Any RMF_Any
                                                                RMF_Any RMF_Any))
                                                          else
                                                            (do
                                                              if (((96 ≤b op) && (op ≤b 107)) : Bool)
                                                              then do
                                                                (pure (rm_forms mp RMF_Any RMF_Any
                                                                    RMF_None RMF_None))
                                                              else
                                                                (do
                                                                  if (((op == 108) || (op == 109)) : Bool)
                                                                  then do
                                                                    (pure (rm_forms mp RMF_None
                                                                        RMF_Any RMF_None RMF_None))
                                                                  else
                                                                    (do
                                                                      match op with
                                                                      | 110 =>
                                                                        (pure (rm_forms mp RMF_Any
                                                                            RMF_Any RMF_None
                                                                            RMF_None))
                                                                      | 111 =>
                                                                        (pure (rm_forms mp RMF_Any
                                                                            RMF_Any RMF_Any RMF_None))
                                                                      | 112 =>
                                                                        (pure (rm_forms mp RMF_Any
                                                                            RMF_Any RMF_Any RMF_Any))
                                                                      | op =>
                                                                        (do
                                                                          if (((op == 113) || (op == 114)) : Bool)
                                                                          then
                                                                            (if (((reg == 2) || ((reg == 4) || (reg == 6))) : Bool)
                                                                            then do
                                                                              (pure (rm_forms mp
                                                                                  RMF_Reg RMF_Reg
                                                                                  RMF_None RMF_None))
                                                                            else (pure RMF_None))
                                                                          else
                                                                            (do
                                                                              match op with
                                                                              | 115 =>
                                                                                (if (((reg == 2) || (reg == 6)) : Bool)
                                                                                then do
                                                                                  (pure (rm_forms mp
                                                                                      RMF_Reg
                                                                                      RMF_Reg
                                                                                      RMF_None
                                                                                      RMF_None))
                                                                                else
                                                                                  (if (((reg == 3) || (reg == 7)) : Bool)
                                                                                  then do
                                                                                    (pure (rm_forms
                                                                                        mp RMF_None
                                                                                        RMF_Reg
                                                                                        RMF_None
                                                                                        RMF_None))
                                                                                  else do
                                                                                    (pure RMF_None)))
                                                                              | op =>
                                                                                (do
                                                                                  if (((116 ≤b op) && (op ≤b 118)) : Bool)
                                                                                  then do
                                                                                    (pure (rm_forms
                                                                                        mp RMF_Any
                                                                                        RMF_Any
                                                                                        RMF_None
                                                                                        RMF_None))
                                                                                  else
                                                                                    (do
                                                                                      if (((op == 124) || (op == 125)) : Bool)
                                                                                      then do
                                                                                        (pure (with_feature
                                                                                            (← readReg has_sse3)
                                                                                            (rm_forms
                                                                                              mp
                                                                                              RMF_None
                                                                                              RMF_Any
                                                                                              RMF_None
                                                                                              RMF_Any)))
                                                                                      else
                                                                                        (do
                                                                                          match op with
                                                                                          | 126 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_None))
                                                                                          | 127 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_None))
                                                                                          | 194 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_Any))
                                                                                          | 196 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_None
                                                                                                RMF_None))
                                                                                          | 197 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Reg
                                                                                                RMF_Reg
                                                                                                RMF_None
                                                                                                RMF_None))
                                                                                          | 198 =>
                                                                                            (pure (rm_forms
                                                                                                mp
                                                                                                RMF_Any
                                                                                                RMF_Any
                                                                                                RMF_None
                                                                                                RMF_None))
                                                                                          | 208 =>
                                                                                            (pure (with_feature
                                                                                                (← readReg has_sse3)
                                                                                                (rm_forms
                                                                                                  mp
                                                                                                  RMF_None
                                                                                                  RMF_Any
                                                                                                  RMF_None
                                                                                                  RMF_Any)))
                                                                                          | op =>
                                                                                            (do
                                                                                              if (((209 ≤b op) && (op ≤b 213)) : Bool)
                                                                                              then do
                                                                                                (pure (rm_forms
                                                                                                    mp
                                                                                                    RMF_Any
                                                                                                    RMF_Any
                                                                                                    RMF_None
                                                                                                    RMF_None))
                                                                                              else
                                                                                                (do
                                                                                                  match op with
                                                                                                  | 214 =>
                                                                                                    (pure (rm_forms
                                                                                                        mp
                                                                                                        RMF_None
                                                                                                        RMF_Any
                                                                                                        RMF_Reg
                                                                                                        RMF_Reg))
                                                                                                  | 215 =>
                                                                                                    (pure (rm_forms
                                                                                                        mp
                                                                                                        RMF_Reg
                                                                                                        RMF_Reg
                                                                                                        RMF_None
                                                                                                        RMF_None))
                                                                                                  | op =>
                                                                                                    (do
                                                                                                      if (((216 ≤b op) && (op ≤b 229)) : Bool)
                                                                                                      then do
                                                                                                        (pure (rm_forms
                                                                                                            mp
                                                                                                            RMF_Any
                                                                                                            RMF_Any
                                                                                                            RMF_None
                                                                                                            RMF_None))
                                                                                                      else
                                                                                                        (do
                                                                                                          match op with
                                                                                                          | 230 =>
                                                                                                            (pure (rm_forms
                                                                                                                mp
                                                                                                                RMF_None
                                                                                                                RMF_Any
                                                                                                                RMF_Any
                                                                                                                RMF_Any))
                                                                                                          | 231 =>
                                                                                                            (pure (rm_forms
                                                                                                                mp
                                                                                                                RMF_Mem
                                                                                                                RMF_Mem
                                                                                                                RMF_None
                                                                                                                RMF_None))
                                                                                                          | op =>
                                                                                                            (do
                                                                                                              if (((232 ≤b op) && (op ≤b 239)) : Bool)
                                                                                                              then do
                                                                                                                (pure (rm_forms
                                                                                                                    mp
                                                                                                                    RMF_Any
                                                                                                                    RMF_Any
                                                                                                                    RMF_None
                                                                                                                    RMF_None))
                                                                                                              else
                                                                                                                (do
                                                                                                                  match op with
                                                                                                                  | 240 =>
                                                                                                                    (pure (with_feature
                                                                                                                        (← readReg has_sse3)
                                                                                                                        (rm_forms
                                                                                                                          mp
                                                                                                                          RMF_None
                                                                                                                          RMF_None
                                                                                                                          RMF_None
                                                                                                                          RMF_Mem)))
                                                                                                                  | op =>
                                                                                                                    (if (((241 ≤b op) && (op ≤b 246)) : Bool)
                                                                                                                    then do
                                                                                                                      (pure (rm_forms
                                                                                                                          mp
                                                                                                                          RMF_Any
                                                                                                                          RMF_Any
                                                                                                                          RMF_None
                                                                                                                          RMF_None))
                                                                                                                    else
                                                                                                                      (match op with
                                                                                                                      | 247 =>
                                                                                                                        (pure (rm_forms
                                                                                                                            mp
                                                                                                                            RMF_Reg
                                                                                                                            RMF_Reg
                                                                                                                            RMF_None
                                                                                                                            RMF_None))
                                                                                                                      | op =>
                                                                                                                        (if (((248 ≤b op) && (op ≤b 254)) : Bool)
                                                                                                                        then do
                                                                                                                          (pure (rm_forms
                                                                                                                              mp
                                                                                                                              RMF_Any
                                                                                                                              RMF_Any
                                                                                                                              RMF_None
                                                                                                                              RMF_None))
                                                                                                                        else do
                                                                                                                          (pure RMF_None))))))))))))))))))))))))))))))))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def simd_0f38_forms (op : Nat) (mp : MandatoryPrefix) : SailM RMForms := do
  let p66 : RMForms := (rm_forms mp RMF_None RMF_Any RMF_None RMF_None)
  match op with
  | op =>
    (do
      if (((op ≤b 11) || ((28 ≤b op) && (op ≤b 30))) : Bool)
      then do
        (pure (with_feature (← readReg has_ssse3) (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None)))
      else
        (do
          if (((op == 16) || ((op == 20) || ((op == 21) || ((op == 23) || (((32 ≤b op) && (op ≤b 37)) || ((op == 40) || ((op == 41) || ((op == 43) || (((48 ≤b op) && (op ≤b 53)) || ((56 ≤b op) && (op ≤b 65))))))))))) : Bool)
          then (pure (with_feature (← readReg has_sse4_1) p66))
          else
            (do
              match op with
              | 42 =>
                (pure (with_feature (← readReg has_sse4_1)
                    (rm_forms mp RMF_None RMF_Mem RMF_None RMF_None)))
              | 55 => (pure (with_feature (← readReg has_sse4_2) p66))
              | op =>
                (do
                  if (((200 ≤b op) && (op ≤b 205)) : Bool)
                  then do
                    (pure (with_feature (← readReg has_sha)
                        (rm_forms mp RMF_Any RMF_None RMF_None RMF_None)))
                  else
                    (do
                      match op with
                      | 207 => (pure (with_feature (← readReg has_gfni) p66))
                      | op =>
                        (do
                          if (((219 ≤b op) && (op ≤b 223)) : Bool)
                          then (pure (with_feature (← readReg has_aesni) p66))
                          else (pure RMF_None)))))))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def simd_0f3a_forms (op : Nat) (mp : MandatoryPrefix) : SailM RMForms := do
  let p66 : RMForms := (rm_forms mp RMF_None RMF_Any RMF_None RMF_None)
  match op with
  | op =>
    (do
      if (((8 ≤b op) && (op ≤b 14)) : Bool)
      then (pure (with_feature (← readReg has_sse4_1) p66))
      else
        (do
          match op with
          | 15 =>
            (pure (with_feature (← readReg has_ssse3)
                (rm_forms mp RMF_Any RMF_Any RMF_None RMF_None)))
          | op =>
            (do
              if ((((20 ≤b op) && (op ≤b 23)) || (((32 ≤b op) && (op ≤b 34)) || ((64 ≤b op) && (op ≤b 66)))) : Bool)
              then (pure (with_feature (← readReg has_sse4_1) p66))
              else
                (do
                  match op with
                  | 68 => (pure (with_feature (← readReg has_pclmulqdq) p66))
                  | op =>
                    (do
                      if (((96 ≤b op) && (op ≤b 99)) : Bool)
                      then (pure (with_feature (← readReg has_sse4_2) p66))
                      else
                        (do
                          match op with
                          | 204 =>
                            (pure (with_feature (← readReg has_sha)
                                (rm_forms mp RMF_Any RMF_None RMF_None RMF_None)))
                          | op =>
                            (do
                              if (((op == 206) || (op == 207)) : Bool)
                              then (pure (with_feature (← readReg has_gfni) p66))
                              else
                                (do
                                  match op with
                                  | 223 => (pure (with_feature (← readReg has_aesni) p66))
                                  | _ => (pure RMF_None)))))))))

/-- Type quantifiers: k_ex1350618_ : Bool -/
def reject_legacy_escape (pfx : Prefixes) (has_imm8 : Bool) : SailM Unit := do
  let _ ← do (fetch_modrm_raw pfx)
  if (has_imm8 : Bool)
  then
    (do
      let _ ← do (fetch 1)
      (pure ()))
  else (pure ())
  (raise_UD ())

/-- Type quantifiers: op : Nat, map : Nat, 1 ≤ map ∧ map ≤ 3, 0 ≤ op ∧ op ≤ 255 -/
def check_legacy_simd (map : Nat) (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (peek_modrm ())
  let is_reg : Bool := ((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2)
  let mp := (get_mandatory_prefix pfx)
  let forms ← (( do
    match map with
    | 1 => (simd_0f_forms op mp (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3)))
    | 2 => (simd_0f38_forms op mp)
    | _ => (simd_0f3a_forms op mp) ) : SailM RMForms )
  match forms with
  | .RMF_None =>
    (do
      if ((map == 1) : Bool)
      then (raise_UD ())
      else (reject_legacy_escape pfx (map == 3)))
  | .RMF_Reg =>
    (do
      if ((! is_reg) : Bool)
      then (raise_UD ())
      else (pure ()))
  | .RMF_Mem =>
    (do
      if (is_reg : Bool)
      then (raise_UD ())
      else (pure ()))
  | .RMF_Any => (pure ())
  let mmx_only : Bool :=
    ((mp == MP_NONE) && (match map with
      | 1 => (((96 ≤b op) && (op ≤b 127)) || ((op == 196) || ((op == 197) || (op ≥b 209))))
      | 2 => ((op ≤b 11) || ((28 ≤b op) && (op ≤b 30)))
      | _ => (op == 15) : Bool))
  if (mmx_only : Bool)
  then (check_cr0_sse ())
  else (check_legacy_sse ())
  if ((map == 1) : Bool)
  then
    (do
      match op with
      | 42 =>
        (do
          if ((is_reg && ((mp == MP_NONE) || (mp == MP_66))) : Bool)
          then (check_pending_x87 ())
          else (pure ()))
      | op =>
        (do
          if (((op == 44) || (op == 45)) : Bool)
          then
            (do
              if (((mp == MP_NONE) || (mp == MP_66)) : Bool)
              then (check_pending_x87 ())
              else (pure ()))
          else
            (do
              match op with
              | 214 =>
                (do
                  if (((mp == MP_F2) || (mp == MP_F3)) : Bool)
                  then (check_pending_x87 ())
                  else (pure ()))
              | _ => (pure ()))))
  else (pure ())

def decode_sha_src (src : XRM) : SailM (BitVec 128) := do
  if (((← readReg vendor) == Vendor_AMD) : Bool)
  then (decode_xmm_src_u src)
  else (decode_xmm_src src)

def dispatch_opcode_2byte (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  if (((op == 255) || (op == 185)) : Bool)
  then
    (do
      if (((← readReg vendor) == Vendor_Intel) : Bool)
      then
        (do
          let _ ← do (fetch_modrm pfx)
          (pure ()))
      else (pure ())
      (raise_UD ()))
  else (pure ())
  if ((pfx.has_lock && (! (← (defer_lock_2byte op)))) : Bool)
  then
    (do
      if (((op == 56) || (op == 58)) : Bool)
      then
        (do
          let _ ← do (fetch 1)
          (reject_legacy_escape pfx (op == 58)))
      else (pure ())
      if (((op == 1) || ((op == 13) || ((24 ≤b op) && (op ≤b 31)))) : Bool)
      then
        (do
          let _ ← do (fetch_modrm_raw pfx)
          (pure ()))
      else (pure ())
      (raise_UD ()))
  else (pure ())
  match op with
  | 56 =>
    (do
      let opcode3 ← do (fetch 1)
      let op3 : Nat := (BitVec.toNatInt opcode3)
      if ((op3 == 245) : Bool)
      then (reject_legacy_escape pfx false)
      else
        (do
          if ((op3 == 246) : Bool)
          then
            (do
              let (reg, src) ← do (fetch_modrm pfx)
              let mp := (get_mandatory_prefix pfx)
              if (((! (← readReg has_adx)) || ((bne mp MP_66) && (bne mp MP_F3))) : Bool)
              then (raise_UD ())
              else (pure ())
              let os : Int :=
                if (pfx.rex_w : Bool)
                then 64
                else 32
              let a ← do (read_gpr_ref (os := os) reg)
              let b ← do (read_rm_val (os := os) src)
              let carry ← do
                if ((mp == MP_66) : Bool)
                then readReg CF
                else readReg OF
              let sum := (((0#1 +++ a) + (0#1 +++ b)) + (zero_extend (m := (1 +i os)) carry))
              if ((mp == MP_66) : Bool)
              then writeReg CF (BitVec.access sum os)
              else writeReg OF (BitVec.access sum os)
              (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                (Sail.BitVec.extractLsb sum (os -i 1) 0)))
          else
            (do
              if (((op3 == 128) && ((get_mandatory_prefix pfx) == MP_66)) : Bool)
              then (exec_invept pfx)
              else
                (do
                  if (((op3 == 129) && ((get_mandatory_prefix pfx) == MP_66)) : Bool)
                  then (exec_invvpid pfx)
                  else
                    (do
                      if (((op3 == 130) && ((get_mandatory_prefix pfx) == MP_66)) : Bool)
                      then
                        (do
                          if ((! (← readReg has_invpcid)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (((← readReg in_vmx_non_root) && (((BitVec.access
                                     (← readReg vmcs).primary_proc_controls 31) == 0#1) || ((BitVec.access
                                     (← readReg vmcs).secondary_proc_controls 12) == 0#1))) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let modrm ← do (fetch 1)
                          if (((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (((← readReg in_vmx_non_root) && ((BitVec.access
                                   (← readReg vmcs).primary_proc_controls 9) == 1#1)) : Bool)
                          then (vmx_exit_descriptor VMEXIT_INVPCID modrm pfx)
                          else (pure ())
                          let reg := (modrm_reg modrm pfx)
                          let m ← (( do
                            match (← (modrm_rm modrm pfx)) with
                            | .RM_mem m => (pure m)
                            | .RM_reg _ => (raise_UD ()) ) : SailM MemRef )
                          if (((← readReg cur_cpl) != 0) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          let inv_type ← (( do
                            if (((← readReg cur_mode) == LongMode) : Bool)
                            then (read_gpr_ref (os := 64) reg)
                            else (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 32) reg))))
                            ) : SailM qword )
                          if (((BitVec.toNatInt inv_type) >b 3) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          let desc ← (( do (read_mem_ref (n := 128) m) ) : SailM xmmword )
                          let reserved : (BitVec 52) := (Sail.BitVec.extractLsb desc 63 12)
                          let pcid : (BitVec 12) := (Sail.BitVec.extractLsb desc 11 0)
                          let top17 ← (( do
                            if ((← readReg has_la57) : Bool)
                            then do
                              (pure (sign_extend (m := 17) (Sail.BitVec.extractLsb desc 127 120)))
                            else (pure (Sail.BitVec.extractLsb desc 127 111)) ) : SailM (BitVec 17)
                            )
                          let is_type_01 : (BitVec 1) :=
                            (Complement.complement (BitVec.access inv_type 1))
                          let is_type_0 : (BitVec 1) :=
                            (Complement.complement
                              ((BitVec.access inv_type 1) ||| (BitVec.access inv_type 0)))
                          let bad_reserved : (BitVec 1) :=
                            (Complement.complement
                              (BitVec.access (BitVec.subInt (0#1 +++ reserved) 1) 52))
                          let bad_pcid ← (( do
                            (pure ((Complement.complement
                                  (BitVec.access (BitVec.subInt (0#1 +++ pcid) 1) 12)) &&& (Complement.complement
                                  (BitVec.access (← readReg CR4) 17)))) ) : SailM (BitVec 1) )
                          let diff : (BitVec 17) :=
                            (top17 ^^^ (sign_extend (m := 17) (BitVec.access top17 16)))
                          let non_canonical : (BitVec 1) :=
                            (Complement.complement
                              (BitVec.access (BitVec.subInt (0#1 +++ diff) 1) 17))
                          let fault : (BitVec 1) :=
                            (bad_reserved ||| ((is_type_01 &&& bad_pcid) ||| (is_type_0 &&& non_canonical)))
                          if ((fault == 1#1) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          let sel ← do
                            (pure { (← (ptc_sel_linear ())) with sel_globals := (inv_type != 0x0000000000000002#64) })
                          match (Sail.BitVec.extractLsb inv_type 1 0) with
                          | 0b00 =>
                            (ptc_invalidate
                              { sel with sel_pcid := (some pcid), sel_addr := (some (Sail.BitVec.extractLsb desc 127 64)) })
                          | 0b01 => (ptc_invalidate { sel with sel_pcid := (some pcid) })
                          | _ => (ptc_invalidate sel)
                          (pure (__tlb_flush ())))
                      else
                        (do
                          if (((op3 == 240) || (op3 == 241)) : Bool)
                          then
                            (do
                              let mp := (get_mandatory_prefix pfx)
                              let (reg, rm) ← do (fetch_modrm pfx)
                              if ((mp == MP_F2) : Bool)
                              then
                                (do
                                  if ((! (← readReg has_sse4_2)) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let os ← do
                                    if ((op3 == 240) : Bool)
                                    then (pure 8)
                                    else (opsize pfx)
                                  let src_val ← do (read_rm_val (os := os) rm)
                                  let result ← (( do
                                    (pure (crc32c (n := (Int.ediv (Sail.BitVec.length src_val) 8))
                                        (← (read_gpr_ref (os := 32) reg)) src_val)) ) : SailM
                                    (BitVec 32) )
                                  if (pfx.rex_w : Bool)
                                  then (write_gpr_ref (os := 64) reg (zero_extend (m := 64) result))
                                  else (write_gpr_ref (os := 32) reg result))
                              else
                                (do
                                  if ((mp == MP_F3) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  if ((! (← readReg has_movbe)) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let os ← do (opsize pfx)
                                  match rm with
                                  | .RM_reg _ => (raise_UD ())
                                  | .RM_mem m =>
                                    (do
                                      if ((op3 == 240) : Bool)
                                      then
                                        (write_gpr_ref (os := os) reg
                                          (bswap (← (read_mov_mem (n := os) m))))
                                      else
                                        (write_mov_mem (n := os) m
                                          (bswap (← (read_gpr_ref (os := os) reg)))))))
                          else
                            (do
                              if (((op3 == 249) && ((get_mandatory_prefix pfx) == MP_NONE)) : Bool)
                              then
                                (do
                                  let (reg, dest) ← do (fetch_modrm pfx)
                                  if ((! (← readReg has_movdiri)) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let os :=
                                    if (pfx.rex_w : Bool)
                                    then 64
                                    else 32
                                  (write_mem_rm (n := os) dest (← (read_gpr_ref (os := os) reg))))
                              else
                                (do
                                  if (((op3 == 248) && ((get_mandatory_prefix pfx) == MP_66)) : Bool)
                                  then (exec_movdir64b pfx)
                                  else
                                    (do
                                      if (((op3 == 248) && (((get_mandatory_prefix pfx) == MP_F2) || ((get_mandatory_prefix
                                                 pfx) == MP_F3))) : Bool)
                                      then (exec_enqcmd pfx ((get_mandatory_prefix pfx) == MP_F3))
                                      else
                                        (do
                                          (check_legacy_simd 2 op3 pfx)
                                          match op3 with
                                          | op3 =>
                                            (do
                                              if (((op3 == 20) || (op3 == 21)) : Bool)
                                              then (dispatch_3byte_38_sse_fp opcode3 pfx)
                                              else
                                                (do
                                                  if (((200 ≤b op3) && (op3 ≤b 205)) : Bool)
                                                  then
                                                    (do
                                                      let modrm ← do (fetch 1)
                                                      let xreg := (modrm_xreg modrm pfx)
                                                      let src ← do (modrm_xrm modrm pfx)
                                                      let src_xmm ← (( do (decode_sha_src src) ) :
                                                        SailM xmmword )
                                                      match op3 with
                                                      | 200 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha1nexte
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm)))
                                                      | 201 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha1msg1
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm)))
                                                      | 202 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha1msg2
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm)))
                                                      | 203 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha256rnds2
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm
                                                              (← (read_simd (vl := 128) 0)))))
                                                      | 204 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha256msg1
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm)))
                                                      | 205 =>
                                                        writeReg ZMM (vectorUpdate (← readReg ZMM)
                                                          xreg
                                                          (Sail.BitVec.updateSubrange
                                                            (GetElem?.getElem! (← readReg ZMM)
                                                              xreg) 127 0
                                                            (sha256msg2
                                                              (← (read_simd (vl := 128) xreg))
                                                              src_xmm)))
                                                      | _ => (raise_UD ()))
                                                  else (dispatch_3byte_38_sse_int opcode3 pfx)))))))))))))
  | 58 =>
    (do
      let opcode3 ← do (fetch 1)
      let op3 : Nat := (BitVec.toNatInt opcode3)
      (check_legacy_simd 3 op3 pfx)
      match op3 with
      | op3 =>
        (do
          if ((((8 ≤b op3) && (op3 ≤b 13)) || ((op3 == 21) || ((op3 == 23) || ((op3 == 33) || ((op3 == 64) || (op3 == 65)))))) : Bool)
          then (dispatch_3byte_3a_sse_fp opcode3 pfx)
          else
            (do
              match op3 with
              | 204 =>
                (do
                  let modrm ← do (fetch 1)
                  let xreg := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  let imm ← (( do (fetch 1) ) : SailM byte )
                  let src_xmm ← (( do (decode_sha_src src) ) : SailM xmmword )
                  writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                    (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                      (sha1rnds4 (← (read_simd (vl := 128) xreg)) src_xmm imm))))
              | _ => (dispatch_3byte_3a_sse_int opcode3 pfx))))
  | op =>
    (do
      if ((((16 ≤b op) && (op ≤b 23)) || (((40 ≤b op) && (op ≤b 47)) || (((80 ≤b op) && (op ≤b 95)) || ((op == 124) || ((op == 125) || ((op == 194) || ((op == 198) || ((op == 208) || ((op == 214) || (op == 230)))))))))) : Bool)
      then
        (do
          (check_legacy_simd 1 op pfx)
          (dispatch_2byte_sse_fp op pfx))
      else
        (do
          if ((((96 ≤b op) && (op ≤b 118)) || ((op == 126) || ((op == 127) || ((op == 196) || ((op == 197) || (((209 ≤b op) && (op ≤b 213)) || (((215 ≤b op) && (op ≤b 229)) || ((231 ≤b op) && (op ≤b 254))))))))) : Bool)
          then
            (do
              (check_legacy_simd 1 op pfx)
              (dispatch_2byte_sse_int op pfx))
          else (dispatch_2byte_gpr op pfx)))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def defer_lock_1byte (op : Nat) : Bool :=
  match op with
  | 15 => true
  | op =>
    (if (((op ≤b 63) && ((Int.tmod op 8) ≤b 5)) : Bool)
    then true
    else
      (if (((128 ≤b op) && (op ≤b 135)) : Bool)
      then true
      else
        (match op with
        | 143 => true
        | 168 => true
        | 169 => true
        | 196 => true
        | op =>
          (if (((198 ≤b op) && (op ≤b 199)) : Bool)
          then true
          else
            (if (((246 ≤b op) && (op ≤b 247)) : Bool)
            then true
            else
              (if (((254 ≤b op) && (op ≤b 255)) : Bool)
              then true
              else false))))))

/-- Type quantifiers: k_ex1350624_ : Bool, old_cpl : Nat, os : Nat, List.elem os [16, 32, 64], 0 ≤
  old_cpl ∧ old_cpl ≤ 3 -/
def restore_iret_flags (os : Nat) (image : (BitVec 64)) (old_cpl : Nat) (protected_return : Bool) : SailM Unit := do
  let flags : qword := image
  let flags ← (( do
    if (protected_return : Bool)
    then
      (do
        let flags ← (( do
          if ((old_cpl >b (BitVec.toNatInt (← readReg IOPL))) : Bool)
          then
            (do
              (pure (BitVec.update flags 9 (← readReg IF_flag))))
          else (pure flags) ) : SailM (BitVec 64) )
        if ((old_cpl != 0) : Bool)
        then
          (do
            (pure (Sail.BitVec.updateSubrange flags 13 12 (← readReg IOPL))))
        else (pure flags))
    else (pure flags) ) : SailM (BitVec 64) )
  if ((os == 16) : Bool)
  then
    (write_rflags
      (((← (read_rflags ())) &&& 0xFFFFFFFFFFFF0000#64) ||| (zero_extend (m := 64)
          (Sail.BitVec.extractLsb flags 15 0))))
  else
    (do
      (write_rflags flags)
      writeReg RF (BitVec.access flags 16)
      if ((protected_return && (old_cpl == 0)) : Bool)
      then
        (do
          writeReg VIF (BitVec.access flags 19)
          writeReg VIP (BitVec.access flags 20))
      else (pure ()))

/-- Type quantifiers: rpl : Nat, 0 ≤ rpl ∧ rpl ≤ 3 -/
def clear_outer_data_segments (rpl : Nat) : SailM Unit := do
  let loop_seg_lower := 0
  let loop_seg_upper := 5
  let mut loop_vars := ()
  for seg in [loop_seg_lower:loop_seg_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      if (((seg != CS) && (seg != SS)) : Bool)
      then
        (do
          let desc ← do (pure (GetElem?.getElem! (← readReg SegCache) seg))
          if ((((Sail.BitVec.extractLsb (← (read_segreg seg)) 15 2) == (zeros
                   (n := ((15 -i 2) +i 1)))) || (((desc.seg_dpl <b rpl) && (((BitVec.access
                       desc.seg_type 3) == 0#1) || ((BitVec.access desc.seg_type 2) == 0#1))) : Bool)) : Bool)
          then
            (do
              let keep_cache ← do (pure (bool_to_bit ((← readReg vendor) == Vendor_AMD)))
              let keep_base ← do
                (pure (keep_cache ||| ((BitVec.access (← readReg EFER) 10) &&& (bool_to_bit
                        ((seg == FS) || (seg == GS))))))
              let limit : dword := (desc.seg_limit &&& (sign_extend (m := 32) keep_cache))
              let base : qword := (desc.seg_base &&& (sign_extend (m := 64) keep_base))
              (write_segreg seg 0x0000#16)
              writeReg SegCache (vectorUpdate (← readReg SegCache) seg
                { (default_seg_desc_cache ()) with seg_present := 0#1, seg_limit := limit, seg_base := base }))
          else (pure ()))
      else (pure ())
  (pure loop_vars)

def validate_return_cs (cs : (BitVec 16)) : SailM SegDescCache := do
  if (((Sail.BitVec.extractLsb cs 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let code ← do (read_descriptor cs)
  let rpl : cpl_t := (BitVec.toNatInt (Sail.BitVec.extractLsb cs 1 0))
  let err := (selector_error_code cs)
  if (((code.seg_s == 0#1) || (((BitVec.access code.seg_type 3) == 0#1) || (← do
           (pure (rpl <b (← readReg cur_cpl)))))) : Bool)
  then sailThrow ((Fault (EXN_GP, err)))
  else (pure ())
  if (((((BitVec.access code.seg_type 2) == 1#1) && ((code.seg_dpl >b rpl) : Bool)) || (((BitVec.access
             code.seg_type 2) == 0#1) && ((code.seg_dpl != rpl) : Bool))) : Bool)
  then sailThrow ((Fault (EXN_GP, err)))
  else (pure ())
  if ((((BitVec.access (← readReg EFER) 10) == 1#1) && ((code.seg_l == 1#1) && (code.seg_db == 1#1))) : Bool)
  then (raise_GP err)
  else (pure ())
  if ((code.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, err)))
  else (pure ())
  (pure code)

/-- Type quantifiers: rpl : Nat, 0 ≤ rpl ∧ rpl ≤ 3 -/
def validate_return_ss (ss : (BitVec 16)) (rpl : Nat) : SailM SegDescCache := do
  if (((Sail.BitVec.extractLsb ss 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let stack ← do (read_descriptor ss)
  let ss_err := (selector_error_code ss)
  if ((((BitVec.toNatInt (Sail.BitVec.extractLsb ss 1 0)) != rpl) || (((stack.seg_dpl != rpl) || ((stack.seg_s == 0#1) || (((BitVec.access
                 stack.seg_type 3) == 1#1) || ((BitVec.access stack.seg_type 1) == 0#1)))) : Bool)) : Bool)
  then sailThrow ((Fault (EXN_GP, ss_err)))
  else (pure ())
  if ((stack.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_SS, ss_err)))
  else (pure ())
  (pure stack)

def return_code_target (code : SegDescCache) (ip : (BitVec 64)) : SailM (BitVec 64) := do
  let to_long ← do (pure ((BitVec.access (← readReg EFER) 10) &&& code.seg_l))
  let dest : qword := (ip &&& ((sign_extend (m := 64) to_long) ||| 0x00000000FFFFFFFF#64))
  let offset ← do
    if (((← readReg vendor) == Vendor_AMD) : Bool)
    then (pure ip)
    else (pure dest)
  if (((! (← (is_canonical_linear dest))) || ((to_long == 0#1) && (((BitVec.toNatInt offset) >b (BitVec.toNatInt
             code.seg_limit)) : Bool))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (pure dest)

/-- Type quantifiers: rpl : Nat, 0 ≤ rpl ∧ rpl ≤ 3 -/
def return_stack_descriptor (ss : (BitVec 16)) (rpl : Nat) (to_long : (BitVec 1)) : SailM SegDescCache := do
  if (((Sail.BitVec.extractLsb ss 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then
    (do
      if (((to_long == 0#1) || ((rpl == 3) || (((← readReg vendor) == Vendor_Intel) && (((BitVec.toNatInt
                   (Sail.BitVec.extractLsb ss 1 0)) != rpl) : Bool)))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (pure { (default_seg_desc_cache ()) with seg_dpl := rpl }))
  else (validate_return_ss ss rpl)

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_iret (os : Nat) : SailM Unit := do
  if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
  then
    (do
      sail_assert ((os == 16) || (os == 32)) "insn_dispatch.sail:1000.30-1000.31"
      (iret_in_vm86 os))
  else
    (do
      if ((((← readReg NT) == 1#1) && (bne (← readReg cur_mode) RealMode)) : Bool)
      then (raise_GP0 ())
      else (pure ())
      let old_cpl ← do readReg cur_cpl
      let (ip, cs, flags) ← do (pop_iret_frame os)
      if (((← readReg cur_mode) == RealMode) : Bool)
      then
        (do
          if (((BitVec.toNatInt ip) >b (BitVec.toNatInt
                 (GetElem?.getElem! (← readReg SegCache) CS).seg_limit)) : Bool)
          then (raise_GP0 ())
          else (pure ())
          (load_segment_register CS cs)
          (restore_iret_flags os flags old_cpl false)
          writeReg next_rip (some ip))
      else
        (do
          let ia32e ← do (pure ((BitVec.access (← readReg EFER) 10) == 1#1))
          if (((! ia32e) && ((os == 32) && ((old_cpl == 0) && ((BitVec.access flags 17) == 1#1)))) : Bool)
          then
            (do
              (iret_to_vm86 ip cs flags))
          else
            (do
              let rpl : cpl_t := (BitVec.toNatInt (Sail.BitVec.extractLsb cs 1 0))
              let outer := (rpl >b old_cpl)
              let pop_stack ← do (pure (((← readReg cur_mode) == LongMode) || outer))
              if ((rpl <b old_cpl) : Bool)
              then (raise_GP (selector_error_code cs))
              else (pure ())
              let (code, sp, ss) ← do
                if (pop_stack : Bool)
                then
                  (do
                    if (((← readReg vendor) == Vendor_AMD) : Bool)
                    then
                      (do
                        let (sp, ss) ← do (pop_far_pointer os)
                        (pure ((← (validate_return_cs cs)), sp, ss)))
                    else
                      (do
                        let code ← do (validate_return_cs cs)
                        let (sp, ss) ← do (pop_far_pointer os)
                        (pure (code, sp, ss))))
                else (pure ((← (validate_return_cs cs)), 0x0000000000000000#64, 0x0000#16))
              let to_long ← do (pure ((BitVec.access (← readReg EFER) 10) &&& code.seg_l))
              let null_ss := ((Sail.BitVec.extractLsb ss 15 2) == (zeros (n := ((15 -i 2) +i 1))))
              let stack := { (default_seg_desc_cache ()) with seg_dpl := rpl }
              let stack ← (( do
                if (pop_stack : Bool)
                then
                  (do
                    (return_stack_descriptor ss rpl to_long))
                else (pure stack) ) : SailM SegDescCache )
              let dest ← do (return_code_target code ip)
              let accessed_code ← do (access_segment_descriptor cs code)
              let stack ← (( do
                if ((pop_stack && (! null_ss)) : Bool)
                then
                  (do
                    (access_segment_descriptor ss stack))
                else (pure stack) ) : SailM SegDescCache )
              (write_segreg CS cs)
              writeReg SegCache (vectorUpdate (← readReg SegCache) CS accessed_code)
              if (ia32e : Bool)
              then
                (set_mode
                  (if ((to_long == 1#1) : Bool)
                  then LongMode
                  else CompatibilityMode))
              else (pure ())
              writeReg cur_cpl rpl
              if (pop_stack : Bool)
              then
                (do
                  (write_segreg SS ss)
                  writeReg SegCache (vectorUpdate (← readReg SegCache) SS stack)
                  if (ia32e : Bool)
                  then (write_gpr (os := 64) RSP sp)
                  else
                    (do
                      let sas ← do (stack_addr_size ())
                      (write_gpr (os := (((sas -i 1) -i 0) +i 1)) RSP
                        (Sail.BitVec.extractLsb sp (sas -i 1) 0))))
              else (pure ())
              if (outer : Bool)
              then (clear_outer_data_segments rpl)
              else (pure ())
              (restore_iret_flags os flags old_cpl true)
              writeReg next_rip (some dest))))

def release_return_bytes (count : (BitVec 16)) : SailM Unit := do
  let sas ← do (stack_addr_size ())
  (write_gpr (os := sas) RSP ((← (read_gpr (os := sas) RSP)) + (zero_extend (m := sas) count)))

def exec_retf (pfx : Prefixes) (adjustment : (BitVec 16)) : SailM Unit := do
  let os ← do (opsize pfx)
  let (ip, cs) ← do (pop_far_pointer os)
  if ((((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)) : Bool)
  then
    (do
      if (((BitVec.toNatInt ip) >b (BitVec.toNatInt
             (GetElem?.getElem! (← readReg SegCache) CS).seg_limit)) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (load_segment_register CS cs)
      (release_return_bytes adjustment)
      writeReg next_rip (some ip))
  else
    (do
      let rpl : cpl_t := (BitVec.toNatInt (Sail.BitVec.extractLsb cs 1 0))
      let (accessed_code, dest) ← do
        if ((rpl == (← readReg cur_cpl)) : Bool)
        then
          (do
            let code ← do (validate_return_cs cs)
            let target ← do (return_code_target code ip)
            let accessed ← do (access_segment_descriptor cs code)
            (release_return_bytes adjustment)
            (pure (accessed, target)))
        else
          (do
            let (code, sp, ss) ← do
              if (((← readReg vendor) == Vendor_AMD) : Bool)
              then
                (do
                  (release_return_bytes adjustment)
                  let (sp, ss) ← do (pop_far_pointer os)
                  (pure ((← (validate_return_cs cs)), sp, ss)))
              else
                (do
                  let code ← do (validate_return_cs cs)
                  (release_return_bytes adjustment)
                  let (sp, ss) ← do (pop_far_pointer os)
                  (pure (code, sp, ss)))
            let to_long ← do (pure ((BitVec.access (← readReg EFER) 10) &&& code.seg_l))
            let stack ← do (return_stack_descriptor ss rpl to_long)
            let target ← do (return_code_target code ip)
            let accessed ← do (access_segment_descriptor cs code)
            let accessed_stack ← do
              if (((Sail.BitVec.extractLsb ss 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
              then (pure stack)
              else (access_segment_descriptor ss stack)
            (write_segreg SS ss)
            writeReg SegCache (vectorUpdate (← readReg SegCache) SS accessed_stack)
            let sas : Int :=
              if ((to_long == 1#1) : Bool)
              then 64
              else
                (if ((stack.seg_db == 1#1) : Bool)
                then 32
                else 16)
            (write_gpr (os := (((sas -i 1) -i 0) +i 1)) RSP
              ((Sail.BitVec.extractLsb sp (sas -i 1) 0) + (zero_extend
                  (m := (((sas -i 1) -i 0) +i 1)) adjustment)))
            writeReg cur_cpl rpl
            (clear_outer_data_segments rpl)
            writeReg umonitor_armed false
            (pure (accessed, target)))
      (write_segreg CS cs)
      writeReg SegCache (vectorUpdate (← readReg SegCache) CS accessed_code)
      if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
      then
        (set_mode
          (if ((accessed_code.seg_l == 1#1) : Bool)
          then LongMode
          else CompatibilityMode))
      else (pure ())
      writeReg next_rip (some dest))

def decode_execute (_ : Unit) : SailM Unit := do
  let (pfx, opcode) ← do (scan_prefixes ())
  let op : Nat := (BitVec.toNatInt opcode)
  if ((pfx.has_lock && (! (defer_lock_1byte op))) : Bool)
  then
    (do
      let n := op
      if ((((136 ≤b n) && (n ≤b 142)) || ((216 ≤b n) && (n ≤b 223))) : Bool)
      then
        (do
          let _ ← do (fetch_modrm_raw pfx)
          (pure ()))
      else
        (do
          if (((160 ≤b n) && (n ≤b 163)) : Bool)
          then
            (do
              let nbytes ← (get_address_size pfx)
              let _ ← (fetch (Int.tdiv nbytes 8))
              (pure ()))
          else
            (do
              if (((176 ≤b n) && (n ≤b 183)) : Bool)
              then
                (do
                  let _ ← do (fetch 1)
                  (pure ()))
              else
                (do
                  if (((184 ≤b n) && (n ≤b 191)) : Bool)
                  then
                    (do
                      let nbytes ← (opsize pfx)
                      let _ ← (fetch (Int.tdiv nbytes 8))
                      (pure ()))
                  else (pure ()))))
      (raise_UD ()))
  else (pure ())
  writeReg locked_insn pfx.has_lock
  if (((op ≤b 63) && ((Int.tmod op 8) ≤b 5)) : Bool)
  then (dispatch_alu_opcode op pfx)
  else
    (do
      match op with
      | 6 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (push_segreg (← (opsize pfx)) ES))
      | 7 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (load_data_segment_register ES (← (pop_selector (← (opsize pfx))))))
      | 14 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (push_segreg (← (opsize pfx)) CS))
      | 15 =>
        (do
          let opcode2 ← do (fetch 1)
          (dispatch_opcode_2byte opcode2 pfx))
      | 22 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (push_segreg (← (opsize pfx)) SS))
      | 23 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (load_data_segment_register SS (← (pop_selector (← (opsize pfx)))))
          writeReg ss_shadow 2)
      | 30 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (push_segreg (← (opsize pfx)) DS))
      | 31 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          (load_data_segment_register DS (← (pop_selector (← (opsize pfx))))))
      | 39 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          let old_al ← (( do (read_gpr (os := 8) RAX) ) : SailM byte )
          let old_cf ← do readReg CF
          let lo : (BitVec 4) := (Sail.BitVec.extractLsb old_al 3 0)
          let cond1 ← (( do
            (pure (((BitVec.access lo 3) &&& ((BitVec.access lo 2) ||| (BitVec.access lo 1))) ||| (← readReg AF)))
            ) : SailM (BitVec 1) )
          let al1 : byte := (old_al + (0x06#8 &&& (sign_extend (m := 8) cond1)))
          writeReg AF (BitVec.access cond1 0)
          let cond2 : (BitVec 1) :=
            ((Complement.complement (BitVec.access ((0#1 +++ old_al) - 0b010011010#9) 8)) ||| old_cf)
          let al_final : byte := (al1 + (0x60#8 &&& (sign_extend (m := 8) cond2)))
          writeReg CF (BitVec.access cond2 0)
          (write_gpr (os := 8) RAX al_final)
          (update_SF_ZF_PF al_final)
          writeReg OF (← (undefined_bitvector 1)))
      | 47 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          let old_al ← (( do (read_gpr (os := 8) RAX) ) : SailM byte )
          let old_cf ← do readReg CF
          let lo : (BitVec 4) := (Sail.BitVec.extractLsb old_al 3 0)
          let cond1 ← (( do
            (pure (((BitVec.access lo 3) &&& ((BitVec.access lo 2) ||| (BitVec.access lo 1))) ||| (← readReg AF)))
            ) : SailM (BitVec 1) )
          let diff : (BitVec 9) :=
            ((0#1 +++ old_al) - (0b000000110#9 &&& (sign_extend (m := 9) cond1)))
          writeReg AF (BitVec.access cond1 0)
          let cond2 : (BitVec 1) :=
            ((Complement.complement (BitVec.access ((0#1 +++ old_al) - 0b010011010#9) 8)) ||| old_cf)
          let al_final : byte :=
            ((Sail.BitVec.extractLsb diff 7 0) - (0x60#8 &&& (sign_extend (m := 8) cond2)))
          writeReg CF ((BitVec.access cond2 0) ||| (BitVec.access diff 8))
          (write_gpr (os := 8) RAX al_final)
          (update_SF_ZF_PF al_final)
          writeReg OF (← (undefined_bitvector 1)))
      | 55 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          let lo ← (( do (pure (Sail.BitVec.extractLsb (← (read_gpr (os := 8) RAX)) 3 0)) ) :
            SailM (BitVec 4) )
          let cond ← (( do
            (pure (((BitVec.access lo 3) &&& ((BitVec.access lo 2) ||| (BitVec.access lo 1))) ||| (← readReg AF)))
            ) : SailM (BitVec 1) )
          let new_ax ← (( do
            (pure ((← (read_gpr (os := 16) RAX)) + (0x0106#16 &&& (sign_extend (m := 16) cond))))
            ) : SailM word )
          (write_gpr (os := 16) RAX new_ax)
          writeReg AF (BitVec.access cond 0)
          writeReg CF (BitVec.access cond 0)
          (write_gpr (os := ((7 -i 0) +i 1)) RAX ((Sail.BitVec.extractLsb new_ax 7 0) &&& 0x0F#8))
          writeReg OF (← (undefined_bitvector 1))
          writeReg SF (← (undefined_bitvector 1))
          writeReg ZF (← (undefined_bitvector 1))
          writeReg PF (← (undefined_bitvector 1)))
      | 63 =>
        (do
          if (((← readReg cur_mode) == LongMode) : Bool)
          then (raise_UD ())
          else (pure ())
          let lo ← (( do (pure (Sail.BitVec.extractLsb (← (read_gpr (os := 8) RAX)) 3 0)) ) :
            SailM (BitVec 4) )
          let cond ← (( do
            (pure (((BitVec.access lo 3) &&& ((BitVec.access lo 2) ||| (BitVec.access lo 1))) ||| (← readReg AF)))
            ) : SailM (BitVec 1) )
          let new_ax ← (( do
            (pure ((← (read_gpr (os := 16) RAX)) - (0x0106#16 &&& (sign_extend (m := 16) cond))))
            ) : SailM word )
          (write_gpr (os := 16) RAX new_ax)
          writeReg AF (BitVec.access cond 0)
          writeReg CF (BitVec.access cond 0)
          (write_gpr (os := ((7 -i 0) +i 1)) RAX ((Sail.BitVec.extractLsb new_ax 7 0) &&& 0x0F#8))
          writeReg OF (← (undefined_bitvector 1))
          writeReg SF (← (undefined_bitvector 1))
          writeReg ZF (← (undefined_bitvector 1))
          writeReg PF (← (undefined_bitvector 1)))
      | op =>
        (do
          if (((64 ≤b op) && (op ≤b 71)) : Bool)
          then
            (do
              let reg : Nat := (op -i 64)
              let os ← do (opsize pfx)
              (write_gpr (os := os) reg (← (exec_inc (← (read_gpr (os := os) reg))))))
          else
            (do
              if (((72 ≤b op) && (op ≤b 79)) : Bool)
              then
                (do
                  let reg : Nat := (op -i 72)
                  let os ← do (opsize pfx)
                  (write_gpr (os := os) reg (← (exec_dec (← (read_gpr (os := os) reg))))))
              else
                (do
                  if (((80 ≤b op) && (op ≤b 87)) : Bool)
                  then
                    (do
                      let reg_field : Nat := (op -i 80)
                      let reg := (BitVec.toNatInt (pfx.rex_b +++ (to_bits (l := 3) reg_field)))
                      let os ← do (opsize_default64 pfx)
                      match os with
                      | 16 => (push (n := 16) (← (read_gpr (os := 16) reg)))
                      | 32 =>
                        (do
                          if (((← readReg cur_mode) == LongMode) : Bool)
                          then
                            (push (n := 64) (zero_extend (m := 64) (← (read_gpr (os := 32) reg))))
                          else (push (n := 32) (← (read_gpr (os := 32) reg))))
                      | _ => (push (n := 64) (← (read_gpr (os := 64) reg))))
                  else
                    (do
                      if (((88 ≤b op) && (op ≤b 95)) : Bool)
                      then
                        (do
                          let reg_field : Nat := (op -i 88)
                          let reg := (BitVec.toNatInt (pfx.rex_b +++ (to_bits (l := 3) reg_field)))
                          let os ← do (opsize_default64 pfx)
                          (exec_pop_reg reg os))
                      else
                        (do
                          match op with
                          | 96 =>
                            (do
                              if (((← readReg cur_mode) == LongMode) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              if (((← (opsize pfx)) == 32) : Bool)
                              then (exec_pusha 32)
                              else (exec_pusha 16))
                          | 97 =>
                            (do
                              if (((← readReg cur_mode) == LongMode) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let os ← do (opsize pfx)
                              match os with
                              | 32 =>
                                (do
                                  (write_gpr (os := 32) RDI (← (pop (n := 32))))
                                  (write_gpr (os := 32) RSI (← (pop (n := 32))))
                                  (write_gpr (os := 32) RBP (← (pop (n := 32))))
                                  let _ ← do (pop (n := 32))
                                  (write_gpr (os := 32) RBX (← (pop (n := 32))))
                                  (write_gpr (os := 32) RDX (← (pop (n := 32))))
                                  (write_gpr (os := 32) RCX (← (pop (n := 32))))
                                  (write_gpr (os := 32) RAX (← (pop (n := 32)))))
                              | _ =>
                                (do
                                  (write_gpr (os := 16) RDI (← (pop (n := 16))))
                                  (write_gpr (os := 16) RSI (← (pop (n := 16))))
                                  (write_gpr (os := 16) RBP (← (pop (n := 16))))
                                  let _ ← do (pop (n := 16))
                                  (write_gpr (os := 16) RBX (← (pop (n := 16))))
                                  (write_gpr (os := 16) RDX (← (pop (n := 16))))
                                  (write_gpr (os := 16) RCX (← (pop (n := 16))))
                                  (write_gpr (os := 16) RAX (← (pop (n := 16))))))
                          | 98 =>
                            (do
                              if (((← readReg cur_mode) == LongMode) : Bool)
                              then
                                (do
                                  if ((vex_after_legacy_prefix pfx) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  (dispatch_evex pfx))
                              else
                                (do
                                  let byte2 ← do (fetch 1)
                                  if (((Sail.BitVec.extractLsb byte2 7 6) == 0b11#2) : Bool)
                                  then
                                    (do
                                      if ((vex_after_legacy_prefix pfx) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      (dispatch_evex_with_p0 byte2 pfx))
                                  else
                                    (do
                                      let modrm := byte2
                                      let src ← do (modrm_rm modrm pfx)
                                      match src with
                                      | .RM_reg _ => (raise_UD ())
                                      | .RM_mem m =>
                                        (do
                                          let os ← do (opsize pfx)
                                          sail_assert (os ≤b 32) "insn_dispatch.sail:1386.31-1386.32"
                                          let reg := (modrm_reg modrm pfx)
                                          let index ← do (read_gpr_ref (os := os) reg)
                                          let upper ← do
                                            (pure (next_mem_field m (← (get_address_size pfx))
                                                (Int.tdiv os 8)))
                                          let lower ← do (read_memref_val (os := os) m)
                                          let outside ← (( do
                                            if (((← readReg vendor) == Vendor_Intel) : Bool)
                                            then do
                                              (pure (((BitVec.toInt index) <b (BitVec.toInt lower)) || (← do
                                                    (pure ((BitVec.toInt
                                                          (← (read_memref_val (os := os) upper))) <b (BitVec.toInt
                                                          index))))))
                                            else
                                              (do
                                                let hi ← do (read_memref_val (os := os) upper)
                                                let below : (BitVec 1) := (is_gt lower index)
                                                let above : (BitVec 1) := (is_gt index hi)
                                                (pure ((below ||| above) == 1#1))) ) : SailM Bool )
                                          if (outside : Bool)
                                          then (raise_BR ())
                                          else (pure ())))))
                          | 99 =>
                            (do
                              if (((← readReg cur_mode) == LongMode) : Bool)
                              then
                                (do
                                  let (reg, src) ← do (fetch_modrm pfx)
                                  if (pfx.rex_w : Bool)
                                  then
                                    (write_gpr_ref (os := 64) reg
                                      (sign_extend (m := 64) (← (read_mov_rm (n := 32) src))))
                                  else
                                    (do
                                      let os ← do (opsize pfx)
                                      if (((os == 16) && ((← readReg vendor) == Vendor_AMD)) : Bool)
                                      then
                                        (write_gpr_ref (os := ((15 -i 0) +i 1)) reg
                                          (Sail.BitVec.extractLsb (← (read_mov_rm (n := 32) src))
                                            15 0))
                                      else
                                        (write_gpr_ref (os := os) reg
                                          (← (read_mov_rm (n := os) src)))))
                              else
                                (do
                                  if ((((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)) : Bool)
                                  then (raise_UD ())
                                  else
                                    (do
                                      let (reg, dest) ← do (fetch_modrm pfx)
                                      let d ← (( do (read_rm_val (os := 16) dest) ) : SailM word )
                                      let s ← (( do (read_gpr_ref (os := 16) reg) ) : SailM word )
                                      if (((BitVec.toNatInt (Sail.BitVec.extractLsb d 1 0)) <b (BitVec.toNatInt
                                             (Sail.BitVec.extractLsb s 1 0))) : Bool)
                                      then
                                        (do
                                          writeReg ZF 1#1
                                          (write_rm_val
                                            (os := (((15 -i 2) +i 1) +i ((1 -i 0) +i 1))) dest
                                            ((Sail.BitVec.extractLsb d 15 2) +++ (Sail.BitVec.extractLsb
                                                s 1 0))))
                                      else writeReg ZF 0#1)))
                          | 104 =>
                            (do
                              let os ← do (opsize_default64 pfx)
                              let imm ← (( do
                                (pure (sign_extend (m := 64)
                                    (← (fetch
                                        (if ((os == 16) : Bool)
                                        then 2
                                        else 4))))) ) : SailM qword )
                              (exec_push_imm (os := (((os -i 1) -i 0) +i 1))
                                (Sail.BitVec.extractLsb imm (os -i 1) 0)))
                          | 105 =>
                            (do
                              let os ← do (opsize pfx)
                              let (reg, src) ← do (fetch_modrm pfx)
                              let imm ← (( do
                                (pure (sign_extend (m := 64)
                                    (← (fetch
                                        (if ((os == 16) : Bool)
                                        then 2
                                        else 4))))) ) : SailM qword )
                              let src_val ← do (read_rm_val (os := os) src)
                              let product : Int :=
                                ((BitVec.toInt (Sail.BitVec.extractLsb src_val (os -i 1) 0)) *i (BitVec.toInt
                                    (Sail.BitVec.extractLsb imm (os -i 1) 0)))
                              let result : qword := (to_bits_truncate (l := 64) product)
                              let w : (BitVec (os * 2)) :=
                                (to_bits_truncate (l := (os *i 2)) product)
                              writeReg CF (is_nonzero
                                ((Sail.BitVec.extractLsb w ((os *i 2) -i 1) os) ^^^ (sign_extend
                                    (m := ((((os *i 2) -i 1) -i os) +i 1))
                                    (BitVec.access w (os -i 1)))))
                              writeReg OF (← readReg CF)
                              writeReg SF (← (undefined_bitvector 1))
                              writeReg ZF (← (undefined_bitvector 1))
                              writeReg AF (← (undefined_bitvector 1))
                              writeReg PF (← (undefined_bitvector 1))
                              (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                                (Sail.BitVec.extractLsb result (os -i 1) 0)))
                          | 106 =>
                            (do
                              let os ← do (opsize_default64 pfx)
                              let imm ← (( do (pure (sign_extend (m := 64) (← (fetch 1)))) ) :
                                SailM qword )
                              (exec_push_imm (os := (((os -i 1) -i 0) +i 1))
                                (Sail.BitVec.extractLsb imm (os -i 1) 0)))
                          | 107 =>
                            (do
                              let os ← do (opsize pfx)
                              let (reg, src) ← do (fetch_modrm pfx)
                              let imm ← (( do (pure (sign_extend (m := 64) (← (fetch 1)))) ) :
                                SailM qword )
                              let src_val ← do (read_rm_val (os := os) src)
                              let product : Int :=
                                ((BitVec.toInt (Sail.BitVec.extractLsb src_val (os -i 1) 0)) *i (BitVec.toInt
                                    (Sail.BitVec.extractLsb imm (os -i 1) 0)))
                              let result : qword := (to_bits_truncate (l := 64) product)
                              let w : (BitVec (os * 2)) :=
                                (to_bits_truncate (l := (os *i 2)) product)
                              writeReg CF (is_nonzero
                                ((Sail.BitVec.extractLsb w ((os *i 2) -i 1) os) ^^^ (sign_extend
                                    (m := ((((os *i 2) -i 1) -i os) +i 1))
                                    (BitVec.access w (os -i 1)))))
                              writeReg OF (← readReg CF)
                              writeReg SF (← (undefined_bitvector 1))
                              writeReg ZF (← (undefined_bitvector 1))
                              writeReg AF (← (undefined_bitvector 1))
                              writeReg PF (← (undefined_bitvector 1))
                              (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                                (Sail.BitVec.extractLsb result (os -i 1) 0)))
                          | 108 =>
                            (do
                              let rep := (pfx.has_rep || pfx.has_repne)
                              (check_io_access (← (read_gpr (os := 16) RDX)) 8 true
                                (if (rep : Bool)
                                then IO_rep_string
                                else IO_string))
                              let asz ← do (get_address_size pfx)
                              if (rep : Bool)
                              then (exec_rep REP_rep STR_ins 8 asz pfx)
                              else (exec_ins 8 asz))
                          | 109 =>
                            (do
                              let os ← do (opsize pfx)
                              let rep := (pfx.has_rep || pfx.has_repne)
                              (check_io_access (← (read_gpr (os := 16) RDX)) os true
                                (if (rep : Bool)
                                then IO_rep_string
                                else IO_string))
                              let asz ← do (get_address_size pfx)
                              if (rep : Bool)
                              then (exec_rep REP_rep STR_ins os asz pfx)
                              else (exec_ins os asz))
                          | 110 =>
                            (do
                              let rep := (pfx.has_rep || pfx.has_repne)
                              (check_io_access (← (read_gpr (os := 16) RDX)) 8 false
                                (if (rep : Bool)
                                then IO_rep_string
                                else IO_string))
                              let asz ← do (get_address_size pfx)
                              if (rep : Bool)
                              then (exec_rep REP_rep STR_outs 8 asz pfx)
                              else (exec_outs 8 asz pfx))
                          | 111 =>
                            (do
                              let os ← do (opsize pfx)
                              let rep := (pfx.has_rep || pfx.has_repne)
                              (check_io_access (← (read_gpr (os := 16) RDX)) os false
                                (if (rep : Bool)
                                then IO_rep_string
                                else IO_string))
                              let asz ← do (get_address_size pfx)
                              if (rep : Bool)
                              then (exec_rep REP_rep STR_outs os asz pfx)
                              else (exec_outs os asz pfx))
                          | op =>
                            (do
                              if (((112 ≤b op) && (op ≤b 127)) : Bool)
                              then
                                (do
                                  let cc : cc_idx := (op -i 112)
                                  let offset ← (( do
                                    (pure (sign_extend (m := 64) (← (fetch 1)))) ) : SailM qword )
                                  if (((← (eval_cc cc)) == 1#1) : Bool)
                                  then
                                    (do
                                      let os ← do (opsize_forced64 pfx)
                                      (branch_near (← (relative_target os offset))))
                                  else (pure ()))
                              else
                                (do
                                  if (((op == 128) || (op == 130)) : Bool)
                                  then
                                    (do
                                      let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                                      let imm ← (( do (fetch 1) ) : SailM byte )
                                      if (((op == 130) && ((← readReg cur_mode) == LongMode)) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let alu_op := (group1_op reg_field)
                                      (check_lock_rm pfx dest (alu_op == ALU_CMP))
                                      (exec_alu_rm_imm alu_op dest imm 8))
                                  else
                                    (do
                                      match op with
                                      | 129 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                                          let imm ← (( do
                                            (pure (sign_extend (m := 64)
                                                (← (fetch
                                                    (if ((os == 16) : Bool)
                                                    then 2
                                                    else 4))))) ) : SailM qword )
                                          let alu_op := (group1_op reg_field)
                                          (check_lock_rm pfx dest (alu_op == ALU_CMP))
                                          (exec_alu_rm_imm alu_op dest
                                            (Sail.BitVec.extractLsb imm (os -i 1) 0) os))
                                      | 131 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                                          let imm ← (( do
                                            (pure (sign_extend (m := 64) (← (fetch 1)))) ) : SailM
                                            qword )
                                          let alu_op := (group1_op reg_field)
                                          (check_lock_rm pfx dest (alu_op == ALU_CMP))
                                          (exec_alu_rm_imm alu_op dest
                                            (Sail.BitVec.extractLsb imm (os -i 1) 0) os))
                                      | 132 =>
                                        (do
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          if (pfx.has_lock : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (update_flags_logic
                                            ((← (read_rm_val (os := 8) src)) &&& (← (read_gpr_ref
                                                  (os := 8) reg)))))
                                      | 133 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          if (pfx.has_lock : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (update_flags_logic
                                            ((← (read_rm_val (os := os) src)) &&& (← (read_gpr_ref
                                                  (os := os) reg)))))
                                      | 134 =>
                                        (do
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (check_lock_rm pfx dest false)
                                          match dest with
                                          | .RM_mem _ => writeReg locked_insn true
                                          | .RM_reg _ => (pure ())
                                          let tmp ← (( do (read_rmw (os := 8) dest) ) : SailM byte
                                            )
                                          (write_rm_val (os := 8) dest
                                            (← (read_gpr_ref (os := 8) reg)))
                                          (write_gpr_ref (os := 8) reg tmp))
                                      | 135 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (check_lock_rm pfx dest false)
                                          match dest with
                                          | .RM_mem _ => writeReg locked_insn true
                                          | .RM_reg _ => (pure ())
                                          let tmp ← do (read_rmw (os := os) dest)
                                          (write_rm_val (os := (Sail.BitVec.length tmp)) dest
                                            (← (read_gpr_ref (os := os) reg)))
                                          (write_gpr_ref (os := (Sail.BitVec.length tmp)) reg tmp))
                                      | 136 =>
                                        (do
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (write_rm_val (os := 8) dest
                                            (← (read_gpr_ref (os := 8) reg))))
                                      | 137 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (write_mov_rm (n := os) dest
                                            (← (read_gpr_ref (os := os) reg))))
                                      | 138 =>
                                        (do
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          (write_gpr_ref (os := 8) reg
                                            (← (read_rm_val (os := 8) src))))
                                      | 139 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          (write_gpr_ref (os := os) reg
                                            (← (read_mov_rm (n := os) src))))
                                      | 140 =>
                                        (do
                                          let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                                          if ((reg_field >b 5) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          sail_assert (reg_field ≤b 5) "insn_dispatch.sail:1648.29-1648.30"
                                          let seg : segreg_idx := reg_field
                                          match dest with
                                          | .RM_reg r =>
                                            (do
                                              let os ← do (opsize pfx)
                                              (write_gpr_ref (os := os) r
                                                (zero_extend (m := os) (← (read_segreg seg)))))
                                          | .RM_mem m =>
                                            (write_mov_mem (n := 16) m (← (read_segreg seg))))
                                      | 141 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          match src with
                                          | .RM_mem m =>
                                            (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                                              (Sail.BitVec.extractLsb m.addr (os -i 1) 0))
                                          | .RM_reg _ => (raise_UD ()))
                                      | 142 =>
                                        (do
                                          let (reg_field, src) ← do (fetch_modrm_raw pfx)
                                          if ((reg_field >b 5) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          sail_assert (reg_field ≤b 5) "insn_dispatch.sail:1673.29-1673.30"
                                          let seg : segreg_idx := reg_field
                                          if ((seg == CS) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (load_data_segment_register seg
                                            (← (read_mov_rm (n := 16) src)))
                                          if ((seg == SS) : Bool)
                                          then writeReg ss_shadow 2
                                          else (pure ()))
                                      | 143 =>
                                        (do
                                          let modrm ← do (fetch 1)
                                          let reg_field : Nat :=
                                            (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                                          if ((reg_field != 0) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let os ← do (opsize_default64 pfx)
                                          let mod_field : Nat :=
                                            (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 7 6))
                                          if ((mod_field == 3) : Bool)
                                          then
                                            (do
                                              if (pfx.has_lock : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              let idx :=
                                                (BitVec.toNatInt
                                                  (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))
                                              (exec_pop_reg idx os))
                                          else
                                            (do
                                              let sas ← (stack_addr_size ())
                                              let sp ← (read_gpr (os := sas) RSP)
                                              let delta :=
                                                ((zero_extend (m := 64)
                                                    (BitVec.addInt sp (Int.tdiv os 8))) - (zero_extend
                                                    (m := 64) sp))
                                              let dest ← do (modrm_rm_adjust_sp modrm pfx delta)
                                              if (pfx.has_lock : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              let a ← (( do
                                                (pure (zero_extend (m := 64) (← (pop (n := os)))))
                                                ) : SailM qword )
                                              match dest with
                                              | .RM_mem m =>
                                                (write_memref_val (os := (((os -i 1) -i 0) +i 1)) m
                                                  (Sail.BitVec.extractLsb a (os -i 1) 0))
                                              | _ => (raise_UD ())))
                                      | 144 =>
                                        (do
                                          if ((pfx.has_rep && ((pfx.rex_b == 0#1) || ((← readReg vendor) == Vendor_Intel))) : Bool)
                                          then (vmx_exit_if_pause ())
                                          else
                                            (do
                                              if ((pfx.rex_b == 1#1) : Bool)
                                              then (exec_xchg_reg_reg RAX R8 (← (opsize pfx)))
                                              else (pure ())))
                                      | op =>
                                        (do
                                          if (((145 ≤b op) && (op ≤b 151)) : Bool)
                                          then
                                            (do
                                              let reg_field : Nat := (op -i 144)
                                              let reg :=
                                                (BitVec.toNatInt
                                                  (pfx.rex_b +++ (to_bits (l := 3) reg_field)))
                                              let os ← do (opsize pfx)
                                              (exec_xchg_reg_reg RAX reg os))
                                          else
                                            (do
                                              match op with
                                              | 152 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  (write_gpr (os := os) RAX
                                                    (sign_extend (m := os)
                                                      (← (read_gpr (os := (Int.tdiv os 2)) RAX)))))
                                              | 153 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  (write_gpr (os := os) RDX
                                                    (sign_extend (m := os)
                                                      (BitVec.access (← (read_gpr (os := os) RAX))
                                                        (os -i 1)))))
                                              | 154 =>
                                                (do
                                                  if (((← readReg cur_mode) == LongMode) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let os ← do (opsize pfx)
                                                  sail_assert (os ≤b 32) "insn_dispatch.sail:1748.23-1748.24"
                                                  let offset ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (fetch
                                                            (if ((os == 16) : Bool)
                                                            then 2
                                                            else 4))))) ) : SailM qword )
                                                  let selector ← (( do (fetch 2) ) : SailM word )
                                                  (exec_far_call selector offset os))
                                              | 155 =>
                                                (do
                                                  if ((((BitVec.access (← readReg CR0) 1) == 1#1) && ((BitVec.access
                                                           (← readReg CR0) 3) == 1#1)) : Bool)
                                                  then (raise_NM ())
                                                  else (pure ())
                                                  (check_pending_x87 ())
                                                  (pure (__wait ())))
                                              | 156 =>
                                                (do
                                                  let os ← do (opsize_default64 pfx)
                                                  let flags ← do
                                                    (pure ((← (read_rflags ())) &&& 0x0000000000FCFFFF#64))
                                                  let flags ← (( do
                                                    if ((((← readReg cur_mode) == Virtual8086Mode) && ((← readReg IOPL) != 0b11#2)) : Bool)
                                                    then
                                                      (do
                                                        if ((((BitVec.access (← readReg CR4) 0) == 0#1) || (os != 16)) : Bool)
                                                        then (raise_GP0 ())
                                                        else (pure ())
                                                        let flags ←
                                                          (pure (BitVec.update flags 9
                                                              (← readReg VIF)))
                                                        (pure (Sail.BitVec.updateSubrange flags 13
                                                            12 0b11#2)))
                                                    else (pure flags) ) : SailM (BitVec 64) )
                                                  (exec_push_imm (os := (((os -i 1) -i 0) +i 1))
                                                    (Sail.BitVec.extractLsb flags (os -i 1) 0)))
                                              | 157 =>
                                                (do
                                                  let os ← do (opsize_default64 pfx)
                                                  let virtualize ← do
                                                    (pure (((← readReg cur_mode) == Virtual8086Mode) && ((← readReg IOPL) != 0b11#2)))
                                                  if ((virtualize && (((BitVec.access
                                                             (← readReg CR4) 0) == 0#1) || (os != 16))) : Bool)
                                                  then (raise_GP0 ())
                                                  else (pure ())
                                                  let v ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (pop (n := os))))) ) : SailM qword )
                                                  if (virtualize : Bool)
                                                  then
                                                    (do
                                                      if ((((BitVec.access v 8) == 1#1) || (((← readReg VIP) == 1#1) && ((BitVec.access
                                                                 v 9) == 1#1))) : Bool)
                                                      then (raise_GP0 ())
                                                      else (pure ())
                                                      writeReg VIF (BitVec.access v 9))
                                                  else (pure ())
                                                  let cpl2 ← do
                                                    (pure (to_bits (l := 2) (← readReg cur_cpl)))
                                                  let v ←
                                                    (pure (Sail.BitVec.updateSubrange v 13 12
                                                        (blend (← readReg IOPL)
                                                          (Sail.BitVec.extractLsb v 13 12)
                                                          (is_eq cpl2 0b00#2))))
                                                  let v ←
                                                    (pure (BitVec.update v 9
                                                        (blend (← readReg IF_flag)
                                                          (BitVec.access v 9)
                                                          (is_le_u cpl2
                                                            (Sail.BitVec.extractLsb v 13 12)))))
                                                  match os with
                                                  | 16 =>
                                                    (do
                                                      let v ←
                                                        (pure (BitVec.update v 18
                                                            (← readReg AC_flag)))
                                                      let v ←
                                                        (pure (BitVec.update v 21 (← readReg ID)))
                                                      (write_rflags v))
                                                  | 32 => (write_rflags v)
                                                  | _ =>
                                                    (do
                                                      (write_rflags v)
                                                      writeReg RF 0#1))
                                              | 158 =>
                                                (do
                                                  let ah ← do
                                                    (pure (Sail.BitVec.extractLsb
                                                        (GetElem?.getElem! (← readReg GPR) RAX) 15
                                                        8))
                                                  writeReg CF (BitVec.access ah 0)
                                                  writeReg PF (BitVec.access ah 2)
                                                  writeReg AF (BitVec.access ah 4)
                                                  writeReg ZF (BitVec.access ah 6)
                                                  writeReg SF (BitVec.access ah 7))
                                              | 159 =>
                                                writeReg GPR (vectorUpdate (← readReg GPR) RAX
                                                  (Sail.BitVec.updateSubrange
                                                    (GetElem?.getElem! (← readReg GPR) RAX) 15 8
                                                    ((← readReg SF) +++ ((← readReg ZF) +++ (0#1 +++ ((← readReg AF) +++ (0#1 +++ ((← readReg PF) +++ (1#1 +++ (← readReg CF))))))))))
                                              | 160 =>
                                                (do
                                                  let moffs ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (fetch
                                                            (Int.tdiv (← (get_address_size pfx)) 8)))))
                                                    ) : SailM qword )
                                                  let addr : MemRef :=
                                                    { seg := (resolve_seg pfx DS)
                                                      addr := moffs }
                                                  (write_gpr (os := 8) RAX
                                                    (← (read_mem_ref (n := 8) addr))))
                                              | 161 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let moffs ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (fetch
                                                            (Int.tdiv (← (get_address_size pfx)) 8)))))
                                                    ) : SailM qword )
                                                  let addr : MemRef :=
                                                    { seg := (resolve_seg pfx DS)
                                                      addr := moffs }
                                                  (write_gpr (os := os) RAX
                                                    (← (read_mov_mem (n := os) addr))))
                                              | 162 =>
                                                (do
                                                  let moffs ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (fetch
                                                            (Int.tdiv (← (get_address_size pfx)) 8)))))
                                                    ) : SailM qword )
                                                  let addr : MemRef :=
                                                    { seg := (resolve_seg pfx DS)
                                                      addr := moffs }
                                                  (write_mem_ref (n := 8) addr
                                                    (← (read_gpr (os := 8) RAX))))
                                              | 163 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let moffs ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (fetch
                                                            (Int.tdiv (← (get_address_size pfx)) 8)))))
                                                    ) : SailM qword )
                                                  let addr : MemRef :=
                                                    { seg := (resolve_seg pfx DS)
                                                      addr := moffs }
                                                  (write_mov_mem (n := os) addr
                                                    (← (read_gpr (os := os) RAX))))
                                              | 164 =>
                                                (do
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_movs 8 asz pfx)
                                                  else (exec_movs 8 asz pfx))
                                              | 165 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_movs os asz pfx)
                                                  else (exec_movs os asz pfx))
                                              | 166 =>
                                                (do
                                                  let asz ← do (get_address_size pfx)
                                                  if (pfx.has_rep : Bool)
                                                  then (exec_rep REP_repe STR_cmps 8 asz pfx)
                                                  else
                                                    (do
                                                      if (pfx.has_repne : Bool)
                                                      then (exec_rep REP_repne STR_cmps 8 asz pfx)
                                                      else (exec_cmps 8 asz pfx)))
                                              | 167 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let asz ← do (get_address_size pfx)
                                                  if (pfx.has_rep : Bool)
                                                  then (exec_rep REP_repe STR_cmps os asz pfx)
                                                  else
                                                    (do
                                                      if (pfx.has_repne : Bool)
                                                      then (exec_rep REP_repne STR_cmps os asz pfx)
                                                      else (exec_cmps os asz pfx)))
                                              | 168 =>
                                                (do
                                                  let imm ← (( do
                                                    (pure (zero_extend (m := 64) (← (fetch 1)))) )
                                                    : SailM qword )
                                                  if (pfx.has_lock : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let a ← (( do
                                                    (pure (zero_extend (m := 64)
                                                        (← (read_gpr (os := 8) RAX)))) ) : SailM
                                                    qword )
                                                  let result := (a &&& imm)
                                                  (update_flags_logic
                                                    (Sail.BitVec.extractLsb result 7 0)))
                                              | 169 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let imm ← do
                                                    (pure (sign_extend (m := os)
                                                        (← (fetch
                                                            (if ((os == 16) : Bool)
                                                            then 2
                                                            else 4)))))
                                                  if (pfx.has_lock : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let a ← do (read_gpr (os := os) RAX)
                                                  let result := (a &&& imm)
                                                  (update_flags_logic result))
                                              | 170 =>
                                                (do
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_stos 8 asz pfx)
                                                  else (exec_stos 8 asz))
                                              | 171 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_stos os asz pfx)
                                                  else (exec_stos os asz))
                                              | 172 =>
                                                (do
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_lods 8 asz pfx)
                                                  else (exec_lods 8 asz pfx))
                                              | 173 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let asz ← do (get_address_size pfx)
                                                  if ((pfx.has_rep || pfx.has_repne) : Bool)
                                                  then (exec_rep REP_rep STR_lods os asz pfx)
                                                  else (exec_lods os asz pfx))
                                              | 174 =>
                                                (do
                                                  let asz ← do (get_address_size pfx)
                                                  if (pfx.has_rep : Bool)
                                                  then (exec_rep REP_repe STR_scas 8 asz pfx)
                                                  else
                                                    (do
                                                      if (pfx.has_repne : Bool)
                                                      then (exec_rep REP_repne STR_scas 8 asz pfx)
                                                      else (exec_scas 8 asz)))
                                              | 175 =>
                                                (do
                                                  let os ← do (opsize pfx)
                                                  let asz ← do (get_address_size pfx)
                                                  if (pfx.has_rep : Bool)
                                                  then (exec_rep REP_repe STR_scas os asz pfx)
                                                  else
                                                    (do
                                                      if (pfx.has_repne : Bool)
                                                      then (exec_rep REP_repne STR_scas os asz pfx)
                                                      else (exec_scas os asz)))
                                              | op =>
                                                (do
                                                  if (((176 ≤b op) && (op ≤b 183)) : Bool)
                                                  then
                                                    (do
                                                      let gpr_idx :=
                                                        (BitVec.toNatInt
                                                          (pfx.rex_b +++ (to_bits (l := 3)
                                                              (op -i 176))))
                                                      let reg : GPRRef :=
                                                        { gpr_idx := gpr_idx
                                                          has_rex := pfx.has_rex }
                                                      (write_gpr_ref (os := (8 *i 1)) reg
                                                        (← (fetch 1))))
                                                  else
                                                    (do
                                                      if (((184 ≤b op) && (op ≤b 191)) : Bool)
                                                      then
                                                        (do
                                                          let reg :=
                                                            (BitVec.toNatInt
                                                              (pfx.rex_b +++ (to_bits (l := 3)
                                                                  (op -i 184))))
                                                          let os ← do (opsize pfx)
                                                          (write_gpr (os := (8 *i (Int.ediv os 8)))
                                                            reg (← (fetch (Int.tdiv os 8)))))
                                                      else
                                                        (do
                                                          match op with
                                                          | 192 =>
                                                            (do
                                                              let (reg_field, dest) ← do
                                                                (fetch_modrm_raw pfx)
                                                              let count ← do (fetch 1)
                                                              (exec_shift_rm reg_field dest count 8))
                                                          | 193 =>
                                                            (do
                                                              let os ← do (opsize pfx)
                                                              let (reg_field, dest) ← do
                                                                (fetch_modrm_raw pfx)
                                                              let count ← do (fetch 1)
                                                              (exec_shift_rm reg_field dest count os))
                                                          | 194 =>
                                                            (do
                                                              let imm ← do (fetch 2)
                                                              let os ← do (opsize_forced64 pfx)
                                                              (branch_near
                                                                (zero_extend (m := 64)
                                                                  (← (pop (n := os)))))
                                                              (release_return_bytes imm))
                                                          | 195 =>
                                                            (branch_near
                                                              (zero_extend (m := 64)
                                                                (← (pop
                                                                    (n := (← (opsize_forced64 pfx)))))))
                                                          | 196 =>
                                                            (do
                                                              let byte2 ← (( do (fetch 1) ) :
                                                                SailM byte )
                                                              if ((((← readReg cur_mode) == LongMode) || ((Sail.BitVec.extractLsb
                                                                       byte2 7 6) == 0b11#2)) : Bool)
                                                              then
                                                                (dispatch_vex_with_byte2 0xC4#8
                                                                  byte2 pfx)
                                                              else
                                                                (do
                                                                  if (pfx.has_lock : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let os ← do (opsize pfx)
                                                                  let reg := (modrm_reg byte2 pfx)
                                                                  let src ← do
                                                                    (modrm_rm byte2 pfx)
                                                                  match src with
                                                                  | .RM_mem m =>
                                                                    (do
                                                                      let (far_offset, selector) ← do
                                                                        (read_far_pointer os
                                                                          (← (get_address_size pfx))
                                                                          m)
                                                                      (load_data_segment_register ES
                                                                        selector)
                                                                      (write_gpr_ref
                                                                        (os := (((os -i 1) -i 0) +i 1))
                                                                        reg
                                                                        (Sail.BitVec.extractLsb
                                                                          far_offset (os -i 1) 0)))
                                                                  | .RM_reg _ => (raise_UD ())))
                                                          | 197 =>
                                                            (do
                                                              if (((← readReg cur_mode) == LongMode) : Bool)
                                                              then
                                                                (do
                                                                  if ((vex_after_legacy_prefix pfx) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  (dispatch_vex 0xC5#8 pfx))
                                                              else
                                                                (do
                                                                  let byte2 ← do (fetch 1)
                                                                  if (((Sail.BitVec.extractLsb byte2
                                                                         7 6) == 0b11#2) : Bool)
                                                                  then
                                                                    (do
                                                                      if ((vex_after_legacy_prefix
                                                                           pfx) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      (dispatch_vex_with_byte2
                                                                        0xC5#8 byte2 pfx))
                                                                  else
                                                                    (do
                                                                      let os ← do (opsize pfx)
                                                                      let reg :=
                                                                        (modrm_reg byte2 pfx)
                                                                      let src ← do
                                                                        (modrm_rm byte2 pfx)
                                                                      match src with
                                                                      | .RM_mem m =>
                                                                        (do
                                                                          let (far_offset, selector) ← do
                                                                            (read_far_pointer os
                                                                              (← (get_address_size
                                                                                  pfx)) m)
                                                                          (load_data_segment_register
                                                                            DS selector)
                                                                          (write_gpr_ref
                                                                            (os := (((os -i 1) -i 0) +i 1))
                                                                            reg
                                                                            (Sail.BitVec.extractLsb
                                                                              far_offset (os -i 1) 0)))
                                                                      | .RM_reg _ => (raise_UD ()))))
                                                          | op =>
                                                            (do
                                                              if (((op == 198) || (op == 199)) : Bool)
                                                              then
                                                                (do
                                                                  let modrm ← do (fetch 1)
                                                                  let dest ← do
                                                                    (modrm_rm modrm pfx)
                                                                  let os ← do (opsize pfx)
                                                                  let n : Int :=
                                                                    if ((op == 198) : Bool)
                                                                    then 1
                                                                    else
                                                                      (if ((os == 16) : Bool)
                                                                      then 2
                                                                      else 4)
                                                                  let imm ← (( do
                                                                    (pure (sign_extend (m := 64)
                                                                        (← (fetch n)))) ) : SailM
                                                                    qword )
                                                                  if (pfx.has_lock : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  if ((modrm == 0xF8#8) : Bool)
                                                                  then
                                                                    (do
                                                                      if ((op == 198) : Bool)
                                                                      then
                                                                        (do
                                                                          if ((! (← readReg rtm_force_abort)) : Bool)
                                                                          then (raise_UD ())
                                                                          else (pure ()))
                                                                      else
                                                                        (do
                                                                          if ((! (← readReg rtm_force_abort)) : Bool)
                                                                          then (raise_UD ())
                                                                          else (pure ())
                                                                          (branch_near
                                                                            (← (relative_target
                                                                                (← do
                                                                                  if (((← readReg cur_mode) == LongMode) : Bool)
                                                                                  then (pure 64)
                                                                                  else (pure 32))
                                                                                imm)))
                                                                          (write_gpr (os := 32) RAX
                                                                            0x00000000#32)))
                                                                  else
                                                                    (do
                                                                      if (((Sail.BitVec.extractLsb
                                                                             modrm 5 3) != 0b000#3) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      if ((op == 198) : Bool)
                                                                      then
                                                                        (write_rm_val
                                                                          (os := ((7 -i 0) +i 1))
                                                                          dest
                                                                          (Sail.BitVec.extractLsb
                                                                            imm 7 0))
                                                                      else
                                                                        (write_mov_rm
                                                                          (n := (((os -i 1) -i 0) +i 1))
                                                                          dest
                                                                          (Sail.BitVec.extractLsb
                                                                            imm (os -i 1) 0))))
                                                              else
                                                                (do
                                                                  match op with
                                                                  | 200 =>
                                                                    (do
                                                                      let size ← do (fetch 2)
                                                                      let level ← do (fetch 1)
                                                                      let os ← do
                                                                        (opsize_default64 pfx)
                                                                      let sas ← do
                                                                        (stack_addr_size ())
                                                                      let nesting : Nat :=
                                                                        (Int.tmod
                                                                          (BitVec.toNatInt level) 32)
                                                                      (push (n := os)
                                                                        (← (read_gpr (os := os)
                                                                            RBP)))
                                                                      let frame_temp ← do
                                                                        (read_gpr (os := os) RSP)
                                                                      if ((nesting >b 1) : Bool)
                                                                      then
                                                                        (do
                                                                          let fp ← (( do
                                                                            (read_gpr (os := sas)
                                                                              RBP) ) : SailM
                                                                            (BitVec sas) )
                                                                          let fp ← (( do
                                                                            let loop_i_lower := 1
                                                                            let loop_i_upper :=
                                                                              (nesting -i 1)
                                                                            let mut loop_vars := fp
                                                                            for i in
                                                                            [loop_i_lower:loop_i_upper:1]i
                                                                            do
                                                                              let fp := loop_vars
                                                                              loop_vars ← do
                                                                                let fp : (BitVec sas) :=
                                                                                  (BitVec.subInt fp
                                                                                    (Int.tdiv os 8))
                                                                                let m : MemRef :=
                                                                                  { seg := SS
                                                                                    addr := (zero_extend
                                                                                        (m := 64) fp) }
                                                                                (push (n := os)
                                                                                  (← (read_mem_ref
                                                                                      (n := os) m)))
                                                                                (pure fp)
                                                                            (pure loop_vars) ) :
                                                                            SailM (BitVec sas) )
                                                                          (pure ()))
                                                                      else (pure ())
                                                                      if ((nesting ≥b 1) : Bool)
                                                                      then
                                                                        (push (n := os) frame_temp)
                                                                      else (pure ())
                                                                      let final_sp ← (( do
                                                                        (pure ((← (read_gpr
                                                                                (os := sas) RSP)) - (zero_extend
                                                                              (m := sas) size))) ) :
                                                                        SailM (BitVec sas) )
                                                                      let m : MemRef :=
                                                                        { seg := SS
                                                                          addr := (zero_extend
                                                                              (m := 64) final_sp) }
                                                                      (check_crossing_pages
                                                                        (← (seg_linear_write m
                                                                            (Int.tdiv os 8)))
                                                                        (Int.tdiv os 8) PT_Write)
                                                                      (write_gpr (os := os) RBP
                                                                        frame_temp)
                                                                      (write_gpr (os := sas) RSP
                                                                        final_sp))
                                                                  | 201 =>
                                                                    (do
                                                                      let os ← do
                                                                        (opsize_default64 pfx)
                                                                      let sas ← do
                                                                        (stack_addr_size ())
                                                                      (write_gpr (os := sas) RSP
                                                                        (← (read_gpr (os := sas)
                                                                            RBP)))
                                                                      (write_gpr (os := os) RBP
                                                                        (← (pop (n := os)))))
                                                                  | 202 =>
                                                                    (exec_retf pfx (← (fetch 2)))
                                                                  | 203 => (exec_retf pfx 0x0000#16)
                                                                  | 204 =>
                                                                    (do
                                                                      if ((← readReg system_mode) : Bool)
                                                                      then
                                                                        (do
                                                                          writeReg sw_return_rip (some
                                                                            (← readReg decode_pos))
                                                                          writeReg next_event_type (some
                                                                            0b110#3)
                                                                          (deliver_exception 3
                                                                            0x00000000#32
                                                                            EV_SoftwareInt)
                                                                          writeReg next_rip (some
                                                                            (← readReg RIP)))
                                                                      else
                                                                        (do
                                                                          writeReg RIP (← readReg decode_pos)
                                                                          writeReg sw_return_rip (some
                                                                            (← readReg decode_pos))
                                                                          (pure (__software_interrupt
                                                                              0x03#8))))
                                                                  | 205 =>
                                                                    (do
                                                                      let imm ← do (fetch 1)
                                                                      if ((← (redirect_vm86_interrupt
                                                                             (BitVec.toNatInt imm)
                                                                             (← readReg decode_pos))) : Bool)
                                                                      then (pure ())
                                                                      else
                                                                        (do
                                                                          if ((← readReg system_mode) : Bool)
                                                                          then
                                                                            (do
                                                                              writeReg sw_return_rip (some
                                                                                (← readReg decode_pos))
                                                                              (deliver_exception
                                                                                (BitVec.toNatInt imm)
                                                                                0x00000000#32
                                                                                EV_SoftwareInt)
                                                                              writeReg next_rip (some
                                                                                (← readReg RIP)))
                                                                          else
                                                                            (do
                                                                              writeReg RIP (← readReg decode_pos)
                                                                              writeReg sw_return_rip (some
                                                                                (← readReg decode_pos))
                                                                              (pure (__software_interrupt
                                                                                  imm)))))
                                                                  | 206 =>
                                                                    (do
                                                                      if (((← readReg cur_mode) == LongMode) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      if (((← readReg OF) == 1#1) : Bool)
                                                                      then
                                                                        (do
                                                                          if ((← readReg system_mode) : Bool)
                                                                          then
                                                                            (do
                                                                              writeReg sw_return_rip (some
                                                                                (← readReg decode_pos))
                                                                              writeReg next_event_type (some
                                                                                0b110#3)
                                                                              (deliver_exception
                                                                                EXN_OF 0x00000000#32
                                                                                EV_SoftwareInt)
                                                                              writeReg next_rip (some
                                                                                (← readReg RIP)))
                                                                          else
                                                                            (do
                                                                              writeReg RIP (← readReg decode_pos)
                                                                              writeReg sw_return_rip (some
                                                                                (← readReg decode_pos))
                                                                              (pure (__software_interrupt
                                                                                  0x04#8))))
                                                                      else (pure ()))
                                                                  | 207 =>
                                                                    (do
                                                                      writeReg nmi_blocked ((← readReg nmi_blocked) && ((← readReg vendor) == Vendor_AMD))
                                                                      (exec_iret (← (opsize pfx)))
                                                                      writeReg nmi_blocked false
                                                                      writeReg umonitor_armed false)
                                                                  | 208 =>
                                                                    (do
                                                                      let (reg_field, dest) ← do
                                                                        (fetch_modrm_raw pfx)
                                                                      (exec_shift_rm reg_field dest
                                                                        0x01#8 8))
                                                                  | 209 =>
                                                                    (do
                                                                      let os ← do (opsize pfx)
                                                                      let (reg_field, dest) ← do
                                                                        (fetch_modrm_raw pfx)
                                                                      (exec_shift_rm reg_field dest
                                                                        0x01#8 os))
                                                                  | 210 =>
                                                                    (do
                                                                      let (reg_field, dest) ← do
                                                                        (fetch_modrm_raw pfx)
                                                                      let count ← (( do
                                                                        (read_gpr (os := 8) RCX) ) :
                                                                        SailM byte )
                                                                      (exec_shift_rm reg_field dest
                                                                        count 8))
                                                                  | 211 =>
                                                                    (do
                                                                      let os ← do (opsize pfx)
                                                                      let (reg_field, dest) ← do
                                                                        (fetch_modrm_raw pfx)
                                                                      let count ← (( do
                                                                        (read_gpr (os := 8) RCX) ) :
                                                                        SailM byte )
                                                                      (exec_shift_rm reg_field dest
                                                                        count os))
                                                                  | 212 =>
                                                                    (do
                                                                      if (((← readReg cur_mode) == LongMode) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      let imm ← do (fetch 1)
                                                                      if ((imm == 0x00#8) : Bool)
                                                                      then (raise_DE ())
                                                                      else (pure ())
                                                                      let temp_al ← (( do
                                                                        (read_gpr (os := 8) RAX) ) :
                                                                        SailM byte )
                                                                      let divisor :=
                                                                        (BitVec.toNatInt imm)
                                                                      sail_assert (divisor >b 0) "insn_dispatch.sail:2221.26-2221.27"
                                                                      (write_gpr (os := (8 +i 8))
                                                                        RAX
                                                                        ((to_bits (l := 8)
                                                                            (Int.tdiv
                                                                              (BitVec.toNatInt
                                                                                temp_al) divisor)) +++ (to_bits
                                                                            (l := 8)
                                                                            (Int.tmod
                                                                              (BitVec.toNatInt
                                                                                temp_al) divisor))))
                                                                      (update_SF_ZF_PF
                                                                        (← (read_gpr (os := 8) RAX)))
                                                                      writeReg OF (← (undefined_bitvector
                                                                          1))
                                                                      writeReg AF (← (undefined_bitvector
                                                                          1))
                                                                      writeReg CF (← (undefined_bitvector
                                                                          1)))
                                                                  | 213 =>
                                                                    (do
                                                                      if (((← readReg cur_mode) == LongMode) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      let imm ← do (fetch 1)
                                                                      let temp_al ← do
                                                                        (read_gpr (os := 8) RAX)
                                                                      let temp_ah ← do
                                                                        (pure (Sail.BitVec.extractLsb
                                                                            (← (read_gpr
                                                                                (os := 16) RAX)) 15
                                                                            8))
                                                                      let result : byte :=
                                                                        (to_bits (l := 8)
                                                                          (Int.tmod
                                                                            ((BitVec.toNatInt
                                                                                temp_al) +i ((BitVec.toNatInt
                                                                                  temp_ah) *i (BitVec.toNatInt
                                                                                  imm))) 256))
                                                                      (write_gpr (os := (8 +i 8))
                                                                        RAX (0x00#8 +++ result))
                                                                      (update_SF_ZF_PF result)
                                                                      writeReg OF (← (undefined_bitvector
                                                                          1))
                                                                      writeReg AF (← (undefined_bitvector
                                                                          1))
                                                                      writeReg CF (← (undefined_bitvector
                                                                          1)))
                                                                  | 214 =>
                                                                    (do
                                                                      if (((← readReg cur_mode) == LongMode) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      (write_gpr (os := 8) RAX
                                                                        (sign_extend (m := 8)
                                                                          (← readReg CF))))
                                                                  | 215 =>
                                                                    (do
                                                                      let asz ← do
                                                                        (get_address_size pfx)
                                                                      let al ← (( do
                                                                        (pure (zero_extend (m := 64)
                                                                            (← (read_gpr (os := 8)
                                                                                RAX)))) ) : SailM
                                                                        qword )
                                                                      let sum ← (( do
                                                                        (pure ((zero_extend
                                                                              (m := 64)
                                                                              (← (read_gpr
                                                                                  (os := asz) RBX))) + al))
                                                                        ) : SailM qword )
                                                                      let seg : segreg_idx :=
                                                                        match pfx.seg_override with
                                                                        | .some s => s
                                                                        | none => DS
                                                                      let src : MemRef :=
                                                                        { seg := seg
                                                                          addr := (zero_extend
                                                                              (m := 64)
                                                                              (Sail.BitVec.extractLsb
                                                                                sum (asz -i 1) 0)) }
                                                                      (write_gpr (os := 8) RAX
                                                                        (← (read_mem_ref (n := 8)
                                                                            src))))
                                                                  | op =>
                                                                    (do
                                                                      if (((216 ≤b op) && (op ≤b 223)) : Bool)
                                                                      then (dispatch_x87 opcode pfx)
                                                                      else
                                                                        (do
                                                                          match op with
                                                                          | 224 =>
                                                                            (do
                                                                              let rel ← do
                                                                                (fetch 1)
                                                                              let asz ← do
                                                                                (get_address_size
                                                                                  pfx)
                                                                              (exec_loop rel LOOP_ne
                                                                                asz
                                                                                (← (opsize_forced64
                                                                                    pfx))))
                                                                          | 225 =>
                                                                            (do
                                                                              let rel ← do
                                                                                (fetch 1)
                                                                              let asz ← do
                                                                                (get_address_size
                                                                                  pfx)
                                                                              (exec_loop rel LOOP_e
                                                                                asz
                                                                                (← (opsize_forced64
                                                                                    pfx))))
                                                                          | 226 =>
                                                                            (do
                                                                              let rel ← do
                                                                                (fetch 1)
                                                                              let asz ← do
                                                                                (get_address_size
                                                                                  pfx)
                                                                              (exec_loop rel
                                                                                LOOP_always asz
                                                                                (← (opsize_forced64
                                                                                    pfx))))
                                                                          | 227 =>
                                                                            (do
                                                                              let rel ← (( do
                                                                                (pure (sign_extend
                                                                                    (m := 64)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM qword )
                                                                              let asz ← do
                                                                                (get_address_size
                                                                                  pfx)
                                                                              let count_reg ← do
                                                                                (read_gpr
                                                                                  (os := asz) RCX)
                                                                              if ((count_reg == (zeros
                                                                                     (n := (Sail.BitVec.length
                                                                                       count_reg)))) : Bool)
                                                                              then
                                                                                (do
                                                                                  let os ← do
                                                                                    (opsize_forced64
                                                                                      pfx)
                                                                                  (branch_near
                                                                                    (← (relative_target
                                                                                        os rel))))
                                                                              else (pure ()))
                                                                          | 228 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (pure (zero_extend
                                                                                    (m := 16)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM word )
                                                                              (check_io_access port
                                                                                8 true IO_imm)
                                                                              (exec_in port 8))
                                                                          | 229 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (pure (zero_extend
                                                                                    (m := 16)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM word )
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              (check_io_access port
                                                                                os true IO_imm)
                                                                              (exec_in port os))
                                                                          | 230 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (pure (zero_extend
                                                                                    (m := 16)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM word )
                                                                              (check_io_access port
                                                                                8 false IO_imm)
                                                                              (exec_out port 8))
                                                                          | 231 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (pure (zero_extend
                                                                                    (m := 16)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM word )
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              (check_io_access port
                                                                                os false IO_imm)
                                                                              (exec_out port os))
                                                                          | 232 =>
                                                                            (do
                                                                              let rs ← do
                                                                                (opsize_rel pfx)
                                                                              let offset ← (( do
                                                                                (pure (sign_extend
                                                                                    (m := 64)
                                                                                    (← (fetch
                                                                                        (Int.tdiv rs
                                                                                          8))))) ) :
                                                                                SailM qword )
                                                                              let os ← do
                                                                                (opsize_forced64 pfx)
                                                                              (call_near os
                                                                                (← (relative_target
                                                                                    os offset))))
                                                                          | 233 =>
                                                                            (do
                                                                              let os ← do
                                                                                (opsize_forced64 pfx)
                                                                              let rs ← do
                                                                                (opsize_rel pfx)
                                                                              let offset ← (( do
                                                                                (pure (sign_extend
                                                                                    (m := 64)
                                                                                    (← (fetch
                                                                                        (Int.tdiv rs
                                                                                          8))))) ) :
                                                                                SailM qword )
                                                                              (branch_near
                                                                                (← (relative_target
                                                                                    os offset))))
                                                                          | 234 =>
                                                                            (do
                                                                              if (((← readReg cur_mode) == LongMode) : Bool)
                                                                              then (raise_UD ())
                                                                              else (pure ())
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              let offset ← (( do
                                                                                (pure (zero_extend
                                                                                    (m := 64)
                                                                                    (← (fetch
                                                                                        (if ((os == 16) : Bool)
                                                                                        then 2
                                                                                        else 4)))))
                                                                                ) : SailM qword )
                                                                              let selector ← (( do
                                                                                (fetch 2) ) : SailM
                                                                                word )
                                                                              (exec_far_jmp selector
                                                                                offset os))
                                                                          | 235 =>
                                                                            (do
                                                                              let os ← do
                                                                                (opsize_forced64 pfx)
                                                                              let rel ← (( do
                                                                                (pure (sign_extend
                                                                                    (m := 64)
                                                                                    (← (fetch 1))))
                                                                                ) : SailM qword )
                                                                              (branch_near
                                                                                (← (relative_target
                                                                                    os rel))))
                                                                          | 236 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (read_gpr (os := 16)
                                                                                  RDX) ) : SailM
                                                                                word )
                                                                              (check_io_access port
                                                                                8 true IO_dx)
                                                                              (exec_in port 8))
                                                                          | 237 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (read_gpr (os := 16)
                                                                                  RDX) ) : SailM
                                                                                word )
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              (check_io_access port
                                                                                os true IO_dx)
                                                                              (exec_in port os))
                                                                          | 238 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (read_gpr (os := 16)
                                                                                  RDX) ) : SailM
                                                                                word )
                                                                              (check_io_access port
                                                                                8 false IO_dx)
                                                                              (exec_out port 8))
                                                                          | 239 =>
                                                                            (do
                                                                              let port ← (( do
                                                                                (read_gpr (os := 16)
                                                                                  RDX) ) : SailM
                                                                                word )
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              (check_io_access port
                                                                                os false IO_dx)
                                                                              (exec_out port os))
                                                                          | 241 =>
                                                                            (do
                                                                              writeReg DR6 (← (dr6_after_db
                                                                                  true))
                                                                              if ((← readReg system_mode) : Bool)
                                                                              then
                                                                                (do
                                                                                  writeReg sw_return_rip (some
                                                                                    (← readReg decode_pos))
                                                                                  writeReg next_event_type (some
                                                                                    0b101#3)
                                                                                  (deliver_exception
                                                                                    EXN_DB
                                                                                    0x00000000#32
                                                                                    EV_Exception)
                                                                                  writeReg next_rip (some
                                                                                    (← readReg RIP)))
                                                                              else
                                                                                (do
                                                                                  writeReg RIP (← readReg decode_pos)
                                                                                  writeReg sw_return_rip (some
                                                                                    (← readReg decode_pos))
                                                                                  (pure (__software_interrupt
                                                                                      0x01#8))))
                                                                          | 244 =>
                                                                            (do
                                                                              if (((← readReg cur_cpl) != 0) : Bool)
                                                                              then (raise_GP0 ())
                                                                              else (pure ())
                                                                              (vmx_exit_if_hlt ())
                                                                              writeReg RIP (← readReg decode_pos)
                                                                              writeReg system_state SysHalted)
                                                                          | 245 =>
                                                                            writeReg CF (Complement.complement
                                                                              (← readReg CF))
                                                                          | 246 =>
                                                                            (do
                                                                              let (reg_field, dest) ← do
                                                                                (fetch_modrm_raw pfx)
                                                                              (dispatch_group3_byte
                                                                                pfx reg_field dest))
                                                                          | 247 =>
                                                                            (do
                                                                              let os ← do
                                                                                (opsize pfx)
                                                                              let (reg_field, dest) ← do
                                                                                (fetch_modrm_raw pfx)
                                                                              (dispatch_group3 pfx
                                                                                reg_field dest os))
                                                                          | 248 => writeReg CF 0#1
                                                                          | 249 => writeReg CF 1#1
                                                                          | 250 =>
                                                                            (exec_interrupt_flag
                                                                              false)
                                                                          | 251 =>
                                                                            (exec_interrupt_flag
                                                                              true)
                                                                          | 252 => writeReg DF 0#1
                                                                          | 253 => writeReg DF 1#1
                                                                          | 254 =>
                                                                            (do
                                                                              let (reg_field, dest) ← do
                                                                                (fetch_modrm_raw pfx)
                                                                              if ((pfx.has_lock && (reg_field ≥b 2)) : Bool)
                                                                              then (raise_UD ())
                                                                              else (pure ())
                                                                              (check_lock_rm pfx
                                                                                dest false)
                                                                              match reg_field with
                                                                              | 0 =>
                                                                                (write_rm_val
                                                                                  (os := 8) dest
                                                                                  (← (exec_inc
                                                                                      (← (read_rmw
                                                                                          (os := 8)
                                                                                          dest)))))
                                                                              | 1 =>
                                                                                (write_rm_val
                                                                                  (os := 8) dest
                                                                                  (← (exec_dec
                                                                                      (← (read_rmw
                                                                                          (os := 8)
                                                                                          dest)))))
                                                                              | _ => (raise_UD ()))
                                                                          | 255 =>
                                                                            (do
                                                                              let (reg_field, dest) ← do
                                                                                (fetch_modrm_raw pfx)
                                                                              if ((pfx.has_lock && (reg_field ≥b 2)) : Bool)
                                                                              then (raise_UD ())
                                                                              else (pure ())
                                                                              (check_lock_rm pfx
                                                                                dest false)
                                                                              (dispatch_group5
                                                                                reg_field dest pfx))
                                                                          | _ => (raise_UD ())))))))))))))))))))

