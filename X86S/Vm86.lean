import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Regs
import X86S.Rflags
import X86S.Mem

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

def iret_to_vm86 (ip : (BitVec 64)) (cs : (BitVec 16)) (flags : (BitVec 64)) : SailM Unit := do
  if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let sp ← (( do (pop (n := 32)) ) : SailM dword )
  let ss ← (( do (pure (Sail.BitVec.extractLsb (← (pop (n := 32))) 15 0)) ) : SailM word )
  let es ← (( do (pure (Sail.BitVec.extractLsb (← (pop (n := 32))) 15 0)) ) : SailM word )
  let ds ← (( do (pure (Sail.BitVec.extractLsb (← (pop (n := 32))) 15 0)) ) : SailM word )
  let fs ← (( do (pure (Sail.BitVec.extractLsb (← (pop (n := 32))) 15 0)) ) : SailM word )
  let gs ← (( do (pure (Sail.BitVec.extractLsb (← (pop (n := 32))) 15 0)) ) : SailM word )
  if (((← readReg cpu_vm86_iret_limit_gp) && (← do
         (pure (((BitVec.toNatInt ip) >b 65535) || (← do
               (pure ((BitVec.toNatInt ip) >b (BitVec.toNatInt
                     (GetElem?.getElem! (← readReg SegCache) CS).seg_limit)))))))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  writeReg cur_mode Virtual8086Mode
  writeReg cur_cpl 3
  (write_rflags flags)
  writeReg RF (BitVec.access flags 16)
  writeReg VIF (BitVec.access flags 19)
  writeReg VIP (BitVec.access flags 20)
  (load_vm86_segment CS cs)
  (load_vm86_segment SS ss)
  (load_vm86_segment ES es)
  (load_vm86_segment DS ds)
  (load_vm86_segment FS fs)
  (load_vm86_segment GS gs)
  (write_gpr (os := 32) RSP sp)
  writeReg next_rip (some (zero_extend (m := 64) (Sail.BitVec.extractLsb ip 15 0)))

/-- Type quantifiers: os : Nat, List.elem os [16, 32] -/
def iret_in_vm86 (os : Nat) : SailM Unit := do
  let virtualize ← do (pure ((← readReg IOPL) != 0b11#2))
  if ((virtualize && (((BitVec.access (← readReg CR4) 0) == 0#1) || ((os != 16) && ((← readReg vendor) == Vendor_Intel)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let (ip, cs, image) ← do (pop_iret_frame os)
  let flags : qword := image
  if (((BitVec.toNatInt ip) >b 65535) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let flags ← (( do
    if (virtualize : Bool)
    then
      (do
        if (((os != 16) || (((BitVec.access flags 8) == 1#1) || (((← readReg VIP) == 1#1) && ((BitVec.access
                     flags 9) == 1#1)))) : Bool)
        then (raise_GP0 ())
        else (pure ())
        writeReg VIF (BitVec.access flags 9)
        (pure (BitVec.update flags 9 (← readReg IF_flag))))
    else (pure flags) ) : SailM (BitVec 64) )
  let flags ← (pure (Sail.BitVec.updateSubrange flags 13 12 (← readReg IOPL)))
  let flags ← (( do
    if ((os == 16) : Bool)
    then
      (do
        let flags ← (pure (BitVec.update flags 18 (← readReg AC_flag)))
        (pure (BitVec.update flags 21 (← readReg ID))))
    else (pure flags) ) : SailM (BitVec 64) )
  (write_rflags flags)
  if ((os == 32) : Bool)
  then writeReg RF (BitVec.access flags 16)
  else (pure ())
  (load_vm86_segment CS cs)
  writeReg next_rip (some ip)

/-- Type quantifiers: nbytes : Nat, 1 ≤ nbytes ∧ nbytes ≤ 4 -/
def check_io_permission (port : (BitVec 16)) (nbytes : Nat) : SailM Unit := do
  if (((bne (← readReg cur_mode) RealMode) && (((← readReg cur_mode) == Virtual8086Mode) || (← do
           (pure ((← readReg cur_cpl) >b (BitVec.toNatInt (← readReg IOPL))))))) : Bool)
  then
    (do
      if (((BitVec.toNatInt (← readReg TR_limit)) <b 103) : Bool)
      then (raise_GP0 ())
      else (pure ())
      let map_base ← (( do (read_mem_implicit (n := 16) (BitVec.addInt (← readReg TR_base) 102))
        ) : SailM word )
      let offset :=
        ((BitVec.toNatInt map_base) +i (BitVec.toNatInt (Sail.BitVec.extractLsb port 15 3)))
      if (((offset +i 1) >b (BitVec.toNatInt (← readReg TR_limit))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      let permissions ← (( do
        (read_mem_implicit (n := 16) (BitVec.addInt (← readReg TR_base) offset)) ) : SailM word )
      let mask : word := (BitVec.subInt (shiftl 0x0001#16 nbytes) 1)
      if ((((shiftr permissions (BitVec.toNatInt (Sail.BitVec.extractLsb port 2 0))) &&& mask) != (zeros
             (n := 16))) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  else (pure ())

/-- Type quantifiers: k_ex1350236_ : Bool -/
def exec_interrupt_flag (enable : Bool) : SailM Unit := do
  if ((((← readReg cur_mode) == RealMode) || (← do
         (pure ((← readReg cur_cpl) ≤b (BitVec.toNatInt (← readReg IOPL)))))) : Bool)
  then
    (do
      if ((enable && ((← readReg IF_flag) == 0#1)) : Bool)
      then writeReg sti_shadow 2
      else (pure ())
      writeReg IF_flag (if (enable : Bool)
      then 1#1
      else 0#1))
  else
    (do
      let virtualize ← do
        (pure (((← readReg cur_cpl) == 3) && (← do
              if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
              then (pure ((BitVec.access (← readReg CR4) 0) == 1#1))
              else (pure ((BitVec.access (← readReg CR4) 1) == 1#1)))))
      if (((! virtualize) || (enable && ((← readReg VIP) == 1#1))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      writeReg VIF (if (enable : Bool)
      then 1#1
      else 0#1))

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def redirect_vm86_interrupt (vec : Nat) (return_ip : (BitVec 64)) : SailM Bool := SailME.run do
  if ((bne (← readReg cur_mode) Virtual8086Mode) : Bool)
  then (pure false)
  else
    (do
      if (((BitVec.access (← readReg CR4) 0) == 1#1) : Bool)
      then
        (do
          if (((BitVec.toNatInt (← readReg TR_limit)) <b 103) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let map_base ← (( do
            (read_mem_implicit (n := 16) (BitVec.addInt (← readReg TR_base) 102)) ) : SailME Bool
            word )
          let base : Nat := (BitVec.toNatInt map_base)
          let vec_bits : byte := (to_bits (l := 8) vec)
          let offset := ((base -i 32) +i (BitVec.toNatInt (Sail.BitVec.extractLsb vec_bits 7 3)))
          if (((offset <b 0) || (← do
                 (pure (offset >b (BitVec.toNatInt (← readReg TR_limit)))))) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let entry ← (( do
            (read_mem_implicit (n := 8) (BitVec.addInt (← readReg TR_base) offset)) ) : SailME
            Bool byte )
          if (((BitVec.access entry (BitVec.toNatInt (Sail.BitVec.extractLsb vec_bits 2 0))) == 0#1) : Bool)
          then
            SailME.throw (← do
                let target ← (( do (read_mem_implicit (n := 32) (to_bits (l := 64) (vec *i 4))) )
                  : SailME Bool dword )
                let flags0 ← (( do (pure (Sail.BitVec.extractLsb (← (read_rflags ())) 15 0)) ) :
                  SailME Bool word )
                let flags ← (( do
                  if (((← readReg IOPL) != 0b11#2) : Bool)
                  then do
                    (pure (Sail.BitVec.updateSubrange (BitVec.update flags0 9 (← readReg VIF)) 13
                        12 0b11#2))
                  else (pure flags0) ) : SailME Bool word )
                (push (n := 16) flags)
                (push (n := 16) (← (read_segreg CS)))
                (push (n := ((15 -i 0) +i 1)) (Sail.BitVec.extractLsb return_ip 15 0))
                if (((← readReg IOPL) == 0b11#2) : Bool)
                then writeReg IF_flag 0#1
                else writeReg VIF 0#1
                writeReg TF 0#1
                (load_vm86_segment CS (Sail.BitVec.extractLsb target 31 16))
                writeReg next_rip (some (zero_extend (m := 64) (Sail.BitVec.extractLsb target 15 0)))
                writeReg event_delivered true
                (pure true))
          else (pure ()))
      else (pure ())
      if (((← readReg IOPL) != 0b11#2) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (pure false))

