import X86S.Prelude
import X86S.Extern
import X86S.Regs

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

def undefined_PTCKind (_ : Unit) : SailM PTCKind := do
  (internal_pick [PTC_Paging32, PTC_PAE, PTC_Paging4, PTC_Paging5, PTC_EPT])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def PTCKind_of_num (arg_ : Nat) : PTCKind :=
  match arg_ with
  | 0 => PTC_Paging32
  | 1 => PTC_PAE
  | 2 => PTC_Paging4
  | 3 => PTC_Paging5
  | _ => PTC_EPT

def num_of_PTCKind (arg_ : PTCKind) : Int :=
  match arg_ with
  | .PTC_Paging32 => 0
  | .PTC_PAE => 1
  | .PTC_Paging4 => 2
  | .PTC_Paging5 => 3
  | .PTC_EPT => 4

def undefined_ptc_entry (_ : Unit) : SailM ptc_entry := do
  (pure { ptc_kind := ← (undefined_PTCKind ())
          ptc_vpid := ← (undefined_bitvector 16)
          ptc_pcid := ← (undefined_bitvector 12)
          ptc_combined := ← (undefined_bool ())
          ptc_ep4ta := ← (undefined_bitvector 64)
          ptc_level := ← (undefined_range 0 4)
          ptc_mask := ← (undefined_bitvector 64)
          ptc_addr := ← (undefined_bitvector 64)
          ptc_entry := ← (undefined_bitvector 64)
          ptc_rights := ← (undefined_bitvector 64)
          ptc_leaf := ← (undefined_bool ())
          ptc_global := ← (undefined_bool ()) })

def ptc_invalidate_pcid (pcid : (BitVec 12)) : SailM Unit := do
  (ptc_invalidate { (← (ptc_sel_linear ())) with sel_pcid := (some pcid), sel_globals := false })

def ptc_vmx_transition (_ : Unit) : SailM Unit := do
  if ((! (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
             (← readReg vmcs).secondary_proc_controls 5) == 1#1))) : Bool)
  then (ptc_invalidate { (ptc_sel_all ()) with sel_vpid := (some 0x0000#16) })
  else (pure ())

/-- Type quantifiers: n : Nat, n > 0 -/
def phys_read {n : _} (addr : (BitVec 64)) : SailM (BitVec n) := do
  (phys_read_acc (n := n) acc_implicit addr)

/-- Type quantifiers: n : Nat, n > 0 -/
def phys_write {n : _} (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  (phys_write_acc (n := n) acc_implicit addr data)

/-- Type quantifiers: n : Nat, n > 0 -/
def host_phys_read {n : _} (addr : (BitVec 64)) : SailM (BitVec n) := do
  (mem_read_event (n := n) acc_implicit (← (a20_mask addr)))

/-- Type quantifiers: n : Nat, n > 0 -/
def host_phys_write {n : _} (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  (mem_write_event (n := n) acc_implicit (← (a20_mask addr)) data)

def pae_pdptes_ok (entries : (BitVec 256)) : Bool :=
  (! ((pae_invalid_pdpte (Sail.BitVec.extractLsb entries 63 0)) || ((pae_invalid_pdpte
          (Sail.BitVec.extractLsb entries 127 64)) || ((pae_invalid_pdpte
            (Sail.BitVec.extractLsb entries 191 128)) || (pae_invalid_pdpte
            (Sail.BitVec.extractLsb entries 255 192))))))

def read_pae_pdptes (cr3 : (BitVec 64)) : SailM (BitVec 256) := do
  let base : qword := (cr3 &&& 0x00000000FFFFFFE0#64)
  let e0 ← (( do (phys_read_acc (n := 64) acc_ttw base) ) : SailM qword )
  let e1 ← (( do (phys_read_acc (n := 64) acc_ttw (BitVec.addInt base 8)) ) : SailM qword )
  let e2 ← (( do (phys_read_acc (n := 64) acc_ttw (BitVec.addInt base 16)) ) : SailM qword )
  let e3 ← (( do (phys_read_acc (n := 64) acc_ttw (BitVec.addInt base 24)) ) : SailM qword )
  (pure (e3 +++ (e2 +++ (e1 +++ e0))))

def load_pae_pdptes (cr3 : (BitVec 64)) : SailM Unit := do
  let entries ← do (read_pae_pdptes cr3)
  if ((! (pae_pdptes_ok entries)) : Bool)
  then (raise_GP0 ())
  else (pure ())
  writeReg pae_pdptes (some entries)

def pae_pdptes_of_vector (v : (Vector (BitVec 64) 4)) : (BitVec 256) :=
  ((GetElem?.getElem! v 3) +++ ((GetElem?.getElem! v 2) +++ ((GetElem?.getElem! v 1) +++ (GetElem?.getElem!
          v 0))))

def pae_pdptes_to_vector (e : (BitVec 256)) : (Vector (BitVec 64) 4) :=
  #v[(Sail.BitVec.extractLsb e 63 0), (Sail.BitVec.extractLsb e 127 64), (Sail.BitVec.extractLsb e
      191 128), (Sail.BitVec.extractLsb e 255 192)]

def pae_paging (cr0 : (BitVec 64)) (cr4 : (BitVec 64)) (lma : (BitVec 1)) : Bool :=
  (((BitVec.access cr0 31) == 1#1) && (((BitVec.access cr4 5) == 1#1) && (lma == 0#1)))

def efer_write_ok (v : (BitVec 64)) : SailM Bool := do
  (pure (((v &&& 0xFFFFFFFFFFFFF2FE#64) == (zeros (n := 64))) && (((BitVec.access (← readReg CR0)
            31) == 0#1) || ((BitVec.access v 8) == (BitVec.access (← readReg EFER) 8)))))

def efer_write (v : (BitVec 64)) : SailM Unit := do
  let e := v
  let e ← (pure (BitVec.update e 10 (BitVec.access (← readReg EFER) 10)))
  writeReg EFER e
  (pure (__tlb_flush ()))

