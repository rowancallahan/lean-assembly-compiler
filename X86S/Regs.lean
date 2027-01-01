import X86S.X86S
import X86S.Flow
import X86S.Vector
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes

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

/-- Type quantifiers: idx : Nat, os : Nat, List.elem os [8, 16, 32, 64], 0 ≤ idx ∧ idx ≤ 15 -/
def read_gpr {os : _} (idx : Nat) : SailM (BitVec os) := do
  match os with
  | 8 => (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 7 0))
  | 16 => (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 15 0))
  | 32 => (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 31 0))
  | _ => (pure (GetElem?.getElem! (← readReg GPR) idx))

def gpr32_result (v : (BitVec 32)) : SailM (BitVec 64) := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (pure (zero_extend (m := 64) v))
  else do
    (pure ((← do
          (undefined_bitvector 32)) +++ v))

/-- Type quantifiers: idx : Nat, os : Nat, List.elem os [8, 16, 32, 64], 0 ≤ idx ∧ idx ≤ 15 -/
def write_gpr {os : _} (idx : Nat) (v : (BitVec os)) : SailM Unit := do
  match os with
  | 8 =>
    writeReg GPR (vectorUpdate (← readReg GPR) idx
      ((Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 63 8) +++ v))
  | 16 =>
    writeReg GPR (vectorUpdate (← readReg GPR) idx
      ((Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 63 16) +++ v))
  | 32 => writeReg GPR (vectorUpdate (← readReg GPR) idx (← (gpr32_result v)))
  | _ => writeReg GPR (vectorUpdate (← readReg GPR) idx v)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def read_gpr_ref {os : _} (r : GPRRef) : SailM (BitVec os) := do
  let idx := r.gpr_idx
  if ((os == 8) : Bool)
  then
    (do
      if (((! r.has_rex) && ((4 ≤b idx) && (idx ≤b 7))) : Bool)
      then (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) (idx -i 4)) 15 8))
      else (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg GPR) idx) 7 0)))
  else (read_gpr (os := os) idx)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def write_gpr_ref {os : _} (r : GPRRef) (v : (BitVec os)) : SailM Unit := do
  let idx := r.gpr_idx
  if ((os == 8) : Bool)
  then
    (do
      if (((! r.has_rex) && ((4 ≤b idx) && (idx ≤b 7))) : Bool)
      then
        writeReg GPR (vectorUpdate (← readReg GPR) (idx -i 4)
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg GPR) (idx -i 4)) 15 8 v))
      else
        writeReg GPR (vectorUpdate (← readReg GPR) idx
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg GPR) idx) 7 0 v)))
  else (write_gpr (os := os) idx v)

/-- Type quantifiers: k_n : Nat, k_n ≥ 7 -/
def ad_bits_to_set (pte : (BitVec k_n)) (access : PTAccess) : (BitVec k_n) :=
  let set : (BitVec k_n) := (zeros (n := (Sail.BitVec.length pte)))
  let set : (BitVec k_n) :=
    if (((BitVec.access pte 5) == 0#1) : Bool)
    then (BitVec.update set 5 1#1)
    else set
  if ((((access == PT_Write) || (access == PT_ImplicitWrite)) && ((BitVec.access pte 6) == 0#1)) : Bool)
  then (BitVec.update set 6 1#1)
  else set

def check_pte_permissions (pte : (BitVec 64)) (access : PTAccess) : SailM Bool := do
  let rw := (BitVec.access pte 1)
  let us := (BitVec.access pte 2)
  let xd := (BitVec.access pte 63)
  if ((access == PT_Implicit) : Bool)
  then (pure true)
  else
    (do
      if ((access == PT_ImplicitWrite) : Bool)
      then (pure ((rw == 1#1) || ((BitVec.access (← readReg CR0) 16) == 0#1)))
      else
        (do
          if ((((← readReg cur_cpl) == 3) && (us == 0#1)) : Bool)
          then (pure false)
          else
            (do
              if ((((access == PT_Write) || (access == PT_ImplicitWrite)) && (rw == 0#1)) : Bool)
              then
                (do
                  if (((← readReg cur_cpl) == 3) : Bool)
                  then (pure false)
                  else (pure ((BitVec.access (← readReg CR0) 16) == 0#1)))
              else
                (do
                  if (((access == PT_Execute) && ((xd == 1#1) && ((BitVec.access (← readReg EFER)
                             11) == 1#1))) : Bool)
                  then (pure false)
                  else (pure true)))))

def combine_rights (rights : (BitVec 64)) (pte : (BitVec 64)) : (BitVec 64) :=
  ((rights &&& (pte ||| 0xFFFFFFFFFFFFFFF9#64)) ||| (pte &&& 0x8000000000000000#64))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def leaf_frame (kind : PTCKind) (level : Nat) (pte : (BitVec 64)) : (BitVec 64) :=
  if ((kind == PTC_Paging32) : Bool)
  then
    (if ((level == 1) : Bool)
    then
      ((pte &&& 0x00000000FFC00000#64) ||| (((zero_extend (m := 64)
            (Sail.BitVec.extractLsb pte 20 13)) : qword) <<< 32))
    else (pte &&& 0x00000000FFFFF000#64))
  else (pte &&& 0x000FFFFFFFFFF000#64)

/-- Type quantifiers: k_ex1349542_ : Bool, k_ex1349541_ : Bool -/
def mk_pf_error (access : PTAccess) (present : Bool) (reserved : Bool) : SailM (BitVec 32) := do
  let ec : dword := 0x00000000#32
  let ec : dword := (BitVec.update ec 0 (bool_to_bit present))
  let ec : (BitVec 32) :=
    if (((access == PT_Write) || (access == PT_ImplicitWrite)) : Bool)
    then (BitVec.update ec 1 1#1)
    else ec
  let ec ← (( do
    if ((((← readReg cur_cpl) == 3) && ((bne access PT_Implicit) && (bne access PT_ImplicitWrite))) : Bool)
    then (pure (BitVec.update ec 2 1#1))
    else (pure ec) ) : SailM (BitVec 32) )
  let ec : dword := (BitVec.update ec 3 (bool_to_bit reserved))
  if (((access == PT_Execute) && (((BitVec.access (← readReg CR4) 20) == 1#1) || (((BitVec.access
               (← readReg CR4) 5) == 1#1) && ((BitVec.access (← readReg EFER) 11) == 1#1)))) : Bool)
  then (pure (BitVec.update ec 4 1#1))
  else (pure ec)

def ptc_cur_pcid (_ : Unit) : SailM (BitVec 12) := do
  if (((BitVec.access (← readReg CR4) 17) == 1#1) : Bool)
  then (pure (Sail.BitVec.extractLsb (← readReg CR3) 11 0))
  else (pure (zeros (n := 12)))

def ptc_selected (s : ptc_sel) (e : ptc_entry) : Bool :=
  let vpid_ok : Bool :=
    match s.sel_vpid with
    | .some v => (e.ptc_vpid == v)
    | none => true
  let pcid_ok : Bool :=
    if (e.ptc_global : Bool)
    then s.sel_globals
    else
      (match s.sel_pcid with
      | .some p => (e.ptc_pcid == p)
      | none => true)
  let combined_ok : Bool :=
    match s.sel_combined with
    | .some c => (e.ptc_combined == c)
    | none => true
  let ep4ta_ok : Bool :=
    match s.sel_ep4ta with
    | .some x => (e.ptc_ep4ta == x)
    | none => true
  let addr_ok : Bool :=
    match s.sel_addr with
    | .some a => ((a &&& e.ptc_mask) == e.ptc_addr)
    | none => true
  let leaf_ok : Bool :=
    match s.sel_leaf with
    | .some b => (e.ptc_leaf == b)
    | none => true
  (((e.ptc_kind == PTC_EPT) == s.sel_ept) && (vpid_ok && (((! s.sel_not_vpid0) || (e.ptc_vpid != (zeros
              (n := 16)))) && (pcid_ok && (combined_ok && (ep4ta_ok && (addr_ok && leaf_ok)))))))

def ptc_remove (s : ptc_sel) (l : (List ptc_entry)) : (List ptc_entry) :=
  match l with
  | [] => []
  | (e :: rest) =>
    (if ((ptc_selected s e) : Bool)
    then (ptc_remove s rest)
    else (e :: (ptc_remove s rest)))

def ptc_invalidate (s : ptc_sel) : SailM Unit := do
  writeReg ptc (ptc_remove s (← readReg ptc))

def ptc_cur_ep4ta (_ : Unit) : SailM (BitVec 64) := do
  (pure ((← readReg vmcs).ept_pointer &&& 0x000FFFFFFFFFF000#64))

def ptc_cur_vpid (_ : Unit) : SailM (BitVec 16) := do
  if (((← readReg in_vmx_non_root) && (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
             (← readReg vmcs).secondary_proc_controls 5) == 1#1))) : Bool)
  then (pure (← readReg vmcs).vpid)
  else (pure (zeros (n := 16)))

def ptc_sel_all (_ : Unit) : ptc_sel :=
  { sel_ept := false
    sel_vpid := none
    sel_not_vpid0 := false
    sel_pcid := none
    sel_globals := true
    sel_combined := none
    sel_ep4ta := none
    sel_addr := none
    sel_leaf := none }

def ptc_sel_linear (_ : Unit) : SailM ptc_sel := do
  let ep4ta ← (( do
    if ((← readReg ept_active) : Bool)
    then (pure (some (← (ptc_cur_ep4ta ()))))
    else (pure none) ) : SailM (Option qword) )
  (pure { (ptc_sel_all ()) with sel_vpid := ← (pure (some (← (ptc_cur_vpid ())))), sel_combined := ← (pure (some (← readReg ept_active))), sel_ep4ta := ep4ta })

/-- Type quantifiers: k_a : Type -/
def page_fault (linear : (BitVec 64)) (err : (BitVec 32)) : SailM k_a := do
  if ((! (← readReg ptc_speculating)) : Bool)
  then
    (ptc_invalidate
      { (← (ptc_sel_linear ())) with sel_pcid := ← (pure (some (← (ptc_cur_pcid ())))), sel_globals := false, sel_addr := (some linear) })
  else (pure ())
  writeReg pf_prev_cr2 (← readReg CR2)
  writeReg CR2 linear
  sailThrow ((Fault (EXN_PF, err)))

def a20_mask (addr : (BitVec 64)) : SailM (BitVec 64) := do
  if (((! (← readReg a20_enabled)) && (← readReg system_mode)) : Bool)
  then (pure (addr &&& 0xFFFFFFFFFFEFFFFF#64))
  else (pure addr)

def ept_enabled (_ : Unit) : SailM Bool := do
  readReg ept_active

def ptc_sel_ept (_ : Unit) : ptc_sel :=
  { (ptc_sel_all ()) with sel_ept := true }

/-- Type quantifiers: k_a : Type -/
def ept_misconfig (gpa : (BitVec 64)) : SailM k_a := do
  if ((! (← readReg ptc_speculating)) : Bool)
  then
    (ptc_invalidate
      { (ptc_sel_ept ()) with sel_ep4ta := ← (pure (some (← (ptc_cur_ep4ta ())))), sel_addr := (some gpa) })
  else (pure ())
  writeReg vmcs { (← readReg vmcs) with guest_physical_address := gpa }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
  let qual ← (( do (undefined_bitvector 64) ) : SailM qword )
  sailThrow ((VMExit (VMEXIT_EPT_MISCONFIG, qual)))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def ept_misconfigured (level : Nat) (epte : (BitVec 64)) : Bool :=
  let m : Nat := 39
  let leaf : Bool :=
    ((level == 0) || (((level == 1) || (level == 2)) && ((BitVec.access epte 7) == 1#1)))
  let mt : (BitVec 3) := (Sail.BitVec.extractLsb epte 5 3)
  ((((BitVec.access epte 1) == 1#1) && ((BitVec.access epte 0) == 0#1)) || (((epte &&& ((((ones
                (n := 64)) : qword) <<< m) &&& 0x000FFFFFFFFFFFFF#64)) != (zeros (n := 64))) || (((! leaf) && ((Sail.BitVec.extractLsb
              epte 7 3) != 0b00000#5)) || ((leaf && ((mt == 0b010#3) || ((mt == 0b011#3) || (mt == 0b111#3)))) || (((level == 2) && (leaf && ((epte &&& 0x000000003FFFF000#64) != (zeros
                    (n := 64))))) || ((level == 1) && (leaf && ((epte &&& 0x00000000001FF000#64) != (zeros
                    (n := 64))))))))))

/-- Type quantifiers: k_a : Type -/
def ept_violation (gpa : (BitVec 64)) (qual : (BitVec 64)) : SailM k_a := do
  if ((! (← readReg ptc_speculating)) : Bool)
  then
    (ptc_invalidate
      { (ptc_sel_ept ()) with sel_ep4ta := ← (pure (some (← (ptc_cur_ep4ta ())))), sel_addr := (some gpa) })
  else (pure ())
  writeReg vmcs { (← readReg vmcs) with guest_physical_address := gpa }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
  sailThrow ((VMExit (VMEXIT_EPT_VIOLATION, qual)))

def ept_violation_qual (access : PTAccess) (rwx : (BitVec 3)) : (BitVec 64) :=
  let qual : qword := (zeros (n := 64))
  let qual : (BitVec 64) :=
    if (((access == PT_Read) || (access == PT_Implicit)) : Bool)
    then (BitVec.update qual 0 1#1)
    else qual
  let qual : (BitVec 64) :=
    if (((access == PT_Write) || (access == PT_ImplicitWrite)) : Bool)
    then (BitVec.update qual 1 1#1)
    else qual
  let qual : (BitVec 64) :=
    if ((access == PT_Execute) : Bool)
    then (BitVec.update qual 2 1#1)
    else qual
  (Sail.BitVec.updateSubrange qual 5 3 rwx)

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def __monomorphize (bv : (BitVec k_n)) : (BitVec k_n) :=
  bv

def __monomorphize_reads : Bool := false

/-- Type quantifiers: n : Nat, n > 0 -/
def mem_read_event {n : _} (acc : x86_mem_acc) (addr : (BitVec 64)) : SailM (BitVec n) := do
  let nbytes := (Int.tdiv n 8)
  sail_assert ((nbytes >b 0) && ((8 *i nbytes) == n)) "memory accesses are whole bytes"
  let req : (Mem_request nbytes 0 64 Unit x86_mem_acc) :=
    { access_kind := acc
      address := addr
      address_space := ()
      size := nbytes
      num_tag := 0 }
  match (← (sail_mem_read req)) with
  | .Ok (bytes, _) => (pure (from_bytes_le (n := (Int.ediv n 8)) bytes))
  | .Err () =>
    (do
      sail_assert false "memory read aborted"
      throw Error.Exit)

def ptc_choose (_ : Unit) : SailM Bool := do
  let b ← (( do (undefined_bool ()) ) : SailM Bool )
  (pure (b || (← readReg ptc_always)))

/-- Type quantifiers: k_ex1349787_ : Bool, level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def ptc_fill (kind : PTCKind) (level : Nat) (mask : (BitVec 64)) (addr : (BitVec 64)) (entry : (BitVec 64)) (rights : (BitVec 64)) (leaf : Bool) : SailM Unit := do
  if ((← (ptc_choose ())) : Bool)
  then
    (do
      let lin : Bool := (bne kind PTC_EPT)
      let e ← (( do
        (pure { ptc_kind := kind
                ptc_vpid := ← if (lin : Bool)
                  then (ptc_cur_vpid ())
                  else (pure (zeros (n := 16)))
                ptc_pcid := ← if (lin : Bool)
                  then (ptc_cur_pcid ())
                  else (pure (zeros (n := 12)))
                ptc_combined := ← (pure (lin && (← readReg ept_active)))
                ptc_ep4ta := ← if (((← readReg ept_active) || (! lin)) : Bool)
                  then (ptc_cur_ep4ta ())
                  else (pure (zeros (n := 64)))
                ptc_level := level
                ptc_mask := mask
                ptc_addr := addr
                ptc_entry := entry
                ptc_rights := rights
                ptc_leaf := leaf
                ptc_global := ← (pure (lin && (leaf && (((BitVec.access entry 8) == 1#1) && ((BitVec.access
                              (← readReg CR4) 7) == 1#1))))) }) ) : SailM ptc_entry )
      writeReg ptc (e :: (← readReg ptc)))
  else (pure ())

def acc_ttw : x86_mem_acc :=
  { access_type := AT_ttw
    locked := false }

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def ept_walk (gpa : (BitVec 64)) (access : PTAccess) (table_base : (BitVec 64)) (level : Nat) (rwx : (BitVec 3)) (cached : (Option ptc_entry)) : SailM (BitVec 64) := do
  let shift : Nat := (12 +i (9 *i level))
  let fresh : Bool :=
    match cached with
    | .some _ => false
    | none => true
  let epte ← (( do
    match cached with
    | .some e => (pure e.ptc_entry)
    | none =>
      (mem_read_event (n := 64) acc_ttw
        (table_base + (shiftl ((shiftr gpa shift) &&& 0x00000000000001FF#64) 3))) ) : SailM qword )
  let rights : (BitVec 3) := (rwx &&& (Sail.BitVec.extractLsb epte 2 0))
  if (((Sail.BitVec.extractLsb epte 2 0) == 0b000#3) : Bool)
  then (ept_violation gpa (ept_violation_qual access rights))
  else (pure ())
  if ((fresh && (ept_misconfigured level epte)) : Bool)
  then (ept_misconfig gpa)
  else (pure ())
  let is_leaf : Bool :=
    ((level == 0) || (((level == 1) || (level == 2)) && ((BitVec.access epte 7) == 1#1)))
  let mask : qword := (shiftl (ones (n := 64)) shift)
  if (fresh : Bool)
  then (ptc_fill PTC_EPT level mask (gpa &&& mask) epte (zero_extend (m := 64) rwx) is_leaf)
  else (pure ())
  if (is_leaf : Bool)
  then
    (do
      let denied : Bool :=
        match access with
        | .PT_Read => ((BitVec.access rights 0) == 0#1)
        | .PT_Write => ((BitVec.access rights 1) == 0#1)
        | .PT_Execute => ((BitVec.access rights 2) == 0#1)
        | .PT_Implicit => ((BitVec.access rights 0) == 0#1)
        | .PT_ImplicitWrite => ((BitVec.access rights 1) == 0#1)
      if (denied : Bool)
      then (ept_violation gpa (ept_violation_qual access rights))
      else (pure ())
      (pure ((epte &&& (0x000FFFFFFFFFF000#64 &&& mask)) ||| (gpa &&& (Complement.complement mask)))))
  else
    (do
      if ((level >b 0) : Bool)
      then (ept_walk gpa access (epte &&& 0x000FFFFFFFFFF000#64) (level -i 1) rights none)
      else (ept_violation gpa (ept_violation_qual access rights)))
termination_by (let (_, _, _, level, _, _) := (gpa, access, table_base, level, rwx, cached)
level).toNat

/-- Type quantifiers: k_ex1349790_ : Bool -/
def ptc_usable (e : ptc_entry) (kind : PTCKind) (addr : (BitVec 64)) (write : Bool) : SailM Bool := do
  let context ← (( do
    if ((kind == PTC_EPT) : Bool)
    then (pure ((e.ptc_kind == PTC_EPT) && (e.ptc_ep4ta == (← (ptc_cur_ep4ta ())))))
    else do
      (pure ((bne e.ptc_kind PTC_EPT) && (((e.ptc_kind == kind) || e.ptc_leaf) && ((e.ptc_vpid == (← (ptc_cur_vpid
                    ()))) && ((e.ptc_combined == (← readReg ept_active)) && (((! (← readReg ept_active)) || (e.ptc_ep4ta == (← (ptc_cur_ep4ta
                          ())))) && (e.ptc_global || (e.ptc_pcid == (← (ptc_cur_pcid ()))))))))))
    ) : SailM Bool )
  (pure (context && (((addr &&& e.ptc_mask) == e.ptc_addr) && ((! (write && e.ptc_leaf)) || ((BitVec.access
              e.ptc_entry 6) == 1#1)))))

/-- Type quantifiers: k_ex1349792_ : Bool, k_ex1349791_ : Bool -/
def ptc_find (l : (List ptc_entry)) (kind : PTCKind) (addr : (BitVec 64)) (write : Bool) (leaf : Bool) : SailM (Option ptc_entry) := do
  match l with
  | [] => (pure none)
  | (e :: rest) =>
    (do
      if (((e.ptc_leaf == leaf) && ((← (ptc_usable e kind addr write)) && (← (ptc_choose ())))) : Bool)
      then (pure (some e))
      else (ptc_find rest kind addr write leaf))

/-- Type quantifiers: k_ex1349793_ : Bool -/
def ptc_start (kind : PTCKind) (addr : (BitVec 64)) (write : Bool) : SailM (Option ptc_entry) := do
  match (← (ptc_find (← readReg ptc) kind addr write true)) with
  | .some e => (pure (some e))
  | none => (ptc_find (← readReg ptc) kind addr write false)

def ept_translate (gpa : (BitVec 64)) (access : PTAccess) : SailM (BitVec 64) := do
  if ((← (ept_enabled ())) : Bool)
  then
    (do
      match (← (ptc_start PTC_EPT gpa false)) with
      | .some e =>
        (ept_walk gpa access (zeros (n := 64)) e.ptc_level (Sail.BitVec.extractLsb e.ptc_rights 2 0)
          (some e))
      | none => (ept_walk gpa access (← (ptc_cur_ep4ta ())) 3 0b111#3 none))
  else (pure gpa)

/-- Type quantifiers: n : Nat, n > 0 -/
def phys_read_acc {n : _} (acc : x86_mem_acc) (addr : (BitVec 64)) : SailM (BitVec n) := do
  let pa ← do (a20_mask addr)
  if ((← readReg ept_active) : Bool)
  then (mem_read_event (n := n) acc (← (ept_translate pa PT_Read)))
  else (mem_read_event (n := n) acc pa)

def __monomorphize_writes : Bool := false

/-- Type quantifiers: n : Nat, n > 0 -/
def mem_write_event {n : _} (acc : x86_mem_acc) (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  let nbytes := (Int.tdiv n 8)
  sail_assert ((nbytes >b 0) && ((8 *i nbytes) == n)) "memory accesses are whole bytes"
  let req : (Mem_request nbytes 0 64 Unit x86_mem_acc) :=
    { access_kind := acc
      address := addr
      address_space := ()
      size := nbytes
      num_tag := 0 }
  match (← (sail_mem_write req (to_bytes_le (n := nbytes) data) #v[])) with
  | .Ok _ => (pure ())
  | .Err () => sail_assert false "memory write aborted"

/-- Type quantifiers: n : Nat, n > 0 -/
def phys_write_acc {n : _} (acc : x86_mem_acc) (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  let pa ← do (a20_mask addr)
  if ((← readReg ept_active) : Bool)
  then (mem_write_event (n := n) acc (← (ept_translate pa PT_Write)) data)
  else (mem_write_event (n := n) acc pa data)

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def phys_set_bits_locked (acc : x86_mem_acc) (addr : (BitVec 64)) (bits : (BitVec k_n)) : SailM Unit := do
  let lacc := { acc with locked := true }
  let old ← (( do (phys_read_acc (n := (Sail.BitVec.length bits)) lacc addr) ) : SailM
    (BitVec k_n) )
  (phys_write_acc (n := (Sail.BitVec.length old)) lacc addr (old ||| bits))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def pte_reserved (kind : PTCKind) (level : Nat) (pte : (BitVec 64)) : SailM Bool := do
  let m : Nat := 39
  if ((kind == PTC_Paging32) : Bool)
  then
    (do
      if (((level == 1) && (((BitVec.access pte 7) == 1#1) && ((BitVec.access (← readReg CR4) 4) == 1#1))) : Bool)
      then
        (let pse36 : Nat :=
          if ((m ≥b 40) : Bool)
          then 21
          else (m -i 19)
        (pure ((pte &&& ((0x00000000003FE000#64 <<< (pse36 -i 13)) &&& 0x00000000003FE000#64)) != (zeros
              (n := 64)))))
      else (pure false))
  else
    (do
      let above : qword :=
        ((((ones (n := 64)) : qword) <<< m) &&& (if ((kind == PTC_PAE) : Bool)
          then 0x7FFFFFFFFFFFFFFF#64
          else 0x000FFFFFFFFFFFFF#64))
      let ps : Bool := ((BitVec.access pte 7) == 1#1)
      (pure (((pte &&& above) != (zeros (n := 64))) || ((((BitVec.access pte 63) == 1#1) && ((BitVec.access
                  (← readReg EFER) 11) == 0#1)) || (((level ≥b 3) && ps) || (((level == 2) && (ps && ((! (← readReg has_page1gb)) || ((pte &&& 0x000000003FFFE000#64) != (zeros
                          (n := 64)))))) || ((level == 1) && (ps && ((pte &&& 0x00000000001FE000#64) != (zeros
                        (n := 64)))))))))))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 4 -/
def lin_walk (kind : PTCKind) (linear : (BitVec 64)) (access : PTAccess) (table_base : (BitVec 64)) (level : Nat) (rights : (BitVec 64)) (cached : (Option ptc_entry)) : SailM (BitVec 64) := do
  let narrow : Bool := (kind == PTC_Paging32)
  let shift : Nat :=
    if ((narrow && (level == 1)) : Bool)
    then 22
    else (12 +i (9 *i level))
  let fresh : Bool :=
    match cached with
    | .some _ => false
    | none => true
  let pte_addr : qword :=
    if (narrow : Bool)
    then (table_base + (shiftl ((shiftr linear shift) &&& 0x00000000000003FF#64) 2))
    else (table_base + (shiftl ((shiftr linear shift) &&& 0x00000000000001FF#64) 3))
  let pte ← (( do
    match cached with
    | .some e => (pure e.ptc_entry)
    | none =>
      (do
        if (narrow : Bool)
        then
          (do
            let d ← (( do (phys_read_acc (n := 32) acc_ttw pte_addr) ) : SailM dword )
            (pure (zero_extend (m := 64) d)))
        else (phys_read_acc (n := 64) acc_ttw pte_addr)) ) : SailM qword )
  if (((BitVec.access pte 0) == 0#1) : Bool)
  then (page_fault linear (← (mk_pf_error access false false)))
  else (pure ())
  if ((fresh && (← (pte_reserved kind level pte))) : Bool)
  then (page_fault linear (← (mk_pf_error access true true)))
  else (pure ())
  let is_leaf ← (( do
    match cached with
    | .some e => (pure e.ptc_leaf)
    | none =>
      (pure ((level == 0) || (((BitVec.access pte 7) == 1#1) && (← do
              match kind with
              | .PTC_Paging32 =>
                (pure ((level == 1) && ((BitVec.access (← readReg CR4) 4) == 1#1)))
              | .PTC_PAE => (pure (level == 1))
              | _ => (pure (level ≤b 2)))))) ) : SailM Bool )
  let mask : qword :=
    match cached with
    | .some e => e.ptc_mask
    | none => (shiftl (ones (n := 64)) shift)
  if (is_leaf : Bool)
  then
    (do
      if ((! (← (check_pte_permissions (combine_rights rights pte) access))) : Bool)
      then (page_fault linear (← (mk_pf_error access true false)))
      else (pure ())
      let set : qword :=
        if (fresh : Bool)
        then (ad_bits_to_set pte access)
        else (zeros (n := 64))
      if ((set != (zeros (n := 64))) : Bool)
      then
        (do
          if (narrow : Bool)
          then (phys_set_bits_locked acc_ttw pte_addr (Sail.BitVec.extractLsb set 31 0))
          else (phys_set_bits_locked acc_ttw pte_addr set))
      else (pure ())
      if (fresh : Bool)
      then (ptc_fill kind level mask (linear &&& mask) (pte ||| set) rights true)
      else (pure ())
      let frame : qword :=
        match cached with
        | .some e => (leaf_frame e.ptc_kind e.ptc_level pte)
        | none => (leaf_frame kind level pte)
      (pure ((frame &&& mask) ||| (linear &&& (Complement.complement mask)))))
  else
    (do
      if ((level >b 0) : Bool)
      then
        (do
          let set : qword :=
            if ((fresh && ((BitVec.access pte 5) == 0#1)) : Bool)
            then 0x0000000000000020#64
            else (zeros (n := 64))
          if ((set != (zeros (n := 64))) : Bool)
          then
            (do
              if (narrow : Bool)
              then (phys_set_bits_locked acc_ttw pte_addr (Sail.BitVec.extractLsb set 31 0))
              else (phys_set_bits_locked acc_ttw pte_addr set))
          else (pure ())
          if (fresh : Bool)
          then (ptc_fill kind level mask (linear &&& mask) (pte ||| set) rights false)
          else (pure ())
          let table : qword :=
            if (narrow : Bool)
            then (pte &&& 0x00000000FFFFF000#64)
            else (pte &&& 0x000FFFFFFFFFF000#64)
          (lin_walk kind linear access table (level -i 1) (combine_rights rights pte) none))
      else (page_fault linear (← (mk_pf_error access true true))))
termination_by (let (_, _, _, _, level, _, _) :=
  (kind, linear, access, table_base, level, rights, cached)
level).toNat

def pae_invalid_pdpte (entry : (BitVec 64)) : Bool :=
  (((BitVec.access entry 0) == 1#1) && (((Sail.BitVec.extractLsb entry 2 1) != 0b00#2) || (((Sail.BitVec.extractLsb
            entry 8 5) != 0x0#4) || ((Sail.BitVec.extractLsb entry 63 39) != (zeros
            (n := ((63 -i 39) +i 1)))))))

def pae_pdpte_for (linear : (BitVec 64)) : SailM (BitVec 64) := do
  match (← readReg pae_pdptes) with
  | .some entries =>
    (pure (Sail.BitVec.extractLsb
        (shiftr entries ((BitVec.toNatInt (Sail.BitVec.extractLsb linear 31 30)) *i 64)) 63 0))
  | none =>
    (phys_read_acc (n := 64) acc_ttw
      (((← readReg CR3) &&& 0x00000000FFFFFFE0#64) + (zero_extend (m := 64)
          ((Sail.BitVec.extractLsb linear 31 30) +++ 0b000#3))))

def all_rights : qword := 0x0000000000000006#64

def lin_translate (kind : PTCKind) (linear : (BitVec 64)) (access : PTAccess) : SailM (BitVec 64) := do
  let write : Bool := ((access == PT_Write) || (access == PT_ImplicitWrite))
  match (← (ptc_start kind linear write)) with
  | .some e => (lin_walk kind linear access (zeros (n := 64)) e.ptc_level e.ptc_rights (some e))
  | none =>
    (do
      match kind with
      | .PTC_Paging5 =>
        (lin_walk kind linear access ((← readReg CR3) &&& 0x000FFFFFFFFFF000#64) 4 all_rights none)
      | .PTC_PAE =>
        (do
          let pdpte ← do (pae_pdpte_for linear)
          if (((BitVec.access pdpte 0) == 0#1) : Bool)
          then (page_fault linear (← (mk_pf_error access false false)))
          else (pure ())
          if ((pae_invalid_pdpte pdpte) : Bool)
          then (page_fault linear (← (mk_pf_error access true true)))
          else (pure ())
          (lin_walk kind linear access (pdpte &&& 0x000FFFFFFFFFF000#64) 1 all_rights none))
      | .PTC_Paging32 =>
        (lin_walk kind linear access ((← readReg CR3) &&& 0x00000000FFFFF000#64) 1 all_rights none)
      | _ =>
        (lin_walk kind linear access ((← readReg CR3) &&& 0x000FFFFFFFFFF000#64) 3 all_rights none))

def tlb_key (access : PTAccess) : SailM (BitVec 4) := do
  let kind : (BitVec 2) :=
    match access with
    | .PT_Read => 0b00#2
    | .PT_Write => 0b01#2
    | .PT_Execute => 0b10#2
    | _ => 0b11#2
  let user ← (( do
    if ((((← readReg cur_cpl) == 3) && (bne access PT_Implicit)) : Bool)
    then (pure 1#1)
    else (pure 0#1) ) : SailM (BitVec 1) )
  (pure (0#1 +++ (user +++ kind)))

def translate_addr (linear : (BitVec 64)) (access : PTAccess) : SailM (BitVec 64) := do
  if (((BitVec.access (← readReg CR0) 31) == 0#1) : Bool)
  then (pure linear)
  else
    (do
      if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
      then
        (do
          let key ← do (tlb_key access)
          match (if ((access == PT_ImplicitWrite) : Bool)
          then none
          else (__tlb_lookup linear key)) with
          | .some paddr => (pure paddr)
          | none =>
            (do
              let kind ← (( do
                if (((BitVec.access (← readReg CR4) 12) == 1#1) : Bool)
                then (pure PTC_Paging5)
                else (pure PTC_Paging4) ) : SailM PTCKind )
              let paddr ← do (lin_translate kind linear access)
              let _ : Unit :=
                if ((bne access PT_ImplicitWrite) : Bool)
                then (__tlb_insert linear paddr key)
                else ()
              (pure paddr)))
      else
        (do
          if (((BitVec.access (← readReg CR4) 5) == 1#1) : Bool)
          then (lin_translate PTC_PAE linear access)
          else (lin_translate PTC_Paging32 linear access)))

/-- Type quantifiers: nbytes : Int -/
def check_crossing_pages (addr : (BitVec 64)) (nbytes : Int) (access : PTAccess) : SailM Unit := do
  let _ ← do (translate_addr addr access)
  let page : qword := ((addr &&& 0xFFFFFFFFFFFFF000#64) + 0x0000000000001000#64)
  let page ← (( do
    let mut loop_vars := page
    while (λ page => ((BitVec.toNatInt (page - addr)) <b nbytes)) loop_vars do
      let page := loop_vars
      loop_vars ← do
        let _ ← do (translate_addr page access)
        (pure (page + 0x0000000000001000#64))
    (pure loop_vars) ) : SailM (BitVec 64) )
  (pure ())

def acc_data (_ : Unit) : SailM x86_mem_acc := do
  (pure { access_type := AT_data
          locked := ← readReg locked_insn })

def acc_ifetch : x86_mem_acc :=
  { access_type := AT_ifetch
    locked := false }

def acc_implicit : x86_mem_acc :=
  { access_type := AT_implicit
    locked := false }

def linear_acc (access : PTAccess) : SailM x86_mem_acc := do
  match access with
  | .PT_Execute => (pure acc_ifetch)
  | .PT_Implicit => (pure acc_implicit)
  | .PT_ImplicitWrite => (pure acc_implicit)
  | _ => (acc_data ())

/-- Type quantifiers: k_ex1350015_ : Bool, n : Nat, 0 ≤ n ∧ n ≤ 3 -/
def note_breakpoint_match (n : Nat) (len8 : Bool) : SailM Unit := do
  let long_mode ← (( do
    (pure (((← readReg cur_mode) == LongMode) || ((← readReg cur_mode) == CompatibilityMode))) )
    : SailM Bool )
  if ((((BitVec.access (← readReg DR7) (2 *i n)) == 1#1) || ((BitVec.access (← readReg DR7)
           ((2 *i n) +i 1)) == 1#1)) : Bool)
  then
    (do
      if (((! len8) || (long_mode || (← do
               (undefined_bool ())))) : Bool)
      then writeReg pending_dbp (BitVec.update (← readReg pending_dbp) n 1#1)
      else (pure ()))
  else writeReg open_dbp (BitVec.update (← readReg open_dbp) n 1#1)

/-- Type quantifiers: k_ex1350017_ : Bool, nbytes : Int -/
def note_data_access (lin : (BitVec 64)) (nbytes : Int) (is_write : Bool) : SailM Unit := do
  let loop_n_lower := 0
  let loop_n_upper := 3
  let mut loop_vars := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let rw ← (( do
        (pure (Sail.BitVec.extractLsb (← readReg DR7) (17 +i (4 *i n)) (16 +i (4 *i n)))) ) :
        SailM (BitVec 2) )
      let len_field ← (( do
        (pure (Sail.BitVec.extractLsb (← readReg DR7) (19 +i (4 *i n)) (18 +i (4 *i n)))) ) :
        SailM (BitVec 2) )
      let len : Nat :=
        match len_field with
        | 0b00 => 1
        | 0b01 => 2
        | 0b10 => 8
        | _ => 4
      let dr ← (( do
        match n with
        | 0 => readReg DR0
        | 1 => readReg DR1
        | 2 => readReg DR2
        | _ => readReg DR3 ) : SailM qword )
      let base : Int :=
        (BitVec.toNatInt (dr &&& (Complement.complement (to_bits (l := 64) (len -i 1)))))
      let applies : Bool := (((rw == 0b01#2) && is_write) || (rw == 0b11#2))
      if ((applies && ((((BitVec.toNatInt lin) <b (base +i len)) && ((base <b ((BitVec.toNatInt lin) +i nbytes)) : Bool)) : Bool)) : Bool)
      then (note_breakpoint_match n (len_field == 0b10#2))
      else (pure ())
  (pure loop_vars)

/-- Type quantifiers: remaining : Int -/
def split_access_piece (addr : (BitVec 64)) (remaining : Int) : Int :=
  if ((((Sail.BitVec.extractLsb addr 2 0) == 0b000#3) && (remaining ≥b 8)) : Bool)
  then 8
  else
    (if ((((Sail.BitVec.extractLsb addr 1 0) == 0b00#2) && (remaining ≥b 4)) : Bool)
    then 4
    else
      (if ((((BitVec.access addr 0) == 0#1) && (remaining ≥b 2)) : Bool)
      then 2
      else 1))

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_split {n : _} (addr : (BitVec 64)) (access : PTAccess) : SailM (BitVec n) := do
  let acc ← do (linear_acc access)
  let nbytes := (Int.tdiv n 8)
  sail_assert ((nbytes >b 0) && ((8 *i nbytes) == n)) "memory accesses are whole bytes"
  let bytes : (Vector (BitVec 8) nbytes) := (vectorInit 0x00#8)
  let off : Int := 0
  let (bytes, off) ← (( do
    let mut loop_vars := (bytes, off)
    while (λ (bytes, off) => (off <b nbytes)) loop_vars do
      let (bytes, off) := loop_vars
      loop_vars ← do
        let a : qword := (BitVec.addInt addr off)
        let size := (split_access_piece a (nbytes -i off))
        let pa ← do (translate_addr a access)
        let v ← (( do
          match size with
          | 1 => (pure (Sail.BitVec.zeroExtend (← (phys_read_acc (n := 8) acc pa)) 64))
          | 2 => (pure (Sail.BitVec.zeroExtend (← (phys_read_acc (n := 16) acc pa)) 64))
          | 4 => (pure (Sail.BitVec.zeroExtend (← (phys_read_acc (n := 32) acc pa)) 64))
          | _ => (phys_read_acc (n := 64) acc pa) ) : SailM qword )
        let bytes ← (( do
          let loop_i_lower := 0
          let loop_i_upper := (size -i 1)
          let mut loop_vars_1 := bytes
          for i in [loop_i_lower:loop_i_upper:1]i do
            let bytes := loop_vars_1
            loop_vars_1 ← do
              let k : Int := (off +i i)
              sail_assert ((0 ≤b k) && (k <b nbytes)) "mem.sail:174.32-174.33"
              (pure (vectorUpdate bytes k (Sail.BitVec.extractLsb v ((8 *i i) +i 7) (8 *i i))))
          (pure loop_vars_1) ) : SailM (Vector (BitVec 8) nbytes) )
        let off : Int := (off +i size)
        (pure (bytes, off))
    (pure loop_vars) ) : SailM ((Vector (BitVec 8) nbytes) × Int) )
  (pure (from_bytes_le (n := (Int.ediv n 8)) bytes))

/-- Type quantifiers: nbytes : Int -/
def single_event_access (addr : (BitVec 64)) (nbytes : Int) (acc : x86_mem_acc) : Bool :=
  let in_page : Bool := (((BitVec.toNatInt (Sail.BitVec.extractLsb addr 11 0)) +i nbytes) ≤b 4096)
  if ((! in_page) : Bool)
  then false
  else
    (if (((bne acc.access_type AT_data) || acc.locked) : Bool)
    then true
    else
      (if ((nbytes ≤b 8) : Bool)
      then (((BitVec.toNatInt (Sail.BitVec.extractLsb addr 5 0)) +i nbytes) ≤b 64)
      else ((nbytes == 16) && ((Sail.BitVec.extractLsb addr 3 0) == 0x0#4))))

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_linear {n : _} (addr : (BitVec 64)) (access : PTAccess) : SailM (BitVec n) := do
  if ((access == PT_Read) : Bool)
  then (note_data_access addr (Int.tdiv n 8) false)
  else (pure ())
  let acc ← do (linear_acc access)
  if ((single_event_access addr (Int.tdiv n 8) acc) : Bool)
  then
    (do
      let paddr ← do (translate_addr addr access)
      (phys_read_acc (n := n) acc paddr))
  else
    (do
      (check_crossing_pages addr (Int.tdiv n 8) access)
      (read_mem_split (n := n) addr access))

def is_canonical_linear (addr : (BitVec 64)) : SailM Bool := do
  if (((BitVec.access (← readReg CR4) 12) == 1#1) : Bool)
  then do
    (pure (((Sail.BitVec.extractLsb addr 63 56) == (zeros (n := ((63 -i 56) +i 1)))) || ((Sail.BitVec.extractLsb
            addr 63 56) == (ones (n := ((63 -i 56) +i 1))))))
  else do
    (pure (((Sail.BitVec.extractLsb addr 63 47) == (zeros (n := ((63 -i 47) +i 1)))) || ((Sail.BitVec.extractLsb
            addr 63 47) == (ones (n := ((63 -i 47) +i 1))))))

/-- Type quantifiers: k_a : Type -/
def raise_GP0 (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_GP, 0x00000000#32)))

/-- Type quantifiers: k_a : Type -/
def raise_SS0 (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_SS, 0x00000000#32)))

/-- Type quantifiers: access_size : Int, seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def check_canonical_range (seg : Nat) (linear : (BitVec 64)) (access_size : Int) : SailM Unit := do
  if (((! (← (is_canonical_linear linear))) || ((access_size >b 1) && (! (← (is_canonical_linear
               (BitVec.addInt linear (access_size -i 1))))))) : Bool)
  then
    (do
      if ((seg == SS) : Bool)
      then (raise_SS0 ())
      else (raise_GP0 ()))
  else (pure ())

/-- Type quantifiers: access_size : Int, seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def check_seg_access (seg : Nat) (offset : (BitVec 64)) (access_size : Int) (access : SegAccess) : SailM Unit := do
  if ((bne (← readReg cur_mode) LongMode) : Bool)
  then
    (do
      let desc ← do (pure (GetElem?.getElem! (← readReg SegCache) seg))
      let limit : dword := desc.seg_limit
      let expand_down :=
        ((desc.seg_s == 1#1) && ((Sail.BitVec.extractLsb desc.seg_type 3 2) == 0b01#2))
      let last := (((BitVec.toNatInt offset) +i access_size) -i 1)
      let invalid : Bool := false
      let invalid : Bool :=
        if (expand_down : Bool)
        then
          (let upper : Int :=
            if ((desc.seg_db == 1#1) : Bool)
            then 4294967295
            else 65535
          (((BitVec.toNatInt offset) ≤b (BitVec.toNatInt limit)) || (last >b upper)))
        else (last >b (BitVec.toNatInt limit))
      let protected_seg ← do
        (pure (((← readReg cur_mode) == ProtectedMode) || ((← readReg cur_mode) == CompatibilityMode)))
      let code := ((BitVec.access desc.seg_type 3) == 1#1)
      let rw := ((BitVec.access desc.seg_type 1) == 1#1)
      let denied :=
        ((desc.seg_present == 0#1) || ((desc.seg_s == 0#1) || (((access == Seg_Write) && (code || (! rw))) || ((access == Seg_Read) && (code && (! rw))))))
      if ((invalid || (protected_seg && denied)) : Bool)
      then
        (do
          if ((seg == SS) : Bool)
          then sailThrow ((Fault (EXN_SS, 0x00000000#32)))
          else sailThrow ((Fault (EXN_GP, 0x00000000#32))))
      else (pure ()))
  else (pure ())

def rip_relative_offset (_ : Unit) : SailM (BitVec 64) := do
  (pure (((← readReg decode_pos) + (← readReg rip_rel_disp)) &&& (← readReg rip_rel_mask)))

def fixup_addr (addr : (BitVec 64)) : SailM (BitVec 64) := do
  if ((← readReg rip_rel_pending) : Bool)
  then (rip_relative_offset ())
  else (pure addr)

/-- Type quantifiers: seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def get_seg_base (seg : Nat) : SailM (BitVec 64) := do
  if ((((← readReg cur_mode) == LongMode) && ((seg != FS) && (seg != GS))) : Bool)
  then (pure 0x0000000000000000#64)
  else (pure (GetElem?.getElem! (← readReg SegCache) seg).seg_base)

/-- Type quantifiers: access_size : Int, byte_offset : Int -/
def seg_linear_at (m : MemRef) (byte_offset : Int) (access_size : Int) (access : SegAccess) : SailM (BitVec 64) := do
  let base ← do (fixup_addr m.addr)
  let offset := (BitVec.addInt base byte_offset)
  (check_seg_access m.seg offset access_size access)
  let linear ← (( do (pure (offset + (← (get_seg_base m.seg)))) ) : SailM qword )
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      (check_canonical_range m.seg linear access_size)
      (pure linear))
  else (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb linear 31 0)))

/-- Type quantifiers: access_size : Int -/
def seg_linear (m : MemRef) (access_size : Int) : SailM (BitVec 64) := do
  (seg_linear_at m 0 access_size Seg_Read)

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_ref {n : _} (m : MemRef) : SailM (BitVec n) := do
  (read_mem_linear (n := n) (← (seg_linear m (Int.tdiv n 8))) PT_Read)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def read_memref_val {os : _} (m : MemRef) : SailM (BitVec os) := do
  (read_mem_ref (n := os) m)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def read_rm_val {os : _} (rm : RM) : SailM (BitVec os) := do
  match rm with
  | .RM_reg r => (read_gpr_ref (os := os) r)
  | .RM_mem m => (read_mem_ref (n := os) m)

/-- Type quantifiers: access_size : Int -/
def seg_linear_write (m : MemRef) (access_size : Int) : SailM (BitVec 64) := do
  (seg_linear_at m 0 access_size Seg_Write)

/-- Type quantifiers: n : Nat, n > 0 -/
def write_mem_split {n : _} (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  let acc ← do (acc_data ())
  let nbytes := (Int.tdiv n 8)
  sail_assert ((nbytes >b 0) && ((8 *i nbytes) == n)) "memory accesses are whole bytes"
  let bytes : (Vector (BitVec 8) nbytes) := (to_bytes_le (n := nbytes) data)
  let off : Int := 0
  let off ← (( do
    let mut loop_vars := off
    while (λ off => (off <b nbytes)) loop_vars do
      let off := loop_vars
      loop_vars ← do
        let a : qword := (BitVec.addInt addr off)
        let size := (split_access_piece a (nbytes -i off))
        let v : qword := (zeros (n := 64))
        let v ← (( do
          let loop_i_lower := 0
          let loop_i_upper := (size -i 1)
          let mut loop_vars_1 := v
          for i in [loop_i_lower:loop_i_upper:1]i do
            let v := loop_vars_1
            loop_vars_1 ← do
              let k : Int := (off +i i)
              sail_assert ((0 ≤b k) && (k <b nbytes)) "mem.sail:196.32-196.33"
              (pure (Sail.BitVec.updateSubrange v ((8 *i i) +i 7) (8 *i i)
                  (GetElem?.getElem! bytes k)))
          (pure loop_vars_1) ) : SailM (BitVec 64) )
        let pa ← do (translate_addr a PT_Write)
        match size with
        | 1 => (phys_write_acc (n := 8) acc pa (Sail.BitVec.extractLsb v 7 0))
        | 2 => (phys_write_acc (n := 16) acc pa (Sail.BitVec.extractLsb v 15 0))
        | 4 => (phys_write_acc (n := 32) acc pa (Sail.BitVec.extractLsb v 31 0))
        | _ => (phys_write_acc (n := 64) acc pa v)
        (pure (off +i size))
    (pure loop_vars) ) : SailM Int )
  (pure ())

/-- Type quantifiers: n : Nat, n > 0 -/
def write_mem_linear {n : _} (addr : (BitVec 64)) (data : (BitVec n)) : SailM Unit := do
  (note_data_access addr (Int.tdiv n 8) true)
  let acc ← do (acc_data ())
  if ((single_event_access addr (Int.tdiv n 8) acc) : Bool)
  then
    (do
      let paddr ← do (translate_addr addr PT_Write)
      (phys_write_acc (n := n) acc paddr data))
  else
    (do
      (check_crossing_pages addr (Int.tdiv n 8) PT_Write)
      (write_mem_split (n := n) addr data))

/-- Type quantifiers: n : Nat, n > 0 -/
def write_mem_ref {n : _} (m : MemRef) (v : (BitVec n)) : SailM Unit := do
  (write_mem_linear (n := n) (← (seg_linear_write m (Int.tdiv n 8))) v)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def write_memref_val {os : _} (m : MemRef) (x : (BitVec os)) : SailM Unit := do
  (write_mem_ref (n := os) m x)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def write_rm_val {os : _} (rm : RM) (v : (BitVec os)) : SailM Unit := do
  match rm with
  | .RM_reg r => (write_gpr_ref (os := os) r v)
  | .RM_mem m => (write_mem_ref (n := os) m v)

def set_mode (m : ProcessorMode) : SailM Unit := do
  if ((((← readReg cur_mode) == LongMode) && ((bne m LongMode) && (bne m CompatibilityMode))) : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 7
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          writeReg GPR (vectorUpdate (← readReg GPR) i
            ((← do
                (undefined_bitvector 32)) +++ (Sail.BitVec.extractLsb
                (GetElem?.getElem! (← readReg GPR) i) 31 0)))
      (pure loop_vars))
  else (pure ())
  writeReg cur_mode m

def RAX : gpr_idx := 0

def RCX : gpr_idx := 1

def RDX : gpr_idx := 2

def RBX : gpr_idx := 3

def RSP : gpr_idx := 4

def RBP : gpr_idx := 5

def RSI : gpr_idx := 6

def RDI : gpr_idx := 7

def R8 : gpr_idx := 8

def R9 : gpr_idx := 9

def R10 : gpr_idx := 10

def R11 : gpr_idx := 11

def R12 : gpr_idx := 12

def R13 : gpr_idx := 13

def R14 : gpr_idx := 14

def R15 : gpr_idx := 15

def undefined_Vendor (_ : Unit) : SailM Vendor := do
  (internal_pick [Vendor_Intel, Vendor_AMD])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def Vendor_of_num (arg_ : Nat) : Vendor :=
  match arg_ with
  | 0 => Vendor_Intel
  | _ => Vendor_AMD

def num_of_Vendor (arg_ : Vendor) : Int :=
  match arg_ with
  | .Vendor_Intel => 0
  | .Vendor_AMD => 1

def x87_top (_ : Unit) : SailM Nat := do
  (pure (BitVec.toNatInt (Sail.BitVec.extractLsb (← readReg x87_sw) 13 11)))

/-- Type quantifiers: t : Int -/
def x87_set_top (t : Int) : SailM Unit := do
  writeReg x87_sw (Sail.BitVec.updateSubrange (← readReg x87_sw) 13 11
    (to_bits_truncate (l := 3) t))

/-- Type quantifiers: i : Int -/
def x87_physical (i : Int) : SailM Nat := do
  (pure (BitVec.toNatInt (to_bits_truncate (l := 3) ((← (x87_top ())) +i i))))

/-- Type quantifiers: phys : Nat, 0 ≤ phys ∧ phys ≤ 7 -/
def x87_mark_valid (phys : Nat) : SailM Unit := do
  let shift_amt := (2 *i phys)
  let mask : word := (Complement.complement (shiftl 0x0003#16 shift_amt))
  writeReg x87_tw ((← readReg x87_tw) &&& mask)

/-- Type quantifiers: phys : Nat, 0 ≤ phys ∧ phys ≤ 7 -/
def x87_mark_empty (phys : Nat) : SailM Unit := do
  let shift_amt := (2 *i phys)
  let bits : word := (shiftl 0x0003#16 shift_amt)
  writeReg x87_tw ((← readReg x87_tw) ||| bits)

/-- Type quantifiers: i : Int -/
def x87_read_st (i : Int) : SailM (BitVec 80) := do
  (pure (GetElem?.getElem! (← readReg x87_ST) (← (x87_physical i))))

/-- Type quantifiers: i : Int -/
def x87_write_st (i : Int) (v : (BitVec 80)) : SailM Unit := do
  let phys ← do (x87_physical i)
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) phys v)
  (x87_mark_valid phys)

def x87_class_tag (v : (BitVec 80)) : (BitVec 2) :=
  let exp : (BitVec 15) := (Sail.BitVec.extractLsb v 78 64)
  let mant : qword := (Sail.BitVec.extractLsb v 63 0)
  let exp_zero := (BitVec.access (BitVec.subInt (0#1 +++ exp) 1) 15)
  let exp_full := (BitVec.access (BitVec.addInt (0#1 +++ exp) 1) 15)
  let zero := (exp_zero &&& (BitVec.access (BitVec.subInt (0#1 +++ mant) 1) 64))
  let valid := ((Complement.complement (exp_zero ||| exp_full)) &&& (BitVec.access mant 63))
  ((Complement.complement (valid ||| zero)) +++ zero)

def x87_tag_word (_ : Unit) : SailM (BitVec 16) := do
  let tw ← (( do readReg x87_tw ) : SailM word )
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := tw
  for i in [loop_i_lower:loop_i_upper:1]i do
    let tw := loop_vars
    loop_vars ← do
      let empty ← do
        (pure ((BitVec.access (← readReg x87_tw) (2 *i i)) &&& (BitVec.access (← readReg x87_tw)
              ((2 *i i) +i 1))))
      (pure (Sail.BitVec.updateSubrange tw ((2 *i i) +i 1) (2 *i i)
          ((x87_class_tag (GetElem?.getElem! (← readReg x87_ST) i)) ||| (sign_extend (m := 2)
              empty))))
  (pure loop_vars)

def x87_push (v : (BitVec 80)) : SailM Unit := do
  let new_top ← do (x87_physical (Neg.neg 1))
  (x87_set_top new_top)
  writeReg x87_ST (vectorUpdate (← readReg x87_ST) new_top v)
  (x87_mark_valid new_top)

def x87_pop (_ : Unit) : SailM (BitVec 80) := do
  let cur_top ← do (x87_top ())
  let result ← do (pure (GetElem?.getElem! (← readReg x87_ST) cur_top))
  (x87_mark_empty cur_top)
  (x87_set_top (← (x87_physical 1)))
  (pure result)

/-- Type quantifiers: i : Int -/
def x87_free (i : Int) : SailM Unit := do
  (x87_mark_empty (← (x87_physical i)))

/-- Type quantifiers: i : Int -/
def x87_is_empty (i : Int) : SailM Bool := do
  (pure ((Sail.BitVec.extractLsb (shiftr (← readReg x87_tw) (2 *i (← (x87_physical i)))) 1 0) == 0b11#2))

def x87_indefinite : fp80 := 0xFFFFC000000000000000#80

def x87_dec_top (_ : Unit) : SailM Unit := do
  (x87_set_top (← (x87_physical (Neg.neg 1))))

def x87_inc_top (_ : Unit) : SailM Unit := do
  (x87_set_top (← (x87_physical 1)))

def x87_init_env (_ : Unit) : SailM Unit := do
  writeReg x87_cw 0x037F#16
  writeReg x87_sw 0x0000#16
  writeReg x87_tw 0xFFFF#16
  writeReg x87_fip (zeros (n := 64))
  writeReg x87_fcs (zeros (n := 16))
  writeReg x87_fop (zeros (n := 11))
  writeReg x87_fdp (zeros (n := 64))
  writeReg x87_fds (zeros (n := 16))

def x87_init (_ : Unit) : SailM Unit := do
  (x87_init_env ())
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg x87_ST (vectorUpdate (← readReg x87_ST) i (zeros (n := 80)))
  (pure loop_vars)

def x87_update_es (_ : Unit) : SailM Unit := do
  let pending ← (( do
    if ((((Sail.BitVec.extractLsb (← readReg x87_sw) 5 0) &&& (Complement.complement
             (Sail.BitVec.extractLsb (← readReg x87_cw) 5 0))) != 0b000000#6) : Bool)
    then (pure 1#1)
    else (pure 0#1) ) : SailM (BitVec 1) )
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 7 pending)
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 15 pending)

def x87_set_cw (cw : (BitVec 16)) : SailM Unit := do
  writeReg x87_cw ((cw &&& 0x1F3F#16) ||| 0x0040#16)
  (x87_update_es ())

def x87_set_sw (sw : (BitVec 16)) : SailM Unit := do
  writeReg x87_sw sw
  (x87_update_es ())

def x87_saved_selector (sel : (BitVec 16)) : SailM (BitVec 16) := do
  if ((← readReg has_fcs_fds_deprecation) : Bool)
  then (pure 0x0000#16)
  else (pure sel)

def mmx_touch (_ : Unit) : SailM Unit := do
  writeReg x87_sw (Sail.BitVec.updateSubrange (← readReg x87_sw) 13 11 0b000#3)
  writeReg x87_tw 0x0000#16
  writeReg x87_mmx_last true

def x87_real_env (_ : Unit) : SailM Bool := do
  (pure (((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)))

def x87_real_pointer (offset : (BitVec 64)) (selector : (BitVec 16)) : (BitVec 32) :=
  ((Sail.BitVec.extractLsb offset 31 0) + (zero_extend (m := 32) (selector +++ 0x0#4)))

def x87_save_env (_ : Unit) : SailM (BitVec 224) := do
  let buf : (BitVec 224) := (zeros (n := 224))
  let buf ← (pure (Sail.BitVec.updateSubrange buf 15 0 (← readReg x87_cw)))
  let buf ← (pure (Sail.BitVec.updateSubrange buf 47 32 (← readReg x87_sw)))
  let buf ← (pure (Sail.BitVec.updateSubrange buf 79 64 (← (x87_tag_word ()))))
  let buf ←
    (pure (Sail.BitVec.updateSubrange buf 31 16
        (← do
          (undefined_bitvector 16))))
  let buf ←
    (pure (Sail.BitVec.updateSubrange buf 63 48
        (← do
          (undefined_bitvector 16))))
  let buf ←
    (pure (Sail.BitVec.updateSubrange buf 95 80
        (← do
          (undefined_bitvector 16))))
  if ((← (x87_real_env ())) : Bool)
  then
    (do
      let ip ← do (pure (x87_real_pointer (← readReg x87_fip) (← readReg x87_fcs)))
      let dp ← do (pure (x87_real_pointer (← readReg x87_fdp) (← readReg x87_fds)))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 127 96
            ((← do
                (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb ip 15 0))))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 159 128
            (0x0#4 +++ ((Sail.BitVec.extractLsb ip 31 16) +++ (0#1 +++ (← readReg x87_fop))))))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 191 160
            ((← do
                (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb dp 15 0))))
      (pure (Sail.BitVec.updateSubrange buf 223 192
          (0x0#4 +++ ((Sail.BitVec.extractLsb dp 31 16) +++ 0x000#12)))))
  else
    (do
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 127 96
            (Sail.BitVec.extractLsb (← readReg x87_fip) 31 0)))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 143 128
            (← (x87_saved_selector (← readReg x87_fcs)))))
      let buf ← (pure (Sail.BitVec.updateSubrange buf 154 144 (← readReg x87_fop)))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 191 160
            (Sail.BitVec.extractLsb (← readReg x87_fdp) 31 0)))
      let buf ←
        (pure (Sail.BitVec.updateSubrange buf 207 192
            (← (x87_saved_selector (← readReg x87_fds)))))
      (pure (Sail.BitVec.updateSubrange buf 223 208
          (← do
            (undefined_bitvector 16)))))

def x87_load_pointers (buf : (BitVec 224)) : SailM Unit := do
  if ((← (x87_real_env ())) : Bool)
  then
    (do
      writeReg x87_fip (zero_extend (m := 64)
        ((Sail.BitVec.extractLsb buf 155 140) +++ (Sail.BitVec.extractLsb buf 111 96)))
      writeReg x87_fcs (zeros (n := 16))
      writeReg x87_fop (Sail.BitVec.extractLsb buf 138 128)
      writeReg x87_fdp (zero_extend (m := 64)
        ((Sail.BitVec.extractLsb buf 219 204) +++ (Sail.BitVec.extractLsb buf 175 160)))
      writeReg x87_fds (zeros (n := 16)))
  else
    (do
      writeReg x87_fip (zero_extend (m := 64) (Sail.BitVec.extractLsb buf 127 96))
      writeReg x87_fcs (Sail.BitVec.extractLsb buf 143 128)
      writeReg x87_fop (Sail.BitVec.extractLsb buf 154 144)
      writeReg x87_fdp (zero_extend (m := 64) (Sail.BitVec.extractLsb buf 191 160))
      writeReg x87_fds (Sail.BitVec.extractLsb buf 207 192))

def x87_save_env16 (_ : Unit) : SailM (BitVec 112) := do
  if ((← (x87_real_env ())) : Bool)
  then
    (do
      let ip ← do (pure (x87_real_pointer (← readReg x87_fip) (← readReg x87_fcs)))
      let dp ← do (pure (x87_real_pointer (← readReg x87_fdp) (← readReg x87_fds)))
      (pure ((Sail.BitVec.extractLsb dp 19 16) +++ (0x000#12 +++ ((Sail.BitVec.extractLsb dp 15 0) +++ ((Sail.BitVec.extractLsb
                  ip 19 16) +++ (0#1 +++ ((← readReg x87_fop) +++ ((Sail.BitVec.extractLsb ip 15 0) +++ ((← (x87_tag_word
                            ())) +++ ((← readReg x87_sw) +++ (← readReg x87_cw))))))))))))
  else do
    (pure ((← (x87_saved_selector (← readReg x87_fds))) +++ ((Sail.BitVec.extractLsb
            (← readReg x87_fdp) 15 0) +++ ((← (x87_saved_selector (← readReg x87_fcs))) +++ ((Sail.BitVec.extractLsb
                (← readReg x87_fip) 15 0) +++ ((← (x87_tag_word ())) +++ ((← readReg x87_sw) +++ (← readReg x87_cw))))))))

def x87_load_pointers16 (buf : (BitVec 112)) : SailM Unit := do
  if ((← (x87_real_env ())) : Bool)
  then
    (do
      writeReg x87_fip (zero_extend (m := 64)
        ((← do
            (undefined_bitvector 12)) +++ ((Sail.BitVec.extractLsb buf 79 76) +++ (Sail.BitVec.extractLsb
              buf 63 48))))
      writeReg x87_fcs (zeros (n := 16))
      writeReg x87_fop (Sail.BitVec.extractLsb buf 74 64)
      writeReg x87_fdp (zero_extend (m := 64)
        ((← do
            (undefined_bitvector 12)) +++ ((Sail.BitVec.extractLsb buf 111 108) +++ (Sail.BitVec.extractLsb
              buf 95 80))))
      writeReg x87_fds (zeros (n := 16)))
  else
    (do
      writeReg x87_fip (zero_extend (m := 64)
        ((← do
            (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb buf 63 48)))
      writeReg x87_fcs (Sail.BitVec.extractLsb buf 79 64)
      writeReg x87_fop (← (undefined_bitvector 11))
      writeReg x87_fdp (zero_extend (m := 64)
        ((← do
            (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb buf 95 80)))
      writeReg x87_fds (Sail.BitVec.extractLsb buf 111 96))

/-- Type quantifiers: idx : Nat, vl : Nat, List.elem vl [128, 256, 512], 0 ≤ idx ∧ idx ≤ 31 -/
def read_simd {vl : _} (idx : Nat) : SailM (BitVec vl) := do
  match vl with
  | 128 => (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) idx) 127 0))
  | 256 => (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) idx) 255 0))
  | _ => (pure (GetElem?.getElem! (← readReg ZMM) idx))

/-- Type quantifiers: idx : Nat, vl : Nat, List.elem vl [128, 256, 512], 0 ≤ idx ∧ idx ≤ 31 -/
def write_simd {vl : _} (idx : Nat) (v : (BitVec vl)) : SailM Unit := do
  match vl with
  | 128 =>
    (do
      writeReg ZMM (vectorUpdate (← readReg ZMM) idx
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) idx) 511 128
          (zeros (n := 384))))
      writeReg ZMM (vectorUpdate (← readReg ZMM) idx
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) idx) 127 0 v)))
  | 256 =>
    (do
      writeReg ZMM (vectorUpdate (← readReg ZMM) idx
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) idx) 511 256
          (zeros (n := 256))))
      writeReg ZMM (vectorUpdate (← readReg ZMM) idx
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) idx) 255 0 v)))
  | _ => writeReg ZMM (vectorUpdate (← readReg ZMM) idx v)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 7 -/
def read_kreg (idx : Nat) : SailM (BitVec 64) := do
  (pure (GetElem?.getElem! (← readReg KREG) idx))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 7 -/
def write_kreg (idx : Nat) (v : (BitVec 64)) : SailM Unit := do
  writeReg KREG (vectorUpdate (← readReg KREG) idx v)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def read_segreg (idx : Nat) : SailM (BitVec 16) := do
  (pure (GetElem?.getElem! (← readReg SegReg) idx))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def write_segreg (idx : Nat) (v : (BitVec 16)) : SailM Unit := do
  writeReg SegReg (vectorUpdate (← readReg SegReg) idx v)

def get_cs_db (_ : Unit) : SailM (BitVec 1) := do
  (pure (GetElem?.getElem! (← readReg SegCache) CS).seg_db)

def parse_seg_descriptor (lo : (BitVec 32)) (hi : (BitVec 32)) : SegDescCache :=
  let base : dword :=
    ((Sail.BitVec.extractLsb hi 31 24) +++ ((Sail.BitVec.extractLsb hi 7 0) +++ (Sail.BitVec.extractLsb
          lo 31 16)))
  let raw_limit : (BitVec 20) :=
    ((Sail.BitVec.extractLsb hi 19 16) +++ (Sail.BitVec.extractLsb lo 15 0))
  let g : (BitVec 1) := (BitVec.access hi 23)
  let limit : dword :=
    if ((g == 1#1) : Bool)
    then ((zero_extend (m := (32 -i 12)) raw_limit) +++ 0xFFF#12)
    else (zero_extend (m := 32) raw_limit)
  { seg_base := (zero_extend (m := 64) base)
    seg_limit := limit
    seg_type := (Sail.BitVec.extractLsb hi 11 8)
    seg_s := (BitVec.access hi 12)
    seg_dpl := (BitVec.toNatInt (Sail.BitVec.extractLsb hi 14 13))
    seg_present := (BitVec.access hi 15)
    seg_db := (BitVec.access hi 22)
    seg_l := (BitVec.access hi 21)
    seg_g := g }

def undefined_VSIB (_ : Unit) : SailM VSIB := do
  (pure { vsib_base := ← (undefined_bitvector 64)
          vsib_vidx := ← (undefined_range 0 31)
          vsib_scale := ← (undefined_range 0 3)
          vsib_seg := ← (undefined_range 0 5)
          vsib_addr64 := ← (undefined_bool ()) })

def phys_addr_ok (pa : (BitVec 64)) : Bool :=
  ((Sail.BitVec.extractLsb pa 63 39) == (zeros (n := ((63 -i 39) +i 1))))

def dr6_with_reserved_bits (value : (BitVec 64)) : SailM (BitVec 64) := do
  let writable ← do
    (pure (0x000000000000E00F#64 ||| ((← readReg dr6_writable_extra) &&& 0x0000000000010800#64)))
  (pure ((value &&& writable) ||| (0x00000000FFFF0FF0#64 &&& (Complement.complement writable))))

def CR0_PE : Int := 0

def CR0_MP : Int := 1

def CR0_EM : Int := 2

def CR0_TS : Int := 3

def CR0_ET : Int := 4

def CR0_NE : Int := 5

def CR0_WP : Int := 16

def CR0_AM : Int := 18

def CR0_NW : Int := 29

def CR0_CD : Int := 30

def CR0_PG : Int := 31

def CR4_VME : Int := 0

def CR4_PVI : Int := 1

def CR4_TSD : Int := 2

def CR4_DE : Int := 3

def CR4_PSE : Int := 4

def CR4_PAE : Int := 5

def CR4_MCE : Int := 6

def CR4_PGE : Int := 7

def CR4_PCE : Int := 8

def CR4_OSFXSR : Int := 9

def CR4_OSXMMEXCPT : Int := 10

def CR4_LA57 : Int := 12

def CR4_FSGSBASE : Int := 16

def CR4_PCIDE : Int := 17

def CR4_VMXE : Int := 13

def CR4_OSXSAVE : Int := 18

def EFER_SCE : Int := 0

def EFER_LME : Int := 8

def EFER_LMA : Int := 10

def EFER_NXE : Int := 11

def XCR0_X87 : Int := 0

def XCR0_SSE : Int := 1

def XCR0_AVX : Int := 2

def XCR0_OPMASK : Int := 5

def XCR0_ZMM_HI256 : Int := 6

def XCR0_HI16_ZMM : Int := 7

def XCR0_TILECFG : Int := 17

def XCR0_TILEDATA : Int := 18

/-- Type quantifiers: k_ex1350172_ : Bool, offset : Int, size : Int, i : Nat, 0 ≤ i ∧ i ≤ 18 -/
def set_xsave_component (i : Nat) (size : Int) (offset : Int) (align : Bool) : SailM Unit := do
  writeReg xsave_comp_size (vectorUpdate (← readReg xsave_comp_size) i (get_slice_int 32 size 0))
  writeReg xsave_comp_offset (vectorUpdate (← readReg xsave_comp_offset) i
    (get_slice_int 32 offset 0))
  writeReg xsave_comp_align (vectorUpdate (← readReg xsave_comp_align) i align)

def amx_zero_all_tiles (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 127
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg TMM (vectorUpdate (← readReg TMM) i (zeros (n := 512)))
  (pure loop_vars)

def amx_init_tilecfg (_ : Unit) : SailM Unit := do
  writeReg tilecfg_palette 0x00#8
  writeReg tilecfg_start_row 0x00#8
  let loop_n_lower := 0
  let loop_n_upper := 7
  let mut loop_vars := ()
  for n in [loop_n_lower:loop_n_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg tilecfg_colsb (vectorUpdate (← readReg tilecfg_colsb) n 0x0000#16)
      writeReg tilecfg_rows (vectorUpdate (← readReg tilecfg_rows) n 0x00#8)
  (pure loop_vars)

def avx_enabled (_ : Unit) : SailM Bool := do
  (pure (((BitVec.access (← readReg CR4) 18) == 1#1) && (((BitVec.access (← readReg XCR0) 2) == 1#1) && ((BitVec.access
            (← readReg XCR0) 1) == 1#1))))

def avx512_enabled (_ : Unit) : SailM Bool := do
  (pure ((← (avx_enabled ())) && (((BitVec.access (← readReg XCR0) 5) == 1#1) && (((BitVec.access
              (← readReg XCR0) 6) == 1#1) && ((BitVec.access (← readReg XCR0) 7) == 1#1)))))

def cr4_supported_mask (_ : Unit) : SailM (BitVec 64) := do
  let mask : qword := 0x00000000000007FF#64
  let mask ← (pure (BitVec.update mask 12 (bool_to_bit (← readReg has_la57))))
  let mask ← (pure (BitVec.update mask 13 (bool_to_bit (← readReg has_vmx))))
  let mask ← (pure (BitVec.update mask 16 (bool_to_bit (← readReg has_fsgsbase))))
  let mask ← (pure (BitVec.update mask 17 (bool_to_bit (← readReg has_pcid))))
  let mask ← (pure (BitVec.update mask 18 (bool_to_bit (← readReg has_xsave))))
  (pure (BitVec.update mask 21 (bool_to_bit (← readReg has_smap))))

def enable_features_v1 (_ : Unit) : SailM Unit := do
  writeReg CR0 (((← readReg CR0) &&& 0xFFFFFFFFFFFFFFFB#64) ||| 0x0000000000000002#64)
  writeReg XCR0_SUPPORTED 0x0000000000000003#64
  writeReg XCR0 0x0000000000000003#64
  writeReg has_fsgsbase true
  writeReg has_rdtscp true
  writeReg has_sse3 false
  writeReg has_ssse3 false
  writeReg has_sse4_1 false
  writeReg has_sse4_2 false
  writeReg has_cx16 false
  writeReg has_popcnt false
  writeReg has_altmovcr8 false
  writeReg has_lzcnt false
  writeReg has_bmi1 false
  writeReg has_bmi2 false
  writeReg has_fma false
  writeReg has_aesni false
  writeReg has_pclmulqdq false
  writeReg has_vpclmulqdq false
  writeReg has_vaes false
  writeReg has_gfni false
  writeReg has_cmpccxadd false
  writeReg has_avx_vnni false
  writeReg has_f16c false
  writeReg has_movbe false
  writeReg has_adx false
  writeReg has_sha false
  writeReg has_rdrand false
  writeReg has_rdseed false
  writeReg has_rdpid false
  writeReg has_movdiri false
  writeReg has_movdir64b false
  writeReg has_enqcmd false
  writeReg has_xsave false
  writeReg has_avx512f false
  writeReg has_avx512dq false
  writeReg has_avx512_ifma false
  writeReg has_avx512pf false
  writeReg has_avx512er false
  writeReg has_avx512cd false
  writeReg has_avx512bw false
  writeReg has_avx512vl false
  writeReg has_avx512_vbmi false
  writeReg has_avx512_vbmi2 false
  writeReg has_avx512_vnni false
  writeReg has_avx512_bitalg false
  writeReg has_avx512_vpopcntdq false
  writeReg has_avx512_vp2intersect false
  writeReg has_xsaveopt false
  writeReg has_xsavec false
  writeReg has_xgetbv1 false
  writeReg has_xsaves false
  writeReg has_xfd false
  writeReg has_avx512_fp16 false
  writeReg has_avx512_bf16 false
  writeReg has_vmx false
  writeReg has_la57 false
  writeReg has_page1gb true
  writeReg has_pcid false
  writeReg has_amx_tile false
  writeReg has_amx_int8 false
  writeReg has_amx_bf16 false
  writeReg has_prefetchw false
  writeReg has_clflushopt false
  writeReg has_clzero false
  writeReg has_monitorx false
  writeReg has_clwb false
  writeReg has_cldemote false
  writeReg has_tsxldtrk false
  writeReg has_serialize false
  writeReg has_invpcid false
  writeReg has_smap false
  writeReg has_ptwrite false
  writeReg has_sse4a false
  writeReg has_misalignsse false
  writeReg has_waitpkg false
  writeReg CR4 (((← readReg CR4) &&& (← (cr4_supported_mask ()))) ||| 0x0000000000000600#64)
  writeReg MXCSR_MASK 0x0000FFFF#32
  let loop_i_lower := 0
  let loop_i_upper := 18
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do (set_xsave_component i 0 0 false)
  (pure loop_vars)

def enable_features_v2 (_ : Unit) : SailM Unit := do
  let vmxe ← do (pure (BitVec.access (← readReg CR4) 13))
  (enable_features_v1 ())
  writeReg CR4 (BitVec.update (← readReg CR4) 13 vmxe)
  writeReg has_sse3 true
  writeReg has_ssse3 true
  writeReg has_sse4_1 true
  writeReg has_sse4_2 true
  writeReg has_cx16 true
  writeReg has_xsave true
  writeReg has_xsaveopt true
  writeReg has_xsavec true
  writeReg has_xgetbv1 true
  writeReg has_xsaves true
  writeReg has_popcnt true
  writeReg has_pclmulqdq true
  writeReg has_vmx true

def enable_features_v3 (_ : Unit) : SailM Unit := do
  (enable_features_v2 ())
  writeReg CR4 ((← readReg CR4) ||| 0x0000000000040000#64)
  writeReg XCR0_SUPPORTED 0x0000000000000007#64
  writeReg XCR0 0x0000000000000007#64
  (set_xsave_component 2 256 576 false)
  writeReg has_bmi1 true
  writeReg has_bmi2 true
  writeReg has_fma true
  writeReg has_lzcnt true
  writeReg has_f16c true
  writeReg has_movbe true
  writeReg has_rdrand true
  writeReg has_aesni true
  writeReg has_adx true
  writeReg has_prefetchw true

def enable_features_v4 (_ : Unit) : SailM Unit := do
  (enable_features_v3 ())
  writeReg XCR0_SUPPORTED 0x00000000000000E7#64
  writeReg XCR0 0x00000000000000E7#64
  (set_xsave_component 5 64 1088 false)
  (set_xsave_component 6 512 1152 false)
  (set_xsave_component 7 1024 1664 false)
  writeReg has_avx512f true
  writeReg has_avx512dq true
  writeReg has_avx512_ifma true
  writeReg has_avx512cd true
  writeReg has_avx512bw true
  writeReg has_avx512vl true
  writeReg has_avx512_vbmi true
  writeReg has_avx512_vbmi2 true
  writeReg has_avx512_vnni true
  writeReg has_avx512_bitalg true
  writeReg has_avx512_vpopcntdq true
  writeReg has_avx512_vp2intersect true
  writeReg has_avx512_fp16 true
  writeReg has_avx512_bf16 true
  writeReg has_clflushopt true
  writeReg has_clwb true
  writeReg has_rdseed true
  writeReg has_rdpid true
  writeReg has_sha true
  writeReg has_vpclmulqdq true
  writeReg has_vaes true
  writeReg has_gfni true
  writeReg has_avx_vnni true

def enable_features_all (_ : Unit) : SailM Unit := do
  (enable_features_v4 ())
  writeReg XCR0_SUPPORTED ((← readReg XCR0_SUPPORTED) ||| 0x0000000000060000#64)
  writeReg XCR0 ((← readReg XCR0) ||| 0x0000000000060000#64)
  writeReg has_invpcid true
  writeReg has_cmpccxadd true
  writeReg has_avx512er true
  writeReg has_avx512pf true
  (set_xsave_component 17 64 2752 true)
  (set_xsave_component 18 8192 2816 true)
  writeReg has_xfd true
  writeReg has_altmovcr8 true
  writeReg has_amx_tile true
  writeReg has_amx_int8 true
  writeReg has_amx_bf16 true
  writeReg has_page1gb true
  writeReg has_pcid true
  writeReg has_cldemote true
  writeReg has_serialize true
  writeReg has_waitpkg true
  writeReg has_enqcmd true

def msr_read (idx : (BitVec 32)) : SailM (BitVec 64) := do
  match idx with
  | 0xC0000081 => readReg IA32_STAR
  | 0xC0000082 => readReg IA32_LSTAR
  | 0xC0000083 => readReg IA32_CSTAR
  | 0xC0000084 => readReg IA32_FMASK
  | 0x00000174 => readReg IA32_SYSENTER_CS
  | 0x00000175 => readReg IA32_SYSENTER_ESP
  | 0x00000176 => readReg IA32_SYSENTER_EIP
  | 0xC0000103 => readReg IA32_TSC_AUX
  | 0x000000E1 => readReg IA32_UMWAIT_CONTROL
  | 0x00000277 => readReg IA32_PAT
  | 0x000001D9 => readReg IA32_DEBUGCTL
  | _ => (__rdmsr idx)

def msr_write (idx : (BitVec 32)) (v : (BitVec 64)) : SailM Unit := do
  match idx with
  | 0xC0000081 => writeReg IA32_STAR v
  | 0xC0000082 => writeReg IA32_LSTAR v
  | 0xC0000083 => writeReg IA32_CSTAR v
  | 0xC0000084 => writeReg IA32_FMASK v
  | 0x00000174 => writeReg IA32_SYSENTER_CS v
  | 0x00000175 => writeReg IA32_SYSENTER_ESP v
  | 0x00000176 => writeReg IA32_SYSENTER_EIP v
  | 0xC0000103 => writeReg IA32_TSC_AUX v
  | 0x000000E1 => writeReg IA32_UMWAIT_CONTROL v
  | 0x00000277 => writeReg IA32_PAT v
  | 0x000001D9 => writeReg IA32_DEBUGCTL v
  | _ => (pure (__wrmsr idx v))

