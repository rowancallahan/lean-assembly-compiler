/- By hand: the block of mutually recursive functions around `currentlyEnabled`. -/
import Restricted.Gen
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 4000000

mutual
theorem keeps.LeanRV64D.Functions.currentlyEnabled [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (e : extension) :
    K s0 (_root_.LeanRV64D.Functions.currentlyEnabled e) := by
  cases e <;> unfold _root_.LeanRV64D.Functions.currentlyEnabled <;> keeps
termination_by (_root_.LeanRV64D.Functions.currentlyEnabled_measure e).toNat
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.check_stateen_bit [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (p : Privilege) (b : stateen_bit) (n : Nat) :
    K s0 (_root_.LeanRV64D.Functions.check_stateen_bit p b n) := by
  unfold _root_.LeanRV64D.Functions.check_stateen_bit; keeps
termination_by 7
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_hstateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (i : Nat) :
    K s0 (_root_.LeanRV64D.Functions.get_hstateen i) := by
  unfold _root_.LeanRV64D.Functions.get_hstateen; keeps
termination_by 6
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_sstateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (i : Nat) :
    K s0 (_root_.LeanRV64D.Functions.get_sstateen i) := by
  unfold _root_.LeanRV64D.Functions.get_sstateen; keeps
termination_by 3
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_xLPE [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (p : Privilege) :
    K s0 (_root_.LeanRV64D.Functions.get_xLPE p) := by
  unfold _root_.LeanRV64D.Functions.get_xLPE; keeps
termination_by 2
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_hstateen_accessible [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_hstateen_accessible u) := by
  unfold _root_.LeanRV64D.Functions.is_hstateen_accessible; keeps
termination_by 5
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_sstateen_accessible [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_sstateen_accessible u) := by
  unfold _root_.LeanRV64D.Functions.is_sstateen_accessible; keeps
termination_by 2
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_zfinx_enabled_by_stateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_zfinx_enabled_by_stateen u) := by
  unfold _root_.LeanRV64D.Functions.is_zfinx_enabled_by_stateen; keeps
termination_by 8
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.virtual_memory_supported [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.virtual_memory_supported u) := by
  unfold _root_.LeanRV64D.Functions.virtual_memory_supported; keeps
termination_by 3
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
end

/- The page table walk (recursive). -/
keeps_callees LeanRV64D.Functions.pt_walk

theorem keeps.LeanRV64D.Functions.pt_walk [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (w : Nat)
    (vpn : BitVec (w - 12)) (access : MemoryAccessType mem_payload) (priv : Privilege)
    (mxr sum : Bool) (base : BitVec (if (w = 32 : Bool) then 22 else 44)) (level : Nat) (glob : Bool)
    (ext : Unit) :
    K s0 (_root_.LeanRV64D.Functions.pt_walk w vpn access priv mxr sum base level glob ext) := by
  unfold _root_.LeanRV64D.Functions.pt_walk; keeps
termination_by level
decreasing_by all_goals (simp_all; omega)

/- CSR access. -/
keeps_callees LeanRV64D.Functions.write_CSR

/- A CSR `b` of User level has bits 9 and 8 zero. No test of `write_CSR` for a higher CSR can
then pass: either a number, or a slice of the number. -/
theorem csr_bits {b : BitVec 12} (h : _root_.LeanRV64D.Functions.csrPriv b = 0#2) :
    b.getLsbD 8 = false ∧ b.getLsbD 9 = false := by
  have e0 := congrArg (fun x => BitVec.getLsbD x 0) h
  have e1 := congrArg (fun x => BitVec.getLsbD x 1) h
  simp [_root_.LeanRV64D.Functions.csrPriv, Sail.BitVec.extractLsb] at e0 e1
  exact ⟨e0, e1⟩

theorem csr_num {b n : BitVec 12} (h : _root_.LeanRV64D.Functions.csrPriv b = 0#2)
    (hn : n.getLsbD 8 = true ∨ n.getLsbD 9 = true) : b ≠ n := by
  have := csr_bits h
  intro e; subst e; simp [← BitVec.getLsbD_eq_getElem, this.1, this.2] at hn

theorem csr_slice4 {b : BitVec 12} {n : BitVec 8} (h : _root_.LeanRV64D.Functions.csrPriv b = 0#2)
    (hn : n.getLsbD 4 = true ∨ n.getLsbD 5 = true) : Sail.BitVec.extractLsb b 11 4 ≠ n := by
  have := csr_bits h
  intro e; subst e; simp [← BitVec.getLsbD_eq_getElem, Sail.BitVec.extractLsb, this.1, this.2] at hn

theorem csr_slice5 {b : BitVec 12} {n : BitVec 7} (h : _root_.LeanRV64D.Functions.csrPriv b = 0#2)
    (hn : n.getLsbD 3 = true ∨ n.getLsbD 4 = true) : Sail.BitVec.extractLsb b 11 5 ≠ n := by
  have := csr_bits h
  intro e; subst e; simp [← BitVec.getLsbD_eq_getElem, Sail.BitVec.extractLsb, this.1, this.2] at hn

macro "csr_dead" h:ident c:ident : tactic => `(tactic|
  (exfalso
   simp only [Bool.and_eq_true, beq_iff_eq] at $c:ident
   first
   | exact csr_num $h (by decide) $c
   | exact csr_num $h (by decide) ($c).1
   | exact csr_slice4 $h (by decide) $c
   | exact csr_slice4 $h (by decide) ($c).1
   | exact csr_slice5 $h (by decide) $c
   | exact csr_slice5 $h (by decide) ($c).1))

theorem keeps.LeanRV64D.Functions.write_CSR [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (b : BitVec 12)
    (h : _root_.LeanRV64D.Functions.csrPriv b = 0#2) (v : BitVec 64) :
    K s0 (_root_.LeanRV64D.Functions.write_CSR b v) := by
  unfold _root_.LeanRV64D.Functions.write_CSR
  repeat' (first | (rename_i c; csr_dead h c; done) | keeps_step)

/- `doCSR` reaches `write_CSR` only after the privilege check. -/
keeps_callees LeanRV64D.Functions.doCSR

theorem check_CSR_result_above_user (b : BitVec 12) (a : CSRAccessType)
    (h : _root_.LeanRV64D.Functions.csrPriv b ≠ 0#2) :
    check_CSR_result b .User a = pure (.CSR_Illegal ()) := by
  have e : zopz0zKzJ_u (0#2) (_root_.LeanRV64D.Functions.csrPriv b) = false := by
    revert h
    generalize _root_.LeanRV64D.Functions.csrPriv b = x
    revert x; decide
  have v : (Privilege.User == Privilege.VirtualSupervisor
      || Privilege.User == Privilege.VirtualUser) = false := by decide
  simp [check_CSR_result, check_CSR, check_CSR_priv, privLevel_to_CSR_privbits, andM, ToBool.toBool,
    e, v]

theorem keeps.LeanRV64D.Functions.doCSR [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (b : BitVec 12)
    (v : BitVec 64) (rd : regidx) (op : csrop) (a : CSRAccessType) :
    K s0 (_root_.LeanRV64D.Functions.doCSR b v rd op a) := by
  by_cases h : _root_.LeanRV64D.Functions.csrPriv b = 0#2
  · unfold _root_.LeanRV64D.Functions.doCSR
    keeps
    all_goals keeps_step
  · unfold _root_.LeanRV64D.Functions.doCSR
    refine K_readPriv h0.user _ ?_
    rw [check_CSR_result_above_user b a h, pure_bind]
    keeps

end Restricted
