-- SPDX-License-Identifier: GPL-2.0-only
import Cr3
import Bridge
/-! # Our first instructions: cr4, cr0, cr3. Behind them no old page entry is left that could be used, whatever the firmware did -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {s : St}
theorem remove_keeps (q : ptc_sel) {c : List ptc_entry} (g : NoGlobal c) : NoGlobal (ptc_remove q c) := fun e h l => g e ((removed q c e).1 h).1 l
theorem same_bit (x : BitVec 64) (i : Nat) (y : BitVec 1) (h : BitVec.access x i = y) : Sail.BitVec.update x i y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [upd1, ite_eq_left hj, ← h]; split
  · rename_i e; rw [access_bit, e]
  · rfl
/-- the bits of cr4 up to 10 are on every processor of the model -/
theorem cr4_known (x : BitVec 64) (low : x.toNat < 2 ^ 11) (Q : BitVec 64 → St → Prop) (E) (h : ∀ k, x &&& ~~~ k = 0#64 → Q k s) : Runs (cr4_supported_mask ()) Q E s := by
  simp only [cr4_supported_mask, bind', pure']
  refine h _ ?_
  have c : ∀ j, j < 11 → (0x7FF#64 : BitVec 64).getLsbD j = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases a : j < 11
  · simp only [upd1]; simp [-BitVec.getLsbD_eq_getElem, hj, c j a, show j ≠ 12 by omega, show j ≠ 13 by omega, show j ≠ 16 by omega, show j ≠ 17 by omega, show j ≠ 18 by omega, show j ≠ 21 by omega]
  · have : x.getLsbD j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [-BitVec.getLsbD_eq_getElem, this]
/-- the cache of `u` holds nothing that that of `v` did not hold -/
def Fewer (v u : St) : Prop := ∀ e ∈ u.regs .ptc, e ∈ v.regs .ptc
/-- **`mov cr4, x` with PGE off**, whether PGE was on before or not. If it was off, we must believe that the firmware has left no global entry -/
theorem cr4_clean (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (off : BitVec.access x 7 = 0#1) (pae : BitVec.access x 5 = 1#1) (la57 : BitVec.access x 12 = 0#1) (pcid : BitVec.access x 17 = 0#1) (low : x.toNat < 2 ^ 11) (R : St → Prop)
    (D : Runs (decode_mov_cr pfx) (fun a v => (a = (4, rm)) ∧ (Plain v) ∧ (gpr v rm = x) ∧ (v.regs .in_vmx_root = false) ∧ (BitVec.access (v.regs .CR4) 7 = 1#1 ∨ NoGlobal (v.regs .ptc)) ∧ (R v)) (fun _ _ => False) s) :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR4 = x) ∧ (NoGlobal (u.regs .ptc)) ∧ (∃ v, (R v) ∧ (Only .CR4 v u) ∧ (Fewer v u))) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  refine mono D (fun a v ha => ?_) (fun _ _ h => h)
  obtain ⟨rfl, p, gx, root, on, rv⟩ := ha
  have long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  unfold gpr at gx
  simp [bind', ite', p.vmx, vmx_prepare_cr_write, read_system_gpr, p.mode, read_gpr, cr_reserved_mask, long, gx]
  refine cr4_known x low _ _ fun k hk => ?_
  simp [hk, zeros, p.long, p.paging, p.four, p.pcid, pae, la57, pcid, off, vmx_cr_fixed_check, root, bind', ite', ptc_sel_linear, p.ept, ptc_cur_vpid, p.vmx, ptc_invalidate, ptc_cur_pcid, ptc_invalidate_pcid]
  have fin (c : List ptc_entry) (hc : NoGlobal c) (few : ∀ e ∈ c, e ∈ v.regs .ptc) : Runs (finish_system_register_move ()) (fun _ u => (u.regs .CR4 = x) ∧ (NoGlobal (u.regs .ptc)) ∧ (∃ v, (R v) ∧ (Only .CR4 v u) ∧ (Fewer v u))) (fun _ _ => False) ((v.set .ptc c).set .CR4 x) := by
    refine finish _ _ fun u hm hr => ⟨?_, ?_, v, rv, ⟨hm, fun r h1 h2 h3 => ?_⟩, ?_⟩
    · rw [hr _ rfl]; simp
    · rw [hr _ rfl, other _ _ _ (by decide), same]; exact hc
    · rw [hr r h1, other _ _ _ (Ne.symm h2), other _ _ _ (Ne.symm h3)]
    · intro e h; rw [hr _ rfl, other _ _ _ (by decide), same] at h; exact few e h
  have self : v.set .ptc (v.regs .ptc) = v := v.set_self _
  split
  · rename_i h
    have g : NoGlobal (v.regs .ptc) := on.resolve_left (by rw [← h]; decide)
    split
    · exact fin _ (remove_keeps _ g) fun e h => ((removed _ _ _).1 h).1
    · have := fin _ g fun _ h => h; rwa [self] at this
  · exact fin _ (fun e h l => absurd l (none_left _ e h)) fun e h => ((removed _ _ _).1 h).1
set_option maxHeartbeats 4000000 in
/-- **`mov cr0, x`** with paging on before and after, in 64-bit mode: nothing else changes but flags that say nothing -/
theorem cr0_sets (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (pg : BitVec.access x 31 = 1#1) (pe : BitVec.access x 0 = 1#1) (nw : BitVec.access x 29 = 0#1 ∨ BitVec.access x 30 = 1#1) (hx : (x &&& 0xE005003F#64) ||| 0x10#64 = x) (hi : x &&& 0xFFFFFFFF00000000#64 = 0#64) (R : St → Prop)
    (D : Runs (decode_mov_cr pfx) (fun a v => (a = (0, rm)) ∧ (Plain v) ∧ (gpr v rm = x) ∧ (v.regs .in_vmx_root = false) ∧ (BitVec.access (v.regs .EFER) 8 = 1#1) ∧ ((v.regs .SegCache)[1]!.seg_l = 1#1) ∧ (R v)) (fun _ _ => False) s) :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR0 = x) ∧ (∃ v, (R v) ∧ (Only .CR0 v u) ∧ (u.regs .ptc = v.regs .ptc))) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  refine mono D (fun a v ha => ?_) (fun _ _ h => h)
  obtain ⟨rfl, p, gx, root, lme, L, rv⟩ := ha
  have long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  unfold gpr at gx
  simp [bind', ite', p.vmx, vmx_prepare_cr_write, read_system_gpr, p.mode, read_gpr, cr_reserved_mask, long, gx, hi, zeros, hx, p.paging, pg, pe, lme, L, vmx_cr_fixed_check, root]
  have no : ¬ (BitVec.access x 29 &&& ~~~BitVec.access x 30 = 1#1) := by rcases nw with h | h <;> rw [h] <;> rcases one (BitVec.access x 30) with k | k <;> rcases one (BitVec.access x 29) with k' | k' <;> simp_all
  rw [ite_eq_right no]
  have L' : (v.regs .SegCache)[1].seg_l = 1#1 := by rw [← L]; simp
  simp [root, lme, L, L', CS, bind', ite', p.long, same_bit]
  refine finish _ _ fun u hm hr => ⟨?_, v, rv, ⟨hm, fun r h1 h2 h3 => ?_⟩, ?_⟩
  · rw [hr _ rfl]; simp
  · rw [hr r h1]; by_cases c : r = .cur_mode
    · subst c; simp [p.mode]
    · by_cases d : r = .EFER
      · subst d; simp [same_bit _ _ _ p.long]
      · rw [other _ _ _ (Ne.symm c), other _ _ _ (Ne.symm d), other _ _ _ (Ne.symm h2)]
  · rw [hr _ rfl]; simp
theorem efer_bits (x : BitVec 64) (only : x &&& ~~~ 0xD01#64 = 0#64) : (Sail.BitVec.extractLsb x 63 11 ++ (BitVec.access x 10 ++ (Sail.BitVec.extractLsb x 9 8 ++ (0#7 ++ BitVec.access x 0))) : BitVec 64) = x := by
  have c : ∀ j, j < 64 → (1 ≤ j ∧ j ≤ 7) → (~~~ 0xD01#64 : BitVec 64).getLsbD j = true := by decide
  have z (j : Nat) (hj : j < 64) (k : 1 ≤ j ∧ j ≤ 7) : x.getLsbD j = false := by
    have t : (x &&& ~~~ 0xD01#64).getLsbD j = false := by rw [only]; simp
    rwa [BitVec.getLsbD_and, c j hj k, Bool.and_true] at t
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
  by_cases a : j < 11
  · by_cases b : j < 10
    · by_cases d : j < 8
      · by_cases e : j < 1
        · obtain rfl : j = 0 := by omega
          simpa [-BitVec.getLsbD_eq_getElem] using access_bit x 0
        · have := z j (by omega) (by omega); simp [-BitVec.getLsbD_eq_getElem, show j < 11 by omega, show j < 10 by omega, show j < 8 by omega, e, this]
      · simp [-BitVec.getLsbD_eq_getElem, show j < 11 by omega, show j < 10 by omega, d, show j - 8 < 2 by omega, show 8 + (j - 8) = j by omega]
    · obtain rfl : j = 10 := by omega
      simpa [-BitVec.getLsbD_eq_getElem] using access_bit x 10
  · simp [-BitVec.getLsbD_eq_getElem, show ¬ j < 11 by omega, show j - 11 < 53 by omega, show 11 + (j - 11) = j by omega]
/-- **`wrmsr` with ecx = 0xC0000080**: EFER gets the bits SCE, LME and NXE of `x`; LMA stays as it is. Nothing else changes -/
theorem efer_sets (pfx : Prefixes) (x : BitVec 64) (p : Plain s) (zero : s.regs .cur_cpl = 0) (c : Sail.BitVec.extractLsb (gpr s 1) 31 0 = 0xC0000080#32) (hx : (Sail.BitVec.extractLsb (gpr s 2) 31 0 +++ Sail.BitVec.extractLsb (gpr s 0) 31 0 : BitVec 64) = x)
    (only : x &&& ~~~ 0xD01#64 = 0#64) (lme : BitVec.access x 8 = BitVec.access (s.regs .EFER) 8) (lma : BitVec.access x 10 = BitVec.access (s.regs .EFER) 10) :
    Runs (dispatch_2byte_gpr 48 pfx) (fun _ u => u = s.set .EFER x) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  have c : Sail.BitVec.extractLsb (s.regs .GPR)[1] 31 0 = 0xC0000080#32 := by simpa [gpr] using c
  have hx : (Sail.BitVec.extractLsb (s.regs .GPR)[2] 31 0 +++ Sail.BitVec.extractLsb (s.regs .GPR)[0] 31 0 : BitVec 64) = x := by simpa [gpr] using hx
  have a1 : zopz0zIzJ_u 0xC0000080#32 0xC0000102#32 = true ∧ zopz0zKzJ_u 0xC0000080#32 0xC0000100#32 = false ∧ zopz0zIzJ_u 0xC0000080#32 623#32 = false ∧ zopz0zIzJ_u 0xC0000080#32 527#32 = false := by decide
  have m1 (Q : Bool → St → Prop) (E) : Runs (msr_unavailable 0xC0000080#32 true) Q E s ↔ Q false s := by
    have b : is_mtrr 0xC0000080#32 = false ∧ zopz0zKzJ_u 0xC0000080#32 0xC0000080#32 = true ∧ zopz0zIzJ_u 0xC0000080#32 0xC0000084#32 = true := by decide
    simp [msr_unavailable, bind', b]
  have m2 (Q : Bool → St → Prop) (E) : Runs (invalid_efer_write x) Q E s ↔ Q false s := by
    have z (y : BitVec 64) : x &&& ~~~(0xD01#64 ||| y) = 0#64 := by rw [BitVec.not_or, ← BitVec.and_assoc, only]; simp
    simp [invalid_efer_write, bind', p.paging, lme, lma, z, zeros]
  have m3 : invalid_memory_type_write 0xC0000080#32 x = false := by
    simp [invalid_memory_type_write, fixed_mtrr, variable_mtrr, a1]
  have m4 (Q : Bool → St → Prop) (E) : (∀ b, Q b s) → Runs (canonical_cpu_address x) Q E s := by
    intro h; simp [canonical_cpu_address, bind', ite']; split <;> exact h _
  simp [bind', ite', zero, p.vmx, vmx_exit_if_wrmsr, read_gpr, RCX, RDX, RAX, c, hx, m1]
  refine m4 _ _ fun b => ?_
  simp [m2, m3, a1, bind', ite']
  have o : (4294967295#64 ||| sign_extend (bool_to_bit true)) = BitVec.allOnes 64 := by decide
  rw [o, BitVec.and_allOnes, ← lma]; exact congrArg (s.set .EFER) (efer_bits x only)
/-- **`wrmsr` with ecx = 0x174**: SYSENTER_CS gets the low 32 bits -/
theorem sysenter_sets (pfx : Prefixes) (x : BitVec 64) (p : Plain s) (zero : s.regs .cur_cpl = 0) (c : Sail.BitVec.extractLsb (gpr s 1) 31 0 = 0x174#32) (hx : (Sail.BitVec.extractLsb (gpr s 2) 31 0 +++ Sail.BitVec.extractLsb (gpr s 0) 31 0 : BitVec 64) = x) :
    Runs (dispatch_2byte_gpr 48 pfx) (fun _ u => u = s.set .IA32_SYSENTER_CS (x &&& 0xFFFFFFFF#64)) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  have c : Sail.BitVec.extractLsb (s.regs .GPR)[1] 31 0 = 0x174#32 := by simpa [gpr] using c
  have hx : (Sail.BitVec.extractLsb (s.regs .GPR)[2] 31 0 +++ Sail.BitVec.extractLsb (s.regs .GPR)[0] 31 0 : BitVec 64) = x := by simpa [gpr] using hx
  have a1 : zopz0zKzJ_u 0x174#32 0xC0000100#32 = false ∧ zopz0zKzJ_u 0x174#32 616#32 = false ∧ zopz0zKzJ_u 0x174#32 512#32 = false ∧ is_mtrr 0x174#32 = false ∧ zopz0zKzJ_u 0x174#32 0x174#32 = true ∧ zopz0zIzJ_u 0x174#32 0x176#32 = true := by decide
  have m1 (Q : Bool → St → Prop) (E) : Runs (msr_unavailable 0x174#32 true) Q E s ↔ Q false s := by
    simp [msr_unavailable, bind', a1]
  have m2 (Q : Bool → St → Prop) (E) : (∀ b, Q b s) → Runs (invalid_efer_write x) Q E s := by
    intro h; simp only [invalid_efer_write, bind']; exact h _
  have m3 : invalid_memory_type_write 0x174#32 x = false := by
    simp [invalid_memory_type_write, fixed_mtrr, variable_mtrr, a1]
  have m4 (Q : Bool → St → Prop) (E) : (∀ b, Q b s) → Runs (canonical_cpu_address x) Q E s := by
    intro h; simp [canonical_cpu_address, bind', ite']; split <;> exact h _
  simp [bind', ite', zero, p.vmx, vmx_exit_if_wrmsr, read_gpr, RCX, RDX, RAX, c, hx, m1]
  refine m4 _ _ fun b => m2 _ _ fun b' => ?_
  simp [m3, a1, bind', ite', msr_write]
  have o : (4294967295#64 ||| sign_extend (bool_to_bit false)) = 4294967295#64 := by decide
  rw [o]
end Runs
