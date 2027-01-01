-- SPDX-License-Identifier: GPL-2.0-only
import Translate
/-! # `mov cr3`: afterwards the cache holds only what a walk would find in the new tables -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {s : St}
/-- no entry that may be used is global. Only with PGE (cr4, bit 7) does the processor make global ones, and when PGE is switched off it forgets all (`cr4_forgets`) -/
def NoGlobal (c : List ptc_entry) : Prop := ∀ e ∈ c, Live e → e.ptc_global = false
theorem removed (q : ptc_sel) (c : List ptc_entry) : ∀ e, e ∈ ptc_remove q c ↔ (e ∈ c ∧ ptc_selected q e = false) := by
  induction c with
  | nil => intro e; simp [ptc_remove]
  | cons a c ih =>
    intro e; rw [ptc_remove]; split
    · rename_i h; rw [ih]; constructor
      · exact fun ⟨a, b⟩ => ⟨List.mem_cons_of_mem _ a, b⟩
      · rintro ⟨x, b⟩; rcases List.mem_cons.1 x with rfl | x
        · rw [h] at b; cases b
        · exact ⟨x, b⟩
    · rename_i h; rw [List.mem_cons, List.mem_cons, ih]; constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨.inl rfl, by simpa using h⟩
        · exact ⟨.inr a, b⟩
      · rintro ⟨rfl | a, b⟩
        · exact .inl rfl
        · exact .inr ⟨a, b⟩
theorem undef1 (Q : BitVec 1 → St → Prop) (E) : Runs (undefined_bitvector 1) Q E s ↔ (Q 0#1 s ∧ Q 1#1 s) := by
  change (0 < 2 ^ 1 ∧ ∀ c : Fin (2 ^ 1), Q (BitVec.ofFin c) s) ↔ _
  constructor
  · exact fun ⟨_, h⟩ => ⟨h 0, h 1⟩
  · rintro ⟨a, b⟩; refine ⟨by decide, fun c => ?_⟩
    rcases c with ⟨c, hc⟩; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · exact a
    · exact b
/-- the flags that say nothing any more after `mov` to a control register -/
def dull (r : Register) : Bool := match r with | .CF | .PF | .AF | .ZF | .SF | .OF => true | _ => false
theorem finish (Q : Unit → St → Prop) (E) (q : ∀ u : St, (u.mem = s.mem) → (∀ r, dull r = false → u.regs r = s.regs r) → Q () u) : Runs (finish_system_register_move ()) Q E s := by
  have step (t : St) (ht : (t.mem = s.mem) ∧ ∀ r, dull r = false → t.regs r = s.regs r) (r : Register) (x : RegisterType r) (hr : dull r = true) : ((t.set r x).mem = s.mem) ∧ ∀ r', dull r' = false → (t.set r x).regs r' = s.regs r' :=
    ⟨ht.1, fun r' h' => by rw [other _ _ _ (by rintro rfl; rw [hr] at h'; cases h')]; exact ht.2 r' h'⟩
  have z : (s.mem = s.mem) ∧ ∀ r, dull r = false → s.regs r = s.regs r := ⟨rfl, fun _ _ => rfl⟩
  have qq (u : St) (h : (u.mem = s.mem) ∧ ∀ r, dull r = false → u.regs r = s.regs r) : Q () u := q u h.1 h.2
  simp only [finish_system_register_move]
  simp only [bind', ite', undef1, write', read', pure']
  split
  · repeat' constructor
    all_goals
      refine qq _ ?_
      repeat' first | exact z | refine step _ ?_ _ _ rfl
  · exact q s rfl fun _ _ => rfl
/-- what `mov cr3` takes out: every entry that may be used and is not global -/
def taken : ptc_sel := { ptc_sel_all () with sel_vpid := some 0#16, sel_pcid := some 0#12, sel_globals := false, sel_combined := some false }
theorem none_live {c : List ptc_entry} (g : NoGlobal c) : ∀ e ∈ ptc_remove taken c, ¬ Live e := by
  intro e h l
  obtain ⟨h, n⟩ := (removed _ _ _).1 h
  have gl := g e h l
  obtain ⟨l1, l2, l3, l4⟩ := l
  have l4 : e.ptc_pcid = 0#12 := l4.resolve_left (by rw [gl]; decide)
  simp [ptc_selected, taken, ptc_sel_all, l1, l2, l3, l4, gl] at n
theorem fits (x : BitVec 64) (h : x.toNat < 2 ^ 39) : (x &&& ~~~(0#1 +++ zero_extend (m := 63) (ones (n := 39))) = 0#64) ∧ ((0#1 +++ Sail.BitVec.extractLsb x 62 0 : BitVec 64) = x) := by
  have e : (0#1 +++ zero_extend (m := 63) (ones (n := 39)) : BitVec 64) = 0x7FFFFFFFFF#64 := by decide
  have c : ∀ j, j < 64 → (~~~ 0x7FFFFFFFFF#64 : BitVec 64).getLsbD j = decide (39 ≤ j) := by decide
  constructor
  · rw [e]; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, c j hj]
    by_cases k : 39 ≤ j
    · have : x.getLsbD j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) k))
      simp [this]
    · simp [k]
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.append 0#1 (Sail.BitVec.extractLsb x 62 0)).toNat = _
    have a : (Sail.BitVec.extractLsb x 62 0).toNat = x.toNat := by simp [Sail.BitVec.extractLsb]; omega
    have b : (0#1 ++ Sail.BitVec.extractLsb x 62 0).toNat = x.toNat := by rw [BitVec.toNat_append, a]; simp
    exact b
/-- what differs between `v` and `u` is the control register `c`, the cache, and flags that say nothing -/
def Only (c : Register) (v u : St) : Prop := (u.mem = v.mem) ∧ (∀ r, dull r = false → r ≠ c → r ≠ .ptc → u.regs r = v.regs r)
/-- **`mov cr3, x`.** If no usable entry was global, then no entry that may be used is left: the cache is as good as empty, whatever tables `x` leads to. Nothing else changes but cr3 and flags that say nothing.
`D`: the bytes of the instruction name cr3 and a register that holds `x`; reading them may have changed the machine (the cache, for one), `v` is the machine after that, and `R` what is known of it -/
theorem cr3_forgets (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (hx : x.toNat < 2 ^ 39) (R : St → Prop)
    (D : Runs (decode_mov_cr pfx) (fun a v => (a = (3, rm)) ∧ (Plain v) ∧ (gpr v rm = x) ∧ (NoGlobal (v.regs .ptc)) ∧ (R v)) (fun _ _ => False) s) :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR3 = x) ∧ (∀ e ∈ u.regs .ptc, ¬ Live e) ∧ (∃ v, (R v) ∧ (Only .CR3 v u))) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  refine mono D (fun a v ha => ?_) (fun _ _ h => h)
  obtain ⟨rfl, p, gx, g, rv⟩ := ha
  obtain ⟨f1, f2⟩ := fits _ hx
  have long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  unfold gpr at gx
  simp [bind', ite', p.vmx, vmx_prepare_cr_write, read_system_gpr, p.mode, read_gpr, cr_reserved_mask, p.pcid, p.long, ptc_invalidate_pcid, ptc_sel_linear, ptc_invalidate, p.ept, ptc_cur_vpid, zeros, long, gx, f1, f2]
  refine finish _ _ fun u hm hr => ⟨?_, ?_, v, rv, hm, fun r h1 h2 h3 => ?_⟩
  · rw [hr _ rfl]; simp
  · rw [hr _ rfl, same]; exact none_live g
  · rw [hr r h1, other _ _ _ (Ne.symm h3), other _ _ _ (Ne.symm h2)]
/-- so what `iretq_agrees` asks of the cache is true behind `mov cr3`, for any tables -/
theorem known_empty (m : Tables) {c : List ptc_entry} (h : ∀ e ∈ c, ¬ Live e) : Known m c := fun e he l => absurd l (h e he)
/-- as long as PGE is off, the model makes no global entry: `ptc_fill` is its only function that adds one -/
theorem fill_global (kind : PTCKind) (l : Nat) (a y e r : BitVec 64) (b : Bool) (pge : BitVec.access (s.regs .CR4) 7 = 0#1) (g : NoGlobal (s.regs .ptc)) (E) : Runs (ptc_fill kind l a y e r b) (fun _ u => NoGlobal (u.regs .ptc)) E s := by
  have new (x : ptc_entry) (h : x.ptc_global = false) : NoGlobal (x :: s.regs .ptc) := fun e he l => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h
    · exact g e he l
  simp only [ptc_fill]
  simp [bind', choose, ite', ptc_cur_vpid, ptc_cur_pcid, ptc_cur_ep4ta, pge]
  repeat' first | split | constructor
  all_goals first | exact new _ rfl | exact g
/-- what switching PGE off takes out: every entry that may be used -/
def takenAll : ptc_sel := { ptc_sel_all () with sel_vpid := some 0#16, sel_combined := some false }
theorem none_left (c : List ptc_entry) : ∀ e ∈ ptc_remove takenAll c, ¬ Live e := by
  intro e h ⟨l1, l2, l3, _⟩
  have n := ((removed _ _ _).1 h).2
  simp [ptc_selected, takenAll, ptc_sel_all, l1, l2, l3] at n
/-- **`mov cr4, x` that switches PGE off** takes out every entry that may be used, global or not. `M`: the bits that this processor knows. No virtual machines are switched on -/
theorem cr4_forgets (pfx : Prefixes) (rm : Nat) (x k : BitVec 64) (off : BitVec.access x 7 = 0#1) (pae : BitVec.access x 5 = 1#1) (la57 : BitVec.access x 12 = 0#1) (pcid : BitVec.access x 17 = 0#1) (hk : x &&& ~~~ k = 0#64) (R : St → Prop)
    (D : Runs (decode_mov_cr pfx) (fun a v => (a = (4, rm)) ∧ (Plain v) ∧ (gpr v rm = x) ∧ (v.regs .in_vmx_root = false) ∧ (BitVec.access (v.regs .CR4) 7 = 1#1) ∧ (∀ (Q : BitVec 64 → St → Prop) (E), Q k v → Runs (cr4_supported_mask ()) Q E v) ∧ (R v)) (fun _ _ => False) s) :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR4 = x) ∧ (∀ e ∈ u.regs .ptc, ¬ Live e) ∧ (∃ v, (R v) ∧ (Only .CR4 v u))) (fun _ _ => False) s := by
  unfold dispatch_2byte_gpr
  simp (config := { decide := true }) only [bind', ite_true, ite_false, Bool.false_eq_true]
  refine mono D (fun a v ha => ?_) (fun _ _ h => h)
  obtain ⟨rfl, p, gx, root, on, M, rv⟩ := ha
  have long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  unfold gpr at gx
  simp [bind', ite', p.vmx, vmx_prepare_cr_write, read_system_gpr, p.mode, read_gpr, cr_reserved_mask, long, gx]
  refine M _ _ ?_
  simp [hk, zeros, p.long, p.paging, p.four, p.pcid, pae, la57, pcid, on, off, vmx_cr_fixed_check, root, bind', ite', ptc_sel_linear, p.ept, ptc_cur_vpid, p.vmx, ptc_invalidate]
  refine finish _ _ fun u hm hr => ⟨?_, ?_, v, rv, hm, fun r h1 h2 h3 => ?_⟩
  · rw [hr _ rfl]; simp
  · rw [hr _ rfl, other _ _ _ (by decide), same]; exact none_left _
  · rw [hr r h1, other _ _ _ (Ne.symm h2), other _ _ _ (Ne.symm h3)]
end Runs
