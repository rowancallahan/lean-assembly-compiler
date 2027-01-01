-- SPDX-License-Identifier: GPL-2.0-only
import Walk
/-! # An address through the tables, and what is read there -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {x : BitVec 64}
/-- a register of the program, by its number -/
def gpr (s : St) (i : Nat) : BitVec 64 := (s.regs .GPR)[i]!
/-- what is looked for in the cache: nothing is found, or an entry that fits -/
theorem find (a : PTAccess) (b : Bool) (s : St) (p : Plain s) (Q : Option ptc_entry → St → Prop) (E) (c : List ptc_entry)
    (h0 : Q none s) (h1 : ∀ e ∈ c, Live e → x &&& e.ptc_mask = e.ptc_addr → ((writes a = true ∧ e.ptc_leaf = true) → BitVec.access e.ptc_entry 6 = 1#1) → Q (some e) s) :
    Runs (ptc_find c .PTC_Paging4 x (writes a) b) Q E s := by
  induction c with
  | nil => rw [ptc_find]; exact h0
  | cons e c ih =>
    have i := ih (fun e h => h1 e (List.mem_cons_of_mem _ h))
    have h := h1 e List.mem_cons_self
    rw [ptc_find]
    simp [bind', ite', ptc_usable, k3, k4, ptc_cur_vpid, ptc_cur_pcid, ptc_cur_ep4ta, p.vmx, p.pcid, p.ept, choose, zeros, bne]
    have z (o : writes a = false ∨ e.ptc_leaf = false ∨ BitVec.access e.ptc_entry 6 = 1#1) : (writes a = true ∧ e.ptc_leaf = true) → BitVec.access e.ptc_entry 6 = 1#1 := fun ⟨h1, h2⟩ => by
      rcases o with o | o | o
      · rw [o] at h1; cases h1
      · rw [o] at h2; cases h2
      · exact o
    have lv (o : (!e.ptc_kind == PTCKind.PTC_EPT && ((e.ptc_kind == PTCKind.PTC_Paging4 || e.ptc_leaf) && (e.ptc_vpid == 0#16 && (e.ptc_combined == s.regs .ept_active && ((!s.regs .ept_active || e.ptc_ep4ta == (s.regs .vmcs).ept_pointer &&& 4503599627366400#64) &&
        (e.ptc_global || e.ptc_pcid == 0#12)))))) = true) : Live e := by
      rw [p.ept] at o; simp at o
      exact ⟨o.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2⟩
    constructor
    · split
      · rename_i o; exact h (lv o.2.1) o.2.2.1 (z (or_assoc.1 o.2.2.2))
      · exact i
    · split
      · rename_i o; exact h (lv o.2.1.1) o.2.1.2.1 (z (or_assoc.1 o.2.1.2.2))
      · exact i
/-- the walk from an old entry of the cache -/
theorem cached (a : PTAccess) (s : St) (hm : s.tables = m) (p : Plain s) (Q : BitVec 64 → St → Prop) (E) (q r' : BitVec 64) (d : Bool)
    (e : Ends m x 3 m.first all_rights q r' d) (k : Known m (s.regs .ptc)) (al : allowed s r' a = true) (dd : writes a = true → d = true)
    (h : ∀ c, Known m c → Q q (s.set .ptc c)) (o : ptc_entry) (ho : o ∈ s.regs .ptc) (lo : Live o) (hx : x &&& o.ptc_mask = o.ptc_addr) :
    Runs (lin_walk .PTC_Paging4 x a zeros o.ptc_level o.ptc_rights (some o)) Q E s := by
  obtain ⟨ok, om, ol, oo⟩ := k o ho lo
  obtain ⟨t, g, oe, og⟩ := oo x hx
  have e' := e.of_reach g
  have o1 := og.1
  have hs : Q q s := by have := h _ k; rwa [St.set_self] at this
  generalize o.ptc_level = l at *; generalize o.ptc_rights = r at *
  cases e' with
  | page _ _ _ _ f =>
    rw [← oe] at f
    rw [f] at ol
    rw [lin_walk]
    rw [← oe] at al hs
    simp [bind', ite', k1, reserved_eq _ _ _ p, allowed_eq _ _ _ p, al, o1, ol, om, ok, zeros, leaf_frame]
    exact hs
  | next l _ _ _ _ _ _ f n =>
    have g' := Reach.down l t r g (by rw [← oe]; exact og) f
    rw [← oe] at f g' n
    rw [f] at ol
    rw [lin_walk]
    simp [bind', ite', k1, o1, ol]
    exact walk a l _ _ s hm p Q E q r' d g' n k al dd h
theorem translate (a : PTAccess) (s : St) (hm : s.tables = m) (p : Plain s) (Q : BitVec 64 → St → Prop) (E) (q r' : BitVec 64) (d : Bool)
    (e : Ends m x 3 m.first all_rights q r' d) (k : Known m (s.regs .ptc)) (al : allowed s r' a = true) (dd : writes a = true → d = true)
    (h : ∀ c, Known m c → Q q (s.set .ptc c)) : Runs (translate_addr x a) Q E s := by
  simp [translate_addr, tlb_key, bind', ite', p.paging, p.long, p.four, __tlb_lookup, lin_translate]
  have hw : (a == PTAccess.PT_Write || a == PTAccess.PT_ImplicitWrite) = writes a := by cases a <;> rfl
  have c : Runs (lin_walk .PTC_Paging4 x a (s.regs .CR3 &&& 4503599627366400#64) 3 all_rights none) Q E s := by
    subst hm; exact walk a 3 _ _ s rfl p Q E q r' d .top e k al dd h
  have c' := fun o ho lo hx => cached a s hm p Q E q r' d e k al dd h o ho lo hx
  rw [hw]; simp only [ptc_start]; simp [bind']
  refine find a true s p _ _ _ ?_ fun o ho lo hx _ => ?_
  · simp
    refine find a false s p _ _ _ ?_ fun o ho lo hx _ => ?_
    · simpa [bind'] using c
    · simpa using c' o ho lo hx
  · simpa using c' o ho lo hx
/-- the situation: the tables `m`, nothing else in the cache, and no breakpoints -/
structure Sit (m : Tables) (s : St) : Prop where
  tables : s.tables = m
  plain : Plain s
  known : Known m (s.regs .ptc)
  quiet : s.regs .DR7 = 0x400#64
theorem Sit.cache {s : St} (h : Sit m s) (c : List ptc_entry) (k : Known m c) : Sit m (s.set .ptc c) := ⟨h.tables ▸ s.tables_ptc c, h.plain.ptc c, by simpa using k, by simpa using h.quiet⟩
def canon (x : BitVec 64) : Prop := (Sail.BitVec.extractLsb x 63 47 = 0#17) ∨ (Sail.BitVec.extractLsb x 63 47 = BitVec.allOnes 17)
instance (x : BitVec 64) : Decidable (canon x) := by unfold canon; infer_instance
theorem canon_eq (x : BitVec 64) (s : St) (p : Plain s) (Q : Bool → St → Prop) (E) : Runs (is_canonical_linear x) Q E s ↔ Q (decide (canon x)) s := by
  simp [is_canonical_linear, bind', ite', p.four, zeros, ones, sail_ones, canon]
  apply iff_of_eq; congr 1
theorem linear_eq (x : BitVec 64) (s : St) (p : Plain s) (Q : BitVec 64 → St → Prop) (E) (n : Int) (h1 : canon x) (h2 : canon (BitVec.addInt x (n - 1))) : Runs (stack_linear x n) Q E s ↔ Q x s := by
  have k : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  have a : ¬ SS = FS := by decide
  have b : ¬ SS = GS := by decide
  simp [stack_linear, get_seg_base, bind', p.mode, check_canonical_range, ite', canon_eq _ _ p, h1, h2, k, a, b]
theorem note (x : BitVec 64) (n : Int) (w : Bool) (s : St) (Q : Unit → St → Prop) (E) (h : s.regs .DR7 = 0x400#64) : Runs (note_data_access x n w) Q E s ↔ Q () s := by
  simp only [note_data_access, forIn_eq]
  have a : Sail.BitVec.extractLsb 0x400#64 17 16 = 0#2 := by decide
  have b : Sail.BitVec.extractLsb 0x400#64 21 20 = 0#2 := by decide
  have c : Sail.BitVec.extractLsb 0x400#64 25 24 = 0#2 := by decide
  have d : Sail.BitVec.extractLsb 0x400#64 29 28 = 0#2 := by decide
  simp [round, bind', h, a, b, c, d]
/-- `x` leads to the real address `q`, and the access `a` may go there -/
def Leads (m : Tables) (s : St) (a : PTAccess) (x q : BitVec 64) : Prop := ∃ r d, (Ends m x 3 m.first all_rights q r d) ∧ (allowed s r a = true) ∧ (writes a = true → d = true)
theorem single (x : BitVec 64) (n : Int) (al : x.toNat % 8 = 0) (hn : 0 < n ∧ n ≤ 8) (acc : x86_mem_acc) : single_event_access x n acc = true := by
  have a : (Sail.BitVec.extractLsb x 11 0).toNat = x.toNat % 4096 := by simp [Sail.BitVec.extractLsb]
  have c : (Sail.BitVec.extractLsb x 5 0).toNat = x.toNat % 64 := by simp [Sail.BitVec.extractLsb]
  simp only [single_event_access, BitVec.toNatInt, a, c]
  simp [hn.2]; omega
theorem load8 (s : St) (h : Sit m s) (q : BitVec 64) (g : Leads m s .PT_Read x q) (al : x.toNat % 8 = 0) (Q : BitVec 64 → St → Prop) (E) (k : ∀ c, Known m c → Q (s.get q 8) (s.set .ptc c)) :
    Runs (read_mem_data x) Q E s := by
  obtain ⟨r, d, e, al', dd⟩ := g
  simp [read_mem_data, read_mem_linear, bind', ite', note _ _ _ _ _ _ h.quiet, linear_acc, acc_data, h.plain.free]
  rw [ite_eq_left (single x 8 al (by decide) _)]
  refine translate .PT_Read s h.tables h.plain _ _ q r d e h.known al' dd fun c hc => ?_
  have p' := h.plain.ptc c
  rw [read8 _ _ _ _ _ p'.ept p'.a20]; exact k c hc
theorem load2 (s : St) (h : Sit m s) (q : BitVec 64) (g : Leads m s .PT_Read x q) (al : x.toNat % 8 = 0) (Q : BitVec 16 → St → Prop) (E) (k : ∀ c, Known m c → Q (s.get q 2) (s.set .ptc c)) :
    Runs (read_mem_data x) Q E s := by
  obtain ⟨r, d, e, al', dd⟩ := g
  simp [read_mem_data, read_mem_linear, bind', ite', note _ _ _ _ _ _ h.quiet, linear_acc, acc_data, h.plain.free]
  rw [ite_eq_left (single x 2 al (by decide) _)]
  refine translate .PT_Read s h.tables h.plain _ _ q r d e h.known al' dd fun c hc => ?_
  have p' := h.plain.ptc c
  rw [read2 _ _ _ _ _ p'.ept p'.a20]; exact k c hc
/-- the processor itself reads a line of its tables: the rights of the page do not matter -/
theorem loadOwn (s : St) (h : Sit m s) (q : BitVec 64) (g : Leads m s .PT_Implicit x q) (al : x.toNat % 8 = 0) (Q : BitVec 64 → St → Prop) (E) (k : ∀ c, Known m c → Q (s.get q 8) (s.set .ptc c)) :
    Runs (read_descriptor_entry x) Q E s := by
  obtain ⟨r, d, e, al', dd⟩ := g
  simp [read_descriptor_entry, read_mem_implicit, read_mem_linear, bind', ite', note _ _ _ _ _ _ h.quiet, linear_acc]
  rw [ite_eq_left (single x 8 al (by decide) _)]
  refine translate .PT_Implicit s h.tables h.plain _ _ q r d e h.known al' dd fun c hc => ?_
  have p' := h.plain.ptc c
  rw [read8 _ _ _ _ _ p'.ept p'.a20]; exact k c hc
end Runs
