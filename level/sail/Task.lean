-- SPDX-License-Identifier: GPL-2.0-only
import Sets
import Push
/-! # `ltr`: the task state is loaded, and its line is marked as busy -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {s : St}
theorem back1 (x : BitVec (8 * 1)) : from_bytes_le (bitvec_to_vecbytes x) = x := by
  simp only [from_bytes_le, forIn_eq]
  simp [round, Id.run]
  simp only [pure]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [upd]
  repeat' split
  all_goals first | omega | (simp; done) | skip
  all_goals
    refine (congrArg (fun y => BitVec.getLsbD y _) (part x _ ?h)).trans ?_
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem read1 (acc : x86_mem_acc) (a : BitVec 64) (s : St) (Q : BitVec 8 → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_read_acc acc a) Q E s ↔ Q (s.get a 1) s := by
  simp [phys_read_acc, a20_mask, bind', h1, h2, mem_read_event]
  rw [sail_read]; simp [back1]; exact iff_of_eq (congrArg (Q · s) (BitVec.setWidth_eq (s.get a 1)))
theorem cut1 (v : BitVec (8 * 1)) : (to_bytes_le (n := 1) v)[0] = v := by
  simp only [to_bytes_le, forIn_eq]
  simp [round, Id.run, vectorUpdate, vectorInit]
  simp only [pure]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [Sail.BitVec.extractLsb]; omega
theorem write1 (acc : x86_mem_acc) (a : BitVec 64) (v : BitVec 8) (s : St) (Q : Unit → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_write_acc acc a v) Q E s ↔ Q () (s.put a 1 v) := by
  simp [phys_write_acc, a20_mask, bind', h1, h2, mem_write_event]
  rw [sail_write]
  have : vecbytes_to_bitvec (to_bytes_le (n := 1) v) = v := by
    have e : to_bytes_le (n := 1) v = #v[v] := by
      apply Vector.ext; intro k h
      obtain rfl : k = 0 := by omega
      exact cut1 v
    rw [e]; simp [vecbytes_to_bitvec, BitVec.zero]
  simp [this]
/-- what `ltr` needs to see in the table: the two halves `d` and `e` of the line, a free task state of 64 bits, and a place to mark it -/
structure TaskLine (m : Tables) (s : St) (sel : BitVec 16) (d e q : BitVec 64) : Prop where
  some : Sail.BitVec.extractLsb sel 15 2 ≠ 0#14
  global : BitVec.access sel 2 = 0#1
  inside : (sel &&& 0xFFF8#16).toNat + 15 ≤ (s.regs .GDTR_limit).toNat
  even : (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat % 8 = 0
  even' : (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 8#64).toNat % 8 = 0
  low : ∃ p, (Leads m s .PT_Implicit (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64) p) ∧ (s.get p 8 = d)
  up : ∃ p, (Leads m s .PT_Implicit (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 8#64) p) ∧ (s.get p 8 = e)
  free : (descOf d).seg_type = 9#4
  system : (descOf d).seg_s = 0#1
  there : (descOf d).seg_present = 1#1
  zero : Sail.BitVec.extractLsb e 44 40 = 0#5
  base : canon (Sail.BitVec.extractLsb e 31 0 +++ Sail.BitVec.extractLsb (descOf d).seg_base 31 0)
  mark : Leads m s .PT_ImplicitWrite (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 5#64) q
def St.task (s : St) (c : List ptc_entry) (sel : BitVec 16) (d e q : BitVec 64) : St :=
  ((((((s.set .ptc c).put q 1 (s.get q 1 ||| 2#8)).set .TR sel).set .TR_base (Sail.BitVec.extractLsb e 31 0 +++ Sail.BitVec.extractLsb (descOf d).seg_base 31 0)).set .TR_limit (descOf d).seg_limit).set .TR_type 11#4)
theorem ltr_goes (h : Sit m s) (sel : BitVec 16) (d e q : BitVec 64) (t : TaskLine m s sel d e q) (Q : Unit → St → Prop) (E) (k : ∀ c, Known m c → Q () (s.task c sel d e q)) : Runs (load_system_descriptor sel true) Q E s := by
  have md (t : St) (w : Sit m t) : (t.regs .cur_mode == ProcessorMode.LongMode) = true := by rw [w.plain.mode]; rfl
  have lim : (BitVec.toNatInt (sel &&& 65528#16) + 16 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit))) = True := by
    have := t.inside; rw [BitVec.toNat_and, show (65528#16).toNat = 65528 from rfl] at this; simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend]; omega
  have lim8 : (BitVec.toNatInt (sel &&& 65528#16) + 8 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit))) = True := by
    have := t.inside; rw [BitVec.toNat_and, show (65528#16).toNat = 65528 from rfl] at this; simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend]; omega
  have cn (u : St) (Q : Bool → St → Prop) (E) (h : Q true u) : Runs (canonical_cpu_address (Sail.BitVec.extractLsb e 31 0 +++ Sail.BitVec.extractLsb (descOf d).seg_base 31 0)) Q E u := by
    have b := t.base
    generalize (Sail.BitVec.extractLsb e 31 0 +++ Sail.BitVec.extractLsb (descOf d).seg_base 31 0) = y at b ⊢
    have w : y.toNat < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ y.toNat := by
      have := (canon_iff y).1 b; simp only [Level.canonical, decide_eq_true_eq] at this; omega
    have yl := y.isLt
    have a1 : (Sail.BitVec.extractLsb y 63 56 = 0#8) ∨ (Sail.BitVec.extractLsb y 63 56 = 255#8) := by
      rcases w with w | w
      · left; apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]; omega
      · right; apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]; omega
    have a2 : (Sail.BitVec.extractLsb y 63 47 = 0#17) ∨ (Sail.BitVec.extractLsb y 63 47 = BitVec.allOnes 17) := b
    simp [canonical_cpu_address, bind', ite', zeros, ones, sail_ones]
    split
    · rcases a1 with a1 | a1 <;> rw [a1] <;> exact h
    · rcases a2 with a2 | a2 <;> rw [a2] <;> exact h
  obtain ⟨p, l1, v1⟩ := t.low; obtain ⟨p', l2, v2⟩ := t.up
  have ps (c : List ptc_entry) (q : BitVec 64) (a : PTAccess) (x : BitVec 64) (l : Leads m s a x q) : Leads m (s.set .ptc c) a x q := by obtain ⟨r, d, e, al, w⟩ := l; exact ⟨r, d, e, by rw [allowed_ptc]; exact al, w⟩
  have ty : parse_seg_descriptor (Sail.BitVec.extractLsb d 31 0) (Sail.BitVec.extractLsb d 63 32) = descOf d := rfl
  have a8 : BitVec.addInt (s.regs .GDTR_base + zero_extend (sel &&& 65528#16)) 8 = s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 8#64 := rfl
  have wr (c) (kc : Known m c) (Q : Unit → St → Prop) (E) (k : ∀ c, Known m c → Q () ((s.set .ptc c).put q 1 (s.get q 1 ||| 2#8))) : Runs (write_descriptor_access (s.regs .GDTR_base + zero_extend (sel &&& 65528#16)) 2#8) Q E (s.set .ptc c) := by
    obtain ⟨r, d', e', al, w⟩ := t.mark
    have cc := h.cache c kc
    have q0 : (s.set .ptc c).regs .DR7 = 0x400#64 := by rw [other _ _ _ (by decide)]; exact h.quiet
    simp only [write_descriptor_access, bind']
    refine translate .PT_ImplicitWrite _ cc.tables cc.plain _ _ q r d' e' (by rw [same]; exact kc) (by rw [allowed_ptc]; exact al) w fun c' kc' => ?_
    rw [St.set_set]
    have cc' := h.cache c' kc'
    have q1 : (s.set .ptc c').regs .DR7 = 0x400#64 := by rw [other _ _ _ (by decide)]; exact h.quiet
    have fin : Runs (phys_set_bits_locked acc_implicit q 2#8) Q E (s.set .ptc c') := by
      simp only [phys_set_bits_locked, bind']
      exact (read1 _ _ _ _ _ cc'.plain.ept cc'.plain.a20).2 <| (write1 _ _ _ _ _ _ cc'.plain.ept cc'.plain.a20).2 (k c' kc')
    simp [ite', bind', note _ _ _ _ _ _ q1]
    exact fin
  have long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
  simp [load_system_descriptor, t.some, zeros, bind', ite', h.plain.mode, long, descriptor_bytes_in_bounds, t.global, descriptor_address]
  simp only [md s h, Bool.true_and]
  have mx : (max 16 0 : Int) = 16 ∧ (max 8 0 : Int) = 8 := by decide
  cases hv : (s.regs .vendor == Vendor.Vendor_Intel)
  case' true => simp only [ite_true]
  case' false => simp only [Bool.false_eq_true, ite_false]
  · rw [mx.2, ite_eq_left (of_eq_true lim8)]
    refine loadOwn s h p l1 t.even _ _ fun c kc => ?_
    have cc := h.cache c kc
    have lim' : (BitVec.toNatInt (sel &&& 65528#16) + 16 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) ((s.set .ptc c).regs .GDTR_limit))) := by rw [other _ _ _ (by decide)]; exact of_eq_true lim
    rw [v1, ty, ite_eq_right (by rw [t.free, t.system]; simp), ite_eq_right (by rw [t.there]; decide), ite_eq_left (md _ cc), ite_eq_left lim', a8]
    refine loadOwn _ cc p' (ps _ _ _ _ l2) t.even' _ _ fun c' kc' => ?_
    rw [St.set_set, show (s.set .ptc c).get p' 8 = e from v2]
    refine cn _ _ _ ?_
    rw [ite_eq_right (by rw [t.zero]; decide)]
    exact wr c' kc' _ _ fun c kc => by rw [t.free]; exact k c kc
  · rw [mx.1, ite_eq_left (of_eq_true lim)]
    refine loadOwn s h p l1 t.even _ _ fun c kc => ?_
    rw [a8]
    refine loadOwn _ (h.cache c kc) p' (ps _ _ _ _ l2) t.even' _ _ fun c' kc' => ?_
    have cc := h.cache c' kc'
    have lim' : (BitVec.toNatInt (sel &&& 65528#16) + 16 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) ((s.set .ptc c').regs .GDTR_limit))) := by rw [other _ _ _ (by decide)]; exact of_eq_true lim
    rw [St.set_set, show (s.set .ptc c).get p' 8 = e from v2, v1, ty, ite_eq_right (by rw [t.free, t.system]; simp), ite_eq_right (by rw [t.there]; decide), ite_eq_left (md _ cc), ite_eq_left lim']
    refine cn _ _ _ ?_
    rw [ite_eq_right (by rw [t.zero]; decide)]
    exact wr c' kc' _ _ fun c kc => by rw [t.free]; exact k c kc
end Runs
