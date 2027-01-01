-- SPDX-License-Identifier: GPL-2.0-only
import Push
/-! # The way up in the model: a gate, the new stack, and what lies on it then -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {s t : St}
instance : LawfulBEq EventKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl
/-- the processor itself finds `v` at the address `x` -/
def Own (m : Tables) (x v : BitVec 64) : Prop := (x.toNat % 8 = 0) ∧ ∃ q r d, (Ends m x 3 m.first all_rights q r d) ∧ (m.read q = v)
theorem own8 (h : Sit m s) {x v : BitVec 64} (w : Own m x v) (Q : BitVec 64 → St → Prop) (E) (k : ∀ c, Known m c → Q v (s.set .ptc c)) : Runs (read_mem_implicit (n := 64) x) Q E s := by
  obtain ⟨al, q, r, d, e, hv⟩ := w
  simp [read_mem_implicit, read_mem_linear, bind', ite', note _ _ _ _ _ _ h.quiet, linear_acc]
  rw [ite_eq_left (single x 8 al (by decide) _)]
  refine translate .PT_Implicit s h.tables h.plain _ _ q r d e h.known (by cases s; rfl) (fun w => by cases w) fun c hc => ?_
  have p' := h.plain.ptc c
  rw [read8 _ _ _ _ _ p'.ept p'.a20]
  have : s.get q 8 = v := by rw [← hv, ← h.tables]; rfl
  have k := k c hc
  rw [← this] at k; exact k
/-- the gate in its two halves -/
def gateOf (a b : BitVec 64) : IDTGate :=
  { gate_offset := (zero_extend (m := 32) (Sail.BitVec.extractLsb b 31 0)) +++ (Sail.BitVec.extractLsb a 63 48 +++ Sail.BitVec.extractLsb a 15 0)
    gate_sel := Sail.BitVec.extractLsb a 31 16
    gate_ist := (Sail.BitVec.extractLsb a 34 32).toNat
    gate_type := Sail.BitVec.extractLsb a 43 40
    gate_dpl := (Sail.BitVec.extractLsb a 46 45).toNat
    gate_present := BitVec.access a 47 == 1#1
    gate_s := BitVec.access a 44 }
theorem bits_of (a n : Nat) : (to_bits (l := n) a : BitVec n) = BitVec.ofNat n a := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits, get_slice_int]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
theorem gate_read (h : Sit m s) (n : Nat) (hn : n < 256) {a b : BitVec 64} (w1 : Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n)) a) (w2 : Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n) + 8#64) b)
    (Q : IDTGate → St → Prop) (E) (k : ∀ c, Known m c → Q (gateOf a b) (s.set .ptc c)) : Runs (read_idt_gate n) Q E s := by
  have e : (to_bits (l := 64) ((n : Int) * 16).toNat : BitVec 64) = BitVec.ofNat 64 (16 * n) := by
    rw [show ((n : Int) * 16).toNat = 16 * n by omega]; exact bits_of _ _
  simp only [read_idt_gate]
  simp [bind', e]
  refine own8 h w1 _ _ fun c hc => ?_
  have h2 := h.cache c hc
  have w3 : Own m (BitVec.addInt ((s.set .ptc c).regs .IDTR_base + BitVec.ofNat 64 (16 * n)) 8) b := by rw [other _ _ _ (by decide)]; exact w2
  refine own8 h2 w3 _ _ fun c' hc' => ?_
  rw [St.set_set]
  exact k c' hc'
theorem flags_read (pm : s.regs .cur_mode = .LongMode) (Q : BitVec 64 → St → Prop) (E) : Runs (read_rflags ()) Q E s ↔ Q s.rf s := by
  simp only [read_rflags, St.rf]
  simp [bind', ite', pm, zeros]
theorem line_ptc {sel : BitVec 16} {d : BitVec 64} (l : Line m s sel d) (r : Register) (y : RegisterType r) (f : free r = true ∨ r = .ptc) (f2 : r ≠ .cur_cpl) : Line m (s.set r y) sel d := by
  have t (q : Register) (hq : q = .GDTR_limit ∨ q = .GDTR_base) : (s.set r y).regs q = s.regs q := other _ _ _ (by rintro rfl; rcases hq with rfl | rfl <;> simp [free] at f)
  obtain ⟨g, i, a, q, le, v⟩ := l
  exact ⟨g, by rw [t _ (.inl rfl)]; exact i, by rw [t _ (.inr rfl)]; exact a, q, by rw [t _ (.inr rfl)]; exact le.set _ _ ⟨by rintro rfl; simp [free] at f, f2⟩, v⟩
theorem bounds (sel : BitVec 16) {d : BitVec 64} (l : Line m s sel d) (Q : Bool → St → Prop) (E) : Runs (descriptor_in_bounds sel) Q E s ↔ Q true s := by
  simp [descriptor_in_bounds, descriptor_bytes_in_bounds, bind', ite', l.global]
  have i : BitVec.toNatInt (sel &&& 65528#16) + 8 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit)) := by
    have := l.inside; have := (s.regs .GDTR_limit).isLt
    simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend] at *; omega
  simp [i]
/-- the new stack pointer: read from the task state, or the old one; then it goes on in one way -/
theorem branch {P L : Prop} [Decidable P] [Decidable L] {A : Prop} {F : BitVec 64 → St → Prop} {X old sp : BitVec 64} {E : exception → St → Prop} (h : Sit m t) (h1 : P → ((¬ L) ∧ (Own m X sp))) (h2 : ¬ P → sp = old)
    (k : ∀ c, Known m c → F sp (t.set .ptc c)) : if P then (if L then A else Runs (read_mem_implicit X) F E t) else F old t := by
  split
  · rename_i p; rw [ite_eq_right (h1 p).1]; exact own8 h (h1 p).2 _ _ k
  · rename_i p; have := k _ h.known; rw [St.set_self, h2 p] at this; exact this
/-- where the task state has the stack: by the number in the gate, or for ring 0 -/
def spot (ist : Nat) : Nat := if ist = 0 then 4 else 28 + 8 * ist
/-- what the gate `a`, `b` and the line `d` must be, so that the trap comes through -/
structure Open (m : Tables) (s : St) (n : Nat) (kind : EventKind) (a b d sp : BitVec 64) : Prop where
  limit : 16 * n + 15 ≤ (s.regs .IDTR_limit).toNat
  low : Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n)) a
  high : Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n) + 8#64) b
  system : (gateOf a b).gate_s = 0#1
  kind' : (gateOf a b).gate_type = 14#4
  ring : kind = .EV_SoftwareInt → s.regs .cur_cpl ≤ (gateOf a b).gate_dpl
  present : (gateOf a b).gate_present = true
  some' : Sail.BitVec.extractLsb (gateOf a b).gate_sel 15 2 ≠ 0#14
  line : Line m s (gateOf a b).gate_sel d
  code : ((descOf d).seg_s = 1#1) ∧ (BitVec.access (descOf d).seg_type 3 = 1#1) ∧ (BitVec.access (descOf d).seg_type 2 = 0#1) ∧ (BitVec.access (descOf d).seg_type 0 = 1#1)
  long : ((descOf d).seg_l = 1#1) ∧ ((descOf d).seg_db = 0#1)
  zero : (descOf d).seg_dpl = (0 : Nat)
  there : (descOf d).seg_present = 1#1
  stack : if (gateOf a b).gate_ist ≠ 0 ∨ s.regs .cur_cpl ≠ (0 : Nat) then (spot (gateOf a b).gate_ist + 7 ≤ (s.regs .TR_limit).toNat) ∧ (Own m (s.regs .TR_base + BitVec.ofNat 64 (spot (gateOf a b).gate_ist)) sp) else sp = gpr s 4
  canon1 : canon sp
  canon2 : canon (gateOf a b).gate_offset
  canon3 : canon (BitVec.subInt (sp &&& 18446744073709551600#64) 48)
  canon4 : canon (BitVec.subInt (sp &&& 18446744073709551600#64) 40)
/-- the machine behind the trap: `u` is the one after the pushes -/
def St.landed (u : St) (inward : Prop) [Decidable inward] (sp ip : BitVec 64) (cs : BitVec 16) (e : SegDescCache) : St :=
  let v := u.set .GPR (vectorUpdate (u.regs .GPR) 4 sp)
  let w := if inward then (v.set .SegReg (vectorUpdate (v.regs .SegReg) 2 0#16)).set .SegCache (vectorUpdate (v.regs .SegCache) 2 { default_seg_desc_cache () with seg_dpl := 0 }) else v
  (((((((w.set .SegReg (vectorUpdate (w.regs .SegReg) 1 cs)).set .SegCache (vectorUpdate (w.regs .SegCache) 1 e)).set .cur_mode .LongMode).set .RIP ip).set .IF_flag 0#1).set .TF 0#1).set .NT 0#1).set .RF 0#1
/-- does this trap put a code on the stack -/
def coded (n : Nat) (kind : EventKind) : Bool := kind == .EV_Exception && has_error_code n
/-- what it puts there, the last one first -/
def piled (s : St) (n : Nat) (err : BitVec 32) (kind : EventKind) (rip : BitVec 64) : List Nat :=
  (if coded n kind then [err.toNat] else []) ++ [rip.toNat, (s.regs .SegReg)[1]!.toNat, s.rf.toNat, (gpr s 4).toNat, (s.regs .SegReg)[2]!.toNat]
variable {U : Type} {l : Level.State U} {phys tlo thi : Nat} {free' : Nat → Nat → Bool}
/-- the machine before the pushes -/
def St.near (s : St) (c : List ptc_entry) : St := ((s.set .sw_return_rip none).set .ptc c).set .cur_cpl (0 : Nat)
set_option maxHeartbeats 2000000 in
theorem up (h : Sit m s) (n : Nat) (hn : n < 256) (err : BitVec 32) (kind : EventKind) (a b d sp rip : BitVec 64) (o : Open m s n kind a b d sp)
    (hr : rip = match s.regs .sw_return_rip with | some x => x | none => s.regs .RIP)
    (sh : Shut s l.mem phys tlo thi free') (e3 : l.rights.cr3 = (s.regs .CR3).toNat) (ro : Room l (sp &&& 18446744073709551600#64).toNat tlo thi) (Q E)
    (k : ∀ c u sp', Known m c → Pile (s.near c) l (sp &&& 18446744073709551600#64).toNat (piled s n err kind rip) u → sp'.toNat = (sp &&& 18446744073709551600#64).toNat - 8 * (piled s n err kind rip).length →
      Q () (u.landed (0 < s.regs .cur_cpl) sp' (gateOf a b).gate_offset ((gateOf a b).gate_sel &&& 0xFFFC#16) (descOf d))) : Runs (deliver_exception_ia32e n err kind) Q E s := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, ⟨d1, d2, d3, d4⟩, ⟨d5, d6⟩, d7, d8, o10, o11, o12, o13, o14⟩ := o
  simp only [deliver_exception_ia32e]
  have lv : ∀ x : Nat, (if 0 < x then 0 else x) = 0 := fun x => by split <;> omega
  have rf' : (s.set .sw_return_rip none).rf = s.rf := by simp only [St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
  generalize hg : gateOf a b = g at *
  generalize hd : descOf d = e at *
  have i1 : ¬ BitVec.toNatInt (s.regs .IDTR_limit) < (n : Int) * 16 + 15 := by rw [show BitVec.toNatInt (s.regs .IDTR_limit) = ((s.regs .IDTR_limit).toNat : Int) from rfl]; omega
  have i2 : ¬ (kind = .EV_SoftwareInt ∧ g.gate_dpl < s.regs .cur_cpl) := fun ⟨x, y⟩ => Nat.not_lt.2 (o6 x) y
  have rr : ∀ (Q : BitVec 64 → St → Prop), Q rip s → Runs (match s.regs .sw_return_rip with | some x => pure x | none => readReg .RIP) Q E s := fun Q q => by
    rw [hr] at q; revert q; split <;> exact id
  simp [bind', ite', read_segreg, CS, SS, read_gpr, RSP, flags_read h.plain.mode]
  refine rr _ ?_
  have h1 := h.set .sw_return_rip none rfl
  simp [bind', ite', flags_read, h.plain.mode, i1]
  refine gate_read h1 n hn (by simpa using o2) (by simpa using o3) _ _ fun c hc => ?_
  have h2 := h1.cache c hc
  have l2 := line_ptc (line_ptc o9 .sw_return_rip none (.inl rfl) (by decide)) .ptc c (.inr rfl) (by decide)
  rw [hg]
  simp [o4, o5, o7, o8, zeros, i2, bounds _ l2]
  refine descriptor h2 _ _ l2 _ _ fun c hc => ?_
  have h3 := h2.cache c hc
  rw [hd, St.set_set]; rw [St.set_set] at h3
  simp [d1, d2, d3, d4, d5, d6, d7, d8, lv, rf']
  have sz : 4 + 8 * (0 : Int) = 4 := rfl
  refine branch (sp := sp) (old := gpr s 4) h3 ?_ ?_ fun c hc => ?_
  · intro p
    rw [ite_eq_left (p.elim (fun x => .inr (Nat.ne_of_gt x)) .inl)] at o10
    have e : ((if g.gate_ist = 0 then 4 else 28 + 8 * (g.gate_ist : Int)).toNat : Nat) = spot g.gate_ist := by unfold spot; split <;> omega
    have e' : (if g.gate_ist = 0 then 4 else 28 + 8 * (g.gate_ist : Int)) = (spot g.gate_ist : Int) := by unfold spot; split <;> omega
    rw [e, bits_of, e']
    refine ⟨?_, o10.2⟩
    rw [show BitVec.toNatInt (s.regs .TR_limit) = ((s.regs .TR_limit).toNat : Int) from rfl]; have := o10.1; omega
  · intro p
    rw [ite_eq_right (fun q => p (q.elim .inr (fun x => .inl (Nat.pos_of_ne_zero x))))] at o10; exact o10
  rw [St.set_set]
  have h4 := h3.cache c hc; rw [St.set_set] at h4
  have p4 := h4.plain
  have cb : canon (BitVec.subInt (sp &&& 18446744073709551600#64) (if (kind == .EV_Exception && has_error_code n) = true then 48 else 40)) := by split <;> assumption
  simp [canon_eq _ _ p4, o11, o12, cb, used _ _ _ _ d4]
  have h5 := h4.set .cur_cpl (0 : Nat) rfl
  have sh5 : Shut (s.near c) l.mem phys tlo thi free' := by
    refine ⟨sh.same, by simpa [St.near] using sh.big, sh.few, ?_⟩
    have : (s.near c).tables.first = s.tables.first := by simp [St.near, St.tables]
    rw [this]; exact sh.closed
  have e35 : l.rights.cr3 = ((s.near c).regs .CR3).toNat := by simpa [St.near] using e3
  have z5 : (s.near c).regs .cur_cpl = (0 : Nat) := by simp [St.near]
  have m5 : m = (s.near c).tables := h5.tables.symm
  have push := fun {L u} hp few sp v es Q E k => push_one (u := u) (L := L) sh5 e35 h5.plain z5 h5.quiet ro hp few sp v es Q E k
  refine push (pile_none (by rw [← m5]; exact h5.known) sh.same) (by decide) _ _ (by simp) _ _ fun u1 k1 s1 => ?_
  refine push k1 (by simp) _ _ s1 _ _ fun u2 k2 s2 => ?_
  refine push k2 (by simp) _ _ s2 _ _ fun u3 k3 s3 => ?_
  refine push k3 (by simp) _ _ s3 _ _ fun u4 k4 s4 => ?_
  refine push k4 (by simp) _ _ s4 _ _ fun u5 k5 s5 => ?_
  have z2 (x : BitVec 16) : (zero_extend (m := 64) x).toNat = x.toNat := by simp [zero_extend, Sail.BitVec.zeroExtend]; omega
  have z4 (x : BitVec 32) : (zero_extend (m := 64) x).toNat = x.toNat := by simp [zero_extend, Sail.BitVec.zeroExtend]; omega
  rw [z2, z2] at k5
  have fin : ∀ u sp', Pile (s.near c) l (sp &&& 18446744073709551600#64).toNat (piled s n err kind rip) u → sp'.toNat = (sp &&& 18446744073709551600#64).toNat - 8 * (piled s n err kind rip).length → Q () (u.landed (0 < s.regs .cur_cpl) sp' g.gate_offset (g.gate_sel &&& 0xFFFC#16) e) := fun u sp' => k c u sp' hc
  by_cases cd : (kind == .EV_Exception && has_error_code n) = true
  · rw [ite_eq_left cd]
    refine push k5 (by simp) _ _ s5 _ _ fun u6 k6 s6 => ?_
    have := fin u6 _ (by simpa [piled, coded, cd, z4, gpr] using k6) (by simpa [piled, coded, cd] using s6)
    clear k push k5 s5
    have zz : (to_bits (l := 16) 0) = 0#16 := bits_of 0 16
    by_cases iw : 0 < s.regs .cur_cpl
    · simp [bind', write_gpr, write_segreg, iw, zz]
      simp [St.landed, iw] at this
      exact this
    · simp [bind', write_gpr, write_segreg, iw, zz]
      simp [St.landed, iw] at this
      exact this
  · rw [ite_eq_right cd]
    have := fin u5 _ (by simpa [piled, coded, cd, gpr] using k5) (by simpa [piled, coded, cd] using s5)
    clear k push k5 s5
    have zz : (to_bits (l := 16) 0) = 0#16 := bits_of 0 16
    by_cases iw : 0 < s.regs .cur_cpl
    · simp [bind', write_gpr, write_segreg, iw, zz]
      simp [St.landed, iw] at this
      exact this
    · simp [bind', write_gpr, write_segreg, iw, zz]
      simp [St.landed, iw] at this
      exact this
end Runs
