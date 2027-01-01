-- SPDX-License-Identifier: GPL-2.0-only
import Trap
/-! # The trap of Level.lean and the way up in the model: the same step -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {t : St} {ip : BitVec 64} {l l' : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
/-- a gate, read by both -/
theorem gate_bits (a b : BitVec 64) : ((gateOf a b).gate_offset.toNat = Level.bits 0 16 a.toNat + Level.bits 48 16 a.toNat * 2 ^ 16 + Level.bits 0 32 b.toNat * 2 ^ 32) ∧ ((gateOf a b).gate_sel.toNat = Level.bits 16 16 a.toNat) ∧
    ((gateOf a b).gate_ist = Level.bits 32 3 a.toNat) ∧ ((gateOf a b).gate_type.toNat + 16 * (gateOf a b).gate_s.toNat = Level.bits 40 5 a.toNat) ∧ ((gateOf a b).gate_dpl = Level.bits 45 2 a.toNat) ∧ ((gateOf a b).gate_present = Level.bit 47 a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gateOf, Level.bits]
    change (BitVec.append _ (BitVec.append _ _)).toNat = _
    simp [BitVec.toNat_append, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.append]
    have jo (x y k : Nat) (h : y < 2 ^ k) : x * 2 ^ k ||| y = x * 2 ^ k + y := by rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt h x).symm
    have j1 := jo (a.toNat / 281474976710656 % 65536) (a.toNat % 65536) 16 (by omega)
    have j2 := jo (b.toNat % 4294967296) (a.toNat / 281474976710656 % 65536 * 65536 + a.toNat % 65536) 32 (by omega)
    simp only [Nat.reducePow] at j1 j2
    rw [Nat.mod_eq_of_lt (show a.toNat / 281474976710656 % 65536 * 65536 < 18446744073709551616 by omega), Nat.mod_eq_of_lt (show a.toNat % 65536 < 18446744073709551616 by omega), j1, j2]; omega
  · simp [gateOf, Level.bits, Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
  · simp [gateOf, Level.bits, Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
  · have : (BitVec.access a 44).toNat = a.toNat / 2 ^ 44 % 2 := by
      have e := access_bit a 44
      have q : a.getLsbD 44 = decide (a.toNat / 2 ^ 44 % 2 = 1) := by rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      rcases one (BitVec.access a 44) with z | z <;> rw [z] at e ⊢ <;> rw [q] at e <;> simp at e ⊢ <;> omega
    simp only [gateOf, this]
    simp [Level.bits, Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]; omega
  · simp [gateOf, Level.bits, Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
  · simp only [gateOf]; rw [Bool.eq_iff_iff, beq_iff_eq, access_eq _ _ (by omega)]
/-- what Level.lean says of the flags behind a trap -/
theorem flags_up (t u : St) (f : ∀ r, (r = .CF ∨ r = .PF ∨ r = .AF ∨ r = .ZF ∨ r = .SF ∨ r = .DF ∨ r = .OF ∨ r = .IOPL ∨ r = .AC_flag ∨ r = .VIF ∨ r = .VIP ∨ r = .ID) → u.regs r = t.regs r)
    (h1 : u.regs .TF = 0#1) (h2 : u.regs .IF_flag = 0#1) (h3 : u.regs .NT = 0#1) (h4 : u.regs .RF = 0#1) : u.rf = t.rf &&& 0x3CBCFF#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [St.rf, h1, h2, h3, h4, f .CF (by simp), f .PF (by simp), f .AF (by simp), f .ZF (by simp), f .SF (by simp), f .DF (by simp), f .OF (by simp), f .IOPL (by simp), f .AC_flag (by simp), f .VIF (by simp), f .VIP (by simp), f .ID (by simp), BitVec.getLsbD_and]
  simp only [upd, upd1, hj, ite_true]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ 22 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h22
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    have c : ∀ j, j < 64 → 22 ≤ j → (0x3CBCFF#64).getLsbD j = false ∧ (0#64).getLsbD j = false := by decide
    have n (k : Nat) (hk : k < 22) : (j = k) = False := by simp; omega
    have n' : ¬ (12 ≤ j ∧ j < 12 + (13 - 12 + 1)) := by omega
    simp only [n, n', c j hj h22, Nat.reduceLT, ite_false, Bool.and_false]
  all_goals simp [-BitVec.getLsbD_eq_getElem]
/-- the stack pointer that a trap takes: from the task state, or the one that is there -/
def taken' (l : Level.State U) (n : Nat) : Nat := if (Level.gate l n).ist ≠ 0 ∨ l.ring ≠ 0 then l.read (l.rights.tss + spot (Level.gate l n).ist) else l.at'.rsp
/-- all that `trap` in Level.lean has looked at, if it goes through -/
structure Came (l l' : Level.State U) (why : Level.Cause) (n rip : Nat) (code : Option Nat) (g : Level.Gate) (c : Nat) : Prop where
  limit : 16 * n + 15 ≤ l.rights.idtLast
  idt : l.there (l.rights.idt + 16 * n) 16 = true
  kind : g.kind = 14
  ring : why = .asked → l.ring ≤ g.ring
  present : g.present = true
  some' : g.cs / 4 ≠ 0
  named : Level.named l g.cs = true
  gdt : l.there (l.rights.gdt + g.cs / 8 * 8) 8 = true
  line : (Level.isCode c = true) ∧ (Level.conforming c = false) ∧ (Level.marked c = true) ∧ (Level.ringOf c = 0) ∧ (Level.present c = true) ∧ (Level.long c = true)
  canon : Level.canonical g.place = true
  task : (g.ist ≠ 0 ∨ l.ring ≠ 0) → (spot g.ist + 7 ≤ l.rights.tssLast) ∧ (l.there (l.rights.tss + spot g.ist) 8 = true)
  stack : (Level.canonical (taken' l n) = true) ∧ (48 ≤ taken' l n / 16 * 16) ∧ (l.writable (taken' l n / 16 * 16 - 48) 48 = true)
  out : l' = { l.write (taken' l n / 16 * 16 - 8 * (5 + code.toList.length)) ((([l.at'.ss, l.at'.rsp, l.at'.flags, l.at'.cs, rip] ++ code.toList).reverse).flatMap Level.bytes) with
    at' := ⟨g.place, g.cs / 4 * 4, Level.entered l.at'.flags, taken' l n / 16 * 16 - 8 * (5 + code.toList.length), if l.ring = 0 then l.at'.ss else 0⟩ }
section
attribute [local irreducible] Level.State.there Level.State.writable Level.State.write Level.line Level.named Level.State.read Level.canonical Level.bits Level.bit Level.isCode Level.present Level.long Level.marked Level.conforming Level.ringOf Level.about Level.entered Level.gate
theorem came {why : Level.Cause} {n rip : Nat} {code : Option Nat} (g : Level.trap l why n rip code = .goes l') : Came l l' why n rip code (Level.gate l n) (Level.line l (Level.gate l n).cs) := by
  unfold Level.trap at g
  extract_lets q c new ext k changed sp top L t' at g
  obtain ⟨a1, g⟩ := skip g nofun
  obtain ⟨a2, g⟩ := skip g nofun
  obtain ⟨a3, g⟩ := skip g nofun
  obtain ⟨a4, g⟩ := skip g nofun
  obtain ⟨a5, g⟩ := skip g nofun
  obtain ⟨a6, g⟩ := skip g nofun
  obtain ⟨a7, g⟩ := skip g nofun
  obtain ⟨a8, g⟩ := skip g nofun
  obtain ⟨a9, g⟩ := skip g nofun
  obtain ⟨a10, g⟩ := skip g nofun
  obtain ⟨a11, g⟩ := skip g nofun
  obtain ⟨a12, g⟩ := skip g nofun
  obtain ⟨a13, g⟩ := skip g nofun
  obtain ⟨a14, g⟩ := skip g nofun
  obtain ⟨a15, g⟩ := skip g nofun
  have sp' : sp = taken' l n := rfl
  have ek : k = spot q.ist := rfl
  have et : top = taken' l n / 16 * 16 := rfl
  have eL : L.length = 5 + code.toList.length := by simp [L]; omega
  simp at a2 a5 a7 a8 a9 a11 a12 a13 a15
  cases g
  refine ⟨by omega, a2, by show q.kind = 14; omega, fun w => Nat.le_of_not_lt fun z => a4 ⟨w, z⟩, a5, a6, a7, a8, ⟨a9.1, a13.2.1, a13.2.2.1, a13.2.2.2.2, a11, a12⟩, a13.1, fun p => ?_, ⟨by rw [← sp']; exact a15.1, by rw [← et]; exact a15.2.1, by rw [← et]; exact a15.2.2⟩, ?_⟩
  · have := fun z => a14 ⟨p, z⟩
    simp at this
    rw [← ek]; exact ⟨by omega, this.2⟩
  · rw [← et, ← eL]
end
/-- the registers that a trap may change, in the model -/
def lifted (r : Register) : Bool := match r with
  | .GPR | .SegReg | .SegCache | .cur_cpl | .RIP | .sw_return_rip | .ptc | .TF | .IF_flag | .NT | .RF => true
  | _ => false
set_option maxHeartbeats 4000000 in
theorem landed_other (u : St) (p : Prop) [Decidable p] (sp ip : BitVec 64) (cs : BitVec 16) (e : SegDescCache) (c : List ptc_entry) (ur : u.regs = (t.near c).regs) (m : t.regs .cur_mode = .LongMode) (r : Register) (h : lifted r = false) : (u.landed p sp ip cs e).regs r = t.regs r := by
  by_cases k : p <;> cases r <;> first | (exact absurd h (by decide)) | (simp [St.landed, k, ur, St.near]; done) | (simp [St.landed, k, ur, St.near]; exact m.symm)
theorem near_regs (u : St) {c : List ptc_entry} (h : ∃ c', (Known u.tables c') ∧ (u.regs = ((t.near c).set .ptc c').regs)) : ∃ c', (Known u.tables c') ∧ (u.regs = (t.near c').regs) := by
  obtain ⟨c', k, e⟩ := h
  refine ⟨c', k, ?_⟩
  rw [e]; funext r; unfold St.near
  by_cases h1 : Register.ptc = r
  · subst h1; rw [same, other _ _ _ (by decide), same]
  · rw [other _ _ _ h1]
    by_cases h2 : Register.cur_cpl = r
    · subst h2; rw [same, same]
    · rw [other _ _ _ h2, other _ _ _ h2, other _ _ _ h1, other _ _ _ h1]
theorem landed_new (u : St) (p : Prop) [Decidable p] (sp ip : BitVec 64) (cs : BitVec 16) (e : SegDescCache) (c : List ptc_entry) (ur : u.regs = (t.near c).regs) : let w := u.landed p sp ip cs e
    (w.regs .RIP = ip) ∧ (gpr w 4 = sp) ∧ ((w.regs .SegReg)[1]! = cs) ∧ ((w.regs .SegReg)[2]! = if p then 0#16 else (t.regs .SegReg)[2]!) ∧ (w.regs .cur_cpl = (0 : Nat)) ∧
    (∀ i, (i ≠ 1 ∧ i ≠ 2) → ((w.regs .SegReg)[i]! = (t.regs .SegReg)[i]!) ∧ ((w.regs .SegCache)[i]! = (t.regs .SegCache)[i]!)) ∧ (w.rf = t.rf &&& 0x3CBCFF#64) ∧ (w.mem = u.mem) ∧ (w.regs .ptc = c) := by
  intro w
  have b0 : w.regs .SegReg = vectorUpdate (if p then vectorUpdate (t.regs .SegReg) 2 0#16 else t.regs .SegReg) 1 cs := by by_cases k : p <;> simp [w, St.landed, k, ur, St.near]
  have b1 : w.regs .SegCache = vectorUpdate (if p then vectorUpdate (t.regs .SegCache) 2 { default_seg_desc_cache () with seg_dpl := 0 } else t.regs .SegCache) 1 e := by by_cases k : p <;> simp [w, St.landed, k, ur, St.near]
  have b2 : w.regs .GPR = vectorUpdate (t.regs .GPR) 4 sp := by by_cases k : p <;> simp [w, St.landed, k, ur, St.near]
  refine ⟨by simp [w, St.landed], by simp [gpr, b2, vectorUpdate], ?_, ?_, by by_cases k : p <;> simp [w, St.landed, k, ur, St.near], fun i hi => ⟨?_, ?_⟩, ?_, by by_cases k : p <;> simp [w, St.landed, k], by by_cases k : p <;> simp [w, St.landed, k, ur, St.near]⟩
  · rw [b0, vu_eq _ _ _ (by decide)]
  · rw [b0, vu_ne _ _ _ _ (by decide)]; split
    · rw [vu_eq _ _ _ (by decide)]
    · rfl
  · rw [b0, vu_ne _ _ _ _ (Ne.symm hi.1)]; split
    · rw [vu_ne _ _ _ _ (Ne.symm hi.2)]
    · rfl
  · rw [b1, vu_ne _ _ _ _ (Ne.symm hi.1)]; split
    · rw [vu_ne _ _ _ _ (Ne.symm hi.2)]
    · rfl
  · refine flags_up _ _ (fun r hr => ?_) (by simp [w, St.landed]) (by simp [w, St.landed]) (by simp [w, St.landed]) (by simp [w, St.landed])
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> by_cases k : p <;> simp [w, St.landed, k, ur, St.near]
/-- a number of 8 bytes that the processor itself reads, for both -/
theorem own_of (h : Shows t ip l) (o : Ours t l phys tlo thi free) (x : BitVec 64) (al : x.toNat % 8 = 0) (th : l.there x.toNat 8 = true) : Own t.tables x (BitVec.ofNat 64 (l.read x.toNat)) := by
  obtain ⟨_, q, r, d, e, v⟩ := number_at h o.big o.few o.closed x al th
  exact ⟨al, q, r, d, e, by rw [← v]; simp; rfl⟩
theorem shut_of (h : Shows t ip l) (o : Ours t l phys tlo thi free) : Shut t l.mem phys tlo thi free :=
  ⟨h.mem, o.big, o.few, by rw [show t.tables.first.toNat = _ from field _, ← h.cr3]; exact o.closed⟩
theorem low_four (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = x.toNat / 16 * 16 := by
  have c : ∀ j, j < 64 → (18446744073709551600#64).getLsbD j = decide (4 ≤ j) := by decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  change (x &&& 18446744073709551600#64).getLsbD j = _
  rw [BitVec.getLsbD_and]
  have z := BitVec.getLsbD_of_ge x j
  by_cases h : j < 64
  · rw [c j h]; by_cases a : 4 ≤ j
    · simp only [a, decide_true, Bool.and_true, Bool.true_and, show j - 4 + 4 = j by omega]; rfl
    · simp [a]
  · rw [z (by omega)]
    by_cases a : 4 ≤ j
    · simp only [a, decide_true, Bool.false_and, Bool.true_and, show j - 4 + 4 = j by omega]; exact (z (by omega)).symm
    · simp [a]
theorem low_two (x : BitVec 16) : (x &&& 0xFFFC#16).toNat = x.toNat / 4 * 4 := by
  have c : ∀ j, j < 16 → (0xFFFC#16).getLsbD j = decide (2 ≤ j) := by decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  change (x &&& 0xFFFC#16).getLsbD j = _
  rw [BitVec.getLsbD_and]
  have z := BitVec.getLsbD_of_ge x j
  by_cases h : j < 16
  · rw [c j h]; by_cases a : 2 ≤ j
    · simp only [a, decide_true, Bool.and_true, Bool.true_and, show j - 2 + 2 = j by omega]; rfl
    · simp [a]
  · rw [z (by omega)]
    by_cases a : 2 ≤ j
    · simp only [a, decide_true, Bool.false_and, Bool.true_and, show j - 2 + 2 = j by omega]; exact (z (by omega)).symm
    · simp [a]
/-- why the trap came, in the words of Level.lean -/
def causeOf (kind : EventKind) : Level.Cause := match kind with | .EV_SoftwareInt => .asked | _ => .other
/-- where the program goes on, in the model: behind `int n`, or at the instruction itself -/
def St.back (t : St) : BitVec 64 := match t.regs .sw_return_rip with | some x => x | none => t.regs .RIP
/-- 48 bytes below the (rounded) top of the new stack are not in the page tables -/
def Away (l : Level.State U) (n tlo thi : Nat) : Prop := ∀ (i : Nat) (p : Level.Page), i < 48 → Level.translate l.mem l.rights.cr3 (taken' l n / 16 * 16 - 48 + i) = some p → p.place < tlo ∨ thi ≤ p.place
theorem near_shut (h : Shut t l.mem phys tlo thi free) (c : List ptc_entry) : Shut (t.near c) l.mem phys tlo thi free := by
  refine ⟨h.same, by simpa [St.near] using h.big, h.few, ?_⟩
  have : (t.near c).tables.first = t.tables.first := by simp [St.near, St.tables]
  rw [this]; exact h.closed
theorem piled_eq (h : Shows t ip l) (m : t.regs .cur_mode = .LongMode) (n : Nat) (err : BitVec 32) (kind : EventKind) :
    (piled t n err kind t.back = ([l.at'.ss, l.at'.rsp, l.at'.flags, l.at'.cs, t.back.toNat] ++ (if coded n kind then some err.toNat else none).toList).reverse) ∧ ((piled t n err kind t.back).length = 5 + (if coded n kind then some err.toNat else none).toList.length) := by
  have f := (flags_are t _ m).1 h.flags
  rw [piled, f, ← h.cs, ← h.ss, ← h.rsp]
  by_cases k : coded n kind = true <;> simp [k]
set_option maxHeartbeats 1000000 in
/-- **the way up is in the model what `trap` in Level.lean says**: if Level.lean says that it goes to `l'`, then it goes in the model, without a fault, to a machine that is `l'`; no other register changes. The tables of segments and gates begin at a multiple of 8, the task state 4 before one (so that its numbers lie at multiples of 8) -/
theorem trap_agrees (h : Shows t ip l) (o : Ours t l phys tlo thi free) (n : Nat) (hn : n < 256) (err : BitVec 32) (kind : EventKind) (ai : l.rights.idt % 8 = 0) (ag : l.rights.gdt % 8 = 0) (at' : (l.rights.tss + 4) % 8 = 0) (aw : Away l n tlo thi)
    (g : Level.trap l (causeOf kind) n t.back.toNat (if coded n kind then some err.toNat else none) = .goes l') :
    Runs (deliver_exception_ia32e n err kind) (fun _ u => (Shows u (u.regs .RIP) l') ∧ (Ours u l' phys tlo thi free) ∧ (∀ r, lifted r = false → u.regs r = t.regs r)) (fun _ _ => False) t := by
  have C := came g
  unfold Away at aw
  have lim : 16 * n + 15 ≤ (t.regs .IDTR_limit).toNat := by rw [← h.idt.2]; exact C.limit
  -- the gate
  have low0 := there_low C.idt (i := 15) (by omega)
  have x0 : (t.regs .IDTR_base + BitVec.ofNat 64 (16 * n)).toNat = l.rights.idt + 16 * n := by rw [BitVec.toNat_add, ← h.idt.1, BitVec.toNat_ofNat]; omega
  have x1 : (t.regs .IDTR_base + BitVec.ofNat 64 (16 * n) + 8#64).toNat = l.rights.idt + 16 * n + 8 := by rw [BitVec.toNat_add, x0]; simp; omega
  have t0 := there_part C.idt (i := 0) (k := 8) (by omega)
  have t1 := there_part C.idt (i := 8) (k := 8) (by omega)
  rw [Nat.add_zero, ← x0] at t0
  rw [← x1] at t1
  have w0 := own_of h o _ (by rw [x0]; omega) t0
  have w1 := own_of h o _ (by rw [x1]; omega) t1
  have r0 := read_lt h o _ (by rw [x0]; omega) t0
  have r1 := read_lt h o _ (by rw [x1]; omega) t1
  rw [x0] at w0 r0
  rw [x1] at w1 r1
  generalize ha : BitVec.ofNat 64 (l.read (l.rights.idt + 16 * n)) = a at *
  generalize hb : BitVec.ofNat 64 (l.read (l.rights.idt + 16 * n + 8)) = b at *
  have na : a.toNat = l.read (l.rights.idt + 16 * n) := by rw [← ha, BitVec.toNat_ofNat]; omega
  have nb : b.toNat = l.read (l.rights.idt + 16 * n + 8) := by rw [← hb, BitVec.toNat_ofNat]; omega
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gate_bits a b
  rw [na] at g1 g2 g3 g4 g5 g6
  rw [nb] at g1
  change _ = (Level.gate l n).place at g1
  change _ = (Level.gate l n).cs at g2
  change _ = (Level.gate l n).ist at g3
  change _ = (Level.gate l n).kind at g4
  change _ = (Level.gate l n).ring at g5
  change _ = (Level.gate l n).present at g6
  have eo := C.out
  have cs := C.stack
  have ct := C.task
  have tk : taken' l n = if (Level.gate l n).ist ≠ 0 ∨ l.ring ≠ 0 then l.read (l.rights.tss + spot (Level.gate l n).ist) else l.at'.rsp := rfl
  generalize Level.gate l n = G at *
  -- its line
  have nm := C.named; have tg := C.gdt
  rw [← g2] at nm tg
  have ln := line_of h o (gateOf a b).gate_sel ag nm tg
  have lt := line_nat h o (gateOf a b).gate_sel ag tg
  rw [g2] at ln lt
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := C.line
  generalize hc : Level.line l G.cs = c at *
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := line_bits (BitVec.ofNat 64 c)
  rw [lt] at b1 b2 b3 b4 b5 b6
  simp only [Level.isCode, Level.conforming, Level.marked, Level.present, Level.long, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at d1 d2 d3 d5 d6
  -- the stack
  have rg : t.regs .cur_cpl = l.ring := h.ring
  have sz : taken' l n < 2 ^ 64 := by have := cs.1; simp only [Level.canonical, decide_eq_true_eq] at this; omega
  generalize hs : taken' l n = S at *
  have ns : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat]; omega
  have top := low_four (BitVec.ofNat 64 S); rw [ns] at top
  have pen (i : Nat) (hi : i < 48) : Level.canonical (S / 16 * 16 - 48 + i) = true := by
    have := cs.2.2
    simp only [Level.State.writable, List.all_eq_true, List.mem_range] at this
    have := this i hi
    simp only [Level.translate] at this
    split at this
    · assumption
    · cases this
  have down (k : Nat) (hk : k ≤ 48) : (BitVec.subInt (BitVec.ofNat 64 S &&& 18446744073709551600#64) (k : Int)).toNat = S / 16 * 16 - k := by
    change (_ - BitVec.ofInt 64 k).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_sub, top, BitVec.toNat_ofNat]; have := cs.2.1; omega
  have O : Open t.tables t n kind a b (BitVec.ofNat 64 c) (BitVec.ofNat 64 S) := by
    have ty := C.kind
    rw [← g4] at ty
    have s1 := (gateOf a b).gate_s.isLt; have s2 := (gateOf a b).gate_type.isLt
    have at8 : (28 + 8 * (gateOf a b).gate_ist) % 8 = 4 := by omega
    refine ⟨lim, w0, w1, ?_, ?_, fun k => ?_, g6.trans C.present, ?_, ln, ⟨b1.2 d1.1, (b2 3 (by omega)).2 d1.2, ?_, (b2 0 (by omega)).2 d3⟩, ⟨b5.2 d6.1, ?_⟩, b3.trans d4, b4.2 d5, ?_, (canon_iff _).2 (by rw [ns]; exact cs.1), (canon_iff _).2 (by rw [g1]; exact C.canon), (canon_iff _).2 ?_, (canon_iff _).2 ?_⟩
    · apply BitVec.eq_of_toNat_eq; show _ = 0; omega
    · apply BitVec.eq_of_toNat_eq; show _ = 14; omega
    · subst k; rw [rg, g5]; exact C.ring rfl
    · rw [ne_eq, (sel_bits _).1, g2]; exact C.some'
    · rw [not_one, b2 2 (by omega)]; simp [d2]
    · rw [not_one, b6]; simp [d6.2]
    · rw [g3, rg]
      by_cases p : G.ist ≠ 0 ∨ l.ring ≠ 0
      · rw [ite_eq_left p] at tk ⊢
        obtain ⟨q1, q2⟩ := ct p
        have sp4 : spot G.ist % 8 = 4 := by unfold spot; split <;> omega
        have lo := there_low q2 (i := 7) (by omega)
        have xt : (t.regs .TR_base + BitVec.ofNat 64 (spot G.ist)).toNat = l.rights.tss + spot G.ist := by rw [BitVec.toNat_add, ← h.tss.1, BitVec.toNat_ofNat]; omega
        have := own_of h o (t.regs .TR_base + BitVec.ofNat 64 (spot G.ist)) (by rw [xt]; omega) (by rw [xt]; exact q2)
        rw [xt, ← tk] at this
        exact ⟨by rw [← h.tss.2]; exact q1, this⟩
      · rw [ite_eq_right p] at tk ⊢
        rw [tk, h.rsp]; simp
    · have := down 48 (by omega); rw [show ((48 : Nat) : Int) = 48 from rfl] at this; rw [this]; exact pen 0 (by omega)
    · have := down 40 (by omega); rw [show ((40 : Nat) : Int) = 40 from rfl] at this; rw [this]
      have := pen 8 (by omega); rwa [show S / 16 * 16 - 48 + 8 = S / 16 * 16 - 40 by have := cs.2.1; omega] at this
  have sh := shut_of h o
  have ro : Room l (BitVec.ofNat 64 S &&& 18446744073709551600#64).toNat tlo thi := by rw [top]; exact ⟨cs.2.1, by omega, cs.2.2, aw⟩
  obtain ⟨pl, pn⟩ := piled_eq h o.plain.mode n err kind
  refine up ⟨rfl, o.plain, o.known, o.quiet⟩ n hn err kind a b _ _ t.back O rfl sh h.cr3 ro _ _ fun cc u sp' _ pi es => ?_
  obtain ⟨_, su⟩ := pile_alike (near_shut sh cc) ro (by rw [pn]; split <;> simp) pi
  obtain ⟨c', kc', ur⟩ := near_regs u pi.regs
  have pm := pi.mem
  rw [pn, top] at pm es su
  rw [pl] at pm su
  have ot := fun r hr => landed_other u (0 < t.regs .cur_cpl) sp' (gateOf a b).gate_offset ((gateOf a b).gate_sel &&& 0xFFFC#16) (descOf (BitVec.ofNat 64 c)) c' ur o.plain.mode r hr
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := landed_new u (0 < t.regs .cur_cpl) sp' (gateOf a b).gate_offset ((gateOf a b).gate_sel &&& 0xFFFC#16) (descOf (BitVec.ofNat 64 c)) c' ur
  generalize hw : u.landed (0 < t.regs .cur_cpl) sp' (gateOf a b).gate_offset ((gateOf a b).gate_sel &&& 0xFFFC#16) (descOf (BitVec.ofNat 64 c)) = w at *
  have sg {i : Nat} {g : Level.Seg} (hi : i ≠ 1 ∧ i ≠ 2) (q : SegIs t i g) : SegIs w i g := by rw [SegIs, (n6 i hi).1, (n6 i hi).2]; exact q
  have mode : w.regs .cur_mode = .LongMode := by rw [ot _ rfl]; exact o.plain.mode
  have f := (flags_are t _ o.plain.mode).1 h.flags
  have wt : w.tables = u.tables := by
    have e1 : u.regs .CR3 = t.regs .CR3 := by rw [ur]; simp [St.near]
    have e2 : u.regs .has_page1gb = t.regs .has_page1gb := by rw [ur]; simp [St.near]
    have gt : (fun q => w.get q 8) = fun q => u.get q 8 := by funext q; exact get_same 8 q fun i _ => by rw [n8]
    simp only [St.tables, ot .CR3 rfl, ot .has_page1gb rfl, e1, e2, gt]
  refine ⟨?_, ?_, ot⟩
  · rw [eo]
    exact { rip := by rw [n1]; exact g1.symm, cs := by rw [n3, low_two, g2]
            ss := by
              rw [n4, rg]
              by_cases z : l.ring = 0
              · have y : ¬ 0 < l.ring := by omega
                rw [show (if 0 < l.ring then 0#16 else (t.regs .SegReg)[2]!) = _ from ite_eq_right y]; exact (ite_eq_left z).trans h.ss
              · have y : 0 < l.ring := by omega
                rw [show (if 0 < l.ring then 0#16 else (t.regs .SegReg)[2]!) = _ from ite_eq_left y]; exact ite_eq_right z
            rsp := by rw [n2]; exact es.symm
            flags := by rw [flags_are _ _ mode, n7, BitVec.toNat_and, f]; rfl
            ring := by rw [n5]; show 0 = G.cs / 4 * 4 % 4; omega
            mem := by rw [n8]; exact pm
            cr0 := by rw [ot _ rfl]; exact h.cr0
            cr3 := by rw [ot _ rfl]; exact h.cr3
            cr4 := by rw [ot _ rfl]; exact h.cr4
            efer := by rw [ot _ rfl]; exact h.efer
            gdt := by rw [ot _ rfl, ot _ rfl]; exact h.gdt
            idt := by rw [ot _ rfl, ot _ rfl]; exact h.idt
            tss := by rw [ot _ rfl, ot _ rfl]; exact h.tss
            dr7 := by rw [ot _ rfl]; exact h.dr7
            ds := sg (by decide) h.ds, es := sg (by decide) h.es, fs := sg (by decide) h.fs, gs := sg (by decide) h.gs }
  · have q := o.plain
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mode, ?_⟩, by rw [wt, n9]; exact kc', by rw [ot _ rfl]; exact o.quiet, by rw [ot _ rfl]; exact o.big, o.few, ?_⟩
    case refine_10 =>
      have := su.closed
      have e1 : u.regs .CR3 = t.regs .CR3 := by rw [ur]; simp [St.near]
      rw [show u.tables.first.toNat = _ from field _, e1, ← h.cr3] at this
      rw [eo]; exact this
    all_goals rw [ot _ rfl]
    all_goals first | exact q.ept | exact q.a20 | exact q.vmx | exact q.paging | exact q.long | exact q.nx | exact q.four | exact q.pcid | exact q.free
/-- our tables have the stack for the way up outside of the page tables -/
theorem good_away {o : Level.Ours} (G : Level.Good o l) (r : l.ring = 3) {n : Nat} (hn : n < 256) : Away l n o.tlo o.thi := by
  have a : taken' l n = o.stack := by unfold taken'; rw [G.gates n hn, r]; exact G.task
  obtain ⟨k1, k2, _⟩ := G.round
  intro i p hi hp
  rw [a, show o.stack / 16 * 16 = o.stack by omega] at hp
  have := G.stack i hi
  rw [hp] at this
  have e : p.place = o.stackAt + i := Option.some.inj this
  have := G.apart.1; omega
end Runs
