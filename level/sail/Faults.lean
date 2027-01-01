-- SPDX-License-Identifier: GPL-2.0-only
import Bridge
/-! # The faults of `iretq`: where Level.lean says "fault", the model has the same one, with the same code -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {s : St}
theorem ite_of {P A B : Prop} [Decidable P] (p : P) (a : A) : if P then A else B := by rw [ite_eq_left p]; exact a
/-- where a fault leaves the model: only the stack pointer and the cache can have changed. (Level.lean says: nothing has changed; the model puts rsp back when it delivers the fault, which is not in `exec_iret`) -/
def Near (m : Tables) (s u : St) : Prop := (u = s) ∨ ∃ p y, (Known m p) ∧ (u = s.on p y)
theorem nt_fault (h : Sit m s) (nt : s.regs .NT = 1#1) : Runs (exec_iret 64) (fun _ _ => False) (fun e u => (e = .Fault (13, 0#32)) ∧ (u = s)) s := by
  simp only [exec_iret]
  simp [bind', ite', h.plain.mode, nt, raise_GP0, EXN_GP]
/-- if the five numbers are there, a fault comes from one of two places: the check of the code segment, or that of the stack segment. `C`: what the first one lets through -/
theorem two_checks (h : Sit m s) (zero : s.regs .cur_cpl = 0) (nt : s.regs .NT = 0#1) (ip cs fl sp ss : BitVec 64)
    (f0 : Slot m s (gpr s 4) ip) (f1 : Slot m s (gpr s 4 + 8#64) cs) (f2 : Slot m s (gpr s 4 + 16#64) fl) (f3 : Slot m s (gpr s 4 + 24#64) sp) (f4 : Slot m s (gpr s 4 + 32#64) ss)
    (E : X86S.exception → St → Prop) (C : SegDescCache → Prop)
    (V : ∀ p y, Known m p → Runs (validate_return_cs (cs.setWidth 16)) (fun c v => (C c) ∧ ∃ p', (Known m p') ∧ (v = s.on p' y)) E (s.on p y))
    (W : ∀ p y c, Known m p → C c → Runs (return_stack_descriptor (ss.setWidth 16) (BitVec.toNatInt (Sail.BitVec.extractLsb (cs.setWidth 16) 1 0)).toNat (1#1 &&& c.seg_l)) (fun _ _ => False) E (s.on p y)) :
    Runs (exec_iret 64) (fun _ _ => False) E s := by
  simp only [exec_iret]
  simp [bind', ite', h.plain.mode, nt]
  refine three h ip cs fl f0 f1 f2 _ _ fun c1 kc1 => ?_
  rw [show (s.set .ptc c1).gpr 4 (gpr s 4 + 24#64) = s.on c1 (gpr s 4 + 24#64) from rfl]
  have o := on_other s c1 (gpr s 4 + 24#64)
  have md : (s.on c1 (gpr s 4 + 24#64)).regs .cur_mode = .LongMode := by rw [o _ (by decide)]; exact h.plain.mode
  have a1 : Slot m (s.on c1 (gpr s 4 + 24#64)) (gpr (s.on c1 (gpr s 4 + 24#64)) 4) sp := by rw [gpr_on]; exact f3.on _ _
  have a2 : Slot m (s.on c1 (gpr s 4 + 24#64)) (gpr (s.on c1 (gpr s 4 + 24#64)) 4 + 8#64) ss := by rw [gpr_on, BitVec.add_assoc]; exact f4.on _ _
  have lg (p y) : BitVec.access ((s.on p y).regs .EFER) 10 = 1#1 := by rw [on_other _ _ _ _ (by decide)]; exact h.plain.long
  simp [md, zero]
  by_cases v : s.regs .vendor = .Vendor_AMD
  · have vq : ((s.on c1 (gpr s 4 + 24#64)).regs .vendor == Vendor.Vendor_AMD) = true := by rw [o _ (by decide), v]; rfl
    rw [ite_eq_left vq]
    refine far (h.on _ kc1 _) sp ss a1 a2 _ _ fun c2 k2 => ?_
    rw [on_ptc, on_gpr]
    refine mono (V _ _ k2) (fun c u hu => ?_) (fun _ _ e => e)
    obtain ⟨hc, p', k', rfl⟩ := hu
    rw [lg]
    exact mono (W _ _ c k' hc) (fun _ _ f => f.elim) (fun _ _ e => e)
  · have vq : ¬ ((s.on c1 (gpr s 4 + 24#64)).regs .vendor == Vendor.Vendor_AMD) = true := by rw [o _ (by decide)]; simpa using v
    rw [ite_eq_right vq]
    refine mono (V _ _ kc1) (fun c u hu => ?_) (fun _ _ e => e)
    obtain ⟨hc, p', k', rfl⟩ := hu
    refine far (h.on _ k' _) sp ss (by rw [gpr_on]; exact f3.on _ _) (by rw [gpr_on, BitVec.add_assoc]; exact f4.on _ _) _ _ fun c3 k3 => ?_
    rw [on_ptc, on_gpr, lg]
    exact mono (W _ _ c k3 hc) (fun _ _ f => f.elim) (fun _ _ e => e)
/-- the code of a fault that names a segment -/
def err (sel : BitVec 16) : BitVec 32 := selector_error_code sel
/-- what the number names is not in the table; `ldt`: there is no local table -/
def Out (s : St) (sel : BitVec 16) : Prop := (BitVec.access sel 2 = 1#1) ∨ ((s.regs .GDTR_limit).toNat < (sel &&& 0xFFF8#16).toNat + 7)
theorem no_line (sel : BitVec 16) (ldt : s.regs .LDTR_valid = false) (o : Out s sel) (Q : SegDescCache → St → Prop) (E) (e : E (.Fault (13, err sel)) s) : Runs (read_descriptor sel) Q E s := by
  simp only [read_descriptor, descriptor_in_bounds, descriptor_bytes_in_bounds]
  rcases one (BitVec.access sel 2) with z | z
  · have n : ¬ (BitVec.toNatInt (sel &&& 65528#16) + 8 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit))) := by
      have i : (s.regs .GDTR_limit).toNat < (sel &&& 0xFFF8#16).toNat + 7 := by
        rcases o with o | o
        · rw [z] at o; cases o
        · exact o
      have := (s.regs .GDTR_limit).isLt
      simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend] at *; omega
    simp [bind', ite', z, n, ldt]; exact e
  · simp [bind', ite', z, ldt]; exact e
/-- **the code segment**, each way in which it can be refused -/
inductive CodeBad (m : Tables) (s : St) (cs : BitVec 16) : X86S.exception → Prop
  | none : Sail.BitVec.extractLsb cs 15 2 = 0#14 → CodeBad m s cs (.Fault (13, 0#32))
  | out : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14 → Out s cs → CodeBad m s cs (.Fault (13, err cs))
  | kind (d : BitVec 64) : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14 → Line m s cs d → ((descOf d).seg_s = 0#1 ∨ BitVec.access (descOf d).seg_type 3 = 0#1) → CodeBad m s cs (.Fault (13, err cs))
  | ring (d : BitVec 64) : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14 → Line m s cs d → ((BitVec.access (descOf d).seg_type 2 = 1#1 ∧ (Sail.BitVec.extractLsb cs 1 0).toNat < (descOf d).seg_dpl) ∨ (BitVec.access (descOf d).seg_type 2 = 0#1 ∧ (descOf d).seg_dpl ≠ (Sail.BitVec.extractLsb cs 1 0).toNat)) → CodeBad m s cs (.Fault (13, err cs))
  | absent (d : BitVec 64) : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14 → Line m s cs d → (descOf d).seg_s = 1#1 → BitVec.access (descOf d).seg_type 3 = 1#1 →
      ((BitVec.access (descOf d).seg_type 2 = 1#1 ∧ (descOf d).seg_dpl ≤ (Sail.BitVec.extractLsb cs 1 0).toNat) ∨ (BitVec.access (descOf d).seg_type 2 = 0#1 ∧ (descOf d).seg_dpl = (Sail.BitVec.extractLsb cs 1 0).toNat)) → (descOf d).seg_db = 0#1 → (descOf d).seg_present = 0#1 → CodeBad m s cs (.Fault (11, err cs))
theorem code_bad (h : Sit m s) (cs : BitVec 16) (zero : s.regs .cur_cpl = 0) (ldt : s.regs .LDTR_valid = false) (e : X86S.exception) (b : CodeBad m s cs e) (Q : SegDescCache → St → Prop) :
    Runs (validate_return_cs cs) Q (fun e' u => (e' = e) ∧ ((u = s) ∨ ∃ p, (Known m p) ∧ (u = s.set .ptc p))) s := by
  cases b with
  | none a => simp [validate_return_cs, bind', ite', a, zeros, raise_GP0, EXN_GP]
  | out a o =>
    simp [validate_return_cs, bind', ite', a, zeros]
    exact no_line cs ldt o _ _ ⟨rfl, .inl rfl⟩
  | kind d a l k =>
    simp [validate_return_cs, bind', ite', a, zeros]
    refine descriptor h cs d l _ _ fun p kp => ?_
    rcases k with k | k <;> simp [k, EXN_GP, err] <;> exact .inr ⟨p, kp, rfl⟩
  | ring d a l k =>
    simp [validate_return_cs, bind', ite', a, zeros]
    refine descriptor h cs d l _ _ fun p kp => ?_
    simp [zero, BitVec.toNatInt]
    have t : EXN_GP = 13 ∧ selector_error_code cs = err cs := ⟨rfl, rfl⟩
    have u : ∃ p_1, Known m p_1 ∧ s.set .ptc p = s.set .ptc p_1 := ⟨p, kp, rfl⟩
    rw [ite_eq_left (show _ ∨ _ from k)]
    split <;> exact ⟨t, .inr u⟩
  | absent d a l k1 k2 k3 k4 k5 =>
    simp [validate_return_cs, bind', ite', a, zeros]
    refine descriptor h cs d l _ _ fun p kp => ?_
    have n : ¬ ((BitVec.access (descOf d).seg_type 2 = 1#1 ∧ (Sail.BitVec.extractLsb cs 1 0).toNat < (descOf d).seg_dpl) ∨ (BitVec.access (descOf d).seg_type 2 = 0#1 ∧ ¬ (descOf d).seg_dpl = (Sail.BitVec.extractLsb cs 1 0).toNat)) := by
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases k3 with ⟨c, e⟩ | ⟨c, e⟩
      · omega
      · rw [a] at c; cases c
      · rw [a] at c; cases c
      · exact b e
    simp [zero, BitVec.toNatInt, k1, k2, k4, k5]
    rw [ite_eq_right n]
    exact ⟨⟨rfl, rfl⟩, .inr ⟨p, kp, rfl⟩⟩
/-- and the code segment goes through: it is there, 64-bit, and of the new ring (or one that may run there) -/
structure CodeGood (cs : BitVec 16) (c : SegDescCache) : Prop where
  kind : c.seg_s = 1#1 ∧ BitVec.access c.seg_type 3 = 1#1
  ring : (BitVec.access c.seg_type 2 = 1#1 ∧ c.seg_dpl ≤ (Sail.BitVec.extractLsb cs 1 0).toNat) ∨ (BitVec.access c.seg_type 2 = 0#1 ∧ c.seg_dpl = (Sail.BitVec.extractLsb cs 1 0).toNat)
  long : c.seg_l = 1#1 ∧ c.seg_db = 0#1
  there : c.seg_present = 1#1
theorem code_good (h : Sit m s) (cs : BitVec 16) (zero : s.regs .cur_cpl = 0) (d : BitVec 64) (a : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14) (l : Line m s cs d) (k : CodeGood cs (descOf d)) (Q : SegDescCache → St → Prop) (E) (q : ∀ p, Known m p → Q (descOf d) (s.set .ptc p)) :
    Runs (validate_return_cs cs) Q E s := by
  simp [validate_return_cs, bind', ite', a, zeros]
  refine descriptor h cs d l _ _ fun p kp => ?_
  have n : ¬ ((BitVec.access (descOf d).seg_type 2 = 1#1 ∧ (Sail.BitVec.extractLsb cs 1 0).toNat < (descOf d).seg_dpl) ∨ (BitVec.access (descOf d).seg_type 2 = 0#1 ∧ ¬ (descOf d).seg_dpl = (Sail.BitVec.extractLsb cs 1 0).toNat)) := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases k.ring with ⟨c, e⟩ | ⟨c, e⟩
    · omega
    · rw [a] at c; cases c
    · rw [a] at c; cases c
    · exact b e
  simp [zero, BitVec.toNatInt, k.kind, k.long, k.there]
  rw [ite_eq_right n]; exact q p kp
/-- **the stack segment**, each way in which it can be refused; `r`: the new ring -/
inductive StackBad (m : Tables) (s : St) (ss : BitVec 16) (r : Nat) : X86S.exception → Prop
  | none : Sail.BitVec.extractLsb ss 15 2 = 0#14 → r = 3 → StackBad m s ss r (.Fault (13, 0#32))
  | out : Sail.BitVec.extractLsb ss 15 2 ≠ 0#14 → Out s ss → StackBad m s ss r (.Fault (13, err ss))
  | kind (d : BitVec 64) : Sail.BitVec.extractLsb ss 15 2 ≠ 0#14 → Line m s ss d → ((Sail.BitVec.extractLsb ss 1 0).toNat ≠ r ∨ (descOf d).seg_dpl ≠ r ∨ (descOf d).seg_s = 0#1 ∨ BitVec.access (descOf d).seg_type 3 = 1#1 ∨ BitVec.access (descOf d).seg_type 1 = 0#1) → StackBad m s ss r (.Fault (13, err ss))
theorem stack_bad (h : Sit m s) (ss : BitVec 16) (r : Nat) (ldt : s.regs .LDTR_valid = false) (e : X86S.exception) (b : StackBad m s ss r e) (t : BitVec 1) (Q : SegDescCache → St → Prop) :
    Runs (return_stack_descriptor ss r t) Q (fun e' u => (e' = e) ∧ ((u = s) ∨ ∃ p, (Known m p) ∧ (u = s.set .ptc p))) s := by
  cases b with
  | none a r3 => subst r3; simp [return_stack_descriptor, bind', ite', a, zeros, raise_GP0, EXN_GP]
  | out a o =>
    simp [return_stack_descriptor, validate_return_ss, bind', ite', a, zeros]
    exact no_line ss ldt o _ _ ⟨rfl, .inl rfl⟩
  | kind d a l k =>
    simp [return_stack_descriptor, validate_return_ss, bind', ite', a, zeros]
    refine descriptor h ss d l _ _ fun p kp => ?_
    have n : ¬ (((Sail.BitVec.extractLsb ss 1 0).toNat : Int) = (r : Int)) ∨ ¬ (descOf d).seg_dpl = r ∨ (descOf d).seg_s = 0#1 ∨ BitVec.access (descOf d).seg_type 3 = 1#1 ∨ BitVec.access (descOf d).seg_type 1 = 0#1 := by
      rcases k with k | k
      · exact .inl (by omega)
      · exact .inr k
    have t : EXN_GP = 13 ∧ selector_error_code ss = err ss := ⟨rfl, rfl⟩
    have u : ∃ p_1, Known m p_1 ∧ s.set .ptc p = s.set .ptc p_1 := ⟨p, kp, rfl⟩
    simp [BitVec.toNatInt] at n ⊢
    exact ite_of n ⟨t, .inr u⟩
/-! ## Level.lean says the same -/
variable {U : Type} {t : St} {ip : BitVec 64} {l : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
theorem pick {c : Prop} [Decidable c] {x y : Level.Answer U} {n e : Nat} (h : (if c then x else y) = .fault n e) : (c ∧ (x = .fault n e)) ∨ ((¬ c) ∧ (y = .fault n e)) := by
  by_cases k : c
  · rw [ite_eq_left k] at h; exact .inl ⟨k, h⟩
  · rw [ite_eq_right k] at h; exact .inr ⟨k, h⟩
theorem ring_bits (x : BitVec 16) : (Sail.BitVec.extractLsb x 1 0).toNat = x.toNat % 4 := by simp [Sail.BitVec.extractLsb]
theorem err_about (x : BitVec 16) : err x = BitVec.ofNat 32 (Level.about x.toNat) := by
  have m : (x &&& 0xFFFC#16).toNat = x.toNat / 4 * 4 := by
    have c : ∀ j, j < 16 → (0xFFFC#16).getLsbD j = decide (2 ≤ j) := by decide
    apply Nat.eq_of_testBit_eq; intro j
    rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
    change (x &&& 0xFFFC#16).getLsbD j = _
    rw [BitVec.getLsbD_and]
    by_cases h : j < 16
    · rw [c j h]; by_cases a : 2 ≤ j
      · simp only [a, decide_true, Bool.and_true, Bool.true_and, show j - 2 + 2 = j by omega]; rfl
      · simp [a]
    · rw [BitVec.getLsbD_of_ge x j (by omega)]
      have := BitVec.getLsbD_of_ge x j (by omega)
      by_cases a : 2 ≤ j
      · simp only [a, decide_true, Bool.false_and, Bool.true_and, show j - 2 + 2 = j by omega]; exact this.symm
      · simp [a]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [err, selector_error_code, zero_extend, Sail.BitVec.zeroExtend, Level.about, BitVec.toNat_setWidth, BitVec.toNat_ofNat, m]; omega
theorem out_of (h : Shows t ip l) (sel : BitVec 16) (n : Level.named l sel.toNat = false) : Out t sel := by
  have m : (sel &&& 0xFFF8#16).toNat = sel.toNat / 8 * 8 := low_three sel
  simp only [Level.named, Bool.decide_and, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at n
  rcases n with n | n
  · left; rw [access_eq _ _ (by omega)]; simpa using n
  · right; rw [m, ← h.gdt.2]; exact n
theorem on_near {m : Tables} {s : St} {p : List ptc_entry} {y : BitVec 64} (k : Known m p) {u : St} (h : (u = s.on p y) ∨ ∃ p', (Known m p') ∧ (u = (s.on p y).set .ptc p')) : Near m s u := by
  rcases h with rfl | ⟨p', k', rfl⟩
  · exact .inr ⟨p, y, k, rfl⟩
  · exact .inr ⟨p', y, k', on_ptc _ _ _ _⟩
theorem CodeBad.on {m : Tables} {s : St} {cs : BitVec 16} {e : X86S.exception} (b : CodeBad m s cs e) (p : List ptc_entry) (y : BitVec 64) : CodeBad m (s.on p y) cs e := by
  cases b with
  | none a => exact .none a
  | out a o => exact .out a (by rw [Out, on_other _ _ _ _ (by decide)]; exact o)
  | kind d a l k => exact .kind d a (l.on _ _) k
  | ring d a l k => exact .ring d a (l.on _ _) k
  | absent d a l k1 k2 k3 k4 k5 => exact .absent d a (l.on _ _) k1 k2 k3 k4 k5
theorem StackBad.on {m : Tables} {s : St} {ss : BitVec 16} {r : Nat} {e : X86S.exception} (b : StackBad m s ss r e) (p : List ptc_entry) (y : BitVec 64) : StackBad m (s.on p y) ss r e := by
  cases b with
  | none a r3 => exact .none a r3
  | out a o => exact .out a (by rw [Out, on_other _ _ _ _ (by decide)]; exact o)
  | kind d a l k => exact .kind d a (l.on _ _) k
/-- **where Level.lean says that `iretq` is a fault, it is the same fault in the model**, with the same code, to any ring; nothing has changed by then but the stack pointer and the cache. `ldt`: there is no local table of segments -/
theorem iretq_faults (h : Shows t ip l) (o : Ours t l phys tlo thi free) (ldt : t.regs .LDTR_valid = false) (al : l.at'.rsp % 8 = 0) (ag : l.rights.gdt % 8 = 0) {n c : Nat} (g : Level.iretq l = .fault n c) :
    Runs (exec_iret 64) (fun _ _ => False) (fun e u => (e = .Fault (n, BitVec.ofNat 32 c)) ∧ (Near t.tables t u)) t := by
  have sit : Sit t.tables t := ⟨rfl, o.plain, o.known, o.quiet⟩
  have md := o.plain.mode
  unfold Level.iretq at g
  extract_lets f lc ld new at g
  rcases pick g with ⟨_, k⟩ | ⟨a1, g⟩; · cases k
  have r0 : l.ring = 0 := Decidable.not_not.1 a1
  have cp : t.regs .cur_cpl = 0 := by rw [h.ring]; exact r0
  have ntb : Level.bit 14 l.at'.flags = (t.regs .NT).getLsbD 0 := by rw [← (flags_are t _ md).1 h.flags, bit_eq, rf_nt]
  rcases pick g with ⟨a2, k⟩ | ⟨a2, g⟩
  · cases k
    have nt : t.regs .NT = 1#1 := by
      rcases one (t.regs .NT) with q | q
      · rw [ntb, q] at a2; cases a2
      · exact q
    exact mono (nt_fault sit nt) (fun _ _ f => f) (fun _ _ ⟨e, u⟩ => ⟨e, .inl u⟩)
  have nt : t.regs .NT = 0#1 := by
    rcases one (t.regs .NT) with q | q
    · exact q
    · rw [ntb, q] at a2; exact absurd rfl a2
  rcases pick g with ⟨_, k⟩ | ⟨a3, g⟩; · cases k
  have st : l.there l.at'.rsp 40 = true := by simpa using a3
  obtain ⟨ip', cs, fl, sp, ss, f0, f1, f2, f3, f4, wi, wc, wf, wp, ws⟩ := five h o cp al st
  change (cs.setWidth 16).toNat = f.cs at wc
  change (ss.setWidth 16).toNat = f.ss at ws
  clear_value f
  have cp' (p y) : (t.on p y).regs .cur_cpl = 0 := by rw [on_other _ _ _ _ (by decide)]; exact cp
  have ldt' (p y) : (t.on p y).regs .LDTR_valid = false := by rw [on_other _ _ _ _ (by decide)]; exact ldt
  -- a bad code segment
  have codeBad {e : X86S.exception} (b : CodeBad t.tables t (cs.setWidth 16) e) : Runs (exec_iret 64) (fun _ _ => False) (fun e' u => (e' = e) ∧ (Near t.tables t u)) t :=
    two_checks sit cp nt ip' cs fl sp ss f0 f1 f2 f3 f4 _ (fun _ => False)
      (fun p y kp => mono (code_bad (sit.on p kp y) _ (cp' _ _) (ldt' _ _) e (b.on p y) (fun _ _ => False)) (fun _ _ f => f.elim) (fun _ _ ⟨q, w⟩ => ⟨q, on_near kp w⟩))
      (fun _ _ _ _ f => f.elim)
  have c0 := (sel_bits (cs.setWidth 16)).1; rw [wc] at c0
  have s0 := (sel_bits (ss.setWidth 16)).1; rw [ws] at s0
  have cr := ring_bits (cs.setWidth 16); rw [wc] at cr
  have sr := ring_bits (ss.setWidth 16); rw [ws] at sr
  have ec := err_about (cs.setWidth 16); rw [wc] at ec
  have es := err_about (ss.setWidth 16); rw [ws] at es
  rcases pick g with ⟨a4, k⟩ | ⟨a4, g⟩
  · cases k; exact codeBad (.none (c0.2 a4))
  have a4' : ¬ Sail.BitVec.extractLsb (cs.setWidth 16) 15 2 = 0#14 := fun z => a4 (c0.1 z)
  rcases pick g with ⟨a5, k⟩ | ⟨a5, g⟩
  · cases k; rw [← ec]; exact codeBad (.out a4' (out_of h _ (by rw [wc]; simpa using a5)))
  rcases pick g with ⟨_, k⟩ | ⟨a6, g⟩; · cases k
  have th : l.there (l.rights.gdt + (cs.setWidth 16).toNat / 8 * 8) 8 = true := by rw [wc]; simpa using a6
  have ln := line_of h o (cs.setWidth 16) ag (by rw [wc]; simpa using a5) th
  have lt := line_nat h o _ ag th
  rw [wc] at ln lt
  change (BitVec.ofNat 64 lc).toNat = lc at lt
  change Line t.tables t (cs.setWidth 16) (BitVec.ofNat 64 lc) at ln
  obtain ⟨b44, bt, br, b47, b53, b54⟩ := line_bits (BitVec.ofNat 64 lc)
  rw [lt] at b44 bt br b47 b53 b54
  have isc : Level.isCode lc = true ↔ (Level.bit 44 lc = true ∧ Level.bit 43 lc = true) := by simp [Level.isCode]
  have b43 := bt 3 (by omega); have b42 := bt 2 (by omega)
  rcases pick g with ⟨a7, k⟩ | ⟨a7, g⟩
  · cases k; rw [← ec]; refine codeBad (.kind _ a4' ln ?_)
    rw [not_one, not_one, b44, b43]
    have : ¬ (Level.bit 44 lc = true ∧ Level.bit 43 lc = true) := fun z => by rw [isc.2 z] at a7; cases a7
    exact Classical.not_and_iff_not_or_not.1 this
  have kd := isc.1 (by simpa using a7)
  rcases pick g with ⟨a8, k⟩ | ⟨a8, g⟩
  · cases k; rw [← ec]; refine codeBad (.ring _ a4' ln ?_)
    rw [cr, br, not_one, b42]
    by_cases q : Level.conforming lc = true
    · rw [ite_eq_left q] at a8; exact .inl ⟨q, a8⟩
    · rw [ite_eq_right q] at a8; exact .inr ⟨q, a8⟩
  have rg : (Level.conforming lc = true ∧ Level.ringOf lc ≤ new) ∨ ((¬ Level.conforming lc = true) ∧ Level.ringOf lc = new) := by
    by_cases q : Level.conforming lc = true
    · rw [ite_eq_left q] at a8; exact .inl ⟨q, Nat.not_lt.1 a8⟩
    · rw [ite_eq_right q] at a8; exact .inr ⟨q, Decidable.not_not.1 a8⟩
  have lng (q : Level.long lc = true) : Level.bit 53 lc = true ∧ ¬ Level.bit 54 lc = true := by simpa [Level.long] using q
  rcases pick g with ⟨a9, k⟩ | ⟨a9, g⟩
  · cases k; rw [← ec]
    refine codeBad (.absent _ a4' ln (b44.2 kd.1) (b43.2 kd.2) ?_ ?_ ?_)
    · rw [cr, br, not_one, b42]; exact rg
    · rw [not_one, b54]; exact (lng a9.2).2
    · rw [not_one, b47]; intro z
      have a := a9.1; rw [show Level.present lc = true from z] at a; cases a
  rcases pick g with ⟨_, k⟩ | ⟨a10, g⟩; · cases k
  have a10 := not_or.1 a10
  have lo : Level.long lc = true := by simpa using a10.1
  have pr : Level.present lc = true := by
    rcases q : Level.present lc with _ | _
    · exact absurd ⟨by rw [q]; rfl, lo⟩ a9
    · rfl
  have good : CodeGood (cs.setWidth 16) (descOf (BitVec.ofNat 64 lc)) :=
    ⟨⟨b44.2 kd.1, b43.2 kd.2⟩, by rw [cr, br, not_one, b42]; exact rg, ⟨b53.2 (lng lo).1, by rw [not_one, b54]; exact (lng lo).2⟩, b47.2 pr⟩
  -- a bad stack segment
  have stackBad {e : X86S.exception} (b : StackBad t.tables t (ss.setWidth 16) new e) : Runs (exec_iret 64) (fun _ _ => False) (fun e' u => (e' = e) ∧ (Near t.tables t u)) t := by
    refine two_checks sit cp nt ip' cs fl sp ss f0 f1 f2 f3 f4 _ (fun _ => True)
      (fun p y kp => code_good (sit.on p kp y) _ (cp' _ _) _ a4' (ln.on _ _) good _ _ fun p' kp' => ⟨trivial, p', kp', on_ptc _ _ _ _⟩) (fun p y c kp _ => ?_)
    rw [show (BitVec.toNatInt (Sail.BitVec.extractLsb (cs.setWidth 16) 1 0)).toNat = new from cr]
    exact mono (stack_bad (sit.on p kp y) _ new (ldt' _ _) e (b.on p y) _ (fun _ _ => False)) (fun _ _ f => f) (fun _ _ ⟨q, w⟩ => ⟨q, on_near kp w⟩)
  rcases pick g with ⟨a11, k⟩ | ⟨a11, g⟩
  · rcases pick k with ⟨a, k⟩ | ⟨_, k⟩
    · cases k; exact stackBad (.none (s0.2 a11) a)
    · rcases pick k with ⟨_, k⟩ | ⟨_, k⟩; · cases k
      rcases pick k with ⟨_, k⟩ | ⟨_, k⟩ <;> cases k
  have a11' : ¬ Sail.BitVec.extractLsb (ss.setWidth 16) 15 2 = 0#14 := fun z => a11 (s0.1 z)
  rcases pick g with ⟨a12, k⟩ | ⟨a12, g⟩
  · cases k; rw [← es]; exact stackBad (.out a11' (out_of h _ (by rw [ws]; simpa using a12)))
  rcases pick g with ⟨_, k⟩ | ⟨a13, g⟩; · cases k
  have th2 : l.there (l.rights.gdt + (ss.setWidth 16).toNat / 8 * 8) 8 = true := by rw [ws]; simpa using a13
  have ln2 := line_of h o (ss.setWidth 16) ag (by rw [ws]; simpa using a12) th2
  have lt2 := line_nat h o _ ag th2
  rw [ws] at ln2 lt2
  change (BitVec.ofNat 64 ld).toNat = ld at lt2
  change Line t.tables t (ss.setWidth 16) (BitVec.ofNat 64 ld) at ln2
  obtain ⟨d44, dt, dr, _, _, _⟩ := line_bits (BitVec.ofNat 64 ld)
  rw [lt2] at d44 dt dr
  rcases pick g with ⟨a14, k⟩ | ⟨_, g⟩
  · cases k; rw [← es]; refine stackBad (.kind _ a11' ln2 ?_)
    rw [sr, dr, not_one, not_one, d44, dt 3 (by omega), dt 1 (by omega)]
    rcases a14 with z | z | z
    · exact .inl z
    · simp only [Level.isData] at z
      by_cases q1 : Level.bit 44 ld = true
      · by_cases q2 : Level.bit 43 ld = true
        · exact .inr (.inr (.inr (.inl q2)))
        · refine .inr (.inr (.inr (.inr fun q3 => ?_)))
          simp [q1, q2, q3] at z
      · exact .inr (.inr (.inl q1))
    · exact .inr (.inl z)
  rcases pick g with ⟨_, k⟩ | ⟨_, g⟩; · cases k
  rcases pick g with ⟨_, k⟩ | ⟨_, k⟩ <;> cases k
end Runs
