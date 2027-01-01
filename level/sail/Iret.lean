-- SPDX-License-Identifier: GPL-2.0-only
import Translate
/-! # `iretq` in the model -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {s : St}
theorem ptc_in (r : Register) (x : RegisterType r) (c : List ptc_entry) (h : r ≠ .ptc) : (s.set r x).set .ptc c = (s.set .ptc c).set r x := by
  simp only [St.set]; congr 1; funext q
  by_cases a : Register.ptc = q
  · subst a; simp [h]
  · by_cases b : r = q <;> simp [a, b]
def gpr (s : St) (i : Nat) : BitVec 64 := (s.regs .GPR)[i]!
def St.gpr (s : St) (i : Nat) (x : BitVec 64) : St := s.set .GPR (vectorUpdate (s.regs .GPR) i x)
/-- registers that say nothing about the tables -/
def free (r : Register) : Bool := match r with | .GPR | .SegReg | .SegCache | .next_rip | .CF | .PF | .AF | .ZF | .SF | .TF | .IF_flag | .DF | .OF | .IOPL | .NT | .AC_flag | .ID | .RF | .VIF | .VIP => true | _ => false
theorem Sit.set (h : Sit m s) (r : Register) (x : RegisterType r) (f : free r = true) : Sit m (s.set r x) := by
  have t (q : Register) (hq : free q = false) : (s.set r x).regs q = s.regs q := other _ _ _ (by rintro rfl; rw [f] at hq; cases hq)
  have p := h.plain
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← h.tables]; simp only [St.tables, t .CR3 rfl, t .has_page1gb rfl]; rfl
  all_goals first | rw [t _ rfl] | skip
  all_goals first | exact p.ept | exact p.a20 | exact p.vmx | exact p.paging | exact p.long | exact p.nx | exact p.four | exact p.pcid | exact p.mode | exact p.free | exact h.known | exact h.quiet
theorem Leads.set {a : PTAccess} {x q : BitVec 64} (h : Leads m s a x q) (r : Register) (y : RegisterType r) (f : r ≠ .CR0 ∧ r ≠ .cur_cpl) : Leads m (s.set r y) a x q := by
  obtain ⟨r', d, e, al, dd⟩ := h
  refine ⟨r', d, e, ?_, dd⟩
  cases a <;> simpa [allowed, f.1, f.2] using al
/-- a number on the stack: at `x + n`, in the page tables, for 8 bytes; `v` is there -/
structure Slot (m : Tables) (s : St) (x : BitVec 64) (v : BitVec 64) : Prop where
  low : canon x
  high : canon (x + 7#64)
  al : x.toNat % 8 = 0
  there : ∃ q, (Leads m s .PT_Read x q) ∧ (s.get q 8 = v)
theorem get_bit (s : St) (n : Nat) : ∀ (a : BitVec 64) (i : Nat), (s.get a n).getLsbD i = (decide (i < 8 * n) && (s.mem (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n with
  | zero => intro a i; simp [St.get]
  | succ n ih =>
    intro a i
    simp only [St.get, BitVec.getLsbD_cast, BitVec.getLsbD_append, ih]
    by_cases h : i < 8
    · have e : i / 8 = 0 := by omega
      have f : i % 8 = i := by omega
      have g : i < 8 * (n + 1) := by omega
      simp [h, e, f, g]
    · have e : a + 1 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show i / 8 = 1 + (i - 8) / 8 by omega, BitVec.ofNat_add]; rfl
      have f : (i - 8) % 8 = i % 8 := by omega
      have g : (i - 8 < 8 * n) = (i < 8 * (n + 1)) := by simp; omega
      simp only [h, e, f, g, decide_false, Bool.false_eq_true, if_false]
theorem get_low (s : St) (q : BitVec 64) : s.get q 2 = (s.get q 8).setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a : i < 16 := hi
  have b : i < 64 := by omega
  rw [BitVec.getLsbD_setWidth, get_bit, get_bit]; simp [a, b]
theorem ze (x : BitVec 64) : zero_extend (m := 64) x = x := by simp [zero_extend, Sail.BitVec.zeroExtend]
theorem ad (x : BitVec 64) (i : Int) : BitVec.addInt x i = x + BitVec.ofInt 64 i := rfl
theorem long : (ProcessorMode.LongMode == ProcessorMode.LongMode) = true := rfl
theorem canon_one (x : BitVec 64) (al : x.toNat % 8 = 0) (h : canon x) : canon (x + 1#64) := by
  have e : Sail.BitVec.extractLsb (x + 1#64) 63 47 = Sail.BitVec.extractLsb x 63 47 := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
    omega
  unfold canon; rw [e]; exact h
theorem Slot.same {t : St} {x v : BitVec 64} (h : Slot m s x v) (e : t.mem = s.mem) (a : ∀ q, Leads m s .PT_Read x q → Leads m t .PT_Read x q) : Slot m t x v := by
  obtain ⟨q, g, r⟩ := h.there
  refine ⟨h.low, h.high, h.al, q, a q g, ?_⟩
  rw [← r]; have n (n : Nat) : ∀ b, t.get b n = s.get b n := by
    induction n with
    | zero => intro b; rfl
    | succ n ih => intro b; simp only [St.get, ih, e]
  exact n _ _
theorem Slot.set {x v : BitVec 64} (h : Slot m s x v) (r : Register) (y : RegisterType r) (f : r ≠ .CR0 ∧ r ≠ .cur_cpl) : Slot m (s.set r y) x v := h.same rfl fun _ g => g.set r y f
theorem slot8 (h : Sit m s) (x v : BitVec 64) (l : Slot m s x v) (Q : BitVec 64 → St → Prop) (E) (k : ∀ c, Known m c → Q v (s.set .ptc c)) :
    Runs (stack_linear x 8) (fun a t => Runs (read_mem_data a) Q E t) E s := by
  obtain ⟨q, g, e⟩ := l.there
  rw [linear_eq x s h.plain _ _ 8 l.low l.high]
  exact load8 s h q g l.al Q E (by rw [e]; exact k)
theorem slot2 (h : Sit m s) (x v : BitVec 64) (l : Slot m s x v) (Q : BitVec 16 → St → Prop) (E) (k : ∀ c, Known m c → Q (v.setWidth 16) (s.set .ptc c)) :
    Runs (stack_linear x 2) (fun a t => Runs (read_mem_data a) Q E t) E s := by
  obtain ⟨q, g, e⟩ := l.there
  rw [linear_eq x s h.plain _ _ 2 l.low (canon_one x l.al l.low)]
  exact load2 s h q g l.al Q E (by rw [get_low, e]; exact k)
theorem low_word (v : BitVec 64) : Sail.BitVec.extractLsb v 15 0 = v.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.extractLsb]
theorem far (h : Sit m s) (ip cs : BitVec 64) (h0 : Slot m s (gpr s 4) ip) (h1 : Slot m s (gpr s 4 + 8#64) cs) (Q : BitVec 64 × BitVec 16 → St → Prop) (E)
    (k : ∀ c, Known m c → Q (ip, cs.setWidth 16) ((s.set .ptc c).gpr 4 (gpr s 4 + 16#64))) : Runs (pop_far_pointer 64) Q E s := by
  have f (c) : gpr (s.set .ptc c) 4 = gpr s 4 := by simp [gpr]
  simp only [pop_far_pointer, stack_addr_size]
  simp [bind', ite', h.plain.mode, read_gpr, long, ze]
  change (if _ then Runs (stack_linear (gpr s 4 + 8#64) 2) _ E s else Runs (stack_linear (gpr s 4 + 8#64) 8) _ E s)
  split
  · refine slot2 h _ _ h1 _ _ fun c kc => ?_
    refine slot8 (h.cache c kc) _ _ (h0.set _ _ (by decide)) _ _ fun c' kc' => ?_
    simp only [St.set_set]
    simp [write_gpr, bind']
    have := k c' kc'; simp [St.gpr] at this; exact this
  · refine slot8 h _ _ h1 _ _ fun c kc => ?_
    refine slot8 (h.cache c kc) _ _ (h0.set _ _ (by decide)) _ _ fun c' kc' => ?_
    simp only [St.set_set]
    simp [write_gpr, bind', low_word]
    have := k c' kc'; simp [St.gpr] at this; exact this
theorem gpr_set (s : St) (x : BitVec 64) : gpr (s.gpr 4 x) 4 = x := by simp [gpr, St.gpr, vectorUpdate]
theorem gpr_gpr (s : St) (x y : BitVec 64) : (s.gpr 4 x).gpr 4 y = s.gpr 4 y := by
  simp only [St.gpr, St.set_set, same]; congr 1
  simp only [vectorUpdate]; apply Vector.ext; intro i hi
  by_cases h : 4 = i <;> simp [Vector.getElem_setIfInBounds, h]
/-- **the five numbers**: what `iretq` takes from the stack, in the order of the model: flags, rip, cs; then rsp, ss -/
theorem three (h : Sit m s) (ip cs fl : BitVec 64) (h0 : Slot m s (gpr s 4) ip) (h1 : Slot m s (gpr s 4 + 8#64) cs) (h2 : Slot m s (gpr s 4 + 16#64) fl) (Q : BitVec 64 × BitVec 16 × BitVec 64 → St → Prop) (E)
    (k : ∀ c, Known m c → Q (ip, cs.setWidth 16, fl) ((s.set .ptc c).gpr 4 (gpr s 4 + 24#64))) : Runs (pop_iret_frame 64) Q E s := by
  simp only [pop_iret_frame, stack_addr_size]
  simp [bind', ite', h.plain.mode, read_gpr, long, ze]
  refine slot8 h (gpr s 4 + 16#64) fl h2 _ _ fun c kc => ?_
  refine far (h.cache c kc) ip cs (by simpa [gpr] using h0.set .ptc c (by decide)) (by simpa [gpr] using h1.set .ptc c (by decide)) _ _ fun c' kc' => ?_
  simp [write_gpr, bind']
  have := k c' kc'; rw [← gpr_gpr _ (gpr s 4 + 16#64)] at this
  have e : gpr (s.set .ptc c) 4 = gpr s 4 := by simp [gpr]
  have e' : (((s.set .ptc c').gpr 4 (gpr s 4 + 16#64)).regs .GPR)[RSP]! = gpr s 4 + 16#64 := gpr_set _ _
  rw [St.set_set, e, e', ad, BitVec.add_assoc]; exact this
/-- a line of the table of segments: `d` is there, and the processor has marked it as used already -/
structure Line (m : Tables) (s : St) (sel : BitVec 16) (d : BitVec 64) : Prop where
  global : BitVec.access sel 2 = 0#1
  inside : (sel &&& 0xFFF8#16).toNat + 7 ≤ (s.regs .GDTR_limit).toNat
  al : (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat % 8 = 0
  there : ∃ q, (Leads m s .PT_Implicit (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64) q) ∧ (s.get q 8 = d)
def descOf (d : BitVec 64) : SegDescCache := parse_seg_descriptor (Sail.BitVec.extractLsb d 31 0) (Sail.BitVec.extractLsb d 63 32)
theorem descriptor (h : Sit m s) (sel : BitVec 16) (d : BitVec 64) (l : Line m s sel d) (Q : SegDescCache → St → Prop) (E) (k : ∀ c, Known m c → Q (descOf d) (s.set .ptc c)) : Runs (read_descriptor sel) Q E s := by
  obtain ⟨q, g, e⟩ := l.there
  simp [read_descriptor, descriptor_in_bounds, descriptor_bytes_in_bounds, bind', ite', l.global, descriptor_address]
  have i : BitVec.toNatInt (sel &&& 65528#16) + 8 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit)) := by
    have := l.inside; have := (s.regs .GDTR_limit).isLt
    simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend] at *; omega
  rw [ite_eq_left i]
  exact loadOwn s h q g l.al _ E (by rw [e]; exact k)
/-- the segment register `i` may stay as it is on the way to ring `r`: it names a line, and this line is open to that ring -/
def Stays (s : St) (r i : Nat) : Prop := (Sail.BitVec.extractLsb (s.regs .SegReg)[i]! 15 2 ≠ 0#14) ∧ (r ≤ (s.regs .SegCache)[i]!.seg_dpl)
instance : LawfulBEq ProcessorMode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl
instance : LawfulBEq Vendor where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl
/-- a loop that does nothing in each round -/
theorem idle (f : Int → Unit → SailM (ForInStep Unit)) (b : Int) (n : Nat) : ∀ (i : Int), (∀ j, i ≤ j → j < i + n → ∀ (Q : ForInStep Unit → St → Prop) (E), Q (.yield ()) s → Runs (f j ()) Q E s) →
    ∀ (Q : Unit → St → Prop) (E), Q () s → Runs (round b f n i ()) Q E s := by
  induction n with
  | zero => intro i _ Q E q; exact q
  | succ n ih =>
    intro i h Q E q
    rw [round, bind']
    exact h i (by omega) (by omega) _ _ (ih (i + 1) (fun j a b => h j (by omega) (by omega)) Q E q)
theorem outer (s : St) (rpl : Nat) (Q : Unit → St → Prop) (E) (h : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Stays s rpl i) (k : Q () s) : Runs (clear_outer_data_segments rpl) Q E s := by
  simp only [clear_outer_data_segments, forIn_eq]
  rw [bind']
  refine idle _ _ _ _ (fun j a b Q E q => ?_) _ _ (by simpa using k)
  have b : j < 6 := by simpa using b
  by_cases c : j = 1 ∨ j = 2
  · rcases c with rfl | rfl <;> simpa [CS, SS] using q
  · have l : j = ((j.toNat : Nat) : Int) := by omega
    have g := h j.toNat (by omega)
    generalize j.toNat = i at *; subst l
    have g1 : ¬ Sail.BitVec.extractLsb (s.regs .SegReg)[i]! 15 2 = 0#14 := g.1
    have g2 : ¬ ((s.regs .SegCache)[(i : Int)]!.seg_dpl < rpl) := Nat.not_lt.2 g.2
    have g3 : ¬ i = 1 ∧ ¬ i = 2 := by omega
    have g4 : ¬ ((i : Int) = 1) ∧ ¬ ((i : Int) = 2) := by omega
    simp [bind', ite', read_segreg, CS, SS, zeros, g1, g2, g3, g4]
    exact q
/-- what `iretq` to ring 3 asks of the two lines: 64-bit code and a stack, both of ring 3 and marked as used -/
structure Code (d : BitVec 64) : Prop where
  kind : (descOf d).seg_s = 1#1 ∧ BitVec.access (descOf d).seg_type 3 = 1#1 ∧ BitVec.access (descOf d).seg_type 0 = 1#1
  /-- of ring 3, or one that may run in the ring of the caller -/
  ring : (BitVec.access (descOf d).seg_type 2 = 0#1 ∧ (descOf d).seg_dpl = 3) ∨ (BitVec.access (descOf d).seg_type 2 = 1#1 ∧ (descOf d).seg_dpl ≤ 3)
  long : (descOf d).seg_l = 1#1 ∧ (descOf d).seg_db = 0#1
  there : (descOf d).seg_present = 1#1
structure Stack (d : BitVec 64) : Prop where
  kind : (descOf d).seg_s = 1#1 ∧ BitVec.access (descOf d).seg_type 3 = 0#1 ∧ BitVec.access (descOf d).seg_type 1 = 1#1 ∧ BitVec.access (descOf d).seg_type 0 = 1#1
  ring : (descOf d).seg_dpl = 3
  there : (descOf d).seg_present = 1#1
/-- one of our two lines can be used as it is: the processor writes nothing into the table -/
theorem used (sel : BitVec 16) (d : SegDescCache) (Q : SegDescCache → St → Prop) (E) (a : BitVec.access d.seg_type 0 = 1#1) : Runs (access_segment_descriptor sel d) Q E s ↔ Q d s := by
  simp [access_segment_descriptor, a]
theorem check_cs (h : Sit m s) (cs : BitVec 16) (c : BitVec 64) (l : Line m s cs c) (k : Code c) (n : Sail.BitVec.extractLsb cs 15 2 ≠ 0#14) (r : Sail.BitVec.extractLsb cs 1 0 = 3#2) (cpl : s.regs .cur_cpl ≤ 3)
    (Q : SegDescCache → St → Prop) (E) (q : ∀ p, Known m p → Q (descOf c) (s.set .ptc p)) : Runs (validate_return_cs cs) Q E s := by
  simp [validate_return_cs, bind', ite', n, zeros]
  refine descriptor h cs c l _ _ fun p kp => ?_
  have cpl' : ¬ (3 < s.regs .cur_cpl) := Nat.not_lt.2 cpl
  rcases k.ring with ⟨k2, k3⟩ | ⟨k2, k3⟩
  · simp [k.kind, k2, k3, k.long, k.there, r, BitVec.toNatInt, cpl']
    exact q p kp
  · have k4 : ¬ (3 < (descOf c).seg_dpl) := by omega
    simp [k.kind, k2, k4, k.long, k.there, r, BitVec.toNatInt, cpl']
    exact q p kp
theorem check_ss (h : Sit m s) (ss : BitVec 16) (d : BitVec 64) (l : Line m s ss d) (k : Stack d) (n : Sail.BitVec.extractLsb ss 15 2 ≠ 0#14) (r : Sail.BitVec.extractLsb ss 1 0 = 3#2) (b : BitVec 1)
    (Q : SegDescCache → St → Prop) (E) (q : ∀ p, Known m p → Q (descOf d) (s.set .ptc p)) : Runs (return_stack_descriptor ss 3 b) Q E s := by
  simp [return_stack_descriptor, validate_return_ss, bind', ite', n, zeros]
  refine descriptor h ss d l _ _ fun p kp => ?_
  simp [k.kind, k.ring, k.there, r, BitVec.toNatInt]
  exact q p kp
theorem target (h : Sit m s) (c ip : BitVec 64) (k : Code c) (ci : canon ip) (Q : BitVec 64 → St → Prop) (E) : Runs (return_code_target (descOf c) ip) Q E s ↔ Q ip s := by
  have e : ip &&& (sign_extend (m := 64) (1#1 : BitVec 1) ||| 0xFFFFFFFF#64) = ip := by
    have : (sign_extend (m := 64) (1#1 : BitVec 1) ||| 0xFFFFFFFF#64) = BitVec.allOnes 64 := by decide
    rw [this, BitVec.and_allOnes]
  simp [return_code_target, bind', ite', h.plain.long, k.long, e, canon_eq _ _ h.plain, ci]
theorem mode_same (s : St) (Q : Unit → St → Prop) (E) : Runs (set_mode .LongMode) Q E s ↔ Q () (s.set .cur_mode .LongMode) := by
  simp [set_mode, bind']
theorem vu_ne {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (i j : Nat) (x : α) (h : j ≠ i) : (vectorUpdate v j x)[i]! = v[i]! := by
  by_cases a : i < n <;> simp [vectorUpdate, getElem!_def, a, h]
theorem vu_eq {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (i : Nat) (x : α) (h : i < n) : (vectorUpdate v i x)[i]! = x := by
  simp [vectorUpdate, h]
/-- the machine after `iretq`, but for the flags and the place where it goes on: in ring 3, with the two segments, on the program's stack -/
def St.gone (s : St) (sp : BitVec 64) (cs ss : BitVec 16) (c d : BitVec 64) : St :=
  ((((s.set .SegReg (vectorUpdate (vectorUpdate (s.regs .SegReg) 1 cs) 2 ss)).set .SegCache (vectorUpdate (vectorUpdate (s.regs .SegCache) 1 (descOf c)) 2 (descOf d))).set .cur_mode .LongMode).set .cur_cpl (3 : Nat)).gpr 4 sp
theorem St.ext' {s t : St} (h : s.mem = t.mem) (r : ∀ q, s.regs q = t.regs q) : s = t := by
  cases s; cases t; simp only [St.mk.injEq]; exact ⟨funext r, h⟩
theorem rest (s : St) (Q : Unit → St → Prop) (E) (sp c d : BitVec 64) (cs ss : BitVec 16) (st : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Stays s 3 i) (q : Q () (s.gone sp cs ss c d)) :
    Runs (set_mode .LongMode) (fun _ t => Runs (write_gpr RSP sp) (fun _ t => Runs (clear_outer_data_segments 3) Q E t) E
      (((t.set .cur_cpl (3 : Nat)).set .SegReg (vectorUpdate (t.regs .SegReg) SS ss)).set .SegCache (vectorUpdate (t.regs .SegCache) SS (descOf d)))) E
      ((s.set .SegReg (vectorUpdate (s.regs .SegReg) CS cs)).set .SegCache (vectorUpdate (s.regs .SegCache) CS (descOf c))) := by
  rw [mode_same]
  simp [write_gpr, bind']
  refine outer _ 3 _ _ (fun i hi => ?_) ?_
  · have g := st i hi
    have a : 1 ≠ i := by omega
    have b : 2 ≠ i := by omega
    simpa only [Stays, other, same, ne_eq, reduceCtorEq, not_false_eq_true, CS, SS, vu_ne _ _ _ _ a, vu_ne _ _ _ _ b] using g
  · have e : ((((((s.set .SegReg (vectorUpdate (s.regs .SegReg) CS cs)).set .SegCache (vectorUpdate (s.regs .SegCache) CS (descOf c))).set .cur_mode .LongMode).set .cur_cpl (3 : Nat)).set .SegReg (vectorUpdate (vectorUpdate (s.regs .SegReg) CS cs) SS ss)).set .SegCache
        (vectorUpdate (vectorUpdate (s.regs .SegCache) CS (descOf c)) SS (descOf d))).set .GPR (vectorUpdate (s.regs .GPR) RSP sp) = s.gone sp cs ss c d := by
      refine St.ext' rfl fun q => ?_
      simp only [St.gone, St.gpr, CS, SS, RSP]
      cases q <;> simp
    rw [e]; exact q
/-- the states on the way: only the cache and the stack pointer have changed -/
def St.on (s : St) (c : List ptc_entry) (y : BitVec 64) : St := (s.set .ptc c).gpr 4 y
theorem on_ptc (s : St) (c c' : List ptc_entry) (y : BitVec 64) : (s.on c y).set .ptc c' = s.on c' y := by
  simp only [St.on, St.gpr]; rw [ptc_in _ _ _ (by decide), St.set_set]; simp
theorem on_gpr (s : St) (c : List ptc_entry) (y y' : BitVec 64) : (s.on c y).gpr 4 y' = s.on c y' := gpr_gpr _ _ _
theorem gpr_on (s : St) (c : List ptc_entry) (y : BitVec 64) : gpr (s.on c y) 4 = y := gpr_set _ _
theorem on_gone (s : St) (c : List ptc_entry) (y sp : BitVec 64) (cs ss : BitVec 16) (e d : BitVec 64) : (s.on c y).gone sp cs ss e d = (s.set .ptc c).gone sp cs ss e d := by
  have g : (s.on c y).gpr 4 sp = (s.set .ptc c).gpr 4 sp := gpr_gpr _ _ _
  refine St.ext' rfl fun q => ?_
  have g' := congrArg (fun t => t.regs .GPR) g
  simp only [St.gpr, same, St.on] at g'
  simp only [St.gone, St.gpr, St.on]
  cases q <;> simp
  simpa using g'
theorem on_other (s : St) (c : List ptc_entry) (y : BitVec 64) (r : Register) (h : r ≠ .ptc ∧ r ≠ .GPR) : (s.on c y).regs r = s.regs r := by
  simp only [St.on, St.gpr]; rw [other _ _ _ (Ne.symm h.2), other _ _ _ (Ne.symm h.1)]
theorem Line.on {sel : BitVec 16} {d : BitVec 64} (l : Line m s sel d) (c : List ptc_entry) (y : BitVec 64) : Line m (s.on c y) sel d := by
  obtain ⟨q, g, e⟩ := l.there
  have b := on_other s c y .GDTR_base (by decide)
  have z := on_other s c y .GDTR_limit (by decide)
  refine ⟨l.global, by rw [z]; exact l.inside, by rw [b]; exact l.al, q, ?_, e⟩
  rw [b]; exact (g.set _ _ (by decide)).set _ _ (by decide)
theorem Slot.on {x v : BitVec 64} (l : Slot m s x v) (c : List ptc_entry) (y : BitVec 64) : Slot m (s.on c y) x v := (l.set _ _ (by decide)).set _ _ (by decide)
theorem Sit.on (h : Sit m s) (c : List ptc_entry) (k : Known m c) (y : BitVec 64) : Sit m (s.on c y) := (h.cache c k).set _ _ rfl
theorem Stays.on {r i : Nat} (h : Stays s r i) (c : List ptc_entry) (y : BitVec 64) : Stays (s.on c y) r i := by
  simp only [Stays]; rw [on_other _ _ _ _ (by decide), on_other _ _ _ _ (by decide)]; exact h
theorem iret (h : Sit m s) (Q : Unit → St → Prop) (E) (zero : s.regs .cur_cpl = 0) (nt : s.regs .NT = 0#1) (ip cs fl sp ss c d : BitVec 64)
    (f0 : Slot m s (gpr s 4) ip) (f1 : Slot m s (gpr s 4 + 8#64) cs) (f2 : Slot m s (gpr s 4 + 16#64) fl) (f3 : Slot m s (gpr s 4 + 24#64) sp) (f4 : Slot m s (gpr s 4 + 32#64) ss)
    (lc : Line m s (cs.setWidth 16) c) (ld : Line m s (ss.setWidth 16) d) (kc : Code c) (kd : Stack d)
    (rc : (Sail.BitVec.extractLsb (cs.setWidth 16) 1 0) = 3#2) (rd : (Sail.BitVec.extractLsb (ss.setWidth 16) 1 0) = 3#2)
    (nc : (Sail.BitVec.extractLsb (cs.setWidth 16) 15 2) ≠ 0#14) (nd : (Sail.BitVec.extractLsb (ss.setWidth 16) 15 2) ≠ 0#14) (ci : canon ip) (st : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Stays s 3 i)
    (q : ∀ p, Known m p → Runs (restore_iret_flags 64 fl 0 true) (fun _ t => Q () (t.set .next_rip (some ip))) E ((s.set .ptc p).gone sp (cs.setWidth 16) (ss.setWidth 16) c d)) : Runs (exec_iret 64) Q E s := by
  simp only [exec_iret]
  simp [bind', ite', h.plain.mode, nt]
  refine three h ip cs fl f0 f1 f2 _ _ fun c1 kc1 => ?_
  rw [show (s.set .ptc c1).gpr 4 (gpr s 4 + 24#64) = s.on c1 (gpr s 4 + 24#64) from rfl]
  have o := on_other s c1 (gpr s 4 + 24#64)
  simp [o, h.plain.mode, h.plain.long, zero, rc]
  have three : (BitVec.toNatInt 3#2).toNat = 3 := rfl
  have pos : (0 : Int) < BitVec.toNatInt 3#2 := by decide
  have a1 : Slot m (s.on c1 (gpr s 4 + 24#64)) (gpr (s.on c1 (gpr s 4 + 24#64)) 4) sp := by rw [gpr_on]; exact f3.on _ _
  have a2 : Slot m (s.on c1 (gpr s 4 + 24#64)) (gpr (s.on c1 (gpr s 4 + 24#64)) 4 + 8#64) ss := by rw [gpr_on, BitVec.add_assoc]; exact f4.on _ _
  have cp (c y) : (s.on c y).regs .cur_cpl ≤ 3 := by rw [on_other _ _ _ _ (by decide), zero]; decide
  have lm (c' y) : BitVec.access ((s.on c' y).regs .EFER) 10 &&& (descOf c).seg_l = 1#1 := by rw [on_other _ _ _ _ (by decide), h.plain.long, kc.long.1]; rfl
  by_cases v : s.regs .vendor = .Vendor_AMD
  · have vq : ((s.on c1 (gpr s 4 + 24#64)).regs .vendor == Vendor.Vendor_AMD) = true := by rw [o _ (by decide), v]; rfl
    rw [ite_eq_left vq]
    refine far (h.on _ kc1 _) sp ss a1 a2 _ _ fun c2 k2 => ?_
    rw [on_ptc, on_gpr]
    refine check_cs (h.on _ k2 _) _ c (lc.on _ _) kc nc rc (cp _ _) _ _ fun c3 k3 => ?_
    rw [on_ptc, three]
    refine check_ss (h.on _ k3 _) _ d (ld.on _ _) kd nd rd _ _ _ fun c4 k4 => ?_
    rw [on_ptc, target (h.on _ k4 _) c ip kc ci, used _ _ _ _ kc.kind.2.2]
    simp [zeros, nd, pos]
    rw [used _ _ _ _ kd.kind.2.2.2, ite_eq_left (lm _ _)]
    exact rest (s.on c4 _) _ E sp c d _ _ (fun i hi => (st i hi).on _ _) (by rw [on_gone]; exact q c4 k4)
  · have vq : ¬ ((s.on c1 (gpr s 4 + 24#64)).regs .vendor == Vendor.Vendor_AMD) = true := by rw [o _ (by decide)]; simpa using v
    rw [ite_eq_right vq]
    refine check_cs (h.on _ kc1 _) _ c (lc.on _ _) kc nc rc (cp _ _) _ _ fun c2 k2 => ?_
    rw [on_ptc]
    refine far (h.on _ k2 _) sp ss (by rw [gpr_on]; exact f3.on _ _) (by rw [gpr_on, BitVec.add_assoc]; exact f4.on _ _) _ _ fun c3 k3 => ?_
    rw [on_ptc, on_gpr, three]
    refine check_ss (h.on _ k3 _) _ d (ld.on _ _) kd nd rd _ _ _ fun c4 k4 => ?_
    rw [on_ptc, target (h.on _ k4 _) c ip kc ci, used _ _ _ _ kc.kind.2.2]
    simp [zeros, nd, pos]
    rw [used _ _ _ _ kd.kind.2.2.2, ite_eq_left (lm _ _)]
    exact rest (s.on c4 _) _ E sp c d _ _ (fun i hi => (st i hi).on _ _) (by rw [on_gone]; exact q c4 k4)
/-- the flags as the model keeps them, one register for each, from the number `x` -/
def St.flags (s : St) (x : BitVec 64) : St :=
  (((((((((((((((s.set .CF (x.access 0)).set .PF (x.access 2)).set .AF (x.access 4)).set .ZF (x.access 6)).set .SF (x.access 7)).set .TF (x.access 8)).set .IF_flag (x.access 9)).set .DF (x.access 10)).set .OF (x.access 11)).set .IOPL (Sail.BitVec.extractLsb x 13 12)).set .NT (x.access 14)).set .AC_flag (x.access 18)).set .ID (x.access 21)).set .RF (x.access 16)).set .VIF (x.access 19)).set .VIP (x.access 20)
theorem flags_eq (s : St) (x : BitVec 64) (Q : Unit → St → Prop) (E) : Runs (restore_iret_flags 64 x 0 true) Q E s ↔ Q () (s.flags x) := by
  have n : ¬ ((0 : Int) > BitVec.toNatInt (s.regs .IOPL)) := Int.not_lt.2 (Int.natCast_nonneg _)
  simp only [restore_iret_flags, write_rflags]
  simp [bind', St.flags]
/-- **`iretq` from ring 0 to ring 3, in the model, on an Intel or AMD processor.** If the situation is ours (`Sit`), the five numbers lie on the stack, the two lines of the table are ours and `ds`, `es`, `fs`, `gs` name lines open to ring 3,
then it goes, whatever the cache of old page entries holds; no fault comes, and the machine is then `gone` with the new flags and the place `ip`: memory is the same, and so is every register that is not named there, but for that cache -/
theorem iret_goes (h : Sit m s) (zero : s.regs .cur_cpl = 0) (nt : s.regs .NT = 0#1) (ip cs fl sp ss c d : BitVec 64)
    (f0 : Slot m s (gpr s 4) ip) (f1 : Slot m s (gpr s 4 + 8#64) cs) (f2 : Slot m s (gpr s 4 + 16#64) fl) (f3 : Slot m s (gpr s 4 + 24#64) sp) (f4 : Slot m s (gpr s 4 + 32#64) ss)
    (lc : Line m s (cs.setWidth 16) c) (ld : Line m s (ss.setWidth 16) d) (kc : Code c) (kd : Stack d)
    (rc : (Sail.BitVec.extractLsb (cs.setWidth 16) 1 0) = 3#2) (rd : (Sail.BitVec.extractLsb (ss.setWidth 16) 1 0) = 3#2)
    (nc : (Sail.BitVec.extractLsb (cs.setWidth 16) 15 2) ≠ 0#14) (nd : (Sail.BitVec.extractLsb (ss.setWidth 16) 15 2) ≠ 0#14) (ci : canon ip)
    (st : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Stays s 3 i) :
    Runs (exec_iret 64) (fun _ t => ∃ p, (Known m p) ∧ (t = ((((s.set .ptc p).gone sp (cs.setWidth 16) (ss.setWidth 16) c d).flags fl).set .next_rip (some ip)))) (fun _ _ => False) s :=
  iret h _ _ zero nt ip cs fl sp ss c d f0 f1 f2 f3 f4 lc ld kc kd rc rd nc nd ci st fun p kp => by
    rw [flags_eq]; exact ⟨p, kp, rfl⟩
end Runs
