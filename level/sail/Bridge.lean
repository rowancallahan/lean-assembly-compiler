-- SPDX-License-Identifier: GPL-2.0-only
import Pages
/-! # `iretq` in Level.lean and in the model: the same step -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type}
/-- what the program sees of its flags, as the model itself puts them together -/
def FlagsAre (t : St) (f : Nat) : Prop := Runs (read_rflags ()) (fun x u => (x.toNat = f) ∧ (u = t)) (fun _ _ => False) t
def SegIs (t : St) (i : Nat) (g : Level.Seg) : Prop := (g.sel = (t.regs .SegReg)[i]!.toNat) ∧ (g.base = (t.regs .SegCache)[i]!.seg_base.toNat) ∧ (g.ring = (t.regs .SegCache)[i]!.seg_dpl)
/-- **the state `l` of Level.lean is the state `t` of the model**, which goes on at `ip` -/
structure Shows (t : St) (ip : BitVec 64) (l : Level.State U) : Prop where
  rip : l.at'.rip = ip.toNat
  cs : l.at'.cs = (t.regs .SegReg)[1]!.toNat
  ss : l.at'.ss = (t.regs .SegReg)[2]!.toNat
  rsp : l.at'.rsp = (gpr t 4).toNat
  flags : FlagsAre t l.at'.flags
  ring : t.regs .cur_cpl = l.at'.cs % 4
  mem : Same t.mem l.mem
  cr0 : l.rights.cr0 = (t.regs .CR0).toNat
  cr3 : l.rights.cr3 = (t.regs .CR3).toNat
  cr4 : l.rights.cr4 = (t.regs .CR4).toNat
  efer : l.rights.efer = (t.regs .EFER).toNat
  gdt : (l.rights.gdt = (t.regs .GDTR_base).toNat) ∧ (l.rights.gdtLast = (t.regs .GDTR_limit).toNat)
  idt : (l.rights.idt = (t.regs .IDTR_base).toNat) ∧ (l.rights.idtLast = (t.regs .IDTR_limit).toNat)
  tss : (l.rights.tss = (t.regs .TR_base).toNat) ∧ (l.rights.tssLast = (t.regs .TR_limit).toNat)
  dr7 : l.rights.dr7 = (t.regs .DR7).toNat
  ds : SegIs t 3 l.segs.ds
  es : SegIs t 0 l.segs.es
  fs : SegIs t 4 l.segs.fs
  gs : SegIs t 5 l.segs.gs
theorem walk_near {n : Level.Mem} {a i : Nat} (al : a % 8 = 0) (hi : i < 8) : ∀ (l t : Nat) (p g : Level.Page), Level.walk n l t a p = some g → Level.walk n l t (a + i) p = some { g with place := g.place + i } := by
  intro l
  induction l with
  | zero => intro t p g h; simp [Level.walk] at h
  | succ l ih =>
    intro t p g h
    have e : Level.bits (12 + 9 * l) 9 (a + i) = Level.bits (12 + 9 * l) 9 a := by
      have : 2 ^ (12 + 9 * l) = 8 * 2 ^ (9 + 9 * l) := by rw [show 12 + 9 * l = 3 + (9 + 9 * l) by omega, Nat.pow_add]
      simp only [Level.bits, this, ← Nat.div_div_eq_div_mul]; rw [show (a + i) / 8 = a / 8 by omega]
    have f : (a + i) % 2 ^ (12 + 9 * l) = a % 2 ^ (12 + 9 * l) + i := by
      have : 2 ^ (12 + 9 * l) = 8 * 2 ^ (9 + 9 * l) := by rw [show 12 + 9 * l = 3 + (9 + 9 * l) by omega, Nat.pow_add]
      rw [this, Nat.mod_mul, Nat.mod_mul, show (a + i) / 8 = a / 8 by omega]; omega
    simp only [Level.walk, e, f] at h ⊢
    split at h
    · cases h
    · rename_i z; rw [ite_eq_right z]
      split at h
      · rename_i y; rw [ite_eq_left y]; cases h; simp [Nat.add_assoc]
      · rename_i y; rw [ite_eq_right y]; exact ih _ _ _ h
theorem canonical_near {a i : Nat} (al : a % 8 = 0) (hi : i < 8) : Level.canonical (a + i) = Level.canonical a := by
  simp only [Level.canonical]; congr 1; simp only [eq_iff_iff]; omega
theorem canon_iff (x : BitVec 64) : canon x ↔ Level.canonical x.toNat = true := by
  have := x.isLt
  have e : (Sail.BitVec.extractLsb x 63 47).toNat = x.toNat / 2 ^ 47 := by simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]; omega
  have a : (Sail.BitVec.extractLsb x 63 47 = 0#17) ↔ x.toNat / 2 ^ 47 = 0 := by rw [← e, ← BitVec.toNat_inj]; rfl
  have b : (Sail.BitVec.extractLsb x 63 47 = BitVec.allOnes 17) ↔ x.toNat / 2 ^ 47 = 2 ^ 17 - 1 := by rw [← e, ← BitVec.toNat_inj]; rfl
  simp only [canon, a, b, Level.canonical, decide_eq_true_eq]; omega
/-- a number of 8 bytes, at a multiple of 8: Level.lean reads it where the model does -/
theorem number_at {t : St} {ip : BitVec 64} {l : Level.State U} (h : Shows t ip l) (big : t.regs .has_page1gb = true) {phys tlo thi : Nat} {free : Nat → Nat → Bool} (hp : phys ≤ 39)
    (c : Level.closed phys tlo thi free l.mem 4 (Level.bits 12 40 l.rights.cr3 * 4096) ⟨0, true, true, true⟩ = true) (x : BitVec 64) (al : x.toNat % 8 = 0) (th : l.there x.toNat 8 = true) :
    (canon x) ∧ ∃ q r d, (Ends t.tables x 3 t.tables.first all_rights q r d) ∧ ((t.get q 8).toNat = l.read x.toNat) := by
  have t0 : (Level.translate l.mem l.rights.cr3 (x.toNat + 0)).isSome = true := by
    have := List.all_eq_true.1 th 0 (by simp); exact this
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 t0
  rw [Nat.add_zero] at hg
  simp only [Level.translate] at hg
  split at hg
  · rename_i k
    have f : t.tables.first.toNat = Level.bits 12 40 l.rights.cr3 * 4096 := by rw [h.cr3]; exact field _
    rw [← f] at hg c
    obtain ⟨q, r, d, e, eq, lt, _⟩ := walk_ends h.mem big hp x 3 (by omega) t.tables.first all_rights _ g (by rw [f]; have := bits_lt 12 40 l.rights.cr3; omega) (fun _ => by decide) c hg
    refine ⟨(canon_iff x).2 k, q, r, d, e, ?_⟩
    rw [word_eq h.mem q (by omega)]
    have n (i : Nat) (hi : i < 8) : l.mem (q.toNat + i) = ((Level.translate l.mem l.rights.cr3 (x.toNat + i)).map fun p => l.mem p.place).getD 0 := by
      simp only [Level.translate, canonical_near al hi, k, ite_true]
      rw [← f, walk_near al hi 4 _ _ _ hg]; simp [eq]
    simp only [Level.State.read, Level.word, List.range, List.range.loop, List.foldr]
    rw [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7] <;> first | rfl | omega
  · cases hg
theorem sub_bit {w : Nat} (x : BitVec w) (hi lo i : Nat) (h : i < hi - lo + 1) (k : lo + i < w) : (BitVec.access (Sail.BitVec.extractLsb x hi lo) i = 1#1) = (BitVec.access x (lo + i) = 1#1) := by
  rw [access_eq _ _ h, access_eq _ _ k, bit_eq, bit_eq]
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb]
  simp [h]
theorem not_one (x : BitVec 1) : (x = 0#1) ↔ ¬ (x = 1#1) := by rcases one x with rfl | rfl <;> decide
/-- a line of the table, read by both -/
theorem line_bits (d : BitVec 64) : ((descOf d).seg_s = 1#1 ↔ Level.bit 44 d.toNat = true) ∧ (∀ i, i < 4 → (BitVec.access (descOf d).seg_type i = 1#1 ↔ Level.bit (40 + i) d.toNat = true)) ∧ ((descOf d).seg_dpl = Level.ringOf d.toNat) ∧
    ((descOf d).seg_present = 1#1 ↔ Level.bit 47 d.toNat = true) ∧ ((descOf d).seg_l = 1#1 ↔ Level.bit 53 d.toNat = true) ∧ ((descOf d).seg_db = 1#1 ↔ Level.bit 54 d.toNat = true) := by
  refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [descOf, parse_seg_descriptor]; rw [sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega)]
  · simp only [descOf, parse_seg_descriptor]; rw [sub_bit _ _ _ _ (by omega) (by omega), sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega), show 32 + (8 + i) = 40 + i by omega]
  · simp [descOf, parse_seg_descriptor, Level.ringOf, Level.bits, Sail.BitVec.extractLsb, BitVec.toNatInt, Nat.shiftRight_eq_div_pow]; omega
  · simp only [descOf, parse_seg_descriptor]; rw [sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega)]
  · simp only [descOf, parse_seg_descriptor]; rw [sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega)]
  · simp only [descOf, parse_seg_descriptor]; rw [sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega)]
theorem code_of (d : BitVec 64) (h1 : Level.isCode d.toNat = true) (h2 : ¬ (if Level.conforming d.toNat = true then 3 < Level.ringOf d.toNat else Level.ringOf d.toNat ≠ 3)) (h3 : Level.present d.toNat = true) (h4 : Level.long d.toNat = true) (h5 : Level.marked d.toNat = true) : Code d := by
  obtain ⟨a, b, c, e, f, g⟩ := line_bits d
  simp [Level.isCode, Level.present, Level.long, Level.marked] at h1 h3 h4 h5
  refine ⟨⟨a.2 h1.1, (b 3 (by omega)).2 h1.2, (b 0 (by omega)).2 h5⟩, ?_, ⟨f.2 h4.1, ?_⟩, e.2 h3⟩
  · by_cases k : Level.conforming d.toNat = true
    · rw [ite_eq_left k] at h2; exact .inr ⟨(b 2 (by omega)).2 k, by rw [c]; omega⟩
    · rw [ite_eq_right k] at h2; exact .inl ⟨(not_one _).2 (fun z => k ((b 2 (by omega)).1 z)), by rw [c]; omega⟩
  · rw [not_one, g]; simp [h4.2]
theorem stack_of (d : BitVec 64) (h1 : Level.isData d.toNat = true) (h2 : Level.ringOf d.toNat = 3) (h3 : Level.present d.toNat = true) (h5 : Level.marked d.toNat = true) : Stack d := by
  obtain ⟨a, b, c, e, _, _⟩ := line_bits d
  simp [Level.isData, Level.present, Level.marked] at h1 h3 h5
  refine ⟨⟨a.2 h1.1, ?_, (b 1 (by omega)).2 h1.2.2, (b 0 (by omega)).2 h5⟩, by rw [c]; exact h2, e.2 h3⟩
  rw [not_one, b 3 (by omega)]; simp [h1.2.1]
/-- the flags in one number -/
def St.rf (t : St) : BitVec 64 := (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.updateSubrange (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update (BitVec.update 0#64 0 (t.regs .CF)) 1 1#1) 2 (t.regs .PF)) 4 (t.regs .AF)) 6 (t.regs .ZF)) 7 (t.regs .SF)) 8 (t.regs .TF)) 9 (t.regs .IF_flag)) 10 (t.regs .DF)) 11 (t.regs .OF)) 13 12 (t.regs .IOPL)) 14 (t.regs .NT)) 16 (t.regs .RF)) 17 0#1) 18 (t.regs .AC_flag)) 19 (t.regs .VIF)) 20 (t.regs .VIP)) 21 (t.regs .ID))
theorem flags_are (t : St) (f : Nat) (m : t.regs .cur_mode = .LongMode) : FlagsAre t f ↔ t.rf.toNat = f := by
  simp only [FlagsAre, read_rflags, St.rf]
  simp [bind', ite', m, zeros]
theorem upd1 {w : Nat} (x : BitVec w) (n : Nat) (y : BitVec 1) (i : Nat) : (Sail.BitVec.update x n y).getLsbD i = if i < w then (if i = n then y.getLsbD 0 else x.getLsbD i) else false := by
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < w
  · by_cases a : i < n
    · simp [h, a, show i ≠ n by omega]
    · by_cases b : i = n
      · subst b; have : 0 < w := by omega
        simp [h, this]
      · have d : ¬ i - n < 1 := by omega
        simp [h, a, b, d, BitVec.getLsbD_of_ge y (i - n) (by omega)]
  · simp [h, BitVec.getLsbD_of_ge x i (by omega)]
theorem access_bit (x : BitVec 64) (k : Nat) : (BitVec.access x k).getLsbD 0 = x.getLsbD k := by
  have e : x[k]! = x.getLsbD k := by
    by_cases h : k < 64
    · simp [BitVec.getLsbD_eq_getElem, h]
    · rw [BitVec.getLsbD_of_ge x k (by omega), getElem!_neg x k h]; rfl
  rw [Sail.BitVec.access, e]; cases x.getLsbD k <;> rfl
/-- what the model makes of the number `x` from the stack is what Level.lean says -/
theorem flags_loaded (t : St) (x : BitVec 64) : (t.flags x).rf = (x &&& 0x3D7FD5#64) ||| 2#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [St.rf, St.flags, same, other, ne_eq, reduceCtorEq, not_false_eq_true, BitVec.getLsbD_or, BitVec.getLsbD_and]
  simp only [upd, upd1, access_bit, hj, ite_true]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ 22 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h22
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    have c : ∀ j, j < 64 → 22 ≤ j → (0x3D7FD5#64).getLsbD j = false ∧ (2#64).getLsbD j = false ∧ (0#64).getLsbD j = false := by decide
    have n (k : Nat) (hk : k < 22) : (j = k) = False := by simp; omega
    have n' : ¬ (12 ≤ j ∧ j < 12 + (13 - 12 + 1)) := by omega
    simp only [n, n', c j hj h22, Nat.reduceLT, ite_false, Bool.and_false, Bool.or_false]
  all_goals simp [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, -BitVec.getLsbD_eq_getElem]
theorem rf_nt (t : St) : t.rf.getLsbD 14 = (t.regs .NT).getLsbD 0 := by
  simp only [St.rf, upd, upd1]; simp [-BitVec.getLsbD_eq_getElem]
/-- the registers that `iretq` may change, in the model -/
def touched (r : Register) : Bool := match r with
  | .GPR | .SegReg | .SegCache | .cur_cpl | .next_rip | .ptc | .CF | .PF | .AF | .ZF | .SF | .TF | .IF_flag | .DF | .OF | .IOPL | .NT | .AC_flag | .ID | .RF | .VIF | .VIP => true
  | _ => false
/-- what Level.lean asks of the machine for all its theorems (`closed`), and what the model needs besides: no breakpoints, the cache holds only what a walk would find, pages of 1 GiB are known -/
structure Ours (t : St) (l : Level.State U) (phys tlo thi : Nat) (free : Nat → Nat → Bool) : Prop where
  plain : Plain t
  known : Known t.tables (t.regs .ptc)
  quiet : t.regs .DR7 = 0x400#64
  big : t.regs .has_page1gb = true
  few : phys ≤ 39
  closed : Level.closed phys tlo thi free l.mem 4 (Level.bits 12 40 l.rights.cr3 * 4096) ⟨0, true, true, true⟩ = true
variable {t : St} {ip : BitVec 64} {l l' : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
theorem there_part {a n i k : Nat} (h : l.there a n = true) (e : i + k ≤ n) : l.there (a + i) k = true := by
  simp only [Level.State.there, List.all_eq_true, List.mem_range] at h ⊢
  intro j hj; rw [Nat.add_assoc]; exact h (i + j) (by omega)
theorem there_low {a n i : Nat} (h : l.there a n = true) (e : i < n) : a + i < 2 ^ 64 := by
  simp only [Level.State.there, List.all_eq_true, List.mem_range] at h
  have := h i e
  simp only [Level.translate] at this
  split at this
  · rename_i c; simp only [Level.canonical, decide_eq_true_eq] at c; omega
  · cases this
theorem slot_of (h : Shows t ip l) (o : Ours t l phys tlo thi free) (z : t.regs .cur_cpl = 0) (x : BitVec 64) (al : x.toNat % 8 = 0) (th : l.there x.toNat 8 = true) : Slot t.tables t x (BitVec.ofNat 64 (l.read x.toNat)) := by
  obtain ⟨c, q, r, d, e, v⟩ := number_at h o.big o.few o.closed x al th
  have b := there_low th (i := 7) (by omega)
  have a7 : (x + 7#64).toNat = x.toNat + 7 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨c, (canon_iff _).2 (by rw [a7, canonical_near al (by omega)]; exact (canon_iff x).1 c), al, q, ⟨r, d, e, by simp [allowed, z], fun w => by cases w⟩, ?_⟩
  rw [← v]; simp
theorem low_three (sel : BitVec 16) : (sel &&& 0xFFF8#16).toNat = sel.toNat / 8 * 8 := by
  have c : ∀ j, j < 16 → (0xFFF8#16).getLsbD j = decide (3 ≤ j) := by decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  change (sel &&& 0xFFF8#16).getLsbD j = _
  rw [BitVec.getLsbD_and]
  by_cases h : j < 16
  · rw [c j h]; by_cases a : 3 ≤ j
    · simp only [a, decide_true, Bool.and_true, Bool.true_and, show j - 3 + 3 = j by omega]; rfl
    · simp [a]
  · rw [BitVec.getLsbD_of_ge sel j (by omega)]
    have := BitVec.getLsbD_of_ge sel j (by omega)
    by_cases a : 3 ≤ j
    · simp only [a, decide_true, Bool.false_and, Bool.true_and, show j - 3 + 3 = j by omega]; exact this.symm
    · simp [a]
theorem line_of (h : Shows t ip l) (o : Ours t l phys tlo thi free) (sel : BitVec 16) (al : l.rights.gdt % 8 = 0) (n : Level.named l sel.toNat = true) (th : l.there (l.rights.gdt + sel.toNat / 8 * 8) 8 = true) :
    Line t.tables t sel (BitVec.ofNat 64 (Level.line l sel.toNat)) := by
  have m := low_three sel
  simp only [Level.named, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at n
  have b := there_low th (i := 7) (by omega)
  have e : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat = l.rights.gdt + sel.toNat / 8 * 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, m, ← h.gdt.1]; have := sel.isLt; omega
  have a' : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat % 8 = 0 := by rw [e]; omega
  obtain ⟨_, q, r, d, en, v⟩ := number_at h o.big o.few o.closed _ a' (by rw [e]; exact th)
  refine ⟨?_, by rw [m, ← h.gdt.2]; exact n.2, a', q, ⟨r, d, en, rfl, fun w => by cases w⟩, ?_⟩
  · rw [not_one, access_eq _ _ (by omega)]; simpa using n.1
  · rw [Level.line, ← e, ← v]; simp
/-- all that `iretq` in Level.lean has looked at, if it goes to ring 3 -/
structure Passed (l l' : Level.State U) (f : Level.Frame) : Prop where
  ring : l.ring = 0
  nt : Level.bit 14 l.at'.flags = false
  stack : l.there l.at'.rsp 40 = true
  c0 : f.cs / 4 ≠ 0
  c1 : Level.named l f.cs = true
  c2 : l.there (l.rights.gdt + f.cs / 8 * 8) 8 = true
  c3 : Level.isCode (Level.line l f.cs) = true
  c4 : ¬ (if Level.conforming (Level.line l f.cs) = true then 3 < Level.ringOf (Level.line l f.cs) else Level.ringOf (Level.line l f.cs) ≠ 3)
  c5 : Level.long (Level.line l f.cs) = true
  c6 : Level.marked (Level.line l f.cs) = true
  c7 : Level.present (Level.line l f.cs) = true
  s0 : f.ss / 4 ≠ 0
  s1 : Level.named l f.ss = true
  s2 : l.there (l.rights.gdt + f.ss / 8 * 8) 8 = true
  s3 : f.ss % 4 = 3
  s4 : Level.isData (Level.line l f.ss) = true
  s5 : Level.ringOf (Level.line l f.ss) = 3
  s6 : Level.present (Level.line l f.ss) = true
  s7 : Level.marked (Level.line l f.ss) = true
  plain : Level.plain f = true
  fit : l.segs.fit 3 = true
  out : l' = { l with at' := { f with flags := Level.loaded f.flags } }
theorem skip {c : Prop} [Decidable c] {x y : Level.Answer U} (h : (if c then x else y) = .goes l') (n : x ≠ .goes l') : (¬ c) ∧ (y = .goes l') := by
  by_cases k : c
  · rw [ite_eq_left k] at h; exact absurd h n
  · rw [ite_eq_right k] at h; exact ⟨k, h⟩
section
attribute [local irreducible] Level.State.there Level.line Level.named Level.State.read Level.frameAt Level.canonical Level.bits Level.bit Level.isCode Level.isData Level.present Level.long Level.marked Level.conforming Level.ringOf Level.plain Level.loaded Level.Segs.fit Level.about
theorem passed (f : Level.Frame) (hf : f = Level.frameAt l l.at'.rsp) (three : f.cs % 4 = 3) (g : Level.iretq l = .goes l') : Passed l l' f := by
  subst hf
  unfold Level.iretq at g
  extract_lets _ c d new at g
  have tn : new = 3 := three
  clear_value new; subst tn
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
  obtain ⟨a11, g⟩ := skip g (by rw [ite_eq_left rfl]; exact nofun)
  obtain ⟨a12, g⟩ := skip g nofun
  obtain ⟨a13, g⟩ := skip g nofun
  obtain ⟨a14, g⟩ := skip g nofun
  obtain ⟨a15, g⟩ := skip g nofun
  obtain ⟨a16, g⟩ := skip g nofun
  have r0 : l.ring = 0 := Decidable.not_not.1 a1
  simp only [r0] at a16
  simp at a2
  simp at a3
  simp at a5
  simp at a6
  simp at a7
  simp at a9
  simp at a10
  simp at a12
  simp at a13
  simp at a14
  simp at a15
  simp only [show (0 < 3) = True by simp, true_and, not_or] at a16
  simp at a16
  cases g
  exact ⟨r0, a2, a3, a4, a5, a6, a7, a8, a10.1, a10.2, by
      rcases h : Level.present c with _ | _

      · have := a9 h; rw [a10.1] at this; cases this
      · rfl, a11, a12, a13, a14.1, a14.2.1, a14.2.2, a15.1, a15.2, a16.1, a16.2, rfl⟩
end
theorem read_lt (h : Shows t ip l) (o : Ours t l phys tlo thi free) (x : BitVec 64) (al : x.toNat % 8 = 0) (th : l.there x.toNat 8 = true) : l.read x.toNat < 2 ^ 64 := by
  obtain ⟨_, q, _, _, _, v⟩ := number_at h o.big o.few o.closed x al th
  rw [← v]; exact (t.get q 8).isLt
theorem sel_bits (x : BitVec 16) : ((Sail.BitVec.extractLsb x 15 2 = 0#14) ↔ (x.toNat / 4 = 0)) ∧ ((Sail.BitVec.extractLsb x 1 0 = 3#2) ↔ (x.toNat % 4 = 3)) := by
  have := x.isLt
  constructor
  · rw [← BitVec.toNat_inj]; simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]; omega
  · rw [← BitVec.toNat_inj]; simp [Sail.BitVec.extractLsb]
theorem stays_of {g : Level.Seg} {i : Nat} (h : SegIs t i g) (f : g.sel / 4 ≠ 0 ∧ 3 ≤ g.ring) : Stays t 3 i :=
  ⟨fun z => f.1 (by rw [h.1]; exact (sel_bits _).1.1 z), by rw [← h.2.2]; exact f.2⟩
/-- the machine after the step -/
def St.after (t : St) (p : List ptc_entry) (ip sp fl : BitVec 64) (cs ss : BitVec 16) (c d : BitVec 64) : St := ((((t.set .ptc p).gone sp cs ss c d).flags fl).set .next_rip (some ip))
theorem after_other (p : List ptc_entry) (ip sp fl : BitVec 64) (cs ss : BitVec 16) (c d : BitVec 64) (m : t.regs .cur_mode = .LongMode) (r : Register) (h : touched r = false) : (t.after p ip sp fl cs ss c d).regs r = t.regs r := by
  cases r <;> first | (exact absurd h (by decide)) | (simp [St.after, St.flags, St.gone, St.gpr]; done) | (simp [St.after, St.flags, St.gone, St.gpr]; exact m.symm)
theorem line_nat (h : Shows t ip l) (o : Ours t l phys tlo thi free) (sel : BitVec 16) (ag : l.rights.gdt % 8 = 0) (a : l.there (l.rights.gdt + sel.toNat / 8 * 8) 8 = true) : (BitVec.ofNat 64 (Level.line l sel.toNat)).toNat = Level.line l sel.toNat := by
  have b := there_low a (i := 7) (by omega)
  have e : (BitVec.ofNat 64 (l.rights.gdt + sel.toNat / 8 * 8)).toNat = l.rights.gdt + sel.toNat / 8 * 8 := by rw [BitVec.toNat_ofNat]; omega
  have := read_lt h o (BitVec.ofNat 64 (l.rights.gdt + sel.toNat / 8 * 8)) (by rw [e]; omega) (by rw [e]; exact a)
  rw [e] at this; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this
/-- the five numbers on the stack, in the model and in Level.lean -/
theorem five (h : Shows t ip l) (o : Ours t l phys tlo thi free) (cp : t.regs .cur_cpl = 0) (al : l.at'.rsp % 8 = 0) (st : l.there l.at'.rsp 40 = true) : ∃ ip' cs fl sp ss : BitVec 64,
    (Slot t.tables t (gpr t 4) ip') ∧ (Slot t.tables t (gpr t 4 + 8#64) cs) ∧ (Slot t.tables t (gpr t 4 + 16#64) fl) ∧ (Slot t.tables t (gpr t 4 + 24#64) sp) ∧ (Slot t.tables t (gpr t 4 + 32#64) ss) ∧
    (ip'.toNat = (Level.frameAt l l.at'.rsp).rip) ∧ ((cs.setWidth 16).toNat = (Level.frameAt l l.at'.rsp).cs) ∧ (fl.toNat = (Level.frameAt l l.at'.rsp).flags) ∧ (sp.toNat = (Level.frameAt l l.at'.rsp).rsp) ∧ ((ss.setWidth 16).toNat = (Level.frameAt l l.at'.rsp).ss) := by
  have rs := h.rsp
  have lo (i : Nat) (hi : i < 40) := there_low st hi
  -- the five numbers
  have num (k : Nat) (hk : k < 5) : ((gpr t 4 + BitVec.ofNat 64 (8 * k)).toNat = l.at'.rsp + 8 * k) := by
    have := lo (8 * k) (by omega)
    rw [BitVec.toNat_add, ← rs, BitVec.toNat_ofNat]; omega
  have at8 (k : Nat) (hk : k < 5) : (gpr t 4 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [num k hk]; omega
  have th (k : Nat) (hk : k < 5) : l.there (gpr t 4 + BitVec.ofNat 64 (8 * k)).toNat 8 = true := by rw [num k hk]; exact there_part st (by omega)
  have sl (k : Nat) (hk : k < 5) : Slot t.tables t (gpr t 4 + BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 (l.read (l.at'.rsp + 8 * k))) := by
    have := slot_of h o cp _ (at8 k hk) (th k hk); rwa [num k hk] at this
  have lt (k : Nat) (hk : k < 5) : l.read (l.at'.rsp + 8 * k) < 2 ^ 64 := by
    have := read_lt h o _ (at8 k hk) (th k hk); rwa [num k hk] at this
  have val (k : Nat) (hk : k < 5) : (BitVec.ofNat 64 (l.read (l.at'.rsp + 8 * k))).toNat = l.read (l.at'.rsp + 8 * k) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt k hk)
  have f0 := sl 0 (by omega); have f1 := sl 1 (by omega); have f2 := sl 2 (by omega); have f3 := sl 3 (by omega); have f4 := sl 4 (by omega)
  have v0 := val 0 (by omega); have v1 := val 1 (by omega); have v2 := val 2 (by omega); have v3 := val 3 (by omega); have v4 := val 4 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, Nat.reduceMul] at f0 f1 f2 f3 f4 v0 v1 v2 v3 v4
  generalize eip : BitVec.ofNat 64 (l.read l.at'.rsp) = ip' at *
  generalize ecs : BitVec.ofNat 64 (l.read (l.at'.rsp + 8)) = cs at *
  generalize efl : BitVec.ofNat 64 (l.read (l.at'.rsp + 16)) = fl at *
  generalize esp : BitVec.ofNat 64 (l.read (l.at'.rsp + 24)) = sp at *
  generalize ess : BitVec.ofNat 64 (l.read (l.at'.rsp + 32)) = ss at *
  have wc : (cs.setWidth 16).toNat = (Level.frameAt l l.at'.rsp).cs := by rw [BitVec.toNat_setWidth, v1]; rfl
  have ws : (ss.setWidth 16).toNat = (Level.frameAt l l.at'.rsp).ss := by rw [BitVec.toNat_setWidth, v4]; rfl
  have wi : ip'.toNat = (Level.frameAt l l.at'.rsp).rip := v0
  have wf : fl.toNat = (Level.frameAt l l.at'.rsp).flags := v2
  have wp : sp.toNat = (Level.frameAt l l.at'.rsp).rsp := v3
  exact ⟨ip', cs, fl, sp, ss, f0, f1, f2, f3, f4, wi, wc, wf, wp, ws⟩
theorem after_new (t : St) (p : List ptc_entry) (ip sp fl : BitVec 64) (cs ss : BitVec 16) (c d : BitVec 64) : let u := t.after p ip sp fl cs ss c d
    (u.regs .next_rip = some ip) ∧ (gpr u 4 = sp) ∧ ((u.regs .SegReg)[1]! = cs) ∧ ((u.regs .SegReg)[2]! = ss) ∧ (u.regs .cur_cpl = (3 : Nat)) ∧
    (∀ i, (i ≠ 1 ∧ i ≠ 2) → ((u.regs .SegReg)[i]! = (t.regs .SegReg)[i]!) ∧ ((u.regs .SegCache)[i]! = (t.regs .SegCache)[i]!)) ∧ (u.rf = (fl &&& 0x3D7FD5#64) ||| 2#64) ∧ (u.mem = t.mem) := by
  intro u
  have a : u.regs .SegReg = vectorUpdate (vectorUpdate (t.regs .SegReg) 1 cs) 2 ss := by simp [u, St.after, St.flags, St.gone, St.gpr]
  have b : u.regs .SegCache = vectorUpdate (vectorUpdate (t.regs .SegCache) 1 (descOf c)) 2 (descOf d) := by simp [u, St.after, St.flags, St.gone, St.gpr]
  have g : gpr u 4 = sp := by simp [u, St.after, St.flags, St.gone, St.gpr, gpr, vectorUpdate]
  have f : u.rf = (((t.set .ptc p).gone sp cs ss c d).flags fl).rf := by
    simp only [u, St.after, St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨by simp [u, St.after], g, ?_, ?_, by simp [u, St.after, St.flags, St.gone, St.gpr], fun i hi => ⟨?_, ?_⟩, by rw [f]; exact flags_loaded _ _, rfl⟩
  · rw [a, vu_ne _ _ _ _ (by decide), vu_eq _ _ _ (by decide)]
  · rw [a, vu_eq _ _ _ (by decide)]
  · rw [a, vu_ne _ _ _ _ (Ne.symm hi.2), vu_ne _ _ _ _ (Ne.symm hi.1)]
  · rw [b, vu_ne _ _ _ _ (Ne.symm hi.2), vu_ne _ _ _ _ (Ne.symm hi.1)]
/-- **`iretq` from ring 0 to ring 3 is in the model what it is in Level.lean**: if Level.lean says that it goes to `l'`, then it goes in the model, without a fault, to a machine that is `l'`; no other register changes -/
theorem iretq_agrees (h : Shows t ip l) (o : Ours t l phys tlo thi free) (al : l.at'.rsp % 8 = 0) (ag : l.rights.gdt % 8 = 0) (three : (Level.frameAt l l.at'.rsp).cs % 4 = 3) (g : Level.iretq l = .goes l') :
    Runs (exec_iret 64) (fun _ u => ∃ ip', (u.regs .next_rip = some ip') ∧ (Shows u ip' l') ∧ (Ours u l' phys tlo thi free) ∧ (∀ r, touched r = false → u.regs r = t.regs r)) (fun _ _ => False) t := by
  have P := passed _ rfl three g
  have cp : t.regs .cur_cpl = 0 := by rw [h.ring]; exact P.ring
  obtain ⟨ip', cs, fl, sp, ss, f0, f1, f2, f3, f4, wi, wc, wf, wp, ws⟩ := five h o cp al P.stack
  generalize Level.frameAt l l.at'.rsp = f at *
  -- the two lines
  have line_lt := fun sel => line_nat h o sel ag
  have c2 := P.c2; have s2 := P.s2
  rw [← wc] at c2; rw [← ws] at s2
  have lc := line_of h o (cs.setWidth 16) ag (by rw [wc]; exact P.c1) c2
  have ld := line_of h o (ss.setWidth 16) ag (by rw [ws]; exact P.s1) s2
  have ec := line_lt _ c2; have ed := line_lt _ s2
  rw [wc] at lc ec; rw [ws] at ld ed
  have kc : Code (BitVec.ofNat 64 (Level.line l f.cs)) := code_of _ (by rw [ec]; exact P.c3) (by rw [ec]; exact P.c4) (by rw [ec]; exact P.c7) (by rw [ec]; exact P.c5) (by rw [ec]; exact P.c6)
  have kd : Stack (BitVec.ofNat 64 (Level.line l f.ss)) := stack_of _ (by rw [ed]; exact P.s4) (by rw [ed]; exact P.s5) (by rw [ed]; exact P.s6) (by rw [ed]; exact P.s7)
  -- flags and segments before
  have nt : t.regs .NT = 0#1 := by
    have a := (flags_are t _ o.plain.mode).1 h.flags
    have b := P.nt; rw [← a, bit_eq, rf_nt] at b
    rcases one (t.regs .NT) with q | q
    · exact q
    · rw [q] at b; cases b
  have fit := P.fit
  simp only [Level.Segs.fit, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.decide_and] at fit
  have st (i : Nat) (hi : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) : Stays t 3 i := by
    rcases hi with rfl | rfl | rfl | rfl
    · exact stays_of h.es fit.2.1
    · exact stays_of h.ds fit.1
    · exact stays_of h.fs fit.2.2.1
    · exact stays_of h.gs fit.2.2.2
  have pl := P.plain
  simp only [Level.plain, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at pl
  refine mono (iret_goes (m := t.tables) ⟨rfl, o.plain, o.known, o.quiet⟩ cp nt ip' cs fl sp ss _ _ f0 f1 f2 f3 f4 lc ld kc kd ((sel_bits _).2.2 (by rw [wc]; exact three)) ((sel_bits _).2.2 (by rw [ws]; exact P.s3))
    (fun z => P.c0 (by rw [← wc]; exact (sel_bits _).1.1 z)) (fun z => P.s0 (by rw [← ws]; exact (sel_bits _).1.1 z)) ((canon_iff _).2 (by rw [wi]; exact pl.1)) st) (fun _ u hu => ?_) (fun _ _ e => e)
  obtain ⟨p, kp, hu⟩ := hu
  change u = t.after p ip' sp fl (cs.setWidth 16) (ss.setWidth 16) _ _ at hu
  have ot : ∀ r, touched r = false → u.regs r = t.regs r := fun r hr => by rw [hu]; exact after_other _ _ _ _ _ _ _ _ o.plain.mode r hr
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := after_new t p ip' sp fl (cs.setWidth 16) (ss.setWidth 16) (BitVec.ofNat 64 (Level.line l f.cs)) (BitVec.ofNat 64 (Level.line l f.ss))
  rw [← hu] at n1 n2 n3 n4 n5 n6 n7 n8
  have sg {i : Nat} {g : Level.Seg} (hi : i ≠ 1 ∧ i ≠ 2) (q : SegIs t i g) : SegIs u i g := by rw [SegIs, (n6 i hi).1, (n6 i hi).2]; exact q
  have mode : u.regs .cur_mode = .LongMode := by rw [ot _ rfl]; exact o.plain.mode
  have ta : u.tables = t.tables := by
    rw [St.tables, ot .CR3 rfl, ot .has_page1gb rfl, hu]; rfl
  refine ⟨ip', n1, ?_, ?_, ot⟩
  · rw [P.out]
    exact { rip := wi.symm, cs := by rw [n3]; exact wc.symm, ss := by rw [n4]; exact ws.symm, rsp := by rw [n2]; exact wp.symm,
            flags := by
              rw [flags_are _ _ mode, n7, BitVec.toNat_or, BitVec.toNat_and, wf]; rfl
            ring := by rw [n5]; exact three.symm
            mem := by rw [n8]; exact h.mem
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
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mode, ?_⟩, ?_, by rw [ot _ rfl]; exact o.quiet, by rw [ot _ rfl]; exact o.big, o.few, by rw [P.out]; exact o.closed⟩
    case refine_10 => rw [ta, hu]; simpa [St.after, St.flags, St.gone, St.gpr] using kp
    all_goals rw [ot _ rfl]
    all_goals first | exact q.ept | exact q.a20 | exact q.vmx | exact q.paging | exact q.long | exact q.nx | exact q.four | exact q.pcid | exact q.free
end Runs
