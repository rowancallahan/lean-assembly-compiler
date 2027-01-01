-- SPDX-License-Identifier: GPL-2.0-only
import Busy
/-! # `mov` to ds, es, fs, gs: the same step in Level.lean and in the model -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {m : Tables} {s t : St} {l l' : Level.State U} {ip : BitVec 64} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
theorem back4 (x : BitVec (8 * 4)) : from_bytes_le (bitvec_to_vecbytes x) = x := by
  simp only [from_bytes_le, forIn_eq]
  simp [round, Id.run]
  simp only [pure]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h : i < 32 := hi
  simp only [upd]
  repeat' split
  all_goals first | omega | (simp; done) | skip
  all_goals
    refine (congrArg (fun y => BitVec.getLsbD y _) (part x _ ?h)).trans ?_
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem read4 (acc : x86_mem_acc) (a : BitVec 64) (s : St) (Q : BitVec 32 → St → Prop) (E) (h1 : s.regs .ept_active = false) (h2 : s.regs .a20_enabled = true) :
    Runs (phys_read_acc acc a) Q E s ↔ Q (s.get a 4) s := by
  simp [phys_read_acc, a20_mask, bind', h1, h2, mem_read_event]
  rw [sail_read]; simp [back4]; exact iff_of_eq (congrArg (Q · s) (BitVec.setWidth_eq (s.get a 4)))
theorem loadOwn4 {x : BitVec 64} (s : St) (h : Sit m s) (q : BitVec 64) (g : Leads m s .PT_Implicit x q) (al : x.toNat % 4 = 0) (Q : BitVec 32 → St → Prop) (E) (k : ∀ c, Known m c → Q (s.get q 4) (s.set .ptc c)) :
    Runs (read_mem_implicit (n := 32) x) Q E s := by
  obtain ⟨r, d, e, al', dd⟩ := g
  have n : single_event_access x 4 acc_implicit = true := by
    have a : (Sail.BitVec.extractLsb x 11 0).toNat = x.toNat % 4096 := by simp [Sail.BitVec.extractLsb]
    simp only [single_event_access]; split
    · rename_i h
      have k : ((BitVec.toNatInt (Sail.BitVec.extractLsb x 11 0)) + 4 ≤b 4096) = true := decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, a]; omega)
      rw [k] at h; cases h
    · rfl
  simp [read_mem_implicit, read_mem_linear, bind', ite', linear_acc, n]
  refine translate .PT_Implicit s h.tables h.plain _ _ q r d e h.known al' dd fun c hc => ?_
  have p' := h.plain.ptc c
  rw [read4 _ _ _ _ _ p'.ept p'.a20]; exact k c hc
/-- what the load of a data segment needs to see: the line `d`, whose two halves can be read, already marked as used -/
structure SegLine (m : Tables) (s : St) (sel : BitVec 16) (d : BitVec 64) : Prop extends Line m s sel d where
  halves : ∃ q, (Leads m s .PT_Implicit (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64) q) ∧ (Leads m s .PT_Implicit (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 4#64) (q + 4#64)) ∧ (s.get q 8 = d)
  some : Sail.BitVec.extractLsb sel 15 2 ≠ 0#14
  kind : (descOf d).seg_s = 1#1 ∧ (BitVec.access (descOf d).seg_type 3 = 0#1 ∨ BitVec.access (descOf d).seg_type 1 = 1#1)
  ring : (BitVec.access (descOf d).seg_type 3 = 1#1 ∧ BitVec.access (descOf d).seg_type 2 = 1#1) ∨ ((s.regs .cur_cpl ≤ (descOf d).seg_dpl) ∧ (sel.toNat % 4 ≤ (descOf d).seg_dpl))
  here : (descOf d).seg_present = 1#1
  used : BitVec.access (descOf d).seg_type 0 = 1#1
theorem half_low (s : St) (q : BitVec 64) : (s.get q 4 : BitVec 32) = Sail.BitVec.extractLsb (s.get q 8) 31 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, get_bit]
  simp [-BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega]
theorem half_high (s : St) (q : BitVec 64) : (s.get (q + 4#64) 4 : BitVec 32) = Sail.BitVec.extractLsb (s.get q 8) 63 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, get_bit]
  have e : q + 4#64 + BitVec.ofNat 64 (i / 8) = q + BitVec.ofNat 64 ((32 + i) / 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e, show (32 + i) % 8 = i % 8 by omega]
  simp [-BitVec.getLsbD_eq_getElem, hi, show 32 + i < 64 by omega]
/-- the segment register `i` after the load -/
def St.load (s : St) (i : Nat) (sel : BitVec 16) (d : BitVec 64) : St := (s.set .SegReg (vectorUpdate (s.regs .SegReg) i sel)).set .SegCache (vectorUpdate (s.regs .SegCache) i (descOf d))
theorem mov_goes (h : Sit m s) (i : Nat) (hi : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) (sel : BitVec 16) (d : BitVec 64) (L : SegLine m s sel d) (Q : Unit → St → Prop) (E) (k : ∀ c, Known m c → Q () ((s.set .ptc c).load i sel d)) :
    Runs (load_data_segment_register i sel) Q E s := by
  have a1 : (i == SS) = false := by rcases hi with rfl | rfl | rfl | rfl <;> rfl
  have a2 : (i != CS) = true := by rcases hi with rfl | rfl | rfl | rfl <;> rfl
  have b1 : (ProcessorMode.LongMode == ProcessorMode.RealMode) = false := rfl
  have b2 : (ProcessorMode.LongMode == ProcessorMode.Virtual8086Mode) = false := rfl
  have nz : (Sail.BitVec.extractLsb sel 15 2 == 0#14) = false := by simpa using L.some
  obtain ⟨q, l1, l2, v⟩ := L.halves
  have ps (c : List ptc_entry) (q : BitVec 64) (a : PTAccess) (x : BitVec 64) (l : Leads m s a x q) : Leads m (s.set .ptc c) a x q := by obtain ⟨r, d, e, al, w⟩ := l; exact ⟨r, d, e, by rw [allowed_ptc]; exact al, w⟩
  have last : ∀ c, Known m c → Runs (load_segment_register i sel) Q E (s.set .ptc c) := fun c kc => by
    have cc := h.cache c kc
    simp only [load_segment_register, bind', access_segment_descriptor, descriptor_address]
    simp [cc.plain.mode, bind', ite', a2, nz, zeros, L.global, h.plain.mode]
    refine loadOwn4 _ cc q (ps _ _ _ _ l1) (by have := L.al; change (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat % 4 = 0; omega) _ _ fun c' kc' => ?_
    have cc' := h.cache c' kc'
    rw [St.set_set]
    refine loadOwn4 _ cc' (q + 4#64) (ps _ _ _ _ l2) ?_ _ _ fun c'' kc'' => ?_
    · have := L.al
      change (s.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 4#64).toNat % 4 = 0
      rw [BitVec.toNat_add, show (4#64).toNat = 4 from rfl]; omega
    rw [St.set_set, show parse_seg_descriptor ((s.set .ptc c).get q 4) ((s.set .ptc c').get (q + 4#64) 4) = descOf d by
      rw [show (s.set .ptc c).get q 4 = _ from half_low s q, show (s.set .ptc c').get (q + 4#64) 4 = _ from half_high s q, v]; rfl]
    rw [ite_eq_right (by rw [L.used]; simp)]
    simp only [write_segreg, bind', read', write']
    exact k c'' kc''
  unfold load_data_segment_register
  simp only [bind', ite', read', h.plain.mode, b1, b2, a1, nz, zeros, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (fun w => by have w' : (Sail.BitVec.extractLsb sel 15 2 == 0#14) = true := w; rw [nz] at w'; cases w')]
  refine descriptor h sel d L.toLine _ _ fun c kc => ?_
  have lc := last c kc
  have cp : (s.set .ptc c).regs .cur_cpl = s.regs .cur_cpl := other _ _ _ (by decide)
  have g1 : ((descOf d).seg_s == 0#1 || !(BitVec.access (descOf d).seg_type 3 == 0#1 || BitVec.access (descOf d).seg_type 3 == 1#1 && BitVec.access (descOf d).seg_type 1 == 1#1)) = false := by
    rw [L.kind.1]
    rcases one (BitVec.access (descOf d).seg_type 3) with w | w
    · rw [w]; rfl
    · rw [w, L.kind.2.resolve_left (by rw [w]; decide)]; rfl
  have rp : (BitVec.toNatInt (Sail.BitVec.extractLsb sel 1 0)).toNat = sel.toNat % 4 := by
    have a := sub_toNat sel 1 0
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, Int.toNat_natCast]; omega
  rw [ite_eq_right (by rw [g1]; decide)]
  simp only [pure', cp, rp]
  rw [ite_eq_right ?_, ite_eq_right (by rw [L.here]; decide)]
  · exact lc
  · rcases L.ring with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · rw [w1, w2]; simp
    · have gt (a b : Nat) (k : a ≤ b) : (a >b b) = false := decide_eq_false (by omega)
      rw [gt _ _ w2, gt _ _ w1]; simp
/-- the first address in a line, read by both -/
theorem base_bits (d : BitVec 64) : (descOf d).seg_base.toNat = Level.baseOf d.toNat := by
  have dl := d.isLt
  simp only [descOf, parse_seg_descriptor]
  rw [ext_toNat, app_toNat, app_toNat]; simp only [sub_toNat, Level.baseOf, Level.bits, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
  have a1 : d.toNat / 4294967296 % 4294967296 / 16777216 % 256 = d.toNat / 72057594037927936 % 256 := by omega
  have a2 : d.toNat / 4294967296 % 4294967296 / 1 % 256 = d.toNat / 4294967296 % 256 := by omega
  have a3 : d.toNat / 1 % 4294967296 / 65536 % 65536 = d.toNat / 65536 % 65536 := by omega
  have a4 : d.toNat / 65536 % 16777216 = d.toNat / 4294967296 % 256 * 65536 + d.toNat / 65536 % 65536 := by omega
  rw [a1, a2, a3, a4]; omega
/-- the number of a segment register in the model -/
def place' (w : Level.Which) : Nat := match w with | .ds => 3 | .es => 0 | .fs => 4 | .gs => 5
/-- what Level.lean has looked at, if the load goes through -/
structure Loaded (l l' : Level.State U) (w : Level.Which) (sel d : Nat) : Prop where
  some : sel / 4 ≠ 0
  named : Level.named l sel = true
  there : l.there (l.rights.gdt + sel / 8 * 8) 8 = true
  kind : ¬ ((!Level.bit 44 d) = true ∨ (Level.isCode d = true ∧ (!Level.bit 41 d) = true))
  ring : ¬ ((!(Level.isCode d ∧ Level.conforming d : Bool)) = true ∧ (Level.ringOf d < l.ring ∨ Level.ringOf d < sel % 4))
  here : Level.present d = true
  used : Level.marked d = true
  out : l' = { l with segs := l.segs.put w ⟨sel, Level.baseOf d, Level.ringOf d⟩ }
section
attribute [local irreducible] Level.State.there Level.line Level.named Level.bit Level.isCode Level.conforming Level.present Level.marked Level.baseOf Level.ringOf Level.State.ring Level.about
theorem loaded (w : Level.Which) (sel : BitVec 16) (g : Level.loadSeg w sel.toNat l = .goes l') : Loaded l l' w sel.toNat (Level.line l sel.toNat) := by
  unfold Level.loadSeg at g
  rw [Nat.mod_eq_of_lt sel.isLt] at g
  extract_lets d at g
  obtain ⟨c1, g⟩ := skip g nofun
  obtain ⟨c2, g⟩ := skip g nofun
  obtain ⟨c3, g⟩ := skip g nofun
  obtain ⟨c4, g⟩ := skip g nofun
  obtain ⟨c5, g⟩ := skip g nofun
  obtain ⟨c6, g⟩ := skip g nofun
  obtain ⟨c7, g⟩ := skip g nofun
  simp only [Bool.not_eq_true', Bool.not_eq_false] at c2 c3 c6 c7
  exact ⟨c1, c2, c3, c4, by simpa using c5, c6, c7, by cases g; rfl⟩
end
/-- where an address that is in the page tables lies, for both -/
theorem spot_of {n : Level.Mem} (h : Shut t n phys tlo thi free) {cr3 : Nat} (e3 : cr3 = (t.regs .CR3).toNat) (x : BitVec 64) (w : (Level.translate n cr3 x.toNat).isSome = true) :
    ∃ q, (Leads t.tables t .PT_Implicit x q) ∧ (q.toNat < 2 ^ 53) ∧ ((Level.translate n cr3 x.toNat).map (·.place) = some q.toNat) := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 w
  rw [hg]
  simp only [Level.translate] at hg
  split at hg
  · have f : t.tables.first.toNat = Level.bits 12 40 cr3 * 4096 := by rw [e3]; exact field _
    rw [← f] at hg
    obtain ⟨q, r, d, e, eq, lt, _⟩ := walk_ends h.same h.big h.few x 3 (by omega) t.tables.first all_rights _ g (by rw [f]; have := bits_lt 12 40 cr3; omega) (fun _ => by decide) h.closed hg
    exact ⟨q, ⟨r, d, e, rfl, fun w => by cases w⟩, by omega, by rw [eq]; rfl⟩
  · cases hg
/-- 8 bytes at a multiple of 8 lie side by side -/
theorem side {n : Level.Mem} {cr3 a q : Nat} (al : a % 8 = 0) (h : (Level.translate n cr3 a).map (·.place) = some q) (i : Nat) (hi : i < 8) : (Level.translate n cr3 (a + i)).map (·.place) = some (q + i) := by
  obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.1 h
  simp only [Level.translate] at hg
  split at hg
  · rename_i k
    simp only [Level.translate, canonical_near al hi, k, ite_true]
    rw [walk_near al hi 4 _ _ _ hg]; simp [e]
  · cases hg
/-- **`mov` to ds, es, fs or gs**: if Level.lean says that it goes to `l'`, so it is in the model -/
theorem seg_agrees (h : Shows t ip l) (o : Ours t l phys tlo thi free) (ag : l.rights.gdt % 8 = 0) (w : Level.Which) (sel : BitVec 16) (g : Level.loadSeg w sel.toNat l = .goes l') :
    Runs (load_data_segment_register (place' w) sel) (fun _ u => (Shows u ip l') ∧ (Ours u l' phys tlo thi free)) (fun _ _ => False) t := by
  have P := loaded w sel g
  have L0 := line_of h o sel ag P.named P.there
  have dn : (BitVec.ofNat 64 (Level.line l sel.toNat)).toNat = Level.line l sel.toNat := line_nat h o sel ag P.there
  have L : SegLine t.tables t sel (BitVec.ofNat 64 (Level.line l sel.toNat)) := by
    obtain ⟨b1, b2, b3, b4, _, _⟩ := line_bits (BitVec.ofNat 64 (Level.line l sel.toNat))
    rw [dn] at b1 b2 b3 b4
    have m := low_three sel
    have b := there_low P.there (i := 7) (by omega)
    have sl := sel.isLt
    have e : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat = l.rights.gdt + sel.toNat / 8 * 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, m, ← h.gdt.1]; omega
    have e4 : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 4#64).toNat = l.rights.gdt + sel.toNat / 8 * 8 + 4 := by rw [BitVec.toNat_add, e, show (4#64).toNat = 4 from rfl]; omega
    have sh : Shut t l.mem phys tlo thi free := ⟨h.mem, o.big, o.few, by rw [show t.tables.first.toNat = _ from field _, ← h.cr3]; exact o.closed⟩
    have th (i : Nat) (hi : i < 8) : (Level.translate l.mem l.rights.cr3 (l.rights.gdt + sel.toNat / 8 * 8 + i)).isSome = true := by
      have := P.there; simp only [Level.State.there, List.all_eq_true, List.mem_range] at this; exact this i hi
    obtain ⟨q, l1, q53, p1⟩ := spot_of sh h.cr3 _ (by rw [e]; exact th 0 (by omega))
    obtain ⟨q4, l4, _, p4⟩ := spot_of sh h.cr3 _ (by rw [e4]; exact th 4 (by omega))
    rw [e] at p1; rw [e4] at p4
    have pl := side (by omega) p1
    have q4' : q4 = q + 4#64 := by
      apply BitVec.eq_of_toNat_eq
      have := Option.some.inj (p4.symm.trans (pl 4 (by omega)))
      rw [this, BitVec.toNat_add, show (4#64).toNat = 4 from rfl]; omega
    have v : t.get q 8 = BitVec.ofNat 64 (Level.line l sel.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [dn, word_eq h.mem q (by omega), Level.line, read_word pl]
    have cd : Level.isCode (Level.line l sel.toNat) = true ↔ (Level.bit 44 (Level.line l sel.toNat) = true ∧ Level.bit 43 (Level.line l sel.toNat) = true) := by simp [Level.isCode]
    have k1 : Level.bit 44 (Level.line l sel.toNat) = true := by
      rcases w : Level.bit 44 (Level.line l sel.toNat) with _ | _
      · exact absurd (.inl (by rw [w]; rfl)) P.kind
      · rfl
    refine ⟨L0, ⟨q, l1, q4' ▸ l4, v⟩, fun z => P.some ((sel_bits sel).1.1 z), ⟨b1.2 k1, ?_⟩, ?_, b4.2 P.here, (b2 0 (by omega)).2 P.used⟩
    · rcases one (BitVec.access (descOf (BitVec.ofNat 64 (Level.line l sel.toNat))).seg_type 3) with w | w
      · exact .inl w
      · refine .inr ((b2 1 (by omega)).2 ?_)
        rcases z : Level.bit 41 (Level.line l sel.toNat) with _ | _
        · exact absurd (.inr ⟨cd.2 ⟨k1, (b2 3 (by omega)).1 w⟩, by rw [z]; rfl⟩) P.kind
        · rfl
    · rw [b3, h.ring]
      by_cases w : Level.isCode (Level.line l sel.toNat) = true ∧ Level.conforming (Level.line l sel.toNat) = true
      · exact .inl ⟨(b2 3 (by omega)).2 (cd.1 w.1).2, (b2 2 (by omega)).2 w.2⟩
      · refine .inr ?_
        have n : ¬ (Level.ringOf (Level.line l sel.toNat) < l.at'.cs % 4 ∨ Level.ringOf (Level.line l sel.toNat) < sel.toNat % 4) := fun z => P.ring ⟨by rw [Bool.not_eq_true', decide_eq_false_iff_not]; exact w, z⟩
        change l.at'.cs % 4 ≤ _ ∧ _
        omega
  refine mov_goes ⟨rfl, o.plain, o.known, o.quiet⟩ (place' w) (by cases w <;> simp [place']) sel _ L _ _ fun c kc => ?_
  have bs := base_bits (BitVec.ofNat 64 (Level.line l sel.toNat))
  have rn := (line_bits (BitVec.ofNat 64 (Level.line l sel.toNat))).2.2.1
  rw [dn] at bs rn
  have out := P.out
  generalize Level.line l sel.toNat = d at *
  generalize eu : (t.set .ptc c).load (place' w) sel (BitVec.ofNat 64 d) = u
  have rg (r : Register) (z : r ≠ .ptc ∧ r ≠ .SegReg ∧ r ≠ .SegCache) : u.regs r = t.regs r := by
    subst eu; unfold St.load
    rw [other _ _ _ (Ne.symm z.2.2), other _ _ _ (Ne.symm z.2.1), other _ _ _ (Ne.symm z.1)]
  have r1 : u.regs .SegReg = vectorUpdate (t.regs .SegReg) (place' w) sel := by subst eu; simp [St.load]
  have r2 : u.regs .SegCache = vectorUpdate (t.regs .SegCache) (place' w) (descOf (BitVec.ofNat 64 d)) := by subst eu; simp [St.load]
  have rc : u.regs .ptc = c := by subst eu; simp [St.load]
  have um : u.mem = t.mem := by subst eu; rfl
  have new : SegIs u (place' w) ⟨sel.toNat, Level.baseOf d, Level.ringOf d⟩ := by
    have pw : place' w < 6 := by cases w <;> decide
    rw [SegIs, r1, r2, vu_eq _ _ _ pw, vu_eq _ _ _ pw]; exact ⟨rfl, bs.symm, rn.symm⟩
  have old {i : Nat} {g : Level.Seg} (q : SegIs t i g) (z : i ≠ place' w) : SegIs u i g := by rw [SegIs, r1, r2, vu_ne _ _ _ _ (Ne.symm z), vu_ne _ _ _ _ (Ne.symm z)]; exact q
  have pln : Plain u := by
    have q := o.plain
    constructor <;> rw [rg _ (by decide)] <;> first | exact q.ept | exact q.a20 | exact q.vmx | exact q.paging | exact q.long | exact q.nx | exact q.four | exact q.pcid | exact q.mode | exact q.free
  have f : u.rf = t.rf := by simp only [St.rf]; repeat rw [rg _ (by decide)]
  have cs' (i : Nat) (z : i ≠ place' w) : (u.regs .SegReg)[i]! = (t.regs .SegReg)[i]! := by rw [r1, vu_ne _ _ _ _ (Ne.symm z)]
  have tt : u.tables = t.tables := by simp only [St.tables, rg .CR3 (by decide), rg .has_page1gb (by decide)]; congr 1; funext q; exact get_same 8 q fun i _ => by rw [um]
  subst out
  constructor
  · exact { rip := h.rip, cs := by rw [cs' 1 (by cases w <;> decide)]; exact h.cs, ss := by rw [cs' 2 (by cases w <;> decide)]; exact h.ss, rsp := by rw [gpr, rg .GPR (by decide)]; exact h.rsp
            flags := by rw [flags_are _ _ pln.mode, f]; exact (flags_are _ _ o.plain.mode).1 h.flags
            ring := by rw [rg .cur_cpl (by decide)]; exact h.ring
            mem := by rw [um]; exact h.mem
            cr0 := by rw [rg .CR0 (by decide)]; exact h.cr0
            cr3 := by rw [rg .CR3 (by decide)]; exact h.cr3
            cr4 := by rw [rg .CR4 (by decide)]; exact h.cr4
            efer := by rw [rg .EFER (by decide)]; exact h.efer
            gdt := by rw [rg .GDTR_base (by decide), rg .GDTR_limit (by decide)]; exact h.gdt
            idt := by rw [rg .IDTR_base (by decide), rg .IDTR_limit (by decide)]; exact h.idt
            tss := by rw [rg .TR_base (by decide), rg .TR_limit (by decide)]; exact h.tss
            dr7 := by rw [rg .DR7 (by decide)]; exact h.dr7
            ds := by cases w <;> first | exact new | exact old h.ds (by decide)
            es := by cases w <;> first | exact new | exact old h.es (by decide)
            fs := by cases w <;> first | exact new | exact old h.fs (by decide)
            gs := by cases w <;> first | exact new | exact old h.gs (by decide) }
  · exact ⟨pln, by rw [tt, rc]; exact kc, by rw [rg .DR7 (by decide)]; exact o.quiet, by rw [rg .has_page1gb (by decide)]; exact o.big, o.few, o.closed⟩
end Runs
