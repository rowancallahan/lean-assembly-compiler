-- SPDX-License-Identifier: GPL-2.0-only
import Task
/-! # `ltr` in Level.lean and in the model: the same step -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {t : St} {l l' : Level.State U} {ip : BitVec 64} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
theorem sub_toNat {w : Nat} (x : BitVec w) (hi lo : Nat) : (Sail.BitVec.extractLsb x hi lo).toNat = x.toNat / 2 ^ lo % 2 ^ (hi - lo + 1) := by simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
theorem app_toNat {a b : Nat} (x : BitVec a) (y : BitVec b) : (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt y.isLt]
theorem ext_toNat {w : Nat} (m : Nat) (x : BitVec w) : (zero_extend (m := m) x).toNat = x.toNat % 2 ^ m := by simp [zero_extend, Sail.BitVec.zeroExtend]
/-- the line of a task state, read by both -/
theorem task_bits (d : BitVec 64) (k : Level.bits 40 5 d.toNat = 9) (g : Level.bit 55 d.toNat = false) : ((descOf d).seg_type = 9#4) ∧ ((descOf d).seg_s = 0#1) ∧
    ((Sail.BitVec.extractLsb (descOf d).seg_base 31 0).toNat = Level.baseOf d.toNat) ∧ ((descOf d).seg_limit.toNat = Level.bits 0 16 d.toNat + Level.bits 48 4 d.toNat * 2 ^ 16) := by
  have dl := d.isLt
  simp only [Level.bits] at k
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [descOf, parse_seg_descriptor, sub_toNat]; simp; omega
  · rw [not_one, (line_bits d).1]; simp only [Level.bit, decide_eq_true_eq]; omega
  · simp only [descOf, parse_seg_descriptor, sub_toNat]
    rw [ext_toNat, app_toNat, app_toNat]; simp only [sub_toNat, Level.baseOf, Level.bits]; omega
  · have a : ¬ ((BitVec.access (Sail.BitVec.extractLsb d 63 32) 23 == 1#1) = true) := by
      rw [beq_iff_eq, sub_bit _ _ _ _ (by omega) (by omega), access_eq _ _ (by omega), g]; decide
    simp only [descOf, parse_seg_descriptor]
    rw [ite_eq_right a, ext_toNat, app_toNat]; simp only [sub_toNat, Level.bits, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
    have a1 : d.toNat / 4294967296 % 4294967296 / 65536 % 16 = d.toNat / 281474976710656 % 16 := by omega
    have a2 : d.toNat / 1 % 4294967296 / 1 % 65536 = d.toNat / 1 % 65536 := by omega
    rw [a1, a2]; omega
theorem busy_word (m : Level.Mem) (q : Nat) (b : Level.bit 41 (Level.word m q) = false) (i : Nat) (hi : i < 8) :
    (UInt8.ofNat ((Level.word m q + 2 ^ 41) / 256 ^ i)).toNat = if i = 5 then (m (q + 5)).toNat ||| 2 else (m (q + i)).toNat := by
  simp only [Level.word, List.range, List.range.loop, List.foldr] at b ⊢
  have h0 := (m (q + 0)).toNat_lt; have h1 := (m (q + 1)).toNat_lt; have h2 := (m (q + 2)).toNat_lt; have h3 := (m (q + 3)).toNat_lt; have h4 := (m (q + 4)).toNat_lt; have h5 := (m (q + 5)).toNat_lt; have h6 := (m (q + 6)).toNat_lt; have h7 := (m (q + 7)).toNat_lt
  simp only [Level.bit, decide_eq_false_iff_not] at b
  have o : ∀ x, x < 256 → x / 2 % 2 = 0 → x ||| 2 = x + 2 := by decide
  have u (x : Nat) : (UInt8.ofNat x).toNat = x % 256 := by simp
  rw [u]
  have o5 := o _ h5 (by omega)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [reduceIte, Nat.reduceEqDiff, Nat.reducePow, o5] <;> omega
/-- a byte that ring 0 may write, at any place in memory -/
theorem mark_of {n : Level.Mem} (h : Shut t n phys tlo thi free) {cr3 : Nat} (e3 : cr3 = (t.regs .CR3).toNat) (x : BitVec 64) (w : ((Level.translate n cr3 x.toNat).any (·.write)) = true) :
    ∃ q, (Leads t.tables t .PT_ImplicitWrite x q) ∧ (q.toNat < 2 ^ 53) ∧ ((Level.translate n cr3 x.toNat).map (·.place) = some q.toNat) := by
  rw [Option.any_eq_true] at w
  obtain ⟨g, hg, gw⟩ := w
  rw [hg]
  simp only [Level.translate] at hg
  split at hg
  · have f : t.tables.first.toNat = Level.bits 12 40 cr3 * 4096 := by rw [e3]; exact field _
    rw [← f] at hg
    obtain ⟨q, r, d, e, eq, lt, wd⟩ := walk_ends h.same h.big h.few x 3 (by omega) t.tables.first all_rights _ g (by rw [f]; have := bits_lt 12 40 cr3; omega) (fun _ => by decide) h.closed hg
    obtain ⟨w1, w2⟩ := wd gw
    exact ⟨q, ⟨r, d, e, by simp [allowed, w1], fun _ => w2⟩, by omega, by rw [eq]; rfl⟩
  · cases hg
/-- what `ltr` in Level.lean has looked at, if it goes through -/
structure Tasked (l l' : Level.State U) (sel : Nat) : Prop where
  some : sel / 4 ≠ 0
  global : Level.bit 2 sel = false
  inside : sel / 8 * 8 + 15 ≤ l.rights.gdtLast
  there : l.there (l.rights.gdt + sel / 8 * 8) 16 = true
  free : Level.bits 40 5 (l.read (l.rights.gdt + sel / 8 * 8)) = 9
  present : Level.present (l.read (l.rights.gdt + sel / 8 * 8)) = true
  zero : Level.bits 40 5 (l.read (l.rights.gdt + sel / 8 * 8 + 8)) = 0
  bytes : Level.bit 55 (l.read (l.rights.gdt + sel / 8 * 8)) = false
  canon : Level.canonical (Level.baseOf (l.read (l.rights.gdt + sel / 8 * 8)) + Level.bits 0 32 (l.read (l.rights.gdt + sel / 8 * 8 + 8)) * 2 ^ 32) = true
  pen : l.writable (l.rights.gdt + sel / 8 * 8) 8 = true
  out : l' = { l.write (l.rights.gdt + sel / 8 * 8) (Level.bytes (l.read (l.rights.gdt + sel / 8 * 8) + 2 ^ 41)) with rights := { l.rights with tss := Level.baseOf (l.read (l.rights.gdt + sel / 8 * 8)) + Level.bits 0 32 (l.read (l.rights.gdt + sel / 8 * 8 + 8)) * 2 ^ 32, tssLast := Level.bits 0 16 (l.read (l.rights.gdt + sel / 8 * 8)) + Level.bits 48 4 (l.read (l.rights.gdt + sel / 8 * 8)) * 2 ^ 16 } }
section
attribute [local irreducible] Level.State.there Level.State.writable Level.State.read Level.State.write Level.bytes Level.canonical Level.bits Level.bit Level.present Level.baseOf
theorem tasked (sel : BitVec 16) (g : Level.loadTask sel.toNat l = .goes l') : Tasked l l' sel.toNat := by
  unfold Level.loadTask at g
  rw [Nat.mod_eq_of_lt sel.isLt] at g
  extract_lets a d e at g
  obtain ⟨a1, g⟩ := skip g nofun
  obtain ⟨a2, g⟩ := skip g nofun
  obtain ⟨a3, g⟩ := skip g (by split <;> nofun)
  obtain ⟨a4, g⟩ := skip g nofun
  obtain ⟨a5, g⟩ := skip g nofun
  obtain ⟨a6, g⟩ := skip g (by split <;> nofun)
  obtain ⟨a7, g⟩ := skip g nofun
  obtain ⟨a8, g⟩ := skip g nofun
  simp at a2 a4 a6 a8
  exact ⟨a1, a2, by omega, a4, Decidable.not_not.1 a5, a6, Decidable.not_not.1 a7, a8.1, a8.2.1, a8.2.2, by cases g; rfl⟩
end
theorem there_at {a n i : Nat} (h : l.there a n = true) {k : Nat} (e : i + k ≤ n) : l.there (a + i) k = true := there_part h e
theorem get_one (s : St) (a : BitVec 64) : s.get a 1 = s.mem a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi : i < 8 := hi
  rw [get_bit, show i / 8 = 0 by omega, show i % 8 = i by omega]; simp [-BitVec.getLsbD_eq_getElem, hi]
/-- 8 bytes, read through the page tables, are 8 bytes of real memory -/
theorem read_word {a q : Nat} (h : ∀ i, i < 8 → (Level.translate l.mem l.rights.cr3 (a + i)).map (·.place) = some (q + i)) : l.read a = Level.word l.mem q := by
  have g (i : Nat) (hi : i < 8) : ((Level.translate l.mem l.rights.cr3 (a + i)).map fun p => l.mem p.place).getD 0 = l.mem (q + i) := by
    obtain ⟨p, p1, p2⟩ := Option.map_eq_some_iff.1 (h i hi)
    rw [p1, ← p2]; rfl
  simp only [Level.State.read, Level.word, List.range, List.range.loop, List.foldr]
  rw [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7] <;> omega
theorem closed_keep {n n' : Level.Mem} {k T : Nat} {p : Level.Page} (h : ∀ q, tlo ≤ q → q < thi → n' q = n q) (c : Level.closed phys tlo thi free n k T p = true) : Level.closed phys tlo thi free n' k T p = true := Level.closed_same h _ _ _ c
theorem cr3_kept {k : Level.State U} {x y : Nat} (e : l' = { k with rights := { l.rights with tss := x, tssLast := y } }) : l'.rights.cr3 = l.rights.cr3 := by rw [e]
/-- **`ltr`**: if Level.lean says that it goes to `l'`, so it is in the model, for Intel and for AMD, and the line in the table of segments is marked in the same way. The line must not lie in the page tables -/
theorem ltr_agrees (h : Shows t ip l) (o : Ours t l phys tlo thi free) (zero : t.regs .cur_cpl = 0) (ag : l.rights.gdt % 8 = 0) (sel : BitVec 16)
    (apart : ∀ i p, i < 8 → Level.translate l.mem l.rights.cr3 (l.rights.gdt + sel.toNat / 8 * 8 + i) = some p → p.place < tlo ∨ thi ≤ p.place) (g : Level.loadTask sel.toNat l = .goes l') :
    Runs (load_system_descriptor sel true) (fun _ u => (Shows u ip l') ∧ (Ours u l' phys tlo thi free)) (fun _ _ => False) t := by
  have P := tasked sel g
  have m := low_three sel
  have b := there_low P.there (i := 15) (by omega)
  have sl := sel.isLt
  have e : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat = l.rights.gdt + sel.toNat / 8 * 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, m, ← h.gdt.1]; omega
  have e8 : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 8#64).toNat = l.rights.gdt + sel.toNat / 8 * 8 + 8 := by rw [BitVec.toNat_add, e, show (8#64).toNat = 8 from rfl]; omega
  have e5 (i : Nat) (hi : i < 8) : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + BitVec.ofNat 64 i).toNat = l.rights.gdt + sel.toNat / 8 * 8 + i := by rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
  have al : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64).toNat % 8 = 0 := by rw [e]; omega
  have al8 : (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 8#64).toNat % 8 = 0 := by rw [e8]; omega
  obtain ⟨_, q, r, d, en, v⟩ := number_at h o.big o.few o.closed _ al (by rw [e]; exact there_at (i := 0) P.there (by omega))
  obtain ⟨_, q', r', d', en', v'⟩ := number_at h o.big o.few o.closed _ al8 (by rw [e8]; exact there_at P.there (by omega))
  rw [e] at v; rw [e8] at v'
  have sh : Shut t l.mem phys tlo thi free := ⟨h.mem, o.big, o.few, by rw [show t.tables.first.toNat = _ from field _, ← h.cr3]; exact o.closed⟩
  have pen := P.pen
  simp only [Level.State.writable, List.all_eq_true, List.mem_range] at pen
  obtain ⟨Q, _, Q53, pl⟩ := goal_of sh zero h.cr3 _ al fun i hi => by rw [e]; exact pen i hi
  rw [e] at pl
  obtain ⟨q5, l5, _, p5⟩ := mark_of sh h.cr3 (t.regs .GDTR_base + (sel &&& 0xFFF8#16).setWidth 64 + 5#64) (by have := pen 5 (by omega); rwa [← e5 5 (by omega)] at this)
  have q5' : q5.toNat = Q.toNat + 5 := by
    have a := pl 5 (by omega); rw [← e5 5 (by omega)] at a; exact Option.some.inj (p5.symm.trans a)
  have rw8 := read_word pl
  have dn : (t.get q 8).toNat = l.read (l.rights.gdt + sel.toNat / 8 * 8) := v
  have base : (Sail.BitVec.extractLsb (t.get q' 8) 31 0 +++ Sail.BitVec.extractLsb (descOf (t.get q 8)).seg_base 31 0 : BitVec (31 - 0 + 1 + (31 - 0 + 1))).toNat = Level.baseOf (l.read (l.rights.gdt + sel.toNat / 8 * 8)) + Level.bits 0 32 (l.read (l.rights.gdt + sel.toNat / 8 * 8 + 8)) * 2 ^ 32 := by
    rw [app_toNat, (task_bits _ (by rw [dn]; exact P.free) (by rw [dn]; exact P.bytes)).2.2.1, sub_toNat, v', dn]; simp only [Level.bits]; omega
  obtain ⟨k1, k2, k3, k4⟩ := task_bits (t.get q 8) (by rw [dn]; exact P.free) (by rw [dn]; exact P.bytes)
  have T : TaskLine t.tables t sel (t.get q 8) (t.get q' 8) q5 := by
    refine ⟨fun z => P.some ((sel_bits sel).1.1 z), ?_, by rw [m, ← h.gdt.2]; exact P.inside, al, al8, ⟨q, ⟨r, d, en, rfl, fun w => by cases w⟩, rfl⟩, ⟨q', ⟨r', d', en', rfl, fun w => by cases w⟩, rfl⟩, k1, k2, ?_, ?_, ?_, l5⟩
    · rw [not_one, access_eq _ _ (by omega), P.global]; decide
    · rw [(line_bits _).2.2.2.1, dn]; exact P.present
    · apply BitVec.eq_of_toNat_eq; rw [sub_toNat, v']; exact P.zero
    · exact (canon_iff _).2 (by rw [base]; exact P.canon)
  refine ltr_goes ⟨rfl, o.plain, o.known, o.quiet⟩ sel _ _ q5 T _ _ fun c kc => ?_
  have wm (p : Nat) : l'.mem p = if Q.toNat ≤ p ∧ p < Q.toNat + 8 then UInt8.ofNat ((Level.word l.mem Q.toNat + 2 ^ 41) / 256 ^ (p - Q.toNat)) else l.mem p := by
    have := write_more l (l.rights.gdt + sel.toNat / 8 * 8) (Level.word l.mem Q.toNat + 2 ^ 41) Q.toNat p [] pl
    rw [List.append_nil] at this
    rw [P.out, rw8]; exact this
  have b41 : Level.bit 41 (Level.word l.mem Q.toNat) = false := by
    have := P.free; rw [rw8] at this; simp only [Level.bits] at this; simp only [Level.bit, decide_eq_false_iff_not]; omega
  have lo : ∀ p : BitVec 64, (p - q5).toNat < 1 ↔ p = q5 := fun p => by
    constructor
    · intro z; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub] at z; omega
    · rintro rfl; simp
  generalize eu : t.task c sel (t.get q 8) (t.get q' 8) q5 = u
  have um (p : BitVec 64) : u.mem p = if p = q5 then t.mem q5 ||| 2#8 else t.mem p := by
    subst eu
    change (if (p - q5).toNat < 1 then BitVec.extractLsb' (8 * (p - q5).toNat) 8 (t.get q5 1 ||| 2#8) else t.mem p) = _
    by_cases z : p = q5
    · rw [ite_eq_left z, ite_eq_left ((lo p).2 z), z]
      have g : t.get q5 1 = t.mem q5 := get_one t q5
      rw [g]; simp
    · rw [ite_eq_right z, ite_eq_right (fun w => z ((lo p).1 w))]
  have mem : Same u.mem l'.mem := fun p => by
    rw [wm, um]
    by_cases z : Q.toNat ≤ p.toNat ∧ p.toNat < Q.toNat + 8
    · rw [ite_eq_left z, busy_word _ _ b41 _ (by omega), show Q.toNat + (p.toNat - Q.toNat) = p.toNat by omega]
      by_cases y : p = q5
      · rw [ite_eq_left y, ite_eq_left (by rw [y]; omega), ← q5', h.mem q5]; simp
      · have : p.toNat ≠ q5.toNat := fun w => y (BitVec.eq_of_toNat_eq w)
        rw [ite_eq_right y, ite_eq_right (by omega)]; exact h.mem p
    · rw [ite_eq_right z, ite_eq_right (by rintro rfl; omega)]; exact h.mem p
  have rg (r : Register) (z : r ≠ .ptc ∧ r ≠ .TR ∧ r ≠ .TR_base ∧ r ≠ .TR_limit ∧ r ≠ .TR_type) : u.regs r = t.regs r := by
    subst eu; unfold St.task
    rw [other _ _ _ (Ne.symm z.2.2.2.2), other _ _ _ (Ne.symm z.2.2.2.1), other _ _ _ (Ne.symm z.2.2.1), other _ _ _ (Ne.symm z.2.1)]
    exact other _ _ _ (Ne.symm z.1)
  have tb : ((u.regs .TR_base).toNat = l'.rights.tss) ∧ ((u.regs .TR_limit).toNat = l'.rights.tssLast) := by
    subst eu; rw [P.out]
    constructor
    · rw [St.task, other _ _ _ (by decide), other _ _ _ (by decide), same]; exact base
    · rw [St.task, other _ _ _ (by decide), same, k4, dn]
  have out (i : Nat) (hi : i < 8) (p : Nat) (hp : p = Q.toNat + i) : p < tlo ∨ thi ≤ p := by
    obtain ⟨g, g1, g2⟩ := Option.map_eq_some_iff.1 (pl i hi)
    have := apart i g hi g1; omega
  have ak : Alike t u tlo thi := by
    refine ⟨by simp only [St.tables]; rw [rg .CR3 (by decide)], by simp only [St.tables]; rw [rg .has_page1gb (by decide)], fun p h1 h2 => ?_⟩
    rw [um, ite_eq_right]; rintro rfl
    have := out 5 (by omega) _ q5'; omega
  have cl : Level.closed phys tlo thi free l'.mem 4 (Level.bits 12 40 l'.rights.cr3 * 4096) ⟨0, true, true, true⟩ = true := by
    have e : l'.rights.cr3 = l.rights.cr3 := cr3_kept P.out
    have hm (p : Nat) (h1 : tlo ≤ p) (h2 : p < thi) : l'.mem p = l.mem p := by
      rw [wm, ite_eq_right]; intro z
      have := out (p - Q.toNat) (by omega) p (by omega); omega
    have := closed_keep hm sh.closed
    rw [show t.tables.first.toNat = _ from field _, ← h.cr3, ← e] at this
    exact this
  have kn : Known u.tables (u.regs .ptc) := by
    have : u.regs .ptc = c := by subst eu; simp [St.task, St.put]
    rw [this]; exact known_same sh ak kc
  have pln : Plain u := by
    have q := o.plain
    constructor <;> rw [rg _ (by decide)] <;> first | exact q.ept | exact q.a20 | exact q.vmx | exact q.paging | exact q.long | exact q.nx | exact q.four | exact q.pcid | exact q.mode | exact q.free
  have sg {i : Nat} {g : Level.Seg} (w : SegIs t i g) : SegIs u i g := by rw [SegIs, rg .SegReg (by decide), rg .SegCache (by decide)]; exact w
  have f : u.rf = t.rf := by simp only [St.rf]; repeat rw [rg _ (by decide)]
  constructor
  · have L (x : Level.Mem) (y : Level.Rights) (e : l' = { l with mem := x, rights := y }) (ey : y = { l.rights with tss := l'.rights.tss, tssLast := l'.rights.tssLast }) : Shows u ip l' := by
      have hm : l'.mem = x := by rw [e]
      have hr : l'.rights = y := by rw [e]
      have a1 : l'.at' = l.at' := by rw [e]
      have a2 : l'.segs = l.segs := by rw [e]
      rw [← hr] at ey
      exact { rip := by rw [a1]; exact h.rip, cs := by rw [a1, rg .SegReg (by decide)]; exact h.cs, ss := by rw [a1, rg .SegReg (by decide)]; exact h.ss, rsp := by rw [a1, gpr, rg .GPR (by decide)]; exact h.rsp
              flags := by rw [a1, flags_are _ _ pln.mode, f]; exact (flags_are _ _ o.plain.mode).1 h.flags
              ring := by rw [a1, rg .cur_cpl (by decide)]; exact h.ring
              mem := mem
              cr0 := by rw [ey, rg .CR0 (by decide)]; exact h.cr0
              cr3 := by rw [ey, rg .CR3 (by decide)]; exact h.cr3
              cr4 := by rw [ey, rg .CR4 (by decide)]; exact h.cr4
              efer := by rw [ey, rg .EFER (by decide)]; exact h.efer
              gdt := by rw [ey, rg .GDTR_base (by decide), rg .GDTR_limit (by decide)]; exact h.gdt
              idt := by rw [ey, rg .IDTR_base (by decide), rg .IDTR_limit (by decide)]; exact h.idt
              tss := ⟨tb.1.symm, tb.2.symm⟩
              dr7 := by rw [ey, rg .DR7 (by decide)]; exact h.dr7
              ds := by rw [a2]; exact sg h.ds, es := by rw [a2]; exact sg h.es, fs := by rw [a2]; exact sg h.fs, gs := by rw [a2]; exact sg h.gs }
    exact L _ _ P.out (by rw [P.out])
  · exact ⟨pln, kn, by rw [rg .DR7 (by decide)]; exact o.quiet, by rw [rg .has_page1gb (by decide)]; exact o.big, o.few, cl⟩
end Runs
