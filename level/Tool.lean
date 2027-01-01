-- SPDX-License-Identifier: GPL-2.0-only
import Down
import BoxTables
import BoxGates
/-! # nano's two programs make tables that are `Good`, but for the marks
`boxtables` (page tables) and `boxgates` (segments, task state, gates) are proved in nano. Neither sets the marks that a processor writes by itself. So our code must do it, once, after the programs have run: in each entry of the page tables that is not 0 the bits 5 and 6, in the lines 1 to 4 of the segments bit 40. `tool_good`: then `Good` holds, for all places that the two programs accept. `tool_bare`: without that it does not. -/
set_option autoImplicit false
namespace Level
variable {U : Type}
/-- "accessed" and "dirty" in an entry of a page table; "accessed" in a segment -/
def marks (e : Nat) : Nat := if e = 0 then 0 else e ||| 0x60
def used (d : Nat) : Nat := d ||| 2 ^ 40
/-- the memory holds what `boxtables` gives for the places `p`, with our marks; and what `boxgates` gives for `w`, too. (The lines 5 and 6 may be as they like: `ltr` marks the task as busy) -/
def Tables (p : Box.Places) (m : Mem) : Prop := ∃ (m' : Mem), (Box.Loaded p m') ∧ (∀ (i : Nat), i < 2048 → word m (p.tables + i * 8) = marks (word m' (p.tables + i * 8)))
def Gates (w : Gat.Ways) (m : Mem) : Prop := ∃ (m' : Mem), (Gat.Loaded w m') ∧ (∀ (i : Nat), 1 ≤ i → i < 5 → word m (w.gdt + i * 8) = used (word m' (w.gdt + i * 8))) ∧
  (∀ (k : Nat), k < 104 → m (w.tss + k) = m' (w.tss + k)) ∧ (∀ (k : Nat), k < 4096 → m (w.idt + k) = m' (w.idt + k))
/-- the parts lie in the page of ring 0, the stack apart from the other things; and no place is higher than this processor can name -/
structure Fits (phys : Nat) (p : Box.Places) (w : Gat.Ways) : Prop where
  small : (p.Small) ∧ (w.Small)
  places : p.Good
  phys : (phys ≤ 52) ∧ (p.tables + 16384 ≤ 2 ^ phys) ∧ (p.boss + 2097152 ≤ 2 ^ phys) ∧ (p.code + 2097152 ≤ 2 ^ phys) ∧ (p.input + 2097152 ≤ 2 ^ phys) ∧ (p.output + 16777216 ≤ 2 ^ phys) ∧ (p.work + p.pages * 2097152 ≤ 2 ^ phys)
  inside : (p.boss ≤ w.gdt) ∧ (w.gdt + 56 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.idt) ∧ (w.idt + 4096 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.tss) ∧ (w.tss + 104 ≤ p.boss + 2097152) ∧ (p.boss + 48 ≤ w.stack) ∧ (w.stack ≤ p.boss + 2097152) ∧ (p.boss ≤ w.stubs) ∧ (w.stubs + 4096 ≤ p.boss + 2097152)
  stack : (w.stack % 16 = 0) ∧ (w.stack ≤ p.tables ∨ p.tables + 16384 + 48 ≤ w.stack) ∧ (w.stack ≤ w.gdt ∨ w.gdt + 56 + 48 ≤ w.stack) ∧ (w.stack ≤ w.stubs ∨ w.stubs + 4096 + 48 ≤ w.stack)
def ours (phys : Nat) (p : Box.Places) (w : Gat.Ways) : Ours := ⟨w.stubs, w.stack, p.boss, p.boss + 2097152, p.tables, p.tables + 16384, w.gdt, w.idt, w.tss, w.stack - 48, w.stubs, phys⟩
/-- the registers point there, and the switches are ours -/
def Points (phys : Nat) (p : Box.Places) (w : Gat.Ways) (r : Rights) : Prop := (r.cr3 = p.tables) ∧ (r.gdt = w.gdt) ∧ (r.gdtLast = 55) ∧ (r.idt = w.idt) ∧ (r.idtLast = 4095) ∧ (r.tss = w.tss) ∧ (r.tssLast = 103) ∧ (r.cr0 = 0x80010035) ∧ (r.cr4 = 0x300024) ∧ (r.efer = 0xD00) ∧ (r.sysenter = 0) ∧ (r.ldt = 0) ∧ (r.dr7 = 0x400) ∧ (r.phys = phys)
/-! ## Entries with marks -/
theorem word_lt (m : Mem) (a : Nat) : word m a < 2 ^ 64 := by
  unfold word; simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil]
  have h := fun i => (m (a + i)).toNat_lt; have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; omega
theorem marks_add {A k : Nat} (h : A % 4096 = 0) (hk : k < 4096) (h0 : k ≠ 0) : marks (A + k) = A + (k ||| 0x60) := by
  have e : A = 2 ^ 12 * (A / 4096) := by omega
  unfold marks; rw [if_neg (by omega), e, Nat.two_pow_add_eq_or_of_lt hk, Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt (Nat.or_lt_two_pow (n := 12) hk (by decide))]
/-- an entry that leads to a table at `A`: the part of `closed` for it -/
theorem closed_table {phys tlo thi : Nat} {free : Nat → Nat → Bool} {m : Mem} {l A : Nat} {q : Page} {e : Nat} {u : Bool} (h : e = A + if u then 103 else 99) (h1 : A % 4096 = 0) (h2 : A + 4096 ≤ 2 ^ phys) (hp : phys ≤ 52) (hl : l ≠ 0)
    (c : ∀ (q : Page), (u = false → q.user = false) → closed phys tlo thi free m l A q = true) : (!bit 0 e || (if l = 0 ∨ (bit 7 e = true ∧ l ≤ 2) then quiet phys l true (q.write && bit 1 e) e && (!(q.user && bit 2 e) || free (bits 0 52 e / 2 ^ (12 + 9 * l) * 2 ^ (12 + 9 * l)) (2 ^ (12 + 9 * l)))
      else quiet phys l false (q.write && bit 1 e) e && closed phys tlo thi free m l (bits 12 40 e * 4096) ⟨0, q.user && bit 2 e, q.write && bit 1 e, q.exec && !bit 63 e⟩)) = true := by
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hp
  have b7 : bit 7 e = false := by subst h; cases u <;> simp [bit] <;> omega
  have b5 : bit 5 e = true := by subst h; cases u <;> simp [bit] <;> omega
  have b2 : bit 2 e = u := by subst h; cases u <;> simp [bit] <;> omega
  have a : bits 12 40 e * 4096 = A := by subst h; cases u <;> simp [bits] <;> omega
  have s : bits 0 52 e < 2 ^ phys := by subst h; cases u <;> simp [bits] <;> omega
  rw [ite_eq_right (by simp [b7, hl]), a, c _ (by intro z; simp [b2, z])]; simp [quiet, b5, b7, s]
/-- an entry that is a page of 2 MiB -/
theorem closed_page {phys : Nat} {free : Nat → Nat → Bool} {q : Page} {e A k : Nat} (h : e = A + k ∨ e = A + k + 2 ^ 63) (h1 : A % 2097152 = 0) (h2 : A + 2097152 ≤ 2 ^ phys) (hp : phys ≤ 52) (hk : k = 229 ∨ k = 231 ∨ k = 227)
    (f : k = 227 ∨ free A 2097152 = true) (x : Bool) : (!bit 0 e || (if 1 = 0 ∨ (bit 7 e = true ∧ 1 ≤ 2) then quiet phys 1 true (q.write && bit 1 e) e && (!(q.user && bit 2 e) || free (bits 0 52 e / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1)) (2 ^ (12 + 9 * 1))) else x)) = true := by
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hp
  have b7 : bit 7 e = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b5 : bit 5 e = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b6 : bit 6 e = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have a : bits 0 52 e / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1) = A := by unfold bits; omega
  have s : bits 0 52 e < 2 ^ phys := by unfold bits; omega
  have z : bits 13 8 e = 0 := by unfold bits; omega
  have g : (!(q.user && bit 2 e) || free A 2097152) = true := by
    rcases f with f | f
    · have : bit 2 e = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
      simp [this]
    · simp [f]
  rw [ite_eq_left (by simp [b7]), a, show 2 ^ (12 + 9 * 1) = 2097152 from rfl, g]; simp [quiet, b5, b6, s, z]
theorem closed_none {e : Nat} (h : e = 0) (x : Bool) : (!bit 0 e || x) = true := by subst h; rfl
section
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) {m : Mem}
include F
theorem word_marks (T : Tables p m) {i : Nat} (hi : i < 2048) : word m (p.tables + i * 8) = marks (Box.ent p i) := by
  obtain ⟨m', L, h⟩ := T; rw [h i hi]; exact congrArg marks (Box.word_eq p F.small.1 F.places m' L i hi)
/-- **all page tables that `boxtables` makes**, with the marks -/
theorem tables_closed (T : Tables p m) : closed phys p.tables (p.tables + 16384) (ours phys p w).free m 4 (bits 12 40 p.tables * 4096) ⟨0, true, true, true⟩ = true := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := F.places.aligned; obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := F.places.low
  obtain ⟨hp, q0, q1, q2, q3, q4, q5⟩ := F.phys; have W := fun i hi => word_marks F T (i := i) hi
  obtain ⟨c1, c2⟩ := F.places.code; obtain ⟨i1, i2, _⟩ := F.places.input; obtain ⟨o1, o2, _⟩ := F.places.output; obtain ⟨w1, w2, _⟩ := F.places.work
  unfold Box.Apart at c1 c2 i1 i2 o1 o2 w1 w2; simp only [Nat.reduceMul] at *
  have fr : ∀ {A n : Nat}, (A + n ≤ p.tables ∨ p.tables + 16384 ≤ A) → (A + n ≤ p.boss ∨ p.boss + 2097152 ≤ A) → (ours phys p w).free A n = true := fun h1 h2 => by unfold Ours.free ours; rw [Bool.and_eq_true]; exact ⟨decide_eq_true h2, decide_eq_true h1⟩
  have bossT : ∀ (q : Page), (false = false → q.user = false) → closed phys p.tables (p.tables + 16384) (ours phys p w).free m 2 (p.tables + 12288) q = true := fun q _ => by
    unfold closed; rw [Bool.and_eq_true]; refine ⟨decide_eq_true (by omega), List.all_eq_true.2 fun i hi => ?_⟩
    have hi := List.mem_range.1 hi; dsimp only
    have e := W (1536 + i) (by omega); rw [show p.tables + (1536 + i) * 8 = p.tables + 12288 + i * 8 by omega] at e
    unfold Box.ent at e; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at e
    by_cases k : i = p.boss / 2097152 % 512
    · rw [if_pos (by omega), marks_add (by omega) (by decide) (by decide)] at e; exact closed_page (.inl e) a1 q1 hp (.inr (.inr rfl)) (.inl rfl) _
    · rw [if_neg (by omega)] at e; exact closed_none e _
  have userT : ∀ (q : Page), (true = false → q.user = false) → closed phys p.tables (p.tables + 16384) (ours phys p w).free m 2 (p.tables + 8192) q = true := fun q _ => by
    unfold closed; rw [Bool.and_eq_true]; refine ⟨decide_eq_true (by omega), List.all_eq_true.2 fun i hi => ?_⟩
    have hi := List.mem_range.1 hi; dsimp only
    have e := W (1024 + i) (by omega); rw [show p.tables + (1024 + i) * 8 = p.tables + 8192 + i * 8 by omega] at e
    unfold Box.ent at e; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1024 + i - 1024 = i by omega] at e
    have high : ∀ (A k : Nat), A % 2097152 = 0 → k < 4096 → k ≠ 0 → marks (A + (k + 2 ^ 63)) = A + (k ||| 0x60) + 2 ^ 63 := fun A k h1 h2 h3 => by
      rw [show A + (k + 2 ^ 63) = A + 2 ^ 63 + k by omega, marks_add (by omega) h2 h3]; omega
    by_cases k0 : i = 0
    · rw [if_pos k0, marks_add (by omega) (by decide) (by decide)] at e; exact closed_page (.inl e) a2 q2 hp (.inl rfl) (.inr (fr c1 c2)) _
    rw [if_neg k0] at e
    by_cases k1 : i = 8
    · rw [if_pos k1, high p.input 133 a3 (by decide) (by decide)] at e; exact closed_page (.inr e) a3 q3 hp (.inl rfl) (.inr (fr i1 i2)) _
    rw [if_neg k1] at e
    by_cases k2 : 16 ≤ i ∧ i < 24
    · rw [if_pos k2, high (p.output + (i - 16) * 2097152) 135 (by omega) (by decide) (by decide)] at e
      exact closed_page (.inr e) (by omega) (by omega) hp (.inr (.inl rfl)) (.inr (fr (by omega) (by omega))) _
    rw [if_neg k2] at e
    by_cases k3 : 64 ≤ i ∧ i < 64 + p.pages
    · rw [if_pos k3, high (p.work + (i - 64) * 2097152) 135 (by omega) (by decide) (by decide)] at e
      exact closed_page (.inr e) (by omega) (by omega) hp (.inr (.inl rfl)) (.inr (fr (by omega) (by omega))) _
    rw [if_neg k3] at e; exact closed_none e _
  have second : ∀ (q : Page), (true = false → q.user = false) → closed phys p.tables (p.tables + 16384) (ours phys p w).free m 3 (p.tables + 4096) q = true := fun q _ => by
    unfold closed; rw [Bool.and_eq_true]; refine ⟨decide_eq_true (by omega), List.all_eq_true.2 fun i hi => ?_⟩
    have hi := List.mem_range.1 hi; dsimp only
    have e := W (512 + i) (by omega); rw [show p.tables + (512 + i) * 8 = p.tables + 4096 + i * 8 by omega] at e
    unfold Box.ent at e; rw [if_neg (by omega), if_pos (by omega), show 512 + i - 512 = i by omega] at e
    by_cases k0 : i = 2
    · rw [if_pos k0, marks_add (by omega) (by decide) (by decide)] at e; exact closed_table (u := true) e (by omega) (by omega) hp (by decide) userT
    rw [if_neg k0] at e
    by_cases k1 : i = p.boss / 1073741824
    · rw [if_pos k1, marks_add (by omega) (by decide) (by decide)] at e; exact closed_table (u := false) e (by omega) (by omega) hp (by decide) bossT
    rw [if_neg k1] at e; exact closed_none e _
  rw [show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega]
  unfold closed; rw [Bool.and_eq_true]; refine ⟨decide_eq_true (by omega), List.all_eq_true.2 fun i hi => ?_⟩
  have hi := List.mem_range.1 hi; dsimp only
  have e := W i (by omega); unfold Box.ent at e; rw [if_pos hi] at e
  by_cases k0 : i = 0
  · rw [if_pos k0, marks_add (by omega) (by decide) (by decide)] at e; exact closed_table (q := ⟨0, true, true, true⟩) (u := true) e (by omega) (by omega) hp (by decide) second
  · rw [if_neg k0] at e; exact closed_none e _
/-- the page of ring 0: each address in it is its own place, and ring 3 has no access -/
theorem boss_page (T : Tables p m) {a : Nat} (h1 : p.boss ≤ a) (h2 : a < p.boss + 2097152) : translate m p.tables a = some ⟨a, false, true, true⟩ := by
  obtain ⟨a0, a1, _⟩ := F.places.aligned; obtain ⟨l0, l1, _⟩ := F.places.low; simp only [Nat.reduceMul] at a1
  have W := fun i hi => word_marks F T (i := i) hi
  have w4 := W 0 (by decide); have w3 := W (512 + p.boss / 1073741824) (by omega); have w2 := W (1536 + p.boss / 2097152 % 512) (by omega)
  have ne : p.boss / 1073741824 ≠ 2 := by omega
  unfold Box.ent at w4 w3 w2
  rw [if_pos (by decide), if_pos rfl, marks_add (by omega) (by decide) (by decide)] at w4
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), marks_add (by omega) (by decide) (by decide)] at w3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), marks_add (by omega) (by decide) (by decide)] at w2
  rw [show 7 ||| 0x60 = 103 by decide] at w4; rw [show 3 ||| 0x60 = 99 by decide] at w3; rw [show 131 ||| 0x60 = 227 by decide] at w2
  rw [show p.tables + (512 + p.boss / 1073741824) * 8 = p.tables + 4096 + p.boss / 1073741824 * 8 by omega] at w3; rw [show p.tables + (1536 + p.boss / 2097152 % 512) * 8 = p.tables + 12288 + p.boss / 2097152 % 512 * 8 by omega] at w2
  have c : canonical a = true := by unfold canonical; rw [decide_eq_true_eq]; omega
  have x4 : bits 39 9 a = 0 := by unfold bits; omega
  have x3 : bits 30 9 a = p.boss / 1073741824 := by unfold bits; omega
  have x2 : bits 21 9 a = p.boss / 2097152 % 512 := by unfold bits; omega
  unfold translate; rw [ite_eq_left c, show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega]
  have table : ∀ {l t i A k : Nat} {q : Page}, bits (12 + 9 * l) 9 a = i → word m (t + i * 8) = A + k → (k = 103 ∨ k = 99) → A % 4096 = 0 → A < 2 ^ 52 → l ≠ 0 → walk m (l + 1) t a q = walk m l A a ⟨0, q.user && bit 2 (A + k), q.write && bit 1 (A + k), q.exec && !bit 63 (A + k)⟩ := by
    intro l t i A k q h1 h2 hk h3 h4 h5; rw [walk]; dsimp only; rw [h1, h2]
    have b0 : bit 0 (A + k) = true := by unfold bit; rw [decide_eq_true_eq]; omega
    have b7 : bit 7 (A + k) = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
    rw [b0, b7, show bits 12 40 (A + k) * 4096 = A by unfold bits; omega]; simp [h5]
  have b1 : ∀ {A k : Nat}, (k = 103 ∨ k = 99 ∨ k = 227) → A % 4096 = 0 → bit 1 (A + k) = true := fun h1 h2 => by unfold bit; rw [decide_eq_true_eq]; omega
  have b63 : ∀ {A k : Nat}, k < 4096 → A < 2 ^ 52 → bit 63 (A + k) = false := fun h1 h2 => by unfold bit; rw [decide_eq_false_iff_not]; omega
  rw [table (l := 3) (A := p.tables + 4096) (k := 103) x4 w4 (.inl rfl) (by omega) (by omega) (by decide),
    table (l := 2) (i := p.boss / 1073741824) (A := p.tables + 12288) (k := 99) x3 w3 (.inr rfl) (by omega) (by omega) (by decide), walk]
  have w2' : word m (p.tables + 12288 + bits (12 + 9 * 1) 9 a * 8) = p.boss + 227 := by rw [show bits (12 + 9 * 1) 9 a = _ from x2]; exact w2
  dsimp only; rw [w2', b1 (.inl rfl) (by omega), b1 (.inr (.inl rfl)) (by omega), b1 (.inr (.inr rfl)) (by omega), b63 (by decide) (by omega), b63 (by decide) (by omega), b63 (by decide) (by omega),
    show bit 0 (p.boss + 227) = true by unfold bit; rw [decide_eq_true_eq]; omega, show bit 7 (p.boss + 227) = true by unfold bit; rw [decide_eq_true_eq]; omega,
    show bit 2 (p.boss + 227) = false by unfold bit; rw [decide_eq_false_iff_not]; omega, show bits 0 52 (p.boss + 227) / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1) + a % 2 ^ (12 + 9 * 1) = a by unfold bits; omega]; simp
/-- **What the two programs of nano make is `Good`, once our code has set the marks**: for all places that they accept -/
theorem tool_good {s : State U} (T : Tables p s.mem) (Gs : Gates w s.mem) (R : Points phys p w s.rights) : Good (ours phys p w) s := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := R; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; obtain ⟨s1, s2, s3, s4⟩ := F.stack
  obtain ⟨m', L, g1, g2, g3⟩ := Gs; have low := F.places.low.2.1; have hs := F.small.2
  have FL : ∀ {a size : Nat}, p.boss ≤ a → a + size ≤ p.boss + 2097152 → Flat s a size a := fun h1 h2 i hi => by rw [r1, boss_page F T (by omega) (by omega)]; rfl
  have fg : Flat s w.gdt 56 w.gdt := FL i1 i2
  have fi : Flat s w.idt 4096 w.idt := FL i3 i4
  have ft : Flat s w.tss 104 w.tss := FL i5 i6
  have seg : ∀ (i : Nat), 1 ≤ i → i < 5 → s.read (w.gdt + i * 8) = used (Gat.ent w i) := fun i h1 h2 => by rw [fg.read (by omega), g1 i h1 h2]; exact congrArg used (Gat.seg_word hs L i (by omega))
  refine ⟨?_, by rw [r2]; exact fg, by rw [r4]; exact fi, by rw [r6]; exact ft, FL (by show _ ≤ w.stack - 48; omega) (by show w.stack - 48 + 48 ≤ _; omega), fun i hi => ?_, fun n hn => ?_, ?_, ?_, ?_, ?_, ⟨r3, r5, r7⟩, r8, ?_, ?_, ?_, List.all_eq_true.2 fun i hi => by have hi := List.mem_range.1 hi; show (translate s.mem s.rights.cr3 (w.stack - 48 + i)).any (·.write) = true; rw [r1, boss_page F T (a := w.stack - 48 + i) (by omega) (by omega)]; rfl⟩
  · rw [r1]; exact tables_closed F T
  · rw [r1]; exact ⟨_, boss_page F T (a := w.stubs + i) (by omega) (by omega), rfl, rfl⟩
  · have e : ∀ (k : Nat), k + 8 ≤ 4096 → s.read (w.idt + k) = word m' (w.idt + k) := fun k h => by rw [fi.read h]; exact word_congr (a := w.idt + k) (b := w.idt + k) fun i hi => by rw [Nat.add_assoc]; exact g3 (k + i) (by omega)
    unfold gate; rw [r4, Nat.add_assoc, e _ (by omega), e _ (by omega), ← Nat.add_assoc]; have := Gat.gates hs L n hn; unfold Gat.gateAt at this
    have l1 := word_lt m' (w.idt + 16 * n); have l2 := word_lt m' (w.idt + 16 * n + 8)
    have wd : ∀ (x : Nat), Gat.word m' x = word m' x := fun _ => rfl
    dsimp only at this; rw [wd, wd] at this
    generalize word m' (w.idt + 16 * n) = a at *; generalize word m' (w.idt + 16 * n + 8) = b at *; dsimp only at this ⊢
    simp only [Gat.Gate.mk.injEq] at this; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
    have b1 : bits 0 16 a = a % 2 ^ 16 := by unfold bits; rw [Nat.pow_zero, Nat.div_one]
    have b2 : bits 0 32 b = b % 2 ^ 32 := by unfold bits; rw [Nat.pow_zero, Nat.div_one]
    have b3 : bits 48 16 a = a / 2 ^ 48 := Nat.mod_eq_of_lt (by clear h1 h2 h3 h4 h5 h6; omega)
    rw [b1, b2, b3, h1, show bits 16 16 a = _ from h2, show bits 32 3 a = _ from h3, show bits 40 5 a = _ from h4, show bits 45 2 a = _ from h5, show bit 47 a = _ from h6]; rfl
  · unfold line; rw [r2]; exact (seg 1 (by decide) (by decide)).trans (show used 0x00af9a000000ffff = _ by decide)
  · unfold line; rw [r2]; exact (seg 3 (by decide) (by decide)).trans (show used 0x00cff2000000ffff = _ by decide)
  · unfold line; rw [r2]; exact (seg 4 (by decide) (by decide)).trans (show used 0x00affa000000ffff = _ by decide)
  · rw [r6, ft.read (by decide)]; exact (word_congr (m := m') (a := w.tss + 4) fun i hi => by rw [Nat.add_assoc]; exact g2 (4 + i) (by omega)).trans (Gat.task_state hs L).2
  · show (w.stack % 16 = 0) ∧ (48 ≤ w.stack) ∧ (w.stack < 2 ^ 47) ∧ (w.stubs + 4096 ≤ 2 ^ 47); omega
  · show (p.boss ≤ w.gdt) ∧ (w.gdt + 56 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.idt) ∧ (w.idt + 4096 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.tss) ∧ (w.tss + 104 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.stack - 48) ∧ (w.stack - 48 + 48 ≤ p.boss + 2097152) ∧ (p.boss ≤ w.stubs) ∧ (w.stubs + 4096 ≤ p.boss + 2097152); omega
  · show (w.stack - 48 + 48 ≤ p.tables ∨ p.tables + 16384 ≤ w.stack - 48) ∧ (w.stack - 48 + 48 ≤ w.gdt ∨ w.gdt + 56 ≤ w.stack - 48) ∧ (w.stack - 48 + 48 ≤ w.stubs ∨ w.stubs + 4096 ≤ w.stack - 48); omega
/-- **Without the marks it is not**, for no places: the processor would write into the very first entry -/
theorem tool_bare {o : Ours} {s : State U} (L : Box.Loaded p s.mem) (R : s.rights.cr3 = p.tables) : ¬ Good o s := fun G => by
  have c := G.closed; have a0 := F.places.aligned.1; have l0 := F.places.low.1
  rw [R, show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega] at c
  unfold closed at c; rw [Bool.and_eq_true] at c
  have h := List.all_eq_true.1 c.2 0 (List.mem_range.2 (by decide)); dsimp only at h
  have e : word s.mem (p.tables + 0 * 8) = p.tables + 4096 + 7 := Box.word_eq p F.small.1 F.places s.mem L 0 (by decide)
  have b0 : bit 0 (p.tables + 4096 + 7) = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b5 : bit 5 (p.tables + 4096 + 7) = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
  have b7 : bit 7 (p.tables + 4096 + 7) = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
  rw [e, b0, b7] at h; simp [quiet, b5] at h
end
end Level
