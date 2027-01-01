-- SPDX-License-Identifier: GPL-2.0-only
import Trip
import Marks86
/-! # nano's tables are such that our code can run on them
`tool_ident`: in the tables that `boxtables` makes, with the marks, each address of the page of ring 0 leads to itself, and no other address leads there. `tool_ready`: so what `up_way` and `down_way` ask for (`Ready`, `Good`) holds for nano's tables, if our bytes lie in that page. -/
set_option autoImplicit false
namespace Level
section
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) {m : Mem}
theorem step_none {l t a : Nat} {q : Page} (h : word m (t + bits (12 + 9 * l) 9 a * 8) = 0) : walk m (l + 1) t a q = none := by rw [walk]; dsimp only; rw [h]; rfl
theorem step_table {l t a A k : Nat} {q : Page} (h : word m (t + bits (12 + 9 * l) 9 a * 8) = A + k) (hk : k = 103 ∨ k = 99) (h3 : A % 4096 = 0) (h4 : A < 2 ^ 52) (hl : l ≠ 0) :
    walk m (l + 1) t a q = walk m l A a ⟨0, q.user && bit 2 (A + k), q.write && bit 1 (A + k), q.exec && !bit 63 (A + k)⟩ := by
  rw [walk]; dsimp only; rw [h, show bit 0 (A + k) = true by unfold bit; rw [decide_eq_true_eq]; omega, show bit 7 (A + k) = false by unfold bit; rw [decide_eq_false_iff_not]; omega, show bits 12 40 (A + k) * 4096 = A by unfold bits; omega]; simp [hl]
theorem step_page {t a A k e : Nat} {q r : Page} (h : word m (t + bits 21 9 a * 8) = e) (he : e = A + k ∨ e = A + k + 2 ^ 63) (hk : k = 229 ∨ k = 231 ∨ k = 227) (h3 : A % 2097152 = 0) (h4 : A + 2097152 ≤ 2 ^ 52) (g : walk m 2 t a q = some r) :
    (r.place = A + a % 2097152) ∧ (k ≠ 227 → r.user = q.user) := by
  rw [walk] at g; dsimp only at g; rw [show bits (12 + 9 * 1) 9 a = bits 21 9 a from rfl, h, show bit 0 e = true by unfold bit; rw [decide_eq_true_eq]; omega, show bit 7 e = true by unfold bit; rw [decide_eq_true_eq]; omega] at g
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.le_refl, Nat.reduceLeDiff, and_true, or_true, ite_true, true_and] at g; have g := Option.some.inj g; subst g
  refine ⟨?_, fun n => ?_⟩
  · show bits 0 52 e / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1) + a % 2 ^ (12 + 9 * 1) = _; unfold bits; omega
  · show (q.user && bit 2 e) = q.user; rw [show bit 2 e = true by unfold bit; rw [decide_eq_true_eq]; omega, Bool.and_true]
include F
/-- **no other address leads into the page of ring 0** -/
theorem tool_alone (T : Tables p m) {a : Nat} {r : Page} (h : translate m p.tables a = some r) (h1 : p.boss ≤ r.place) (h2 : r.place < p.boss + 2097152) : a = r.place := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := F.places.aligned; obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := F.places.low; simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  have W := fun i hi => word_marks F T (i := i) hi
  have not_user : r.user = false := by
    cases u : r.user with
    | false => rfl
    | true =>
      obtain ⟨b, size, f, _, _⟩ := (translate_closed (tables_closed F T) (m' := m) (fun _ _ _ => rfl) a).2 r h u
      unfold Ours.free ours at f; rw [Bool.and_eq_true] at f; have f : b + size ≤ p.boss ∨ p.boss + 2097152 ≤ b := of_decide_eq_true f.1; omega
  unfold translate at h; split at h
  case isFalse => cases h
  rename_i c; unfold canonical at c; rw [decide_eq_true_eq] at c; rw [show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega] at h
  have x4 : bits 39 9 a < 512 := Nat.mod_lt _ (by decide); have x3 : bits 30 9 a < 512 := Nat.mod_lt _ (by decide); have x2 : bits 21 9 a < 512 := Nat.mod_lt _ (by decide)
  have w4 := W (bits 39 9 a) (by omega); unfold Box.ent at w4; rw [if_pos x4] at w4
  by_cases k4 : bits 39 9 a = 0
  case neg => rw [if_neg k4] at w4; rw [step_none (l := 3) (t := p.tables) w4] at h; cases h
  rw [if_pos k4, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w4; rw [step_table (l := 3) (t := p.tables) (A := p.tables + 4096) w4 (.inl rfl) (by omega) (by omega) (by decide)] at h
  have w3 := W (512 + bits 30 9 a) (by omega); rw [show p.tables + (512 + bits 30 9 a) * 8 = p.tables + 4096 + bits (12 + 9 * 2) 9 a * 8 by show _ = p.tables + 4096 + bits 30 9 a * 8; omega] at w3
  unfold Box.ent at w3; rw [if_neg (by omega), if_pos (by omega), show 512 + bits 30 9 a - 512 = bits 30 9 a by omega] at w3
  by_cases k2 : bits 30 9 a = 2
  · -- the four areas: all of them are open to ring 3
    exfalso
    rw [if_pos k2, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w3; rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 8192) w3 (.inl rfl) (by omega) (by omega) (by decide)] at h
    have w2 := W (1024 + bits 21 9 a) (by omega); rw [show p.tables + (1024 + bits 21 9 a) * 8 = p.tables + 8192 + bits 21 9 a * 8 by omega] at w2
    unfold Box.ent at w2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1024 + bits 21 9 a - 1024 = bits 21 9 a by omega] at w2
    have u : ∀ {A : Nat}, A % 4096 = 0 → bit 2 (A + 103) = true := fun h => by unfold bit; rw [decide_eq_true_eq]; omega
    have no : ∀ (A k e : Nat), word m (p.tables + 8192 + bits 21 9 a * 8) = e → (e = A + k ∨ e = A + k + 2 ^ 63) → (k = 229 ∨ k = 231) → A % 2097152 = 0 → A + 2097152 ≤ 2 ^ 52 → False := fun A k e g1 g2 g3 g4 g5 => by
      have := (step_page g1 g2 (by omega) g4 g5 h).2 (by omega); rw [not_user] at this; simp [u (show (p.tables + 4096) % 4096 = 0 by omega), u (show (p.tables + 8192) % 4096 = 0 by omega)] at this
    have high : ∀ (A k : Nat), A % 2097152 = 0 → k < 4096 → k ≠ 0 → marks (A + (k + 2 ^ 63)) = A + (k ||| 0x60) + 2 ^ 63 := fun A k h1 h2 h3 => by
      rw [show A + (k + 2 ^ 63) = A + 2 ^ 63 + k by omega, marks_add (by omega) h2 h3]; omega
    by_cases j0 : bits 21 9 a = 0
    · rw [if_pos j0, marks_add (by omega) (by decide) (by decide)] at w2; exact no _ 229 _ w2 (.inl rfl) (.inl rfl) a2 (by omega)
    rw [if_neg j0] at w2
    by_cases j1 : bits 21 9 a = 8
    · rw [if_pos j1, high p.input 133 a3 (by decide) (by decide)] at w2; exact no _ 229 _ w2 (.inr rfl) (.inl rfl) a3 (by omega)
    rw [if_neg j1] at w2
    by_cases j2 : 16 ≤ bits 21 9 a ∧ bits 21 9 a < 24
    · rw [if_pos j2, high (p.output + (bits 21 9 a - 16) * 2097152) 135 (by omega) (by decide) (by decide)] at w2; exact no _ 231 _ w2 (.inr rfl) (.inr rfl) (by omega) (by omega)
    rw [if_neg j2] at w2
    by_cases j3 : 64 ≤ bits 21 9 a ∧ bits 21 9 a < 64 + p.pages
    · rw [if_pos j3, high (p.work + (bits 21 9 a - 64) * 2097152) 135 (by omega) (by decide) (by decide)] at w2; exact no _ 231 _ w2 (.inr rfl) (.inr rfl) (by omega) (by omega)
    rw [if_neg j3] at w2; rw [step_none (l := 1) (t := p.tables + 8192) w2] at h; cases h
  rw [if_neg k2] at w3
  by_cases k1 : bits 30 9 a = p.boss / 1073741824
  case neg => rw [if_neg k1] at w3; rw [step_none (l := 2) (t := p.tables + 4096) w3] at h; cases h
  rw [if_pos k1, marks_add (by omega) (by decide) (by decide), show 3 ||| 0x60 = 99 by decide] at w3; rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 12288) w3 (.inr rfl) (by omega) (by omega) (by decide)] at h
  have w2 := W (1536 + bits 21 9 a) (by omega); rw [show p.tables + (1536 + bits 21 9 a) * 8 = p.tables + 12288 + bits 21 9 a * 8 by omega] at w2
  unfold Box.ent at w2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 1536 + bits 21 9 a - 1536 = bits 21 9 a by omega] at w2
  by_cases k0 : bits 21 9 a = p.boss / 2097152 % 512
  case neg => rw [if_neg k0] at w2; rw [step_none (l := 1) (t := p.tables + 12288) w2] at h; cases h
  rw [if_pos k0, marks_add (by omega) (by decide) (by decide), show 131 ||| 0x60 = 227 by decide] at w2
  rw [(step_page w2 (.inl rfl) (.inr (.inr rfl)) a1 (by omega) h).1]; clear h w2 w3 w4 W; unfold bits at k4 k1 k0; omega
/-- the window can be any part of that page -/
theorem tool_ident (T : Tables p m) {W : Nat → Bool} (h : ∀ (a : Nat), W a = true → (p.boss ≤ a) ∧ (a < p.boss + 2097152)) : Ident (translate m p.tables) W :=
  ⟨fun a ha => ⟨_, boss_page F T (h a ha).1 (h a ha).2, rfl, rfl, rfl⟩, fun a r e hr => tool_alone F T e (h _ hr).1 (h _ hr).2, fun a ha => by have := h a ha; have := F.places.low.2.1; omega⟩
/-- **no page that our own code touches is open to ring 3**: all 2 MiB in which our code, the segments, the gates, the task state and our stack lie (`Fits.inside`). `up_way`, `down_way` and `start_way` run with a memory that has nothing but a part of these 2 MiB, and the page tables from `once` before its `mov cr3`. So SMEP and SMAP, which add faults only where ring 0 uses a page of ring 3 (3A, 5.6), never stop our code; and since this does not ask for the flag AC, which a program can set and a trap does not clear, no `clac` is needed -/
theorem own_pages (T : Tables p m) {a : Nat} (h1 : p.boss ≤ a) (h2 : a < p.boss + 2097152) : ∃ (g : Page), (translate m p.tables a = some g) ∧ (g.place = a) ∧ (g.user = false) := ⟨_, boss_page F T h1 h2, rfl, rfl⟩
/-- the bytes of our code, and the 224 below the end of the stack -/
def small (w : Gat.Ways) (a : Nat) : Bool := decide ((w.stubs ≤ a ∧ a < w.stubs + 0x1200) ∨ (w.stack - 224 ≤ a ∧ a < w.stack))
/-- **with nano's tables all that `up_way` and `down_way` ask of them is there**: `Good`, and `Ready` with the window `small`; if our bytes lie at `w.stubs`, and the stack apart from everything -/
theorem tool_ready {s : State MachineData} (T : Tables p s.mem) (Gs : Gates w s.mem) (R : Points phys p w s.rights) (code : ∀ (o : Nat) (l : List UInt8), wayLines o = some l → ∀ (i : Nat) (h : i < l.length), s.mem (w.stubs + o + i) = l[i])
    (room : (w.stubs + 0x1200 ≤ p.boss + 2097152) ∧ (p.boss + 224 ≤ w.stack) ∧ (p.boss + 2097152 ≤ p.tables ∨ p.tables + 16384 ≤ p.boss))
    (apart : ∀ (q : Nat), w.stack - 224 ≤ q → q < w.stack → (q < w.stubs ∨ w.stubs + 0x1200 ≤ q) ∧ (q < w.gdt ∨ w.gdt + 56 ≤ q) ∧ (q < w.idt ∨ w.idt + 4096 ≤ q) ∧ (q < w.tss ∨ w.tss + 104 ≤ q)) :
    (Good (ours phys p w) s) ∧ (Ready (small w) (ours phys p w) s) := by
  have l := F.places.low.2.1; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; obtain ⟨r1, r2, r3⟩ := room
  have sm : ∀ (a : Nat), small w a = true → (p.boss ≤ a) ∧ (a < p.boss + 2097152) := fun a h => by unfold small at h; rw [decide_eq_true_eq] at h; omega
  refine ⟨tool_good F T Gs R, ⟨by rw [R.1]; exact tool_ident F T sm, fun q h1 h2 => ?_, ⟨by show w.stubs + 0x2000 < _; omega, fun o l h i hi => ⟨?_, code o l h i hi⟩⟩, ⟨by show 224 ≤ w.stack; omega, by show w.stack < _; omega, by show w.stack ≤ _; omega, fun q h1 h2 => ⟨?_, (apart q h1 h2).1⟩⟩, fun q h1 h2 => (apart q h1 h2).2⟩⟩
  · have h1 : p.tables ≤ q := h1; have h2 : q < p.tables + 16384 := h2
    cases z : small w q with | false => rfl | true => have := sm q z; omega
  · have := way_end h; show small w (w.stubs + o + i) = true; unfold small; rw [decide_eq_true_eq]; omega
  · have h1 : w.stack - 224 ≤ q := h1; have h2 : q < w.stack := h2; unfold small; rw [decide_eq_true_eq]; omega
end
end Level
