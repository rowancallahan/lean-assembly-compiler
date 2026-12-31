-- SPDX-License-Identifier: GPL-2.0-only
import Checked
/-! # The text pane does not deceive: each promise with a mistake for which it is false -/
namespace Desk
open Look
/-- **a pane with a text draws `textPane` of the bytes of the file** (`textOf`), from the present line and column on. With `screen_is`: this is on the screen at each wait -/
theorem text_shown (x : List UInt8) (p : Pane) (k : (filesOf x).kind p.what = 3) (few : four x 520 ≤ 256) : inner x p = textPane (fontOf x 528) (textOf x p.what) p.pos := by
  have hp : p.what < four x 520 := Classical.byContradiction fun c => by have : (filesOf x).kind p.what = 0 := if_neg c; rw [this] at k; cases k
  have K : (filesOf x).kind p.what = four x (four x 516 + 20 * p.what) := if_pos hp
  have t := four_lt x 516; funext w h a b
  unfold inner; dsimp only; rw [ent_eq x _ (by omega), l4_u x (small_big (by omega)), ← K, k]; rfl

/-! ## Two lines that differ look different -/
def Honest (look : Text × Bool → List Cell) : Prop := ∀ l l', look l = look l' → l = l'
theorem lines_honest : Honest lineCells := by
  rintro ⟨l, n⟩ ⟨l', n'⟩ h; have T : ∀ n : Bool, Tail (if n then [] else [⟨37, true⟩]) := fun n => by cases n; exact .inr (.inr rfl); exact .inl rfl
  obtain ⟨h1, h2⟩ := draw_inj l 0 l' _ _ (T n) (T n') h
  have : n = n' := by cases n <;> cases n' <;> first | rfl | cases h2
  rw [h1, this]
/-- a mistake, and how the first version was: a dot for every byte that is no letter -/
theorem dots_are_not : ¬ Honest fun l => l.1.map fun b => ⟨if 32 ≤ b ∧ b < 127 then b else 46, false⟩ := fun h => absurd (h ([27], true) ([46], true) (by decide)) (by decide)

/-! ## A plain letter is a byte of the file; all else is a mark -/
/-- what is shown plain stands in the line, and is a letter or a space -/
def Plain (look : Text × Bool → List Cell) : Prop := ∀ l, ∀ c ∈ look l, c.dim = false → c.letter ∈ l.1 ∧ (32 ≤ c.letter ∧ c.letter < 127)
theorem draw_plain (t : Text) : ∀ p, ∀ c ∈ draw p t, (c.dim = false → c.letter ∈ t ∧ (32 ≤ c.letter ∧ c.letter < 127)) ∧ (c.dim = true → Good c) := by
  induction t with
  | nil => intro p c h; cases h
  | cons b t ih =>
    intro p c h; rw [draw_cons, List.mem_append] at h; rcases h with h | h
    · unfold group at h; split at h
      · next k => simp only [List.mem_singleton] at h; subst h; refine ⟨fun _ => ⟨by simp, ?_⟩, fun h => (by cases h)⟩
                  rcases k with k | k
                  · exact ⟨UInt8.le_of_lt k.1, k.2⟩
                  · rw [k.1]; decide
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h; exact ⟨fun h => (by cases h), fun _ => marks_good p b d hd⟩
    · have := ih _ c h; exact ⟨fun k => ⟨List.mem_cons_of_mem _ (this.1 k).1, (this.1 k).2⟩, this.2⟩
theorem lines_plain : Plain lineCells := by
  intro l c h k; unfold lineCells at h; rw [List.mem_append] at h; rcases h with h | h
  · exact (draw_plain l.1 0 c h).1 k
  · split at h; cases h; rw [List.mem_singleton] at h; subst h; cases k
/-- a mistake: the marks in the look of letters -/
theorem white_marks_are_not : ¬ Plain fun l => (lineCells l).map fun c => ⟨c.letter, false⟩ := fun h => absurd (h ([27], true) ⟨92, false⟩ (by decide) rfl).1 (by decide)

/-! ## And on the screen -/
/-- no two letters of the font have the same pixels, and none but the space is empty -/
def Clear (f : Font) : Prop := (∀ c i j, f.ink c i j < 256) ∧ ((∀ c, 32 < c → c < 127 → ∃ i < f.wide, ∃ j < f.high, f.ink c i j ≠ 0) ∧
  ∀ c d, 32 ≤ c → c < 127 → 32 ≤ d → d < 127 → c ≠ d → ∃ i < f.wide, ∃ j < f.high, f.ink c i j ≠ f.ink d i j)
/-- what a cell of the pane says: a letter and one of three looks -/
def Show.says : Show → Nat × Nat
  | .cell c => (c.letter.toNat, if c.dim then 1 else 0) | .left => (60, 2) | .right => (62, 2) | .nothing => (32, 0)
/-- as `lineCells` gives them -/
def Show.Fine : Show → Prop
  | .cell c => (32 ≤ c.letter.toNat ∧ c.letter.toNat < 127) ∧ (c.dim = true → 32 < c.letter.toNat) | _ => True
theorem column_fine (l : Text × Bool) (c n i : Nat) : (column (lineCells l) c n i).Fine := by
  unfold column; split; trivial
  split; trivial
  split
  · next k e =>
    have h := List.mem_of_getElem? e; unfold lineCells at h; rw [List.mem_append] at h; unfold Show.Fine
    have w : 32 < k.letter ∧ k.letter < 127 → 32 < k.letter.toNat ∧ k.letter.toNat < 127 := fun h => ⟨UInt8.lt_iff_toNat_lt.1 h.1, UInt8.lt_iff_toNat_lt.1 h.2⟩
    rcases h with h | h
    · have := draw_plain l.1 0 k h; cases d : k.dim
      · have := (this.1 d).2; exact ⟨⟨UInt8.le_iff_toNat_le.1 this.1, UInt8.lt_iff_toNat_lt.1 this.2⟩, fun h => (by rw [d] at h; cases h)⟩
      · have := w (this.2 d); exact ⟨⟨by omega, this.2⟩, fun _ => this.1⟩
    · split at h; cases h; rw [List.mem_singleton] at h; subst h; exact ⟨by decide, fun _ => by decide⟩
  · trivial
def mask (k : Nat) : Nat := if k = 0 then 65793 else if k = 1 then 257 else 65536
/-- **cells that look the same say the same**: no mark can be taken for a letter, nor for another mark -/
theorem looks_differ (f : Font) (C : Clear f) (s s' : Show) (hs : s.Fine) (hs' : s'.Fine) (same : ∀ i < f.wide, ∀ j < f.high, s.ink f i j = s'.ink f i j) : s.says = s'.says := by
  have I : ∀ (s : Show) i j, s.ink f i j = u (f.ink s.says.1 i j * mask s.says.2) := by
    intro s i j; rw [← u_mul]; cases s with
    | cell c => obtain ⟨b, d⟩ := c; cases d <;> rfl
    | left => rfl | right => rfl | nothing => rfl
  have F : ∀ s : Show, s.Fine → (32 ≤ s.says.1 ∧ s.says.1 < 127) ∧ (s.says.2 < 3 ∧ (s.says.2 ≠ 0 → 32 < s.says.1)) := by
    intro s h; cases s with
    | cell c => obtain ⟨b, d⟩ := c; cases d
                · exact ⟨h.1, (by show _ < 3; exact (by decide : (0:Nat) < 3)), fun h => absurd rfl h⟩
                · exact ⟨h.1, (by show _ < 3; exact (by decide : (1:Nat) < 3)), fun _ => h.2 rfl⟩
    | left => decide | right => decide | nothing => decide
  have h1 := F s hs; have h2 := F s' hs'
  have same : ∀ i < f.wide, ∀ j < f.high, f.ink s.says.1 i j * mask s.says.2 = f.ink s'.says.1 i j * mask s'.says.2 := by
    intro i hi j hj; have := same i hi j hj; rw [I, I] at this; have b1 := C.1 s.says.1 i j; have b2 := C.1 s'.says.1 i j
    have m : ∀ k, mask k ≤ 65793 := fun k => by unfold mask; (repeat' split) <;> omega
    have c1 := Nat.mul_le_mul (Nat.le_of_lt b1) (m s.says.2); have c2 := Nat.mul_le_mul (Nat.le_of_lt b2) (m s'.says.2)
    rwa [u_inj (by unfold BIG; omega) (by unfold BIG; omega)] at this
  generalize s.says = a at *; generalize s'.says = b at *; obtain ⟨a, k⟩ := a; obtain ⟨b, l⟩ := b; dsimp only at *
  by_cases kl : k = l
  · subst kl; by_cases ab : a = b
    · rw [ab]
    · obtain ⟨i, hi, j, hj, ne⟩ := C.2.2 a b h1.1.1 h1.1.2 h2.1.1 h2.1.2 ab
      exact absurd (Nat.eq_of_mul_eq_mul_right (by unfold mask; (repeat' split) <;> decide) (same i hi j hj)) ne
  · exfalso      -- other colours: then both would be empty
    have z : ∀ i < f.wide, ∀ j < f.high, f.ink a i j = 0 ∧ f.ink b i j = 0 := by
      intro i hi j hj; have := same i hi j hj; have b1 := C.1 a i j; have b2 := C.1 b i j
      have k3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      have l3 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases k3 with rfl | rfl | rfl <;> rcases l3 with rfl | rfl | rfl <;> simp only [show mask 0 = 65793 from rfl, show mask 1 = 257 from rfl, show mask 2 = 65536 from rfl] at this <;> first | exact absurd rfl kl | omega
    by_cases k0 : k = 0
    · obtain ⟨i, hi, j, hj, ne⟩ := C.2.1 b (h2.2.2 (by omega)) h2.1.2; exact ne (z i hi j hj).2
    · obtain ⟨i, hi, j, hj, ne⟩ := C.2.1 a (h1.2.2 k0) h1.1.2; exact ne (z i hi j hj).1
/-- `Clear` as something that can be computed: desk/test/Table.lean does it for the font in the image -/
def clear (f : Font) : Bool := (List.range' 33 94).all (fun c => (List.range f.wide).any fun i => (List.range f.high).any fun j => f.ink c i j != 0) &&
  (List.range' 32 95).all fun c => (List.range' 32 95).all fun d => c == d || (List.range f.wide).any fun i => (List.range f.high).any fun j => f.ink c i j != f.ink d i j
theorem clear_is (x : List UInt8) (p : Nat) (h : clear (fontOf x p) = true) : Clear (fontOf x p) := by
  simp only [clear, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, List.mem_range'_1, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  refine ⟨fun c i j => ?_, fun c h1 h2 => h.1 c (by omega), fun c d h1 h2 h3 h4 ne => (h.2 c (by omega) d (by omega)).resolve_left ne⟩
  unfold fontOf; dsimp only; split; exact at_lt ..; decide
/-- a font for which it is false: all letters are the same block -/
theorem blocks_are_not_clear : ¬ Clear ⟨1, 1, fun _ _ _ => 255⟩ := fun h => by obtain ⟨_, _, _, _, ne⟩ := h.2.2 65 66 (by decide) (by decide) (by decide) (by decide) (by decide); exact ne rfl

/-! ## Only whole lines -/
def Whole (pane : Font → Text → Nat → Drawing) : Prop := ∀ f t pos w h a b, h < f.high * (b / f.high + 1) → pane f t pos w h a b = 0
theorem only_whole : Whole textPane := by intro f t pos w h a b k; unfold textPane; rw [if_neg (by omega)]
/-- a mistake, and how the first version was: the pane is taken for higher than it is, and its edge cuts a line -/
theorem half_is_not : ¬ Whole fun f t pos w h a b => textPane f t pos w (h + f.high) a b := fun h => absurd (h ⟨1, 2, fun _ _ _ => 1⟩ [65] 0 1 1 0 0 (by decide)) (by decide +kernel)
end Desk
