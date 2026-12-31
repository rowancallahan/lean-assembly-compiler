-- SPDX-License-Identifier: GPL-2.0-only
import Desk
/-! # About the specification: the rectangles, who may draw where, who gets a key
Each promise is a property of a manager, `Tiled`, `Confined`, `FocusOnly`; ours has it, and one with a mistake has not. -/
namespace Desk
/-! ## (b) the rectangles -/
theorem has_iff (r : Rect) (a b : Nat) : r.has a b = true ↔ (r.x ≤ a ∧ a < r.x + r.w) ∧ (r.y ≤ b ∧ b < r.y + r.h) := by simp [Rect.has]
/-- how many of these rectangles have pixel (`a`, `b`) -/
def owners (rs : List Rect) (a b : Nat) : Nat := (rs.filter (·.has a b)).length
/-- a way to lay out: every pixel of the room lies in exactly one rectangle; no rectangle reaches beyond the room -/
def Tiled (lay : Tree → Rect → List Rect) : Prop := ∀ (t : Tree) (r : Rect),
  (∀ a b, owners (lay t r) a b = if r.has a b then 1 else 0) ∧ ∀ q ∈ lay t r, (r.x ≤ q.x ∧ q.x + q.w ≤ r.x + r.w) ∧ (r.y ≤ q.y ∧ q.y + q.h ≤ r.y + r.h)
theorem owners_append (l q : List Rect) (a b : Nat) : owners (l ++ q) a b = owners l a b + owners q a b := by simp [owners]
theorem rects_tiled : Tiled Tree.rects := by
  intro t; induction t with
  | pane p => intro r; refine ⟨fun a b => ?_, fun q hq => ?_⟩
              · by_cases h : r.has a b <;> simp [Tree.rects, owners, h]
              · simp only [Tree.rects, List.mem_singleton] at hq; subst hq; omega
  | beside l q hl hq =>
    intro r; have h1 := hl ⟨r.x, r.y, r.w / 2, r.h⟩; have h2 := hq ⟨r.x + r.w / 2, r.y, r.w - r.w / 2, r.h⟩
    refine ⟨fun a b => ?_, fun k hk => ?_⟩
    · rw [Tree.rects, owners_append, h1.1, h2.1]; simp only [has_iff]; (repeat' split) <;> omega
    · rw [Tree.rects, List.mem_append] at hk; rcases hk with hk | hk
      · have := h1.2 k hk; dsimp only at this; omega
      · have := h2.2 k hk; dsimp only at this; omega
  | above l q hl hq =>
    intro r; have h1 := hl ⟨r.x, r.y, r.w, r.h / 2⟩; have h2 := hq ⟨r.x, r.y + r.h / 2, r.w, r.h - r.h / 2⟩
    refine ⟨fun a b => ?_, fun k hk => ?_⟩
    · rw [Tree.rects, owners_append, h1.1, h2.1]; simp only [has_iff]; (repeat' split) <;> omega
    · rw [Tree.rects, List.mem_append] at hk; rcases hk with hk | hk
      · have := h1.2 k hk; dsimp only at this; omega
      · have := h2.2 k hk; dsimp only at this; omega
/-- **(b) after any keys and ticks, each pixel of the screen lies in the rectangle of exactly one pane, and no rectangle reaches beyond the screen** -/
theorem tiled (F : Files) (w h : Nat) (s : State) (es : List Event) :
    let rs := (after F w h s es).tree.rects ⟨0, 0, w, h⟩
    (∀ a b, owners rs a b = if a < w ∧ b < h then 1 else 0) ∧ ∀ q ∈ rs, q.x + q.w ≤ w ∧ q.y + q.h ≤ h := by
  have h := rects_tiled (after F w h s es).tree ⟨0, 0, w, h⟩
  refine ⟨fun a b => ?_, fun q hq => ?_⟩
  · rw [h.1]; simp [has_iff]
  · have := h.2 q hq; dsimp only at this; omega
/-- as many rectangles as panes -/
theorem rects_count (t : Tree) : ∀ r, (t.rects r).length = t.count := by
  induction t with
  | pane p => intro r; rfl
  | beside l q hl hq => intro r; simp [Tree.rects, Tree.count, Tree.panes, hl, hq]
  | above l q hl hq => intro r; simp [Tree.rects, Tree.count, Tree.panes, hl, hq]
/-- a mistake: each half gets `n / 2 + d` pixels -/
def halves (d : Nat) : Tree → Rect → List Rect
  | .pane _, r => [r]
  | .beside l q, r => halves d l ⟨r.x, r.y, r.w / 2 + d, r.h⟩ ++ halves d q ⟨r.x + r.w / 2, r.y, r.w / 2 + d, r.h⟩
  | .above l q, r => halves d l ⟨r.x, r.y, r.w, r.h / 2 + d⟩ ++ halves d q ⟨r.x, r.y + r.h / 2, r.w, r.h / 2 + d⟩
/-- of three pixels in a row the third one belongs to nobody -/
theorem halves_leave_a_gap : ¬ Tiled (halves 0) := fun h => absurd ((h (.beside (.pane list) (.pane list)) ⟨0, 0, 3, 1⟩).1 2 0) (by decide)
/-- the second one belongs to two -/
theorem halves_overlap : ¬ Tiled (halves 1) := fun h => absurd ((h (.beside (.pane list) (.pane list)) ⟨0, 0, 3, 1⟩).1 1 0) (by decide)

/-! ## (a) a pane draws nowhere else -/
/-- a manager makes a picture from what the panes draw, a layout and the size of the screen. If one pane, `i`, draws anything else, or something wild, no pixel outside of its rectangle changes -/
def Confined (show' : (Nat → Drawing) → List Rect → Nat → Nat → Colour) : Prop := ∀ (draw draw' : Nat → Drawing) (rs : List Rect) (i a b : Nat),
  (∀ j, j ≠ i → draw' j = draw j) → (rs.getD i ⟨0, 0, 0, 0⟩).has a b = false → show' draw' rs a b = show' draw rs a b
/-- **(a)** -/
theorem confined : Confined picture := by
  intro draw draw' rs i a b same out; unfold picture
  cases h : rs.findIdx? (·.has a b) with
  | none => rfl
  | some j =>
    by_cases e : j = i
    · subst e; obtain ⟨hj, hh, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at out; simp [hh] at out
    · simp only [same j e]
/-- a mistake: each pane is drawn one pixel too wide -/
theorem too_wide_is_not_confined : ¬ Confined fun draw rs a b => picture draw (rs.map fun r => { r with w := r.w + 1 }) a b := fun h =>
  absurd (h (fun _ _ _ _ _ => 0) (fun i _ _ _ _ => if i = 0 then 1 else 0) [⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 1⟩] 0 1 0 (fun j hj => by funext _ _ _ _; simp [hj]) (by decide)) (by decide)
/-- where rectangles do not overlap, the picture is what the pane there draws -/
theorem picture_is (draw : Nat → Drawing) (rs : List Rect) (i a b : Nat) (hi : i < rs.length) (h : rs[i].has a b = true) (one : owners rs a b = 1) :
    picture draw rs a b = draw i rs[i].w rs[i].h (a - rs[i].x) (b - rs[i].y) := by
  have f : rs.findIdx? (·.has a b) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.2 ⟨hi, h, fun j hj hh => ?_⟩
    -- two of them would be two
    have e : rs = rs.take i ++ rs[i] :: rs.drop (i + 1) := by simp
    rw [e] at one; simp only [owners, List.filter_append, List.length_append, List.filter_cons, h, if_true, List.length_cons] at one
    have : rs[j] ∈ (rs.take i).filter (·.has a b) := List.mem_filter.2 ⟨List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩, hh⟩
    have := List.length_pos_of_mem this; omega
  simp [picture, f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## (c) who gets a key -/
theorem count_pos (t : Tree) : 0 < t.count := by induction t with | pane p => exact Nat.one_pos | beside l r hl hr => simp only [Tree.count, Tree.panes, List.length_append] at *; omega | above l r hl hr => simp only [Tree.count, Tree.panes, List.length_append] at *; omega
theorem change_panes (f : Pane → Tree) (t : Tree) : ∀ i, i < t.count → (t.change f i).panes = t.panes.take i ++ (f (t.panes.getD i list)).panes ++ t.panes.drop (i + 1) := by
  have two : ∀ (l r : Tree), (∀ i, i < l.count → (l.change f i).panes = l.panes.take i ++ (f (l.panes.getD i list)).panes ++ l.panes.drop (i + 1)) →
      (∀ i, i < r.count → (r.change f i).panes = r.panes.take i ++ (f (r.panes.getD i list)).panes ++ r.panes.drop (i + 1)) → ∀ i, i < (l.panes ++ r.panes).length →
      (if i < l.count then (l.change f i).panes ++ r.panes else l.panes ++ (r.change f (i - l.count)).panes) = (l.panes ++ r.panes).take i ++ (f ((l.panes ++ r.panes).getD i list)).panes ++ (l.panes ++ r.panes).drop (i + 1) := by
    intro l r hl hr i hi; rw [List.length_append] at hi; unfold Tree.count at *
    by_cases c : i < l.panes.length
    · rw [if_pos c, hl i c, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left c, List.append_assoc]
    · rw [if_neg c, hr _ (by omega), List.take_append, List.take_of_length_le (show l.panes.length ≤ i by omega), List.drop_append, List.drop_of_length_le (show l.panes.length ≤ i + 1 by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show l.panes.length ≤ i by omega), List.append_assoc, List.nil_append]; rw [show i + 1 - l.panes.length = i - l.panes.length + 1 by omega]
  induction t with
  | pane p => intro i hi; obtain rfl : i = 0 := by simp [Tree.count, Tree.panes] at hi; exact hi
              simp [Tree.change, Tree.panes]
  | beside l r hl hr => intro i hi; have := two l r hl hr i hi; rw [Tree.change]; split <;> simp_all [Tree.panes]
  | above l r hl hr => intro i hi; have := two l r hl hr i hi; rw [Tree.change]; split <;> simp_all [Tree.panes]
theorem change_pane (g : Pane → Pane) (t : Tree) (i : Nat) (h : i < t.count) : (t.change (fun p => .pane (g p)) i).panes = t.panes.set i (g (t.panes.getD i list)) := by
  rw [change_panes _ t i h, List.set_eq_take_append_cons_drop, if_pos (show i < t.panes.length from h)]; simp [Tree.panes]
/-- a pane that shows something else has the same rectangle -/
theorem change_rects (g : Pane → Pane) (t : Tree) : ∀ i r, (t.change (fun p => .pane (g p)) i).rects r = t.rects r := by
  induction t with
  | pane p => intro i r; rfl
  | beside l q hl hq => intro i r; rw [Tree.change]; split <;> simp [Tree.rects, hl, hq]
  | above l q hl hq => intro i r; rw [Tree.change]; split <;> simp [Tree.rects, hl, hq]
def managers : List Nat := [9, 22, 19, 23, 24]
/-- a way to go on after a key: one that is not the manager's changes at most the pane with the focus, and no rectangle -/
def FocusOnly (go : Files → Nat → Nat → State → Event → State) : Prop := ∀ (F : Files) (w h : Nat) (s : State) (k : Nat), s.focus < s.tree.count → k ∉ managers →
  let s' := go F w h s (.key k)
  (s'.focus = s.focus ∧ s'.time = s.time) ∧ (s'.tree.panes = s.tree.panes.set s.focus ((s.tree.panes.getD s.focus list).key F k) ∧ ∀ r, s'.tree.rects r = s.tree.rects r)
/-- **(c)** -/
theorem focus_only : FocusOnly next := by
  intro F w h s k hf hk; simp only [managers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk; obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  simp only [next, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  exact ⟨by simp, change_pane _ _ _ hf, change_rects _ _ _⟩
/-- so every other pane is as it was -/
theorem others_stay (F : Files) (w h : Nat) (s : State) (k : Nat) (hf : s.focus < s.tree.count) (hk : k ∉ managers) (j : Nat) (hj : j ≠ s.focus) :
    (next F w h s (.key k)).tree.panes[j]? = s.tree.panes[j]? := by
  rw [(focus_only F w h s k hf hk).2.1, List.getElem?_set_ne (Ne.symm hj)]
/-- a mistake: every pane gets the key -/
def Tree.all (f : Pane → Pane) : Tree → Tree
  | .pane p => .pane (f p) | .beside l r => .beside (l.all f) (r.all f) | .above l r => .above (l.all f) (r.all f)
theorem key_to_all_is_not_focus_only : ¬ FocusOnly fun F _ _ s e => match e with | .key k => { s with tree := s.tree.all (Pane.key F · k) } | .tick t => { s with time := t } := fun h =>
  absurd (h ⟨9, fun _ => 0, fun _ => 0⟩ 9 9 ⟨[], 0, .beside (.pane list) (.pane list)⟩ 106 (by decide) (by decide)).2.1 (by decide)
theorem close_panes (t : Tree) : ∀ i, i < t.count → 1 < t.count → (t.close i).panes = t.panes.eraseIdx i := by
  have one : ∀ (l : List Pane) , l.length = 1 → l.eraseIdx 0 = [] := by intro l h; match l, h with | [a], _ => rfl
  have two : ∀ (l r : Tree), (∀ i, i < l.count → 1 < l.count → (l.close i).panes = l.panes.eraseIdx i) → (∀ i, i < r.count → 1 < r.count → (r.close i).panes = r.panes.eraseIdx i) → ∀ i, i < (l.panes ++ r.panes).length →
      (if l.count = 1 ∧ i = 0 then r.panes else if r.count = 1 ∧ i = l.count then l.panes else if i < l.count then (l.close i).panes ++ r.panes else l.panes ++ (r.close (i - l.count)).panes) = (l.panes ++ r.panes).eraseIdx i := by
    intro l r hl hr i hi; have pl := count_pos l; have pr := count_pos r; rw [List.length_append] at hi; unfold Tree.count at *
    by_cases c : i < l.panes.length
    · rw [List.eraseIdx_append_of_lt_length c]
      by_cases c1 : l.panes.length = 1 ∧ i = 0
      · rw [if_pos c1, c1.2, one _ c1.1]; rfl
      · rw [if_neg c1, if_neg (by omega), if_pos c, hl i c (by omega)]
    · rw [List.eraseIdx_append_of_length_le (by omega), if_neg (by omega)]
      by_cases c2 : r.panes.length = 1 ∧ i = l.panes.length
      · rw [if_pos c2, show i - l.panes.length = 0 by omega, one _ c2.1, List.append_nil]
      · rw [if_neg c2, if_neg c, hr _ (by omega) (by omega)]
  induction t with
  | pane p => intro i _ h; simp [Tree.count, Tree.panes] at h
  | beside l r hl hr => intro i hi _; rw [Tree.panes, ← two l r hl hr i hi, Tree.close]; (repeat' split) <;> rfl
  | above l r hl hr => intro i hi _; rw [Tree.panes, ← two l r hl hr i hi, Tree.close]; (repeat' split) <;> rfl
theorem swap_panes (t : Tree) (i j : Nat) (hi : i < t.count) (hj : j < t.count) : (t.swap i j).panes = (t.panes.set i (t.panes.getD j list)).set j (t.panes.getD i list) := by
  have a := change_pane (fun _ => t.panes.getD j list) t i hi
  rw [Tree.swap, change_pane (fun _ => t.panes.getD i list) _ j (by rw [Tree.count, a, List.length_set]; exact hj), a]
/-- **what the manager's own keys do with the panes**: nothing; a new list behind the one with the focus; the one with the focus goes; two change places. None gets another state -/
theorem managers_keys (F : Files) (w h : Nat) (s : State) (hf : s.focus < s.tree.count) :
    ((next F w h s (.key 9)).tree = s.tree ∧ ∀ k, k = 22 ∨ k = 19 → (next F w h s (.key k)) = s ∨ (next F w h s (.key k)).tree.panes = s.tree.panes.take (s.focus + 1) ++ list :: s.tree.panes.drop (s.focus + 1)) ∧
    ((next F w h s (.key 23)).tree.panes = (if s.tree.count = 1 then [list] else s.tree.panes.eraseIdx s.focus) ∧
     (s.tree.count = 1 ∨ let j := (next F w h s (.key 24)).focus; (next F w h s (.key 24)).tree.panes = (s.tree.panes.set s.focus (s.tree.panes.getD j list)).set j (s.tree.panes.getD s.focus list))) := by
  have here : s.tree.panes.take s.focus ++ [s.tree.panes.getD s.focus list] = s.tree.panes.take (s.focus + 1) := by
    unfold Tree.count at hf; rw [List.take_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]; rfl
  refine ⟨⟨rfl, fun k hk => ?_⟩, ?_, ?_⟩
  · rcases hk with rfl | rfl <;> simp only [next, reduceIte, Nat.reduceEqDiff] <;> split
    · refine .inr ?_; rw [change_panes _ _ _ hf, ← here]; simp [Tree.panes]
    · exact .inl rfl
    · refine .inr ?_; rw [change_panes _ _ _ hf, ← here]; simp [Tree.panes]
    · exact .inl rfl
  · simp only [next, reduceIte, Nat.reduceEqDiff]; split
    · next h => cases e : s.tree with
      | pane p => rfl
      | beside l r => have := count_pos l; have := count_pos r; rw [e] at h; simp only [Tree.count, Tree.panes, List.length_append] at *; omega
      | above l r => have := count_pos l; have := count_pos r; rw [e] at h; simp only [Tree.count, Tree.panes, List.length_append] at *; omega
    · exact close_panes _ _ hf (by omega)
  · by_cases h1 : s.tree.count = 1
    · exact .inl h1
    · refine .inr ?_; simp only [next, reduceIte, Nat.reduceEqDiff, if_neg h1]; exact swap_panes _ _ _ hf (by split <;> omega)
end Desk
