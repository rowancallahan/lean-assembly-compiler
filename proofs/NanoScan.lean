-- SPDX-License-Identifier: GPL-2.0-only
import NanoFine
/-! # nano = Lean, 21: one directory of the path, place by place -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
/-! ## The free places, one after the other -/
def e0 (s : Slot) : UInt8 := s.e.getD 0 0
/-- each place, with the one before it -/
def pairs : Option Slot → List Slot → List (Slot × Option Slot)
  | _, [] => []
  | p, s :: t => (s, p) :: pairs (some s) t
/-- each place, with the ones behind and before it -/
def trips : Option Slot → List Slot → List (Slot × Option Slot × Option Slot)
  | _, [] => []
  | p, s :: t => (s, t.head?, p) :: trips (some s) t
def freeB (s : Slot) : Bool := decide (e0 s = 0 ∨ e0 s = 0xE5)
def cands (l : List Slot) : List (Slot × Option Slot) := (pairs none l).filter fun c => freeB c.1
def goodB (a : Name) (c : Slot × Option Slot) : Bool := match c.2 with | some p => !pieceB a p | none => true
theorem pairs_snoc (s : Slot) : ∀ (l : List Slot) (p : Option Slot), pairs p (l ++ [s]) = pairs p l ++ [(s, l.getLast?.or p)]
  | [], p => rfl
  | [b], p => rfl
  | b :: c :: l, p => by
    have := pairs_snoc s (c :: l) (some b)
    rw [List.cons_append, pairs, this, pairs, List.cons_append]; congr 3
theorem cands_snoc (l : List Slot) (s : Slot) : cands (l ++ [s]) = cands l ++ if freeB s then [(s, l.getLast?)] else [] := by
  unfold cands; rw [pairs_snoc, List.filter_append]; congr 1; cases h : freeB s <;> simp [h]
theorem zip_trips : ∀ (l : List Slot) (p : Option Slot), l.zip (((l.drop 1).map some ++ [none]).zip (p :: l.map some)) = trips p l
  | [], _ => rfl
  | [s], _ => rfl
  | s :: b :: l, p => by
    have := zip_trips (b :: l) (some s)
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.cons_append, List.zip_cons_cons, trips, List.head?_cons] at this ⊢; rw [this]
theorem trips_pairs : ∀ (l : List Slot) (p : Option Slot), (trips p l).map (fun t => (t.1, t.2.2)) = pairs p l
  | [], _ => rfl
  | s :: l, p => by rw [trips, List.map_cons, trips_pairs l, pairs]
theorem zip_take' {α β : Type} (k : Nat) : ∀ (l : List α) (w : List β), (l.take k).zip w = (l.zip w).take k := by
  induction k with
  | zero => intro l w; simp
  | succ k ih => intro l w; cases l with
    | nil => simp
    | cons a l => cases w with
      | nil => simp
      | cons b w => simp [ih]
theorem trips_end {z : Slot} {Y : List Slot} : ∀ (X : List Slot) (p : Option Slot), (∀ s ∈ X, e0 s ≠ 0) → ∀ t ∈ (trips p (X ++ z :: Y)).take (X.length + 1), e0 t.1 = 0 → t.2.1 = Y.head?
  | [], p, _, t, m, _ => by simp [trips] at m; rw [m]
  | s :: X, p, l, t, m, h => by
    rw [List.cons_append, trips, List.length_cons, List.take_succ_cons, List.mem_cons] at m
    rcases m with m | m
    · rw [m] at h; exact absurd h (l s (by simp))
    · exact trips_end X _ (fun s m => l s (by simp [m])) t m h
theorem pairs_take (k : Nat) : ∀ (l : List Slot) (p : Option Slot), (pairs p l).take k = pairs p (l.take k) := by
  induction k with
  | zero => intro l p; cases l <;> simp [pairs]
  | succ k ih => intro l p; cases l with
    | nil => rfl
    | cons s l => rw [pairs, List.take_succ_cons, List.take_succ_cons, pairs, ih]
/-- the first good place, else the first one -/
def choice (a : Name) (l : List Slot) : Option (Slot × Option Slot) := ((cands l).filter (goodB a) ++ cands l).head?
theorem room_trips (a : Name) (l : List Slot) : let T := (trips none l).take ((l.takeWhile (·.e.getD 0 0 != 0)).length + 1)
    room a l = (((T.filter fun t => freeB t.1).filter fun t => goodB a (t.1, t.2.2)) ++ T.filter fun t => freeB t.1).head?.map fun t => (t.1, t.2.1) := by
  dsimp only; unfold room; dsimp only
  have e : (((l.drop 1).map some).append [none]) = (l.drop 1).map some ++ [none] := rfl
  rw [List.map_drop, ← List.map_drop, e, zip_take', zip_trips]
  congr 3
theorem room_head (a : Name) (l : List Slot) (k : Nat) : let T := (trips none l).take k
    (((T.filter fun t => freeB t.1).filter fun t => goodB a (t.1, t.2.2)) ++ T.filter fun t => freeB t.1).head?.map (fun t => (t.1, t.2.2)) = choice a (l.take k) := by
  dsimp only; unfold choice cands; rw [← pairs_take, ← trips_pairs, ← List.map_take, ← List.head?_map, List.map_append, List.filter_map, List.filter_map]; rfl
/-- the directory has an end `z` -/
theorem room_end (a : Name) {X Y : List Slot} {z : Slot} (lv : ∀ s ∈ X, e0 s ≠ 0) (h : e0 z = 0) :
    (room a (X ++ z :: Y) = none ↔ choice a (X ++ [z]) = none) ∧ ∀ s q, room a (X ++ z :: Y) = some (s, q) → (∃ p, choice a (X ++ [z]) = some (s, p)) ∧ (e0 s = 0 → q = Y.head?) := by
  have tw : (X ++ z :: Y).takeWhile (·.e.getD 0 0 != 0) = X := by
    rw [List.takeWhile_append_of_pos (fun s m => by simpa [e0] using lv s m), List.takeWhile_cons_of_neg (by simpa [e0] using h), List.append_nil]
  have r := room_trips a (X ++ z :: Y); have c := room_head a (X ++ z :: Y) (X.length + 1); dsimp only at r c
  rw [tw] at r; rw [show (X ++ z :: Y).take (X.length + 1) = X ++ [z] by rw [List.take_append, List.take_of_length_le (by omega)]; simp] at c
  have te := trips_end (z := z) (Y := Y) X none lv
  generalize (trips none (X ++ z :: Y)).take (X.length + 1) = T at r c te
  rw [r, ← c]; refine ⟨by simp only [Option.map_eq_none_iff], fun s q h => ?_⟩
  obtain ⟨t, t1, t2⟩ := Option.map_eq_some_iff.1 h
  injection t2 with t2 t3; subst t2; subst t3
  refine ⟨⟨t.2.2, by rw [t1]; rfl⟩, fun z0 => te t ?_ z0⟩
  have := List.mem_of_mem_head? t1
  simp only [List.mem_append, List.mem_filter] at this; rcases this with m | m
  · exact m.1.1
  · exact m.1
/-- it has no end -/
theorem room_full (a : Name) {X : List Slot} (lv : ∀ s ∈ X, e0 s ≠ 0) :
    (room a X = none ↔ choice a X = none) ∧ ∀ s q, room a X = some (s, q) → (∃ p, choice a X = some (s, p)) ∧ e0 s ≠ 0 := by
  have tw : X.takeWhile (·.e.getD 0 0 != 0) = X := by
    have := List.takeWhile_append_of_pos (p := fun s : Slot => s.e.getD 0 0 != 0) (l₁ := X) (l₂ := []) (fun s m => by simpa [e0] using lv s m); simpa using this
  have r := room_trips a X; have c := room_head a X (X.length + 1); dsimp only at r c
  rw [tw] at r; rw [List.take_of_length_le (l := X) (by omega)] at c
  have mem : ∀ t ∈ (trips none X).take (X.length + 1), t.1 ∈ X := fun t m => by
    have g : ∀ (l : List Slot) p, ∀ t ∈ trips p l, t.1 ∈ l := by
      intro l; induction l with
      | nil => intro p t m; cases m
      | cons s l ih => intro p t m; rcases List.mem_cons.1 m with m | m
                       · rw [m]; simp
                       · simp [ih _ t m]
    exact g _ _ t (List.mem_of_mem_take m)
  generalize (trips none X).take (X.length + 1) = T at r c mem
  rw [r, ← c]; refine ⟨by simp only [Option.map_eq_none_iff], fun s q h => ?_⟩
  obtain ⟨t, t1, t2⟩ := Option.map_eq_some_iff.1 h
  injection t2 with t2 t3; subst t2; subst t3
  refine ⟨⟨t.2.2, by rw [t1]; rfl⟩, lv _ (mem t ?_)⟩
  have := List.mem_of_mem_head? t1
  simp only [List.mem_append, List.mem_filter] at this; rcases this with m | m
  · exact m.1.1
  · exact m.1
/-! ## Bytes of a name -/
theorem same_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (i j : UInt64) (a b : List UInt8), a.length = m → b.length = m → At x i.toNat a → At x j.toNat b → (Change.same m x i j = 1 ↔ a = b) := by
  induction m with
  | zero => intro i j a b h1 h2 _ _; rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]; simp [Change.same]
  | succ m ih =>
    intro i j a b h1 h2 ha hb
    obtain ⟨c, a, rfl⟩ := List.exists_cons_of_ne_nil (l := a) (by rintro rfl; simp at h1)
    obtain ⟨d, b, rfl⟩ := List.exists_cons_of_ne_nil (l := b) (by rintro rfl; simp at h2)
    have next : ∀ {p : UInt64} {c : UInt8} {l : List UInt8}, At x p.toNat (c :: l) → rd x p = c.toUInt64 ∧ At x (p + 1).toNat l := fun {p c l} h => by
      have := h.1; rw [List.length_cons] at this
      have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have q := Fat.At.byte h hx 0 (by simp); rw [UInt64.add_zero] at q
      have s := h.sub 1 l.length (by simp; omega); rw [← p1] at s; exact ⟨q, by simpa using s⟩
    obtain ⟨a1, a2⟩ := next ha; obtain ⟨b1, b2⟩ := next hb
    unfold Change.same; rw [a1, b1, byte_is]; by_cases e : c = d
    · subst e; simp only [decide_true, if_true, ih _ _ a b (by simpa using h1) (by simpa using h2) a2 b2, List.cons.injEq, true_and]
    · simp [e]
theorem sum_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p : UInt64) (c : UInt8) (l : List UInt8), l.length = m → At x p.toNat l → Change.sum m x p c.toUInt64 = (l.foldl (fun s b => s / 2 + s % 2 * 128 + b) c).toUInt64 := by
  induction m with
  | zero => intro p c l h _; rw [List.eq_nil_of_length_eq_zero h]; rfl
  | succ m ih =>
    intro p c l h a; obtain ⟨d, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at h)
    have := a.1; rw [List.length_cons] at this
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have q := Fat.At.byte a hx 0 (by simp); rw [UInt64.add_zero] at q; have q : rd x p = d.toUInt64 := q
    have s := a.sub 1 l.length (by simp; omega); rw [← p1] at s
    unfold Change.sum; rw [q, List.foldl_cons, ← ih (p + 1) _ l (by simpa using h) (by simpa using s)]; congr 1
    rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, UInt64.toNat_and]
    have c1 := c.toNat_lt; have d1 := d.toNat_lt
    simp only [UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_div, UInt8.toNat_mod, UInt64.reduceToNat, UInt8.reduceToNat]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 64) = 2 from rfl]; omega
end Files
