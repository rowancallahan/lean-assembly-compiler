-- SPDX-License-Identifier: GPL-2.0-only
import TreeLook
/-! # A directory as rows: the places (sector, number in it) depend only on its clusters, and each write changes known places. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- entry `i` of a sector -/
def ent (b : List UInt8) (i : Nat) : List UInt8 := (b.drop (32 * i)).take 32
/-- what stands at a place -/
def row (D : Disk) (q : Nat × Nat) : List UInt8 := ent (D q.1) q.2
/-- the places of a directory with the clusters `cs` -/
def places (V : Vol) (cs : List Nat) : List (Nat × Nat) := cs.flatMap fun c => (List.range' (first V c) V.per).flatMap fun s => (List.range 16).map fun i => (s, i)
theorem places_append (V : Vol) (a b) : places V (a ++ b) = places V a ++ places V b := by simp [places]
theorem places_mem {V : Vol} {cs q} : q ∈ places V cs ↔ (∃ c ∈ cs, first V c ≤ q.1 ∧ q.1 < first V c + V.per) ∧ q.2 < 16 := by
  obtain ⟨s, i⟩ := q; unfold places; simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c, c1, s', s1, i', i1, rfl, rfl⟩; exact ⟨⟨c, c1, s1⟩, i1⟩
  · rintro ⟨⟨c, c1, s1⟩, i1⟩; exact ⟨c, c1, s, s1, i, i1, rfl, rfl⟩
theorem places_len (V : Vol) (cs) : (places V cs).length = cs.length * (V.per * 16) := by
  induction cs with
  | nil => simp [places]
  | cons c cs ih =>
    rw [show c :: cs = [c] ++ cs from rfl, places_append, List.length_append, ih]
    have : (places V [c]).length = V.per * 16 := by simp [places, List.length_flatMap, List.map_const']
    rw [this, List.length_append, Nat.add_mul]; simp
theorem places_single {n D V} (F : Fits n D V) : ∀ (cs : List Nat), cs.Nodup → (∀ c ∈ cs, ok V c) → (places V cs).Nodup
  | [], _, _ => by simp [places]
  | c :: cs, h, k => by
    have h := List.nodup_cons.1 h
    rw [show c :: cs = [c] ++ cs from rfl, places_append, List.nodup_append]
    refine ⟨?_, places_single F cs h.2 fun c m => k c (by simp [m]), ?_⟩
    · have : ∀ (n a : Nat), ((List.range' a n).flatMap fun s => (List.range 16).map fun i => (s, i)).Nodup := by
        intro n; induction n with
        | zero => intro a; simp
        | succ n ih =>
          intro a; rw [List.range'_succ, List.flatMap_cons, List.nodup_append]
          refine ⟨(List.nodup_range).map _ (by intro x y h e; exact h (by simpa using e)), ih _, ?_⟩
          rintro ⟨x, x'⟩ m y m' rfl
          simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1, Prod.mk.injEq] at m m'
          obtain ⟨_, _, rfl, _⟩ := m; obtain ⟨_, z, _, _, rfl, _⟩ := m'; omega
      simpa [places] using this _ _
    · rintro x m y m' rfl
      obtain ⟨⟨d, d1, d2⟩, _⟩ := places_mem.1 m; obtain ⟨⟨e, e1, e2⟩, _⟩ := places_mem.1 m'
      simp only [List.mem_singleton] at d1; subst d1
      have := F.apart (k d (by simp)) (k e (by simp [e1])) d2.1 d2.2 e2.1 e2.2
      exact h.1 (this ▸ e1)
theorem slots_places (D : Disk) (V : Vol) (cs) : slots D V cs = (places V cs).map fun q => ⟨q.1, q.2, row D q⟩ := by
  unfold slots places; rw [List.map_flatMap]; congr 1; funext c; rw [List.map_flatMap]; congr 1
/-! ## All entries of a directory, from its rows -/
theorem rows_entries (D : Disk) (V : Vol) (cs) : (places V cs).map (row D) = cs.flatMap (Dir.clusterEntries D V) := by
  unfold places Dir.clusterEntries; rw [List.map_flatMap]; congr 1; funext c; rw [List.map_flatMap]; congr 1
theorem while_app {a b : List (List UInt8)} (h : a.all live = true) : (a ++ b).takeWhile live = a ++ b.takeWhile live := List.takeWhile_append_of_pos (by simpa using h)
/-- the entries up to the end -/
def ends (D : Disk) (V : Vol) (cs : List Nat) : List (List UInt8) := ((places V cs).map (row D)).takeWhile live
theorem all_rows {D : Disk} {V : Vol} (k : Nat) : ∀ c r, run D V k c = some r → Dir.all D V k c = some (ends D V r) := by
  unfold ends; simp only [rows_entries]
  induction k with
  | zero => intro c r h; unfold run at h; cases h
  | succ k ih =>
    intro c r h; unfold run at h; rw [all_succ]; split at h
    · rename_i o; rw [if_pos o]; split at h
      · rename_i z; injection h with h; subst h; rw [if_pos (.inr z)]; simp
      · rename_i z; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        rw [List.flatMap_cons]
        by_cases l : (Dir.clusterEntries D V c).all live = false
        · rw [if_pos (.inl l), List.takeWhile_append, if_neg (Nat.ne_of_lt ((while_len _).2 l))]
        · have a : (Dir.clusterEntries D V c).all live = true := by simpa using l
          rw [if_neg (by rintro (q | q); exact l q; exact z q), ih _ _ h1, while_app a]; rfl
    · cases h
/-! ## A patch in a sector -/
theorem patch_at {b new : List UInt8} {i j : Nat} (h : i + new.length ≤ b.length) : (patch b i new)[j]? = if j < i then b[j]? else if j < i + new.length then new[j - i]? else b[j]? := by
  unfold patch; have l : (b.take i).length = i := by simp; omega
  split
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by assumption)]
  · split
    · rw [List.append_assoc, List.getElem?_append_right (by omega), l, List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 1; simp; omega
theorem ent_at (b : List UInt8) (i j : Nat) : (ent b i)[j]? = if j < 32 then b[32 * i + j]? else none := by
  unfold ent; rw [List.getElem?_take, List.getElem?_drop]
theorem ent_len {b : List UInt8} {i : Nat} (h : b.length = 512) (k : i < 16) : (ent b i).length = 32 := by simp [ent]; omega
/-- bytes at the beginning of entry `i` change this entry, and no other one -/
theorem ent_patch {b new : List UInt8} {i j k : Nat} (h : b.length = 512) (hi : i < 16) (z : k + new.length ≤ 32) : ent (patch b (32 * i + k) new) j = if j = i then patch (ent b i) k new else ent b j := by
  apply List.ext_getElem?; intro m; rw [ent_at, patch_at (by omega)]; by_cases e : j = i
  · subst e; rw [if_pos rfl]; rw [patch_at (by rw [ent_len h hi]; exact z), ent_at]
    by_cases m1 : m < 32
    · rw [if_pos m1, if_pos m1]; simp only [show (32 * j + m < 32 * j + k) = (m < k) by simp, show (32 * j + m < 32 * j + k + new.length) = (m < k + new.length) by rw [Nat.add_assoc]; simp, show 32 * j + m - (32 * j + k) = m - k by omega]
    · rw [if_neg m1, if_neg m1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg e, ent_at]; split
    · rcases Nat.lt_or_gt_of_ne e with e | e
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    · rfl
theorem patch_whole {b new : List UInt8} (h : new.length = b.length) : patch b 0 new = new := by unfold patch; simp [h]
theorem ent_patch0 {b new : List UInt8} {i j : Nat} (h : b.length = 512) (hi : i < 16) (z : new.length ≤ 32) : ent (patch b (32 * i) new) j = if j = i then patch (ent b i) 0 new else ent b j := by
  have := ent_patch (j := j) (k := 0) h hi (by omega : 0 + new.length ≤ 32); simpa using this
/-! ## What a changed row makes of the entries that count -/
/-- nothing that counts: the same entry, or two that do not count, neither of them an end -/
def Mild (x x' : List UInt8) : Prop := x' = x ∨ (live x = true ∧ live x' = true ∧ counts x = false ∧ counts x' = false)
theorem mild_while {A : Type} (f f' : A → List UInt8) : ∀ L : List A, (∀ q ∈ L, Mild (f q) (f' q)) → ((L.map f').takeWhile live).filter counts = ((L.map f).takeWhile live).filter counts
  | [], _ => rfl
  | q :: L, h => by
    have I := mild_while f f' L fun q m => h q (by simp [m])
    rw [List.map_cons, List.map_cons, List.takeWhile_cons, List.takeWhile_cons]
    rcases h q (by simp) with e | ⟨a, b, c, d⟩
    · rw [e]; split
      · rw [List.filter_cons, List.filter_cons, I]
      · rfl
    · rw [if_pos a, if_pos b, List.filter_cons_of_neg (by simp [d]), List.filter_cons_of_neg (by simp [c]), I]
theorem mild_live {A : Type} (f f' : A → List UInt8) (L : List A) (h : ∀ q ∈ L, Mild (f q) (f' q)) (l : (L.map f).all live = true) : (L.map f').all live = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp] at l ⊢; intro q m; rcases h q m with e | e
  · rw [e]; exact l q m
  · exact e.2.1
/-- one row changes in front of the end -/
theorem rows_change {A : Type} (f f' : A → List UInt8) {X Y : List A} {p : A} (hX : (X.map f).all live = true) (h : ∀ q ∈ X ++ Y, Mild (f q) (f' q)) (l : live (f p) = true) (l' : live (f' p) = true) :
    ∃ P Q, (((X ++ p :: Y).map f).takeWhile live).filter counts = P ++ [f p].filter counts ++ Q ∧ (((X ++ p :: Y).map f').takeWhile live).filter counts = P ++ [f' p].filter counts ++ Q := by
  have a : ∀ q ∈ X, Mild (f q) (f' q) := fun q m => h q (by simp [m])
  have key : ∀ g : A → List UInt8, (X.map g).all live = true → live (g p) = true → ((X ++ p :: Y).map g).takeWhile live = X.map g ++ [g p] ++ (Y.map g).takeWhile live := fun g h1 h2 => by
    rw [List.map_append, while_app h1, List.map_cons, List.takeWhile_cons, if_pos h2]; simp
  refine ⟨(X.map f).filter counts, ((Y.map f).takeWhile live).filter counts, ?_, ?_⟩
  · rw [key f hX l]; simp only [List.filter_append]
  · rw [key f' (mild_live f f' X a hX) l']; simp only [List.filter_append]; rw [← mild_while f f' Y fun q m => h q (by simp [m])]
    have := mild_while f f' X a; rw [while_all _ hX, while_all _ (mild_live f f' X a hX)] at this; rw [this]
/-- the end gets an entry, and behind it is the new end -/
theorem rows_end {A : Type} (f f' : A → List UInt8) {X Y : List A} {p : A} (hX : (X.map f).all live = true) (h : ∀ q ∈ X, Mild (f q) (f' q)) (l : live (f p) = false) (l' : live (f' p) = true) (e : ∀ q, Y.head? = some q → live (f' q) = false) :
    ∃ P, (((X ++ p :: Y).map f).takeWhile live).filter counts = P ∧ (((X ++ p :: Y).map f').takeWhile live).filter counts = P ++ [f' p].filter counts := by
  refine ⟨(X.map f).filter counts, ?_, ?_⟩
  · rw [List.map_append, while_app hX, List.map_cons, List.takeWhile_cons, if_neg (by simp [l])]; simp
  · rw [List.map_append, while_app (mild_live f f' X h hX), List.map_cons, List.takeWhile_cons, if_pos l']
    have : (Y.map f').takeWhile live = [] := by cases Y with
      | nil => rfl
      | cons q Y => rw [List.map_cons, List.takeWhile_cons, if_neg (by simp [e q rfl])]
    rw [this]; have := mild_while f f' X h; rw [while_all _ hX, while_all _ (mild_live f f' X h hX)] at this
    rw [List.filter_append, this]
end Files
