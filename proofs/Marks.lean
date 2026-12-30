-- SPDX-License-Identifier: GPL-2.0-only
import Steps
/-! # The entries that the library writes: name, mark, first cluster, size; and the mark of a deleted one. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- the two bytes 0 and 11 decide what an entry is -/
theorem same_kind {e e' : List UInt8} (h0 : e'.getD 0 0 = e.getD 0 0) (h11 : e'.getD 11 0 = e.getD 11 0) : (live e' = live e) ∧ (Dir.listed e' = Dir.listed e) ∧ (isDir e' ↔ isDir e) := by
  unfold live Dir.listed isDir; rw [h0, h11]; exact ⟨rfl, rfl, Iff.rfl⟩
theorem counts_of {e : List UInt8} (h : Dir.listed e = true) (n : e.take 11 ∉ dots) : counts e = true := by unfold counts; simp [h, n]
theorem take_same {e e' : List UInt8} {k : Nat} (h : ∀ j < k, e'[j]? = e[j]?) : e'.take k = e.take k := List.ext_getElem? fun j => by
  rw [List.getElem?_take, List.getElem?_take]; split
  · exact h j (by assumption)
  · rfl
/-! ## First cluster and size -/
theorem points_at {e : List UInt8} (h : e.length = 32) (c z : Nat) {j : Nat} (k : j < 20 ∨ (22 ≤ j ∧ j < 26)) : (points e c z)[j]? = e[j]? := by
  have a : (patch e 20 (num 2 (c / 65536))).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact h
  have b : (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact a
  unfold points
  rw [patch_at (by rw [num_len]; omega), if_pos (by omega), patch_at (by rw [num_len]; omega), if_pos (by omega), patch_at (by rw [num_len]; omega), num_len]
  split
  · rfl
  · rw [if_neg (by omega)]
theorem points_getD {e : List UInt8} (h : e.length = 32) (c z : Nat) {j : Nat} (k : j < 20 ∨ (22 ≤ j ∧ j < 26)) : (points e c z).getD j 0 = e.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, points_at h c z k, List.getD_eq_getElem?_getD]
theorem points_size {e : List UInt8} (h : e.length = 32) (c : Nat) {z : Nat} (k : z < 2 ^ 32) : le (points e c z) 28 4 = z := by
  have a : (patch e 20 (num 2 (c / 65536))).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact h
  have b : (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact a
  unfold points; rw [le_patch (by omega)]; omega
theorem points_cluster {e : List UInt8} (h : e.length = 32) {c : Nat} (z : Nat) (k : c < 2 ^ 32) : cluster (points e c z) = c := by
  have a : (patch e 20 (num 2 (c / 65536))).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact h
  have b : (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)).length = 32 := by rw [patch_len (by rw [num_len]; omega)]; exact a
  unfold cluster points
  rw [le_other (by rw [num_len]; omega) (by omega), le_patch (by omega), le_other (by rw [num_len]; omega) (by omega), le_other (by rw [num_len]; omega) (by rw [num_len]; omega), le_patch (by omega)]; omega
/-- the same entry otherwise -/
theorem points_kind {e : List UInt8} (h : e.length = 32) (c z : Nat) : live (points e c z) = live e ∧ Dir.listed (points e c z) = Dir.listed e ∧ (isDir (points e c z) ↔ isDir e) ∧ (points e c z).take 11 = e.take 11 := by
  obtain ⟨a, b, d⟩ := same_kind (points_getD h c z (j := 0) (by omega)) (points_getD h c z (j := 11) (by omega))
  exact ⟨a, b, d, take_same fun j k => points_at h c z (by omega)⟩
/-! ## A deleted entry -/
theorem gone_kind {e : List UInt8} (h : 0 < e.length) : live (patch e 0 [0xE5]) = true ∧ Dir.listed (patch e 0 [0xE5]) = false := by
  have : (patch e 0 [0xE5]).getD 0 0 = 0xE5 := by simp [patch]
  unfold live Dir.listed; rw [this]; exact ⟨by decide, by simp⟩
theorem unlisted {e : List UInt8} (h : Dir.listed e = false) : counts e = false := by unfold counts; simp [h]
theorem piece_unlisted {e : List UInt8} (h : Dir.piece e = true) : Dir.listed e = false := by
  have key : ∀ x : UInt8, x &&& 63 = 15 → x &&& 8 ≠ 0 := fun x h z => by
    have : x &&& 8 = (x &&& 63) &&& 8 := by rw [UInt8.and_assoc]; rfl
    rw [this, h] at z; exact absurd z (by decide)
  unfold Dir.piece at h; unfold Dir.listed; simp only [decide_eq_true_eq] at h; simp only [decide_eq_false_iff_not]; exact fun g => key _ h g.2
/-! ## A fine name -/
theorem fine_first {a : Name} (h : fineB a = true) : a.getD 0 0 ≠ 0 ∧ a.getD 0 0 ≠ 0xE5 := by
  match a, h with
  | [], h => revert h; decide
  | x :: t, h =>
    unfold fineB at h; simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨_, h1, h2, _⟩ := h
    rw [List.take_succ_cons] at h1 h2; have h1 : x ≠ 32 := by simpa using h1
    have : ∃ r, Dir.trim (x :: t.take 7) = x :: r := by
      unfold Dir.trim; rw [List.reverse_cons, List.dropWhile_append]; split
      · exact ⟨[], by simp [h1]⟩
      · exact ⟨_, by rw [List.reverse_append]; rfl⟩
    obtain ⟨r, hr⟩ := this; rw [hr] at h2; simp at h2; rw [List.getD_cons_zero]
    constructor <;> rintro rfl <;> exact absurd h2.1 (by decide)
/-- the entry gets a new name -/
theorem named_kind {e : List UInt8} (h : e.length = 32) {b : Name} (f : fineB b = true) : live (patch e 0 b) = true ∧ (Dir.listed e = true → Dir.listed (patch e 0 b) = true) ∧ (isDir (patch e 0 b) ↔ isDir e) ∧ (patch e 0 b).take 11 = b ∧
    cluster (patch e 0 b) = cluster e ∧ le (patch e 0 b) 28 4 = le e 28 4 := by
  have l := fine_len f; have f := fine_first f
  have h0 : (patch e 0 b).getD 0 0 = b.getD 0 0 := by have := patch_in (b := e) (i := 0) (j := 0) (new := b) (by omega) (by omega); simpa using this
  have h11 : (patch e 0 b).getD 11 0 = e.getD 11 0 := patch_get (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, le_other (by omega) (by omega)⟩
  · unfold live; rw [h0]; simpa using f.1
  · unfold Dir.listed; rw [h0, h11]; simp only [decide_eq_true_eq]; exact fun g => ⟨f.2, g.2⟩
  · unfold isDir; rw [h11]
  · unfold patch; rw [List.take_zero, List.nil_append]; exact List.take_left' l
  · unfold cluster; rw [le_other (by omega) (by omega), le_other (by omega) (by omega)]
/-! ## Pieces of a long name go, with their entry -/
/-- the entries of these slots in a sector become deleted ones -/
def kills (ps : List Slot) (b : List UInt8) : List UInt8 := ps.foldl (fun b p => patch b (32 * p.at') [0xE5]) b
theorem kills_ent : ∀ (ps : List Slot) (b : List UInt8), b.length = 512 → (∀ p ∈ ps, p.at' < 16) → ∀ j, ent (kills ps b) j = ent b j ∨ (∃ p ∈ ps, p.at' = j) ∧ ent (kills ps b) j = patch (ent b j) 0 [0xE5]
  | [], b, _, _, j => .inl rfl
  | p :: ps, b, h, k, j => by
    have p16 := k p (by simp)
    have h' : (patch b (32 * p.at') [0xE5]).length = 512 := by rw [patch_len (by simp; omega)]; exact h
    have one := ent_patch0 (j := j) (new := [0xE5]) h p16 (by simp)
    have tw : ∀ e : List UInt8, patch (patch e 0 [0xE5]) 0 [0xE5] = patch e 0 [0xE5] := fun e => by simp [patch]
    have e : kills (p :: ps) b = kills ps (patch b (32 * p.at') [0xE5]) := rfl
    rw [e]; rcases kills_ent ps _ h' (fun q m => k q (by simp [m])) j with I | ⟨⟨q, q1, q2⟩, I⟩
    · rw [I, one]; split
      · rename_i jp; subst jp; exact .inr ⟨⟨p, by simp, rfl⟩, rfl⟩
      · exact .inl rfl
    · refine .inr ⟨⟨q, by simp [q1], q2⟩, ?_⟩; rw [I, one]; split
      · rename_i jp; subst jp; rw [tw]
      · rfl
theorem kills_len (ps : List Slot) (b : List UInt8) (h : b.length = 512) (k : ∀ p ∈ ps, p.at' < 16) : (kills ps b).length = 512 := kill_len k b h
/-- `pieces` gives rows in front of the entry, and these are no files -/
theorem pieces_rows {D V mine a X Y p i} (h : places V mine = X ++ p :: Y) (l : X.length = i) : ∀ s ∈ pieces a (slots D V mine) i, ∃ q ∈ X, s.sector = q.1 ∧ s.at' = q.2 ∧ counts (row D q) = false := by
  intro s m; unfold pieces at m
  have m := List.mem_of_mem_take m
  have m1 := List.all_eq_true.1 List.all_takeWhile s m
  have m2 := List.mem_reverse.1 ((List.takeWhile_prefix _).subset m)
  rw [slots_places, h, ← List.map_take, ← l, List.take_left'  rfl, List.mem_map] at m2; obtain ⟨q, q1, rfl⟩ := m2
  simp only [decide_eq_true_eq] at m1; exact ⟨q, q1, rfl, rfl, unlisted (piece_unlisted m1.2.1)⟩
end Files
