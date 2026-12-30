-- SPDX-License-Identifier: GPL-2.0-only
import Frame
import Inside
/-! # Writes that nobody sees: into free clusters, their numbers in the table, the count of free clusters. Any part of them may be on the disk, in any order: the tree is the old one, and sound. -/
namespace Files
open Fat
-- one step at a time, by the theorems of Frame.lean; else Lean counts down from 4096
attribute [local irreducible] Dir.all Fat.find run
/-! ## Used clusters are not free -/
theorem run_busy {D : Disk} {V : Vol} (k : Nat) : ∀ c r, run D V k c = some r → ∀ a ∈ r, Fat.after D V a ≠ 0 := by
  induction k with
  | zero => intro c r h; unfold run at h; cases h
  | succ k ih =>
    intro c r h a m; unfold run at h; split at h
    · split at h
      · injection h with h; subst h; simp only [List.mem_singleton] at m; subst m; omega
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        rcases List.mem_cons.1 m with rfl | m
        · intro z; rw [z] at h1; cases k with
          | zero => unfold run at h1; cases h1
          | succ k => unfold run at h1; rw [if_neg (fun w => by have := w.1; omega)] at h1; cases h1
        · exact ih _ _ h1 a m
    · cases h
theorem chain_busy {D : Disk} {V : Vol} (k : Nat) : ∀ c r, chain D V k c = some r → ∀ a ∈ r, Fat.after D V a ≠ 0 := by
  induction k with
  | zero => intro c r h a m; rw [chain] at h; split at h <;> simp at h; subst h; simp at m
  | succ k ih =>
    intro c r h a m; rw [chain] at h; split at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · intro z; rw [z] at h1; cases k with
        | zero => rw [chain, if_neg (by omega)] at h1; cases h1
        | succ k => rw [chain, if_neg (fun w => by have := w.1; omega)] at h1; cases h1
      · exact ih _ _ h1 a m
    · cases h
theorem own_busy {D : Disk} {V : Vol} {e r} (h : own D V e = some r) : ∀ a ∈ r, Fat.after D V a ≠ 0 := by
  unfold own at h; split at h
  · injection h with h; subst h; simp
  · split at h
    · split at h
      · injection h with h; subst h; simp
      · cases h
    · exact chain_busy _ _ _ h
theorem mapM_all {A B : Type} (f : A → Option B) : ∀ (l : List A) (r : List B), l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b := by
  intro l; induction l with
  | nil => intro r h b m; simp at h; subst h; simp at m
  | cons x t ih =>
    intro r h b m; rw [List.mapM_cons] at h; simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, h1, s, h2, rfl⟩ := h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨x, by simp, h1⟩
    · obtain ⟨a, a1, a2⟩ := ih s h2 b m; exact ⟨a, by simp [a1], a2⟩
/-- all clusters that a tree uses are real ones, and not free -/
theorem uses_busy {D : Disk} {V : Vol} (n : Nat) : ∀ ds l, uses D V n ds = some l → ∀ c ∈ l, ok V c ∧ Fat.after D V c ≠ 0 := by
  induction n with
  | zero => intro ds l h c m; cases ds with
    | nil => simp only [uses, Option.some.injEq] at h; subst h; simp at m
    | cons d t => simp [uses] at h
  | succ n ih => intro ds l h c m; cases ds with
    | nil => simp only [uses, Option.some.injEq] at h; subst h; simp at m
    | cons d t =>
      obtain ⟨mine, es, files, more, a1, -, a3, a4, rfl⟩ := (uses_cons D V _ _ _ _).1 h
      rcases List.mem_append.1 m with m | m
      · rcases List.mem_append.1 m with m | m
        · exact ⟨run_ok _ _ _ a1 c m, run_busy _ _ _ a1 c m⟩
        · obtain ⟨f, f1, f2⟩ := List.mem_flatten.1 m; obtain ⟨e, _, e2⟩ := mapM_all _ _ _ a3 f f1
          exact ⟨own_ok e2 c f2, own_busy e2 c f2⟩
      · exact ih _ _ a4 c m
/-! ## Bytes that stay -/
theorem le_same {a b : List UInt8} (n : Nat) : ∀ i, (∀ j, i ≤ j → j < i + n → a.getD j 0 = b.getD j 0) → le a i n = le b i n := by
  induction n with
  | zero => intro i _; rfl
  | succ n ih => intro i h; rw [le, le, h i (Nat.le_refl _) (by omega), ih (i + 1) fun j a b => h j (by omega) (by omega)]
theorem patch_get {b new : List UInt8} {i j : Nat} (h : i + new.length ≤ b.length) (o : j < i ∨ i + new.length ≤ j) : (patch b i new).getD j 0 = b.getD j 0 := by
  unfold patch; simp only [List.getD_eq_getElem?_getD]
  rcases o with o | o
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt o]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 2; simp; omega
/-- the numbers of the other clusters in a sector of the table stay -/
theorem fold_keep (l : List (Nat × Nat)) : ∀ (b : List UInt8) (c : Nat), b.length = 512 → (∀ x ∈ l, x.1 % 128 ≠ c % 128) →
    le (l.foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) b) (c % 128 * 4) 4 = le b (c % 128 * 4) 4 := by
  induction l with
  | nil => intro b c _ _; rfl
  | cons x l ih =>
    intro b c h k; rw [List.foldl_cons]
    have n4 : ∀ a, (num 4 a).length = 4 := num_len 4
    have k1 := k x (by simp)
    rw [ih _ c (by rw [patch_len (by rw [n4]; omega)]; exact h) fun y m => k y (by simp [m])]
    exact le_same 4 _ fun j j1 j2 => patch_get (by rw [n4]; omega) (by rw [n4]; omega)
/-! ## A write that nobody sees -/
/-- it is not the first sector; if it is in the table, the numbers of the clusters `l` stay; and it is in none of these clusters -/
structure Idle (D : Disk) (V : Vol) (l : List Nat) (w : Nat × List UInt8) : Prop where
  boot : w.1 ≠ 0
  table : ∀ c ∈ l, w.1 = V.table + c / 128 → le w.2 (c % 128 * 4) 4 % 2 ^ 28 = Fat.after D V c
  data : ∀ c ∈ l, ¬(first V c ≤ w.1 ∧ w.1 < first V c + V.per)
/-- **Any of these writes may be there, others not: the two disks agree on what `l` holds.** -/
theorem Idle.agree {D D' : Disk} {V : Vol} {l : List Nat} {g : Writes} (h : ∀ w ∈ g, Idle D V l w) (hD : ∀ i, D' i = D i ∨ (i, D' i) ∈ g) (hl : ∀ c, Seen D V l c → ∃ mine es, Known D V l c mine es) : Agree D D' V l := by
  have sec : ∀ c ∈ l, ∀ s, first V c ≤ s → s < first V c + V.per → D' s = D s := fun c m s a b => (hD s).resolve_right fun w => (h _ w).data c m ⟨a, b⟩
  have aft : ∀ c ∈ l, Fat.after D' V c = Fat.after D V c := fun c m => by
    rcases hD (V.table + c / 128) with q | q
    · unfold Fat.after; rw [q]
    · exact (h _ q).table c m rfl
  have ent : ∀ c ∈ l, Dir.clusterEntries D' V c = Dir.clusterEntries D V c := fun c m => flatMap_same _ _ _ fun s k => by
    simp only [List.mem_range'_1] at k; rw [sec c m s k.1 k.2]
  have all : ∀ k c mine, run D V k c = some mine → mine ⊆ l → Dir.all D' V k c = Dir.all D V k c := by
    intro k; induction k with
    | zero => intro c mine h; unfold run at h; cases h
    | succ k ih =>
      intro c mine h q; unfold run at h; rw [all_succ, all_succ]; split at h
      · rename_i o; split at h
        · rename_i z; injection h with h; subst h; have m := q (List.mem_singleton.2 rfl); rw [ent c m, aft c m, if_pos o, if_pos o, if_pos (.inr z), if_pos (.inr z)]
        · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
          have m : c ∈ l := q (by simp)
          rw [ent c m, aft c m, ih _ _ h1 fun x k => q (by simp [k])]
      · cases h
  refine ⟨(hD 0).resolve_right fun w => (h _ w).boot rfl, aft, fun c S => ?_, fun c S es he e m k f o a af => ?_⟩
  · obtain ⟨mine, es, K⟩ := hl c S; exact all _ _ _ K.run K.mine
  · obtain ⟨mine, es', K⟩ := hl c S
    have : es' = es := by have := K.all.symm.trans he; injection this
    subst this; obtain ⟨f', o', q⟩ := K.own e m k
    have : f' = f := by have := o'.symm.trans o; injection this
    subst this
    exact flatMap_same _ _ _ fun s k => by simp only [List.mem_range'_1] at k; exact sec a (q af) s k.1 k.2
end Files
