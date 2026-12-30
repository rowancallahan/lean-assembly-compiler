-- SPDX-License-Identifier: GPL-2.0-only
import Unseen
/-! # The tree of a disk by its structure. `Kin ds dirs l`: the directories `ds` and all below them are `dirs`, and they use the clusters `l`. It says the same as `uses`, without its queue. `look`: what is at a path, read from the entries that count. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-- the directories among some entries -/
def subs (es : List (List UInt8)) : List Nat := (es.filter fun e => isDir e).map cluster
theorem subs_append (a b) : subs (a ++ b) = subs a ++ subs b := by simp [subs]
inductive Kin (D : Disk) (V : Vol) : List Nat → List Nat → List Nat → Prop
  | nil : Kin D V [] [] []
  | cons {c rest mine es files k lk r lr} : run D V 4096 c = some mine → Dir.all D V 4096 c = some es → (es.filter counts).mapM (own D V) = some files →
      Kin D V (subs (es.filter counts)) k lk → Kin D V rest r lr → Kin D V (c :: rest) (c :: (k ++ r)) (mine ++ files.flatten ++ lk ++ lr)
section
variable {D : Disk} {V : Vol}
theorem Kin.append {a ka la} (h : Kin D V a ka la) {b kb lb} (g : Kin D V b kb lb) : Kin D V (a ++ b) (ka ++ kb) (la ++ lb) := by
  induction h with
  | nil => exact g
  | cons h1 h2 h3 h4 _ _ ih => simpa [List.append_assoc] using Kin.cons h1 h2 h3 h4 ih
theorem Kin.split : ∀ (a : List Nat) {b k l}, Kin D V (a ++ b) k l → ∃ ka la kb lb, Kin D V a ka la ∧ Kin D V b kb lb ∧ k = ka ++ kb ∧ l = la ++ lb
  | [], _, k, l, h => ⟨[], [], k, l, .nil, h, rfl, rfl⟩
  | c :: a, _, _, _, h => by
    cases h with
    | cons h1 h2 h3 h4 h5 =>
      obtain ⟨ka, la, kb, lb, i1, i2, rfl, rfl⟩ := Kin.split a h5
      exact ⟨_, _, kb, lb, .cons h1 h2 h3 h4 i1, i2, by simp, by simp⟩
theorem Kin.det {a k l} (h : Kin D V a k l) : ∀ {k' l'}, Kin D V a k' l' → k = k' ∧ l = l' := by
  induction h with
  | nil => intro k' l' g; cases g; exact ⟨rfl, rfl⟩
  | cons h1 h2 h3 _ _ i4 i5 =>
    intro k' l' g; cases g with
    | cons g1 g2 g3 g4 g5 =>
      have := h1.symm.trans g1; injection this with e1; subst e1
      have := h2.symm.trans g2; injection this with e2; subst e2
      have := h3.symm.trans g3; injection this with e3; subst e3
      obtain ⟨rfl, rfl⟩ := i4 g4; obtain ⟨rfl, rfl⟩ := i5 g5; exact ⟨rfl, rfl⟩
/-! ## The same as `uses` -/
theorem uses_kin : ∀ (n : Nat) (ds l), uses D V n ds = some l → ∃ k l', Kin D V ds k l' ∧ l.Perm l' ∧ k.length ≤ n := by
  intro n; induction n with
  | zero => intro ds l h; cases ds with
    | nil => simp only [uses, Option.some.injEq] at h; subst h; exact ⟨[], [], .nil, .refl _, Nat.le_refl _⟩
    | cons d t => simp [uses] at h
  | succ n ih => intro ds l h; cases ds with
    | nil => simp only [uses, Option.some.injEq] at h; subst h; exact ⟨[], [], .nil, .refl _, Nat.zero_le _⟩
    | cons c t =>
      obtain ⟨mine, es, files, more, a1, a2, a3, a4, rfl⟩ := (uses_cons D V _ _ _ _).1 h
      obtain ⟨k, l', K, p, z⟩ := ih _ _ a4
      obtain ⟨ka, la, kb, lb, i1, i2, rfl, rfl⟩ := Kin.split t K
      refine ⟨_, _, .cons a1 a2 a3 i2 i1, ?_, by simp at z ⊢; omega⟩
      rw [List.append_assoc (mine ++ files.flatten)]; exact (p.trans List.perm_append_comm).append_left _
theorem kin_uses : ∀ (n : Nat) (ds k l), Kin D V ds k l → k.length ≤ n → ∃ l', uses D V n ds = some l' ∧ l'.Perm l := by
  intro n; induction n with
  | zero => intro ds k l h z; cases h with
    | nil => exact ⟨[], by simp [uses], .refl _⟩
    | cons => simp at z
  | succ n ih => intro ds k l h z; cases h with
    | nil => exact ⟨[], by simp [uses], .refl _⟩
    | cons h1 h2 h3 h4 h5 =>
      obtain ⟨m, m1, m2⟩ := ih _ _ _ (h5.append h4) (by simp at z ⊢; omega)
      refine ⟨_, (uses_cons D V _ _ _ _).2 ⟨_, _, _, m, h1, h2, h3, m1, rfl⟩, ?_⟩
      rw [List.append_assoc (_ ++ _)]; exact (m2.trans List.perm_append_comm).append_left _
/-! ## Its clusters -/
theorem run_head {k c r} (h : run D V k c = some r) : ∃ t, r = c :: t := by
  cases k with
  | zero => unfold run at h; cases h
  | succ k => unfold run at h; split at h
              · split at h
                · injection h with h; exact ⟨[], h.symm⟩
                · simp only [Option.map_eq_some_iff] at h; obtain ⟨t, _, rfl⟩ := h; exact ⟨t, rfl⟩
              · cases h
theorem Kin.busy {ds k l} (h : Kin D V ds k l) : ∀ c ∈ l, ok V c ∧ Fat.after D V c ≠ 0 := by
  obtain ⟨l', u, p⟩ := kin_uses _ _ _ _ h (Nat.le_refl _)
  exact fun c m => uses_busy _ _ _ u c (p.mem_iff.2 m)
theorem Kin.short {ds k l} (h : Kin D V ds k l) : k.length ≤ l.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h1 _ _ _ _ i4 i5 => obtain ⟨t, rfl⟩ := run_head h1; simp; omega
theorem single_length : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ c ∈ l, c < n) → l.length ≤ n
  | 0, l, _, h => by cases l with
    | nil => simp
    | cons a t => exact absurd (h a (by simp)) (by omega)
  | n + 1, l, h, k => by
    have a := single_length n (l.erase n) (h.erase _) fun c m => by
      have := (List.Nodup.mem_erase_iff h).1 m; have := k c this.2; omega
    rw [List.length_erase] at a; split at a <;> omega
theorem Kin.few {ds k l} (h : Kin D V ds k l) (s : l.Nodup) : k.length ≤ V.top := Nat.le_trans h.short (single_length _ _ s fun c m => (h.busy c m).1.2)
/-- a directory below, with its own part of the clusters -/
theorem Kin.mem {ds k l} (h : Kin D V ds k l) : ∀ c ∈ k, ∃ k' l', Kin D V [c] k' l' ∧ l'.Sublist l ∧ k'.Sublist k := by
  induction h with
  | nil => intro c m; simp at m
  | cons h1 h2 h3 h4 h5 i4 i5 =>
    intro c m; rcases List.mem_cons.1 m with rfl | m
    · refine ⟨_, _, .cons h1 h2 h3 h4 .nil, ?_, ?_⟩
      · rw [List.append_nil]; exact List.sublist_append_left _ _
      · rw [List.append_nil]; exact (List.sublist_append_left _ _).cons₂ _
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨k', l', a, b, d⟩ := i4 c m
        exact ⟨k', l', a, (b.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _), (d.trans (List.sublist_append_left _ _)).cons _⟩
      · obtain ⟨k', l', a, b, d⟩ := i5 c m
        exact ⟨k', l', a, b.trans (List.sublist_append_right _ _), (d.trans (List.sublist_append_right _ _)).cons _⟩
end
/-! ## What is at a path -/
section
variable (D : Disk) (V : Vol)
/-- the bytes of a file, from its entry -/
def body (e : List UInt8) : List UInt8 := (((own D V e).getD []).flatMap (Fat.bytes D V)).take (le e 28 4)
/-- the entries that count, with this name -/
def those (a : Name) (es : List (List UInt8)) : List (List UInt8) := es.filter fun e => decide (e.take 11 = a)
def look : Path → Nat → Option Node
  | [], _ => some .dir
  | a :: t, c => match (Dir.all D V 4096 c).map fun es => those a (es.filter counts) with
    | some [e] => if isDir e then look t (cluster e) else if t = [] then some (.file (body D V e)) else none
    | _ => none
end
theorem look_cons {D V} {a : Name} {t : Path} {c : Nat} {es} (h : Dir.all D V 4096 c = some es) : look D V (a :: t) c = match those a (es.filter counts) with
    | [e] => if isDir e then look D V t (cluster e) else if t = [] then some (.file (body D V e)) else none
    | _ => none := by
  rw [look, h]; simp only [Option.map_some]
  generalize those a (es.filter counts) = x
  match x with
  | [] => rfl
  | [e] => rfl
  | _ :: _ :: _ => rfl
end Files
