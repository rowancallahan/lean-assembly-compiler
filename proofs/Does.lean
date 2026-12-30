-- SPDX-License-Identifier: GPL-2.0-only
import Safe
/-! # What was carried out was allowed; so (1), `does`, is complete. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
theorem trim_all {t : Text} : t = Dir.trim t ++ List.replicate (t.length - (Dir.trim t).length) 32 := by
  unfold Dir.trim
  have key : ∀ r : Text, r = List.replicate (r.length - (r.dropWhile (· == 32)).length) 32 ++ r.dropWhile (· == 32) := by
    intro r; induction r with
    | nil => rfl
    | cons b r ih =>
      rw [List.dropWhile_cons]; split
      · rename_i h; have h : b = 32 := by simpa using h
        have l := (List.dropWhile_suffix (· == 32) (l := r)).length_le
        rw [List.length_cons, show r.length + 1 - (r.dropWhile (· == 32)).length = (r.length - (r.dropWhile (· == 32)).length) + 1 by omega, List.replicate_succ, h, List.cons_append, ← ih]
      · simp
  have h := congrArg List.reverse (key t.reverse)
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate, List.length_reverse] at h
  rw [List.length_reverse]; exact h
/-! ## `fineB` computes `fine` -/
/-- a letter that a name on the disk can have -/
def letter (b : UInt8) : Prop := 32 < b ∧ b < 127 ∧ b ≠ 92 ∧ b ≠ 46 ∧ ¬(97 ≤ b ∧ b ≤ 122)
theorem fineB_iff {a : Name} : fineB a = true ↔ a.length = 11 ∧ (a.take 8).head? ≠ some 32 ∧ (∀ b ∈ Dir.trim (a.take 8), letter b) ∧ ∀ b ∈ Dir.trim (a.drop 8), letter b := by
  unfold fineB letter; simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
theorem capital_same {b : UInt8} (h : letter b) : Volumes.capital b = b := by unfold Volumes.capital; rw [if_neg h.2.2.2.2]
theorem capital_letter {b : UInt8} (h1 : 32 < b) (h2 : b < 127) (h3 : b ≠ 92) (h4 : b ≠ 46) : letter (Volumes.capital b) := by
  have key : (List.range 256).all (fun n => let b := UInt8.ofNat n; let c := Volumes.capital b; decide (32 < b ∧ b < 127 ∧ b ≠ 92 ∧ b ≠ 46) == false || decide (32 < c ∧ c < 127 ∧ c ≠ 92 ∧ c ≠ 46 ∧ ¬(97 ≤ c ∧ c ≤ 122))) = true := by decide +kernel
  have := List.all_eq_true.1 key b.toNat (List.mem_range.2 b.toNat_lt); dsimp only at this; rw [UInt8.ofNat_toNat, decide_eq_true (⟨h1, h2, h3, h4⟩ : 32 < b ∧ b < 127 ∧ b ≠ 92 ∧ b ≠ 46)] at this
  rw [Bool.or_eq_true] at this; have := of_decide_eq_true (this.resolve_left (by decide)); exact this
theorem trim_pad {n : Nat} {t : Text} (h : ∀ b ∈ t, letter (Volumes.capital b)) : Dir.trim (Volumes.pad n t) = t.map Volumes.capital := by
  unfold Dir.trim Volumes.pad; rw [List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
  have : (t.map Volumes.capital).reverse.dropWhile (· == 32) = (t.map Volumes.capital).reverse := by
    cases q : (t.map Volumes.capital).reverse with
    | nil => rfl
    | cons b r =>
      have m : b ∈ t.map Volumes.capital := List.mem_reverse.1 (by rw [q]; simp)
      obtain ⟨c, c1, rfl⟩ := List.mem_map.1 m
      rw [List.dropWhile_cons, if_neg]; intro z; have z : Volumes.capital c = 32 := by simpa using z
      have := (h c c1).1; rw [z] at this; exact absurd this (by decide)
  rw [this, List.reverse_reverse]
theorem fine_iff {a : Name} : fine a ↔ fineB a = true := by
  rw [fineB_iff]; constructor
  · rintro ⟨s, h⟩; unfold Volumes.name Volumes.cut at h; dsimp only at h
    generalize hx : s.takeWhile (· != 46) = x at h
    generalize hy : (if 46 ∈ s then some ((s.dropWhile (· != 46)).drop 1) else none : Option Text).getD [] = y at h
    split at h
    · rename_i k; obtain ⟨k1, k2, k3, k4, k5⟩ := k; injection h with h
      have k5 : ∀ b ∈ s, 32 < b ∧ b < 127 ∧ b ≠ 92 := by simpa using k5
      have lx : ∀ b ∈ x, letter (Volumes.capital b) := fun b m => by
        rw [← hx] at m; have q := k5 b ((List.takeWhile_prefix _).subset m)
        exact capital_letter q.1 q.2.1 q.2.2 (by simpa using List.all_eq_true.1 List.all_takeWhile b m)
      have ly : ∀ b ∈ y, letter (Volumes.capital b) := fun b m => by
        have q := k5 b (by
          rw [← hy] at m; split at m
          · exact (List.dropWhile_suffix _).subset (List.mem_of_mem_drop m)
          · simp at m)
        exact capital_letter q.1 q.2.1 q.2.2 fun e => k4 (e ▸ m)
      have px : (Volumes.pad 8 x).length = 8 := by unfold Volumes.pad; simp; omega
      have py : (Volumes.pad 3 y).length = 3 := by unfold Volumes.pad; simp; omega
      rw [← h, List.take_left' px, List.drop_left' px, trim_pad lx, trim_pad ly]
      refine ⟨by rw [List.length_append, px, py], ?_, by simpa using lx, by simpa using ly⟩
      cases x with
      | nil => exact absurd rfl k1
      | cons b x => intro e; have e : Volumes.capital b = 32 := by simpa [Volumes.pad] using e
                    have := (lx b (by simp)).1; rw [e] at this; exact absurd this (by decide)
    · cases h
  · rintro ⟨h1, h2, h3, h4⟩
    have ex := trim_all (t := a.take 8); have ey := trim_all (t := a.drop 8)
    have l8 : (a.take 8).length = 8 := by simp; omega
    have l3 : (a.drop 8).length = 3 := by simp; omega
    rw [l8] at ex; rw [l3] at ey
    have nx : Dir.trim (a.take 8) ≠ [] := fun e => by rw [e] at ex; rw [ex] at h2; exact h2 rfl
    have ax : a = a.take 8 ++ a.drop 8 := (List.take_append_drop 8 a).symm
    generalize Dir.trim (a.take 8) = x at *; generalize Dir.trim (a.drop 8) = y at *
    have sx : x.length ≤ 8 := by have := congrArg List.length ex; simp only [l8, List.length_append, List.length_replicate] at this; omega
    have sy : y.length ≤ 3 := by have := congrArg List.length ey; simp only [l3, List.length_append, List.length_replicate] at this; omega
    have same : ∀ {z : Text}, (∀ b ∈ z, letter b) → z.map Volumes.capital = z := fun {z} h => by
      conv => rhs; rw [← List.map_id z]
      exact List.map_congr_left fun b m => capital_same (h b m)
    have ne : ∀ b ∈ x, (b != 46) = true := fun b m => by simpa using (h3 b m).2.2.2.1
    refine ⟨x ++ 46 :: y, ?_⟩
    have c1 : (x ++ 46 :: y).takeWhile (· != 46) = x := by rw [List.takeWhile_append_of_pos ne]; simp
    have c2 : (x ++ 46 :: y).dropWhile (· != 46) = 46 :: y := by rw [List.dropWhile_append_of_pos ne]; simp
    unfold Volumes.name Volumes.cut; dsimp only
    rw [c1, c2, if_pos (by simp : (46 : UInt8) ∈ x ++ 46 :: y)]; simp only [List.drop_succ_cons, List.drop_zero, Option.getD_some]
    rw [if_pos ⟨nx, sx, sy, fun m => (h4 _ m).2.2.2.1 rfl, by
      simp only [List.all_eq_true, List.mem_append, List.mem_cons, decide_eq_true_eq]
      rintro b (m | rfl | m)
      · exact ⟨(h3 b m).1, (h3 b m).2.1, (h3 b m).2.2.1⟩
      · decide
      · exact ⟨(h4 b m).1, (h4 b m).2.1, (h4 b m).2.2.1⟩⟩]
    unfold Volumes.pad; rw [same h3, same h4, ← ex, ← ey, ← ax]
/-! ## What was accepted was legal -/
section
variable {n : Nat} {D : Disk} {V : Vol}
theorem writes_legal (full : Full D) (hV : vol (D 0) = some V) (ht : V.top ≤ 65536) (hs : sound n D V = true) {op : Op} (ea : early op = none) (ty : op.typed = true) {w : Spot} (hw : seek D V op.path = .ok w) {gs : List Writes} (h : writes D V op w = .ok gs) :
    op.legal (tree D) := by
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here full hV ht hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa
  have pl : place (tree D) op.path := ⟨fun e => by rw [e] at pe; simp at pe, H.tree_dir, fun a m => fine_iff.2 (fp a m)⟩
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · have T : tree D op.path = none := by rw [pe, H.tree_name da (named_free da em)]; simp
    unfold writes at h; rw [fn] at h
    cases op with
    | write p data => exact ⟨pl, by change tree D p = none at T; rw [T]; simp⟩
    | mkdir p => exact ⟨pl, T⟩
    | append p m => cases h
    | delete p => cases h
    | rename p q => cases h
    | rmdir p => cases h
  · have U := named_alone (D := D) (V := V) da em
    have T : tree D op.path = if isDir s.e then some .dir else some (.file (body D V s.e)) := by rw [pe, H.tree_name da U]; simp [look]
    unfold writes at h; rw [fs] at h
    cases op with
    | write p data =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; exact ⟨pl, by change tree D p = _ at T; rw [T, if_neg nd]; simp⟩
    | append p m =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; exact ⟨pl, body D V s.e, by change tree D p = _ at T; rw [T, if_neg nd]⟩
    | delete p =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; exact ⟨pl, body D V s.e, by change tree D p = _ at T; rw [T, if_neg nd]⟩
    | mkdir p => cases h
    | rename p q =>
      dsimp only at h; unfold early at ea; dsimp only at ea; split at ea
      · cases ea
      · rename_i k; simp only [not_or, Decidable.not_not] at k; obtain ⟨k1, _, k3⟩ := k
        have eq : q = p.dropLast ++ [q.getLastD []] := by
          rw [k1, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast k3]; exact (List.dropLast_concat_getLast k3).symm
        unfold renamed at h; split at h
        · cases h
        · rename_i fb; have fb : fineB (q.getLastD []) = true := by simpa using fb
          split at h
          · cases h
          · rename_i n2; split at h
            · cases h
            · rename_i n1
              refine ⟨pl, ⟨k3, k1 ▸ pl.2.1, fun a m => fine_iff.2 (List.all_eq_true.1 ty a m)⟩, k1, ?_, ?_⟩
              · change tree D p = _ at T; rw [T]; split <;> simp
              · have := H.tree_name (fine_dots fb) (named_empty (fine_dots fb) n2 n1) []
                change tree D (p.dropLast ++ [q.getLastD []]) = _ at this; rw [← eq] at this; rw [this]; simp
    | rmdir p =>
      dsimp only at h; split at h
      · rename_i dd; refine ⟨pl, by change tree D p = _ at T; rw [T, if_pos dd], fun b r => ?_⟩
        unfold emptied at h; split at h
        · rename_i es old h1 h2; split at h
          · cases h
          · rename_i ev
            have ne : es.filter counts = [] := by
              rw [List.filter_eq_nil_iff]; intro e m k; apply ev; exact List.any_eq_true.2 ⟨e, m, by unfold counts at k; exact k⟩
            change p = p.dropLast ++ [w.a] at pe
            rw [pe, List.append_assoc]; change tree D ((Op.rmdir p).path.dropLast ++ w.a :: b :: r) = none
            rw [H.tree_name da U]; simp only [if_pos dd, look_cons h1, ne]; simp [those]
        · cases h
      · cases h
end
/-- **(1) What the library accepts was allowed, and afterwards the tree is the new one**: the content is under its name, and every other path gives what it gave before. -/
theorem does (n : Nat) (D : Disk) (op : Op) (os : List Order) (hD : ∀ i, (D i).length = 512) (h : change n D op = .ok os) : op.legal (tree D) ∧ tree (done D os) = op.after (tree D) := by
  refine ⟨?_, done_after n D op os hD h⟩
  obtain ⟨V, w, gs, ea, hV, ht, hs, ty, hw, hg, rfl⟩ := change_ok h
  exact writes_legal hD hV ht hs ea ty hw hg
end Files
