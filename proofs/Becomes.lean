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
theorem fineB_iff {a : Name} : fineB a = true ↔ a.length = 11 ∧ (a.take 8).head? ≠ some 32 ∧ (∀ b ∈ Dir.trim (a.take 8), letter b) ∧ ∀ b ∈ Dir.trim (a.drop 8), letter b := by
  unfold fineB; simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
theorem fine_iff {a : Name} : fine a ↔ fineB a = true := fineB_iff.symm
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
    | read p => cases h
    | write p data => exact ⟨pl, by change tree D p = none at T; rw [T]; simp⟩
    | mkdir p => exact ⟨pl, T⟩
    | append p m =>
      cases m with
      | nil => exact ⟨pl, .inr ⟨rfl, T⟩⟩
      | cons => cases h
    | delete p => cases h
    | rename p q => cases h
    | rmdir p => cases h
  · have U := named_alone (D := D) (V := V) da em
    have T : tree D op.path = if isDir s.e then some .dir else some (.file (body D V s.e)) := by rw [pe, H.tree_name da U]; simp [look]
    unfold writes at h; rw [fs] at h
    cases op with
    | read p => cases h
    | write p data =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; exact ⟨pl, by change tree D p = _ at T; rw [T, if_neg nd]; simp⟩
    | append p m =>
      dsimp only at h; split at h
      · cases h
      · rename_i nd; exact ⟨pl, .inl ⟨body D V s.e, by change tree D p = _ at T; rw [T, if_neg nd]⟩⟩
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
