-- SPDX-License-Identifier: GPL-2.0-only
import Glob
import ProgramGlob
import Walk
import Path
/-! # nano/glob.lean: one name against the pattern -/
namespace Glob
/-- the pattern as it stands on the tape against a name, letters of both kinds alike -/
def F (p t : Text) : Bool := Shell.fits ((pattern p).map fun (b, q) => (Prompt.capital b, q)) (t.map Prompt.capital)
theorem F_nil (t : Text) : F [] t = decide (t = []) := by simp [F, pattern, Shell.fits]
theorem F_star (p t : Text) : F (1 :: p) t = true ↔ ∃ k, F p (t.drop k) = true := by
  have h : F (1 :: p) t = (List.range ((t.map Prompt.capital).length + 1)).any fun k => Shell.fits ((pattern p).map fun (b, q) => (Prompt.capital b, q)) ((t.map Prompt.capital).drop k) := by
    unfold F pattern; rw [List.map_cons, List.map_cons, if_pos rfl]; rfl
  rw [h, List.any_eq_true]; simp only [List.mem_range, ← List.map_drop, List.length_map]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    by_cases q : k < t.length + 1
    · exact ⟨k, q, h⟩
    · exact ⟨t.length, by omega, by rw [List.drop_of_length_le (Nat.le_refl _)]; rwa [List.drop_of_length_le (by omega)] at h⟩
/-- a letter of the pattern that is no `*` fits one byte of a name -/
def one (c b : UInt8) : Bool := c = 2 ∨ Prompt.capital c = Prompt.capital b
theorem F_cons {c : UInt8} (h : c ≠ 1) (p t : Text) : F (c :: p) t = match t with | [] => false | b :: t => one c b && F p t := by
  have h1 : ∀ p t, Shell.fits ((63, false) :: p) t = match t with | [] => false | _ :: t => Shell.fits p t := fun p t => by cases t <;> simp [Shell.fits]
  have h2 : ∀ a p t, Shell.fits ((a, true) :: p) t = match t with | [] => false | b :: t => decide (a = b) && Shell.fits p t := fun a p t => by cases t <;> simp [Shell.fits, Bool.decide_and]
  unfold F pattern; rw [List.map_cons, List.map_cons, if_neg h]
  by_cases q : c = 2
  · rw [if_pos q]; show Shell.fits ((63, false) :: _) _ = _; rw [h1]; cases t with
    | nil => rfl
    | cons b t => simp [one, q]
  · rw [if_neg q]; show Shell.fits ((_, true) :: _) _ = _; rw [h2]; cases t with
    | nil => rfl
    | cons b t => simp [one, q]
/-- a piece without `*` fits as many bytes as it is long -/
theorem F_piece (u : Text) : 1 ∉ u → ∀ (w t : Text), F (u ++ w) t = true → u.length ≤ t.length ∧ F w (t.drop u.length) = true := by
  induction u with
  | nil => intro _ w t h; exact ⟨by simp, by simpa using h⟩
  | cons c u ih =>
    intro hu w t h; simp only [List.mem_cons, not_or] at hu
    rw [List.cons_append, F_cons (Ne.symm hu.1)] at h
    cases t with
    | nil => cases h
    | cons b t => simp only [Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := ih hu.2 w t h.2; exact ⟨by simpa using h1, by simpa using h2⟩
theorem up_eq (b : UInt8) : up b.toUInt64 = (Prompt.capital b).toUInt64 := allBytes (P := fun b => up b.toUInt64 = (Prompt.capital b).toUInt64) (by decide +kernel) b
/-- how far the pattern goes before a `*`, its end, or a letter that does not fit -/
theorem seg_eq (n : Nat) : ∀ {x : List UInt8} {p pe i e : UInt64} {pt t : Text}, Seg x p pe pt → rd x pe = 0 → 0 ∉ pt → Seg x i e t → pt.length ≤ n →
    ∃ u v, pt = u ++ v ∧ 1 ∉ u ∧ Seg x p (seg n x p i e) u ∧ Seg x (seg n x p i e) pe v ∧ u.length ≤ t.length ∧ Seg x (i + (seg n x p i e - p)) e (t.drop u.length) ∧
      (∀ w, F (u ++ w) t = F w (t.drop u.length)) ∧ (v = [] ∨ (∃ w, v = 1 :: w) ∨ (∃ c w, v = c :: w ∧ c ≠ 1 ∧ F v (t.drop u.length) = false)) := by
  induction n with
  | zero =>
    intro x p pe i e pt t hp h0 hz ht hn
    have : pt = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
    exact ⟨[], [], rfl, by simp, Seg.none hp.1 (by have := hp.le; omega), hp, by simp, by rw [seg]; simpa using ht, fun w => rfl, .inl rfl⟩
  | succ n ih =>
    intro x p pe i e pt t hp h0 hz ht hn
    have same : ∀ (v : Text), pt = v → seg (n + 1) x p i e = p → (v = [] ∨ (∃ w, v = 1 :: w) ∨ (∃ c w, v = c :: w ∧ c ≠ 1 ∧ F v t = false)) → _ := fun v e1 e2 e3 =>
      (⟨[], v, e1, by simp, by rw [e2]; exact Seg.none hp.1 (by have := hp.le; omega), by rw [e2]; exact e1 ▸ hp, by simp, by rw [e2]; simpa using ht, fun w => rfl, by simpa using e3⟩ :
        ∃ u v, pt = u ++ v ∧ 1 ∉ u ∧ Seg x p (seg (n + 1) x p i e) u ∧ Seg x (seg (n + 1) x p i e) pe v ∧ u.length ≤ t.length ∧ Seg x (i + (seg (n + 1) x p i e - p)) e (t.drop u.length) ∧
          (∀ w, F (u ++ w) t = F w (t.drop u.length)) ∧ (v = [] ∨ (∃ w, v = 1 :: w) ∨ (∃ c w, v = c :: w ∧ c ≠ 1 ∧ F v (t.drop u.length) = false)))
    cases pt with
    | nil => exact same [] rfl (by rw [seg, hp.nil_eq, h0]; rfl) (.inl rfl)
    | cons c pt =>
      obtain ⟨p1, p2, p3, p4⟩ := hp.cons
      simp only [List.mem_cons, not_or] at hz
      by_cases c1 : c = 1
      · subst c1; exact same _ rfl (by rw [seg, p2]; rfl) (.inr (.inl ⟨_, rfl⟩))
      have c2 : ¬ c.toUInt64 < 2 := by
        rw [lt64]; intro q; have q : c.toNat < 2 := by simpa using q
        have : c.toNat = 0 ∨ c.toNat = 1 := by omega
        rcases this with q | q
        · exact hz.1 (UInt8.toNat_inj.1 q.symm)
        · exact c1 (UInt8.toNat_inj.1 q)
      cases t with
      | nil => exact same _ rfl (by rw [seg, p2, if_neg c2, if_neg (by simp [ht.nil])]) (.inr (.inr ⟨c, pt, rfl, c1, by rw [F_cons c1]⟩))
      | cons b t =>
        obtain ⟨t1, t2, t3, t4⟩ := ht.cons
        have cond : (decide (i < e) && (rd x p == 2 || up (rd x p) == up (rd x i))) = one c b := by
          rw [p2, t2, up_eq, up_eq, Bool.eq_iff_iff]; simp [t1, one, u8c, eqn]
        by_cases o : one c b = true
        · have st : seg (n + 1) x p i e = seg n x (p + 1) (i + 1) e := by rw [seg, p2, if_neg c2, ← p2, cond, if_pos o]
          obtain ⟨u, v, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih p3 h0 hz.2 t3 (by simpa using hn)
          rw [st]
          refine ⟨c :: u, v, by rw [g1]; rfl, by simp [g2, Ne.symm c1], ?_, g4, by simpa using g5, ?_, fun w => ?_, by simpa using g8⟩
          · exact Seg.join (a := [c]) ⟨hp.1, by have := hp.2.1; rw [this, p3.2.1]; simp, by simp [p4], by have := p3.le; omega⟩ g3
          · have : i + (seg n x (p + 1) (i + 1) e - p) = i + 1 + (seg n x (p + 1) (i + 1) e - (p + 1)) := by
              generalize seg n x (p + 1) (i + 1) e = q; apply UInt64.toBitVec_inj.1; simp; bv_omega
            rw [this]; simpa using g6
          · rw [List.cons_append, F_cons c1]; simp only [o, Bool.true_and, List.length_cons, List.drop_succ_cons]; exact g7 w
        · exact same _ rfl (by rw [seg, p2, if_neg c2, ← p2, cond, if_neg o]) (.inr (.inr ⟨c, pt, rfl, c1, by rw [F_cons c1]; simp [o]⟩))
/-- `f` says that a `*` stands before the pattern -/
theorem fit_eq (n : Nat) : ∀ {x : List UInt8} {p pe i e f : UInt64} {pt t : Text}, Seg x p pe pt → rd x pe = 0 → 0 ∉ pt → Seg x i e t → pt.length + t.length < n →
    (fit n x p i e f = 1 ∨ fit n x p i e f = 0) ∧ (fit n x p i e f = 1 ↔ F pt t = true ∨ (f = 1 ∧ ∃ k, F pt (t.drop (k + 1)) = true)) := by
  induction n with
  | zero => intro x p pe i e f pt t _ _ _ _ h; omega
  | succ n ih =>
    intro x p pe i e f pt t hp h0 hz ht hn
    obtain ⟨u, v, g1, g2, g3, g4, g5, g6, g7, g8⟩ := seg_eq (len' x) hp h0 hz ht hp.fuel
    rw [fit]; generalize seg (len' x) x p i e = q at *
    have again : F pt t = false → ((if (f == 1 && decide (i < e)) = true then fit n x p (i + 1) e 1 else 0) = 1 ∨ (if (f == 1 && decide (i < e)) = true then fit n x p (i + 1) e 1 else 0) = 0) ∧
        ((if (f == 1 && decide (i < e)) = true then fit n x p (i + 1) e 1 else 0) = 1 ↔ F pt t = true ∨ (f = 1 ∧ ∃ k, F pt (t.drop (k + 1)) = true)) := by
      intro no
      cases t with
      | nil => rw [if_neg (by simp [ht.nil])]; exact ⟨.inr rfl, by simp only [List.drop_nil, no]; simp⟩
      | cons b t =>
        obtain ⟨t1, t2, t3, t4⟩ := ht.cons
        by_cases c : f = 1
        · rw [if_pos (by simp [c, t1])]
          obtain ⟨k1, k2⟩ := ih (f := 1) hp h0 hz t3 (by simp only [List.length_cons] at hn; omega)
          refine ⟨k1, k2.trans ?_⟩
          rw [no]; simp only [c, true_and, List.drop_succ_cons, Bool.false_eq_true, false_or]
          exact ⟨fun h => h.elim (fun h => ⟨0, by simpa using h⟩) (fun ⟨k, h⟩ => ⟨k + 1, h⟩), fun ⟨k, h⟩ => by cases k with | zero => exact .inl (by simpa using h) | succ k => exact .inr ⟨k, h⟩⟩
        · rw [if_neg (by simp [c])]; exact ⟨.inr rfl, by simp [no, c]⟩
    rcases g8 with rfl | ⟨w, rfl⟩ | ⟨c, w, rfl, c1, no⟩
    · have eq : q = pe := g4.nil_eq
      rw [eq, h0, if_neg (by decide)]
      have e1 : (i + (pe - p) == e) = decide (t.drop u.length = []) := by rw [← eq, Bool.eq_iff_iff]; simpa using g6.empty_iff
      have e2 : F pt t = decide (t.drop u.length = []) := by rw [g1, g7, F_nil]
      rw [e1, ← e2]
      cases h : F pt t with
      | true => simp
      | false => simpa [h] using again h
    · obtain ⟨q1, q2, q3, q4⟩ := g4.cons
      rw [q2, if_pos (by decide)]
      obtain ⟨k1, k2⟩ := ih (f := 1) q3 h0 (fun z => hz (by rw [g1]; simp [z])) g6 (by rw [g1] at hn; simp only [List.length_append, List.length_cons, List.length_drop] at *; omega)
      refine ⟨k1, k2.trans ?_⟩
      have here : (F w (t.drop u.length) = true ∨ ((1 : UInt64) = 1 ∧ ∃ k, F w ((t.drop u.length).drop (k + 1)) = true)) ↔ F pt t = true := by
        rw [g1, g7, F_star]
        exact ⟨fun h => h.elim (fun h => ⟨0, by simpa using h⟩) (fun ⟨_, k, h⟩ => ⟨k + 1, h⟩), fun ⟨k, h⟩ => by cases k with | zero => exact .inl (by simpa using h) | succ k => exact .inr ⟨rfl, k, h⟩⟩
      rw [here]
      refine ⟨.inl, fun h => h.elim id fun ⟨_, k, h⟩ => ?_⟩
      -- a later place for the piece `u` is no better than the first one, because the `*` behind it takes what is between
      rw [g1] at h ⊢; have := (F_piece u g2 _ _ h).2
      rw [g7, F_star]; obtain ⟨m, hm⟩ := (F_star _ _).1 this
      exact ⟨k + 1 + m, by rw [List.drop_drop] at hm ⊢; rw [List.drop_drop] at hm; rw [show u.length + (k + 1 + m) = k + 1 + (u.length + m) by omega]; exact hm⟩
    · obtain ⟨q1, q2, q3, q4⟩ := g4.cons
      have c0 : c ≠ 0 := fun z => hz (by rw [g1]; simp [z])
      rw [q2, if_neg (by simpa [eqn] using c1), if_neg (by simp [zero8, c0])]
      exact again (by rw [g1, g7]; exact no)
end Glob
