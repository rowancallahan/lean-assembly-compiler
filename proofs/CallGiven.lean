-- SPDX-License-Identifier: GPL-2.0-only
import CallUu
/-! # nano/next/call.lean: the programs of `grep` and `sed`, as `call` uses them; and their words if some of the files are not there -/
namespace Call
open Operands (How Takes takes)
theorem options_grep (F W cs as) : More.grep.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.grep.options.eq_def]; rfl) cs as
theorem options_sed (F W cs as) : More.sed.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.sed.options.eq_def]; rfl) cs as
/-- **what stands behind the options can be replaced**, if the first word there stays, or if the new first word does not begin with `-` -/
theorem options_rest (F W cs : Text) (as : List Text) : ∀ l ops, options F W cs as = some (l, ops) → ∀ p, as = p ++ ops → ∀ rest : List Text, rest.head? = ops.head? ∨ (∀ a ∈ rest.head?, a.head? ≠ some 45) → options F W cs (p ++ rest) = some (l, rest) := by
  have ad : ∀ {o : UInt8 × Text} {s : Option (List (UInt8 × Text) × List Text)} {l ops}, _root_.add o s = some (l, ops) → ∃ l', s = some (l', ops) ∧ l = o :: l' := fun {o s l ops} h => by
    cases s with | none => simp [_root_.add] at h | some p => obtain ⟨p1, p2⟩ := p; simp [_root_.add] at h; exact ⟨p1, by rw [h.2], h.1.symm⟩
  have nil : ∀ {ops p : List Text}, ops = p ++ ops → p = [] := fun h => List.eq_nil_of_length_eq_zero (by have := congrArg List.length h; simp at this; simp [this])
  have pre : ∀ {a : Text} {as ops p : List Text}, ops <:+ as → a :: as = p ++ ops → ∃ q, p = a :: q ∧ as = q ++ ops := fun {a as ops p} s h => by
    cases p with
    | nil => have := s.length_le; have := congrArg List.length h; simp at this; omega
    | cons b q => simp at h; exact ⟨q, by rw [h.1], h.2⟩
  have free : ∀ rest : List Text, (∀ a ∈ rest.head?, a.head? ≠ some 45) → options F W [] rest = some ([], rest) := fun rest h => by
    cases rest with
    | nil => rw [options.eq_def]
    | cons a r =>
      have h := h a (by simp)
      clear pre nil ad; rw [options.eq_def]; split <;> simp_all
  induction cs, as using options.induct F W with
  | case1 c cs as hc ih => intro l ops h p e rest hr; rw [options_cons, if_pos hc] at h; obtain ⟨l', h1, rfl⟩ := ad h; rw [options_cons, if_pos hc, ih _ _ h1 p e rest hr]; rfl
  | case2 c cs as hc hw hne ih => intro l ops h p e rest hr; rw [options_cons, if_neg hc, if_pos hw, if_pos hne] at h; obtain ⟨l', h1, rfl⟩ := ad h; rw [options_cons, if_neg hc, if_pos hw, if_pos hne, ih _ _ h1 p e rest hr]; rfl
  | case3 c cs hc hw hne => intro l ops h; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; simp at h
  | case4 c cs hc hw hne a as ih =>
    intro l ops h p e rest hr; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; obtain ⟨l', h1, rfl⟩ := ad h
    obtain ⟨q, rfl, e'⟩ := pre (options_suffix _ _ _ _ _ _ h1) e
    rw [List.cons_append, options_cons, if_neg hc, if_pos hw, if_neg hne]; dsimp only; rw [ih _ _ h1 q e' rest hr]; rfl
  | case5 c cs as hc hw => intro l ops h; rw [options_cons, if_neg hc, if_neg hw] at h; simp at h
  | case6 =>
    intro l ops h p e rest hr; rw [options.eq_def] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
    simp at e; rw [e, List.nil_append]; refine free rest ?_
    rcases hr with h | h
    · intro a ha; rw [h] at ha; cases ha
    · exact h
  | case7 as =>
    intro l ops h p e rest hr; rw [options.eq_def] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨q, rfl, e'⟩ := pre (List.suffix_refl _) e; rw [nil e', options.eq_def]; rfl
  | case8 c cs as hne ih =>
    intro l ops h p e rest hr; rw [options] at h
    · obtain ⟨q, rfl, e'⟩ := pre (options_suffix _ _ _ _ _ _ h) e
      rw [List.cons_append, options]
      · exact ih _ _ h q e' rest hr
      · exact hne
    · exact hne
  | case9 a as h1 h2 =>
    have k : ∀ as, options F W [] (a :: as) = some ([], a :: as) := by clear pre nil ad free; intro as; rw [options.eq_def]; split <;> simp_all
    intro l ops h p e rest hr
    rw [k] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; rw [nil e, List.nil_append]
    rcases hr with h | h
    · cases rest with | nil => cases h | cons b r => cases h; exact k r
    · exact free rest h
theorem options_H {F W : Text} (h : 72 ∈ F) (as : List Text) {l ops} (o : options F W [] as = some (l, ops)) : options F W [] ([45, 72] :: as) = some ((72, []) :: l, ops) := by
  rw [options]
  · rw [options_cons, if_pos h, o]; rfl
  · simp
theorem has_grep (c : UInt8) (l : List (UInt8 × Text)) : More.grep.has c l = (valueOf c l).isSome := by
  unfold More.grep.has; congr 1; induction l with | nil => rfl | cons p l ih => obtain ⟨b, a⟩ := p; unfold More.grep.valueOf valueOf; rw [ih]; cases valueOf c l <;> rfl
/-- how many files `grep` looks for -/
theorem files_grep {args : List Text} {l : List (UInt8 × Text)} {ops names : List Text} (ho : options (flagsOf (txt "grep")) (valuesOf (txt "grep")) [] args = some (l, ops)) (h : if (valueOf 101 l).isSome then ops = names else ∃ p, ops = p :: names) : More.grep.filesFor args = if names = [] then 1 else names.length := by
  have ho : More.grep.grepOptions args = some (l, ops) := (options_grep _ _ _ _).trans ho
  unfold More.grep.filesFor; rw [ho]; dsimp only; unfold More.grep.asked; rw [has_grep]
  by_cases e : (valueOf 101 l).isSome = true
  · rw [if_pos e] at h ⊢; subst h; dsimp only; split <;> rfl
  · rw [if_neg e] at h ⊢; obtain ⟨p, rfl⟩ := h; dsimp only; split <;> rfl
/-- the tool, its program, and the specification. `fit`: so many files belong to these words -/
structure Given (n : Text) (t : Tool) (fit : List Text → Nat → Prop) : Prop where
  tool : toolFor n = some t
  place : placeOf n = 108
  gives : ∀ (args files : List Text), args.length ≤ 252 → (∀ a ∈ args, Big a) → Shell.size args + (framed files).length ≤ 1000000 → fit args files.length → prog (progOf n) (block args files []) ≠ [] ∧ decode 108 (prog (progOf n) (block args files [])) = t args files []
  none : ∀ args, options (flagsOf n) (valuesOf n) [] args = Option.none → fit args 0
  bare : ∀ args l, options (flagsOf n) (valuesOf n) [] args = some (l, []) → (valueOf 101 l).isSome = false → fit args 0
  names : ∀ args l ops names, options (flagsOf n) (valuesOf n) [] args = some (l, ops) → (if (valueOf 101 l).isSome then ops = names else ∃ p, ops = p :: names) → fit args (if names = [] then 1 else names.length)
  small : ∀ args l ops, options (flagsOf n) (valuesOf n) [] args = some (l, ops) → (if (valueOf 101 l).isSome then ops = [] else ∃ p, ops = [p]) → (t args [[]] []).2.length ≤ 1000
theorem given_fine {args files : List Text} (h1 : args.length ≤ 252) (h2 : ∀ a ∈ args, Big a) (h3 : Shell.size args + (framed files).length ≤ 1000000) : Fine args files [] := fine_of h1 h2 (show Shell.size args + (framed files).length + 0 < 2 ^ 31 by omega)
theorem given_grep : Given (txt "grep") More.grep.spec (fun args k => k = More.grep.filesFor args) := by
  have s := spot 3 "grep" 108 3 3 rfl
  refine ⟨keys_are 3 _ s.2 rfl, s.1.1, fun args files a b c d => ?_, fun args h => ?_, fun args l h e => ?_, fun args l ops names h e => (files_grep h e).symm, fun args l ops h e => ?_⟩
  · have h := given_fine a b c
    rw [s.1.2]
    have e : prog 3 (block args files []) = (More.grep.spec args files []).2 ++ [(More.grep.spec args files []).1] := More.grep.grep_correct args files d ⟨h.count, h.zero, h.size⟩
    rw [e]; exact ⟨by simp, decode_end _ _⟩
  · have h : More.grep.grepOptions args = none := (options_grep _ _ _ _).trans h
    unfold More.grep.filesFor; rw [h]
  · have h : More.grep.grepOptions args = some (l, []) := (options_grep _ _ _ _).trans h
    unfold More.grep.filesFor; rw [h]; dsimp only; unfold More.grep.asked; rw [has_grep, e]; rfl
  · have h : More.grep.grepOptions args = some (l, ops) := (options_grep _ _ _ _).trans h
    have a : ∃ ts, More.grep.asked l ops = some (ts, [[45]]) := by
      unfold More.grep.asked; rw [has_grep]
      by_cases q : (valueOf 101 l).isSome = true
      · rw [if_pos q] at e ⊢; subst e; exact ⟨_, rfl⟩
      · rw [if_neg q] at e ⊢; obtain ⟨p, rfl⟩ := e; exact ⟨_, rfl⟩
    obtain ⟨ts, a⟩ := a
    unfold More.grep.spec; rw [h]; dsimp only; rw [a]; dsimp only
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · have f : ∀ p v, More.grep.found p v [] = [] := fun _ _ => rfl
        simp only [List.map_cons, List.map_nil, f, List.zipWith_cons_cons, List.zipWith_nil_right, List.flatten_cons, List.flatten_nil, List.append_nil]
        have s1 : (More.grep.shownName [45]).length = 16 := by decide
        have d0 : (More.grep.digits ([] : List (List UInt8 × Nat)).length).length = 1 := by simp [More.grep.digits]
        unfold More.grep.report; dsimp only
        split
        · exact Nat.zero_le _
        · split
          · exact Nat.zero_le _
          · split
            · simp only [List.length_append, d0]; split <;> simp [s1]
            · exact Nat.zero_le _
theorem given_sed : Given (txt "sed") More.sed.spec (fun _ _ => True) := by
  have s := spot 8 "sed" 108 48 8 rfl
  refine ⟨keys_are 8 _ s.2 rfl, s.1.1, fun args files a b c d => ?_, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun args _ _ _ _ => ?_⟩
  · have h := given_fine a b c
    rw [s.1.2]
    have e : prog 48 (block args files []) = (More.sed.spec args files []).2 ++ [(More.sed.spec args files []).1] := More.sed.sed_correct args files ⟨h.count, h.zero, h.size⟩
    rw [e]; exact ⟨by simp, decode_end _ _⟩
  · unfold More.sed.spec; split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · rw [show [([] : Text)].flatMap More.sed.lines = [] from rfl, More.sed.run]; exact Nat.zero_le _
end Call
