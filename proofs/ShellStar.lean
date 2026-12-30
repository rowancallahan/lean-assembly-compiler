-- SPDX-License-Identifier: GPL-2.0-only
import ShellGo
import GlobMeets
/-! # nano/next/shell.lean: a word with `*` or `?`: what `glob` and then `sort` give for it is what `Shell.found` says -/
namespace Script
open Shell (Word Piece State World Cmd)
open Parse (Ok OkW)
/-- `1` and `2` for `*` and `?` mean the same to `glob` -/
theorem fits_code (p : List (UInt8 × Bool)) (h : ∀ a ∈ p, big a.1) : ∀ n : Text, Shell.fits ((Glob.pattern (p.map codeP)).map fun (b, q) => (Prompt.capital b, q)) n = Shell.fits (p.map fun (b, q) => (Prompt.capital b, q)) n := by
  induction p with
  | nil => intro n; rfl
  | cons a p ih =>
    intro n; have ih := ih fun a ha => h a (by simp [ha])
    obtain ⟨b, q⟩ := a; have hb : big b := h (b, q) (by simp)
    have cap : ∀ b : UInt8, (32 ≤ b ∨ b = 10) → b ≠ 42 → b ≠ 63 → b ≠ 1 ∧ b ≠ 2 ∧ Prompt.capital b ≠ 42 ∧ Prompt.capital b ≠ 63 := allBytes (by decide +kernel)
    have big1 : ∀ b : UInt8, (32 ≤ b ∨ b = 10) → b ≠ 1 ∧ b ≠ 2 := allBytes (by decide +kernel)
    simp only [Glob.pattern, List.map_cons, List.map_map] at ih ⊢
    by_cases q1 : (b, q) = (42, false)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q1
      rw [show Prompt.capital 42 = 42 from rfl, show (if codeP (42, false) = 1 then ((42 : UInt8), false) else if codeP (42, false) = 2 then (63, false) else (codeP (42, false), true)) = (42, false) from rfl]
      simp only [show Prompt.capital 42 = 42 from rfl, Shell.fits]; congr 1; funext k; exact ih _
    by_cases q2 : (b, q) = (63, false)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q2
      rw [show (if codeP (63, false) = 1 then ((42 : UInt8), false) else if codeP (63, false) = 2 then (63, false) else (codeP (63, false), true)) = (63, false) from rfl]
      simp only [show Prompt.capital 63 = 63 from rfl, Shell.fits]; cases n with | nil => rfl | cons c n => exact ih _
    have c1 : codeP (b, q) = b := by
      unfold codeP; cases q with | true => rfl | false => simp at q1 q2; simp [q1, q2]
    rw [c1, if_neg (big1 b hb).1, if_neg (big1 b hb).2]
    have eq : ∀ (z : Bool) (P : List (UInt8 × Bool)), (z = false → Prompt.capital b ≠ 42 ∧ Prompt.capital b ≠ 63) → Shell.fits ((Prompt.capital b, z) :: P) n = match n with | [] => false | c :: t => Prompt.capital b = c ∧ Shell.fits P t := by
      intro z P hz; rw [Shell.fits.eq_def]
      split
      · next e => cases e
      · next e => obtain ⟨e1, -⟩ := List.cons.inj e; obtain ⟨e1, e2⟩ := Prod.mk.inj e1; exact absurd e1 (hz e2).1
      · next e => obtain ⟨e1, -⟩ := List.cons.inj e; obtain ⟨e1, e2⟩ := Prod.mk.inj e1; exact absurd e1 (hz e2).2
      · next e => obtain ⟨e1, e2⟩ := List.cons.inj e; obtain ⟨e1, -⟩ := Prod.mk.inj e1; subst e1 e2; rfl
    dsimp only
    rw [eq true _ (by simp), eq q _ (fun z => by subst z; exact (cap b hb (by simpa using q1) (by simpa using q2)).2.2)]
    cases n with | nil => rfl | cons c n => dsimp only; rw [ih n]
theorem of_while {A} {f : A → Bool} {l : List A} {a : A} (h : a ∈ l.takeWhile f) : f a = true := (List.all_eq_true.1 (List.all_takeWhile (l := l))) a h
/-- the letters of a value are typed ones -/
theorem value_big {σ : State} (hv : OkV σ.vars) {w : Word} (h : OkW w) : ∀ a ∈ Shell.value σ w, big a.1 := fun a ha => flat_big hv h a.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
/-- behind the last `/` -/
def tailP (v : List (UInt8 × Bool)) : List (UInt8 × Bool) := (v.reverse.takeWhile (·.1 ≠ 47)).reverse
theorem tail_split (v : List (UInt8 × Bool)) : ∃ d, v = d ++ tailP v ∧ (d = [] ∨ ∃ d' q, d = d' ++ [(47, q)]) ∧ (∀ a ∈ tailP v, a.1 ≠ 47) := by
  refine ⟨(v.reverse.dropWhile (·.1 ≠ 47)).reverse, ?_, ?_, ?_⟩
  · rw [tailP, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · cases h : v.reverse.dropWhile (·.1 ≠ 47) with
    | nil => exact .inl rfl
    | cons a l => have := List.head?_dropWhile_not (fun a : UInt8 × Bool => decide (a.1 ≠ 47)) v.reverse; rw [h] at this
                  refine .inr ⟨l.reverse, a.2, ?_⟩; simp at this; rw [List.reverse_cons, ← this]
  · intro a ha; rw [tailP, List.mem_reverse] at ha; exact fun z => absurd z (by simpa using of_while ha)
/-- the directory of such a word has no `*`: behind one there is no `/` -/
theorem dir_flat {σ : State} {w : Word} (ok : Cmd.starOk.ok w = true) {d p : List (UInt8 × Bool)} (h : Shell.value σ w = d ++ p) (hd : d = [] ∨ ∃ d' q, d = d' ++ [(47, q)]) : d.any star = false := by
  have sp : Shell.value σ w = Shell.value σ (w.takeWhile fun p => Shell.noStar [p]) ++ Shell.value σ (w.dropWhile fun p => Shell.noStar [p]) := by
    conv => lhs; rw [← List.takeWhile_append_dropWhile (p := fun p => Shell.noStar [p]) (l := w)]
    simp only [Shell.value, List.flatMap_append]
  have a1 : (Shell.value σ (w.takeWhile fun p => Shell.noStar [p])).any star = false := by
    rw [star_word, Bool.not_eq_false']; unfold Shell.noStar; rw [List.all_eq_true]; intro p hp; have := of_while hp; simpa [Shell.noStar] using this
  have a2 : ∀ a ∈ Shell.value σ (w.dropWhile fun p => Shell.noStar [p]), a.1 ≠ 47 := by
    intro a ha; obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    unfold Cmd.starOk.ok at ok; have := (List.all_eq_true.1 ok) q hq
    cases q with
    | quote => cases ha
    | lit b f => rw [List.mem_singleton.1 ha]; simpa using this
    | var y => cases this
    | status => cases this
  rcases hd with rfl | ⟨d', q, rfl⟩
  · rfl
  rw [sp] at h; generalize Shell.value σ (w.takeWhile _) = A at *; generalize Shell.value σ (w.dropWhile _) = B at *
  rcases List.append_eq_append_iff.1 h with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
  · -- all of `A` is in front of the last `/`, so the `/` is in `B`, or `m` is empty
    rcases List.eq_nil_or_concat m with rfl | ⟨m', a, rfl⟩
    · rw [List.append_nil] at e1; rw [e1]; exact a1
    · have : a = (47, q) := by have := congrArg List.getLast? e1; simpa using this.symm
      exact absurd (by rw [this]) (a2 a (by rw [e2]; simp))
  · rw [e1, List.any_append, Bool.or_eq_false_iff] at a1; exact a1.1
theorem before_eq (a : Text) : ∀ b : Text, Shell.before a b = lineOrder false a b := by
  induction a with
  | nil => intro b; simp [Shell.before, lineOrder]
  | cons x a ih =>
    intro b; cases b with
    | nil => simp [Shell.before, lineOrder]
    | cons y b => rw [Shell.before, ih]; simp only [lineOrder, Bool.false_eq_true, if_false, decide_eq_true_eq, List.cons_le_cons_iff]
theorem order_app (d a b : Text) : lineOrder false (d ++ a) (d ++ b) = lineOrder false a b := by
  induction d with
  | nil => rfl
  | cons x d ih => simp only [lineOrder, Bool.false_eq_true, if_false, List.cons_append, List.cons_le_cons_iff] at ih ⊢; simpa [UInt8.lt_irrefl] using ih
theorem map_sort (d : Text) (l : List Text) : (l.map (d ++ ·)).mergeSort (lineOrder false) = (l.mergeSort Shell.before).map (d ++ ·) := by
  have e : Shell.before = lineOrder false := by funext a b; exact before_eq a b
  refine (SortedAs.eq (r := false) ⟨(List.mergeSort_perm l _).map _, ?_⟩).symm
  rw [e, List.pairwise_map]
  exact (List.pairwise_mergeSort (order_trans false) (order_total false) l).imp fun {a b} h => by rw [order_app]; exact h
/-- the lines of a list of names -/
theorem lines_names (l : List Text) (h : ∀ a ∈ l, 10 ∉ a) : lines (l.flatMap (· ++ [10])) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.append_assoc, List.singleton_append, lines, linesOf_cons a _ (h a (by simp))]; show [] ++ a :: lines _ = _; rw [ih fun b hb => h b (by simp [hb])]; rfl
/-- **what `sort` makes of the names** -/
theorem sort_names (l : List Text) (h : ∀ a ∈ l, 10 ∉ a) (hl : (l.flatMap (· ++ [10])).length < 2 ^ 31) : Tool.sort.m (0 :: l.flatMap (· ++ [10])) = 0 :: (l.mergeSort (lineOrder false)).flatMap (· ++ [10]) := by
  have := Tool.sort.sort_correct [] [] (l.flatMap (· ++ [10])) rfl ⟨by simp, by simp, by simp only [block, words, List.length_cons, List.length_append, List.flatMap_nil, List.length_nil]; omega⟩
  rw [show block [] [] (l.flatMap (· ++ [10])) = 0 :: l.flatMap (· ++ [10]) from rfl] at this
  rw [this, show Tool.sort.spec [] [] (l.flatMap (· ++ [10])) = (0, ((lines (l.flatMap (· ++ [10]))).mergeSort (lineOrder false)).flatMap (· ++ [10])) by simp only [Tool.sort.spec, show only (options [114, 117] [] [] []) = some [] by simp [only, options]]; rfl, lines_names l h]
/-- **what `glob` finds**, put in order, is what the word means -/
theorem found_eq (W : World) (hW : W.same = Prompt.capital) {σ : State} (hv : OkV σ.vars) {w : Word} (h : OkW w) (t : Text) :
    ((Glob.found (Shell.cut σ w).1 ((Shell.cut σ w).2.map codeP) t).mergeSort (lineOrder false)) = Shell.found W σ w (Prompt.namesIn t) := by
  have hb : ∀ a ∈ (Shell.cut σ w).2, big a.1 := fun a ha => value_big hv h a (by
    obtain ⟨d, e, -, -⟩ := tail_split (Shell.value σ w); rw [e]; exact List.mem_append_right _ ha)
  rw [Glob.found, map_sort, Shell.found]; dsimp only
  congr 2; refine List.filter_congr fun n _ => ?_
  rw [Glob.fitting, fits_code _ hb, hW]; congr 2
  -- a dot in front
  cases (Shell.cut σ w).2 with
  | nil => rfl
  | cons a p =>
    obtain ⟨b, q⟩ := a
    have a1 : ∀ (q : Bool) (b : UInt8), codeP (b, q) = 46 ↔ b = 46 := by intro q; cases q <;> exact allBytes (by decide +kernel)
    simp [a1]
end Script
