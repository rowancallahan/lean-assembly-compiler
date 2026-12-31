-- SPDX-License-Identifier: GPL-2.0-only
import CallOnce
/-! # `call_meets` can fail
All that it assumes is true of the pipelines here, and of a disk without files. If `call` came to any other end than the one here, its conclusion would be false: another output, status, message, or one unit of work more or less. -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
/-- the programs as they are, and an empty disk -/
def P0 (p : Nat) (x : Text) : Option Text := some (prog p x)
def D0 : Disk := fun _ => none
theorem right0 : Right P0 prog := fun _ _ _ => rfl
/-- **no other end is possible** -/
theorem one_end {l : List (List Text × Option Text)} (hl : l ≠ []) (ok : ∀ t ∈ l, OkT t) (only : ∀ t ∈ l, ∃ n ∈ onlyWords ++ Prompt.onlyInput, t.1.head? = some n) (hT : (code l).length ≤ 60000) {left : Nat} (lf : left ≤ Shell.mostWork) (M : Mem) {E : End} (h : ∀ E', Right' D0 l left false E' → E' = E) (E' : End) (ne : E' ≠ E) :
    ¬ Goes D0 P0 (code l) (fun g e => g = false ∧ e = E') false (eventB 5 0 left ++ code l) M := fun bad => by
  obtain ⟨g, e, h1, h2, h3⟩ := goes_both hT (call_meets right0 (fun _ _ => rfl) hl ok only hT lf 0 M) bad
  subst h2; subst h3; exact ne (h _ h1)
def l1 : List (List Text × Option Text) := [([txt "echo", txt "a b"], none), ([txt "tr", txt "a", txt "x"], none)]
def l2 : List (List Text × Option Text) := [([txt "tr", txt "a", txt "x"], some (txt "NIX")), ([txt "tsort", txt "z"], none)]
def l3 : List (List Text × Option Text) := [([txt "tr", txt "a", txt "x"], none)]
theorem fine_123 : ∀ l ∈ [l1, l2, l3], l ≠ [] ∧ (∀ t ∈ l, (∃ n ∈ onlyWords ++ Prompt.onlyInput, t.1.head? = some n) ∧ (∀ w ∈ t.1, ∀ b ∈ w, 32 ≤ b) ∧ ∀ f ∈ t.2, ∀ b ∈ f, 32 ≤ b) ∧ (code l).length ≤ 60000 := by decide +kernel
theorem names_in : ∀ n ∈ onlyWords ++ Prompt.onlyInput, n ∈ Prompt.toolNames [] := by decide +kernel
theorem ends_123 {l : List (List Text × Option Text)} (h : l ∈ [l1, l2, l3]) {left : Nat} (lf : left ≤ Shell.mostWork) (M : Mem) {E : End} (r : ∀ E', Right' D0 l left false E' → E' = E) (E' : End) (ne : E' ≠ E) : ¬ Goes D0 P0 (code l) (fun g e => g = false ∧ e = E') false (eventB 5 0 left ++ code l) M := by
  obtain ⟨a, b, c⟩ := fine_123 l h
  refine one_end a (fun t ht => ?_) (fun t ht => (b t ht).1) c lf M r E' ne
  obtain ⟨⟨n, n1, n2⟩, b2, b3⟩ := b t ht
  obtain ⟨ws, f⟩ := t; cases ws with | nil => simp at n2 | cons m args =>
    simp only [List.head?_cons, Option.some.injEq] at n2; subst n2
    exact ⟨⟨_, _, rfl, names_in _ n1, fun w hw b hb => .inl (b2 w (List.mem_cons_of_mem _ hw) b hb)⟩, fun g hg b hb => .inl (b3 g hg b hb)⟩
theorem gives_123 : (let g := Shell.pipe (Prompt.world D0 helpText) none l1; (g.status, g.output, g.said, g.work)) = (0, txt "x b\n", [], 131084) ∧
    (let g := Shell.pipe (Prompt.world D0 helpText) none l2; (g.status, g.output, g.said, g.work)) = (1, [], txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 196608) ∧
    (let g := Shell.pipe (Prompt.world D0 helpText) none l3; (g.status, g.output, g.said, g.work)) = (2, [], txt "an input is wanted: < FILE, or |\n", 65536) := by decide +kernel
theorem right_is {l : List (List Text × Option Text)} {left : Nat} {s : UInt8} {o m : Text} {w : Nat} (h : (let g := Shell.pipe (Prompt.world D0 helpText) none l; (g.status, g.output, g.said, g.work)) = (s, o, m, w)) (E : End) (r : Right' D0 l left false E) : E = if w ≤ left then .done s (left - w) o m else .much := by
  simp only [Prod.mk.injEq] at h; unfold Right' at r; simp only [Bool.false_eq_true, if_false] at r; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at r
  by_cases q : w ≤ left <;> simpa [q] using r
/-- **`echo 'a b' | tr a x`, `tr a x < NIX | tsort z`, `tr a x`: every end but one is refuted**, with a full account and with one that is one unit too small -/
theorem call_bites (M : Mem) :
    (∀ E, E ≠ .done 0 (2 ^ 26 - 131084) (txt "x b\n") [] → ¬ Goes D0 P0 (code l1) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code l1) M) ∧
    (∀ E, E ≠ .done 0 0 (txt "x b\n") [] → ¬ Goes D0 P0 (code l1) (fun g e => g = false ∧ e = E) false (eventB 5 0 131084 ++ code l1) M) ∧
    (∀ E, E ≠ .much → ¬ Goes D0 P0 (code l1) (fun g e => g = false ∧ e = E) false (eventB 5 0 131083 ++ code l1) M) ∧
    (∀ E, E ≠ .done 1 (2 ^ 26 - 196608) [] (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D0 P0 (code l2) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code l2) M) ∧
    (∀ E, E ≠ .done 2 (2 ^ 26 - 65536) [] (txt "an input is wanted: < FILE, or |\n") → ¬ Goes D0 P0 (code l3) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code l3) M) :=
  ⟨ends_123 (by simp) (by decide) M (fun E r => (right_is gives_123.1 E r).trans (if_pos (by decide))), ends_123 (by simp) (by decide) M (fun E r => (right_is gives_123.1 E r).trans (if_pos (by decide))), ends_123 (by simp) (by decide) M (fun E r => (right_is gives_123.1 E r).trans (if_neg (by decide))),
   ends_123 (by simp) (by decide) M (fun E r => (right_is gives_123.2.1 E r).trans (if_pos (by decide))), ends_123 (by simp) (by decide) M (fun E r => (right_is gives_123.2.2 E r).trans (if_pos (by decide)))⟩
/-- the words decide which program runs: here only `echo` and `tr`, not `sed` -/
theorem own_bites : ¬ Own (code l3) (progOf (txt "sed")) := by
  rintro ⟨a, n, r, h1, h2, h3⟩
  have big := (lines_are n h2).big
  have f : (code l3).head? = some 21 ∧ (21 : UInt8) ∉ (code l3).tail ∧ (code l3).tail.takeWhile (· ≠ 15) = txt "tr" ∧ progOf (txt "sed") ≠ progOf (txt "tr") := by decide +kernel
  cases a with
  | cons c a => exact f.2.1 (by rw [h1]; simp)
  | nil =>
    have k : (n ++ 15 :: r).takeWhile (· ≠ 15) = n := by
      rw [List.takeWhile_append_of_pos (fun b hb => by have := big b hb; simp; rintro rfl; exact absurd this (by decide))]; simp
    have e := f.2.2.1; rw [h1] at e; exact f.2.2.2 (h3.trans (congrArg progOf (k.symm.trans e)))
end Call
