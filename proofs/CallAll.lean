-- SPDX-License-Identifier: GPL-2.0-only
import CallLists
/-! # `call` meets its specification, for every pipeline; and this can fail
A new tool needs its name in `finished` and one line in `finished_ok`; `all_finished` fails if it was forgotten. -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
/-- the tools of which it is proved -/
def finished : List Text := onlyWords ++ Prompt.onlyInput ++ (six ++ ten ++ [txt "cat"] ++ [txt "wc"] ++ five ++ [txt "patch"] ++ [txt "uuencode"] ++ [txt "grep", txt "sed"] ++ [txt "ls", txt "find", txt "du"])
theorem finished_ok {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ∀ n ∈ finished, ToolOk D P n := by
  intro n h; rcases List.mem_append.1 h with h | h
  · exact only_tool hP n h
  rcases List.mem_append.1 h with h | h
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h
    · exact list_tool short (.inl h)
    · exact list_tool short (.inr h)
    · rw [h]; exact du_tool hP short
  rcases List.mem_append.1 h with h | h
  rotate_left
  · exact given_tools hP short n h
  simp only [List.mem_append, List.mem_singleton] at h; rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact one_tools hP short n h
  · exact ten_tools hP short n h
  · rw [h]; exact cat_tool hP short
  · rw [h]; exact wc_tool hP short
  · exact two_tools hP short n h
  · rw [h]; exact patch_tool hP short
  · rw [h]; exact uu_tool hP short
theorem all_finished : ∀ n ∈ Prompt.toolNames [], n ∈ finished := by decide +kernel
/-- **`call` meets its specification**, for every pipeline of the tools of the image, with any words, each also with `< FILE`; for any disk, and whatever comes -/
theorem call_all {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {l : List (List Text × Option Text)} (hl : l ≠ []) (ok : ∀ t ∈ l, OkT t) (hT : (code l).length ≤ 60000) {left : Nat} (lf : left ≤ Shell.mostWork) (b0 : UInt8) (M : Mem) :
    Goes D P (code l) (Right' D l left) false (eventB 5 b0 left ++ code l) M :=
  call_ok short hl ok (fun t h n q => by
    obtain ⟨⟨m, args, e, kn, -⟩, -⟩ := ok t h; rw [e] at q; cases q; exact finished_ok hP short _ (all_finished _ kn)) hT lf b0 M
/-! ## It can fail -/
/-- a disk with two files, and the list of its directory -/
def D2 : Disk := fun p => if p = txt "/A" then some (txt "a\na\nb") else if p = txt "/B" then some (txt "b\nc") else if p = txt "/" ∨ p = txt "//" then some (txt "5 A\n3 B\ndir D/\n") else none
theorem short2 : ∀ p, 254 < p.length → D2 p = none := fun p h => by
  unfold D2; rw [if_neg (fun q => by rw [q] at h; exact absurd h (by decide)), if_neg (fun q => by rw [q] at h; exact absurd h (by decide)), if_neg (fun q => by rcases q with q | q <;> (rw [q] at h; exact absurd h (by decide)))]
/-- **no other end is possible** -/
theorem all_end {l : List (List Text × Option Text)} (fine : l ≠ [] ∧ (∀ t ∈ l, (∃ n ∈ finished, t.1.head? = some n) ∧ (∀ w ∈ t.1, ∀ b ∈ w, 32 ≤ b) ∧ ∀ f ∈ t.2, ∀ b ∈ f, 32 ≤ b) ∧ (code l).length ≤ 60000) {left : Nat} (lf : left ≤ Shell.mostWork) (M : Mem) {s : UInt8} {o m : Text} {w : Nat}
    (h : (let g := Shell.pipe (Prompt.world D2 helpText) none l; (g.status, g.output, g.said, g.work)) = (s, o, m, w)) (E' : End) (ne : E' ≠ if w ≤ left then .done s (left - w) o m else .much) : ¬ Goes D2 P0 (code l) (fun g e => g = false ∧ e = E') false (eventB 5 0 left ++ code l) M := fun bad => by
  have names : ∀ n ∈ finished, n ∈ Prompt.toolNames [] := by decide +kernel
  obtain ⟨a, b, c⟩ := fine
  obtain ⟨g, e, h1, h2, h3⟩ := goes_both c (call_all right0 short2 a (fun t ht => by
    obtain ⟨⟨n, n1, n2⟩, b2, b3⟩ := b t ht
    obtain ⟨ws, f⟩ := t; cases ws with | nil => simp at n2 | cons m args =>
      simp only [List.head?_cons, Option.some.injEq] at n2; subst n2
      exact ⟨⟨_, _, rfl, names _ n1, fun w hw b hb => .inl (b2 w (List.mem_cons_of_mem _ hw) b hb)⟩, fun g hg b hb => .inl (b3 g hg b hb)⟩) c lf 0 M) bad
  subst h2; subst h3
  simp only [Prod.mk.injEq] at h; unfold Right' at h1; simp only [Bool.false_eq_true, if_false] at h1; rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at h1
  refine ne ?_; by_cases q : w ≤ left <;> simpa [q] using h1
def g1 : List (List Text × Option Text) := [([txt "nl", txt "/A", txt "NIX", txt "/B"], none)]
def g3 : List (List Text × Option Text) := [([txt "head", txt "-n", txt "1", txt "/A", txt "NIX", txt "/B"], none), ([txt "cat"], none)]
def g4 : List (List Text × Option Text) := [([txt "sha256sum"], some (txt "/B"))]
def g5 : List (List Text × Option Text) := [([txt "wc", txt "-lc", txt "/A", txt "NIX", txt "/B"], none)]
def g6 : List (List Text × Option Text) := [([txt "diff", txt "/A", txt "/B"], none), ([txt "cat"], none)]
def g7 : List (List Text × Option Text) := [([txt "cmp", txt "NIX", txt "/B"], none)]
def g8 : List (List Text × Option Text) := [([txt "diff", txt "-u", txt "/A", txt "/B"], none), ([txt "patch", txt "-o", txt "-", txt "/A"], none)]
def g9 : List (List Text × Option Text) := [([txt "uuencode", txt "/B", txt "name"], none)]
def g10 : List (List Text × Option Text) := [([txt "grep", txt "b", txt "NIX", txt "/A"], none)]
def g11 : List (List Text × Option Text) := [([txt "sed", txt "-n", txt "-e", txt "s/b/x/p", txt "/A", txt "/B"], none)]
def g12 : List (List Text × Option Text) := [([txt "grep", txt "-q", txt "b", txt "NIX", txt "/A"], none)]
def g13 : List (List Text × Option Text) := [([txt "ls", txt "/", txt "/NIX"], none)]
def g14 : List (List Text × Option Text) := [([txt "find"], none), ([txt "du"], none)]
def g2 : List (List Text × Option Text) := [([txt "uniq", txt "/A"], none), ([txt "expand", txt "-t", txt "x"], none)]
theorem fine_g : ∀ l ∈ [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14], l ≠ [] ∧ (∀ t ∈ l, (∃ n ∈ finished, t.1.head? = some n) ∧ (∀ w ∈ t.1, ∀ b ∈ w, 32 ≤ b) ∧ ∀ f ∈ t.2, ∀ b ∈ f, 32 ≤ b) ∧ (code l).length ≤ 60000 := by decide +kernel
/-- **`nl /A NIX /B`: every end but one is refuted**: the two files without the newline at their end, the message, the status 1, the work to the last unit; with one unit too little, every end but "too much" -/
theorem one_bites (M : Mem) :
    (∀ E, E ≠ .done 1 (2 ^ 26 - 262261) (txt "     1\ta\n     2\ta\n     3\tb\n     4\tb\n     5\tc\n") (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g1) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g1) M) ∧
    (∀ E, E ≠ .much → ¬ Goes D2 P0 (code g1) (fun g e => g = false ∧ e = E) false (eventB 5 0 262260 ++ code g1) M) ∧
    (∀ E, E ≠ .done 1 (2 ^ 26 - 196661) [] [] → ¬ Goes D2 P0 (code g2) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g2) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g1; (g.status, g.output, g.said, g.work)) = (1, txt "     1\ta\n     2\ta\n     3\tb\n     4\tb\n     5\tc\n", txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 262261) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g2; (g.status, g.output, g.said, g.work)) = (1, [], [], 196661) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_neg (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2 E (by rw [if_pos (by decide)]; exact ne)⟩
/-- **`head -n 1 /A NIX /B | cat` and `sha256sum < /B`**: the titles, the empty line between them, the name `-`; no other end -/
theorem ten_bites (M : Mem) :
    (∀ E, E ≠ .done 0 (2 ^ 26 - 327833) (txt "==> /A <==\na\n\n==> /B <==\nb\n") (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g3) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g3) M) ∧
    (∀ E, E ≠ .done 0 (2 ^ 26 - 131167) (txt "6c516cfc306e53636a409aa84780db9730490c6b3928ccab0f183a8fbc39124e  -\n") [] → ¬ Goes D2 P0 (code g4) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g4) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g3; (g.status, g.output, g.said, g.work)) = (0, txt "==> /A <==\na\n\n==> /B <==\nb\n", txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 327833) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g4; (g.status, g.output, g.said, g.work)) = (0, txt "6c516cfc306e53636a409aa84780db9730490c6b3928ccab0f183a8fbc39124e  -\n", [], 131167) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2 E (by rw [if_pos (by decide)]; exact ne)⟩
/-- **`wc -lc /A NIX /B`**: a line for each file that is there, the sum, the message; no other end -/
theorem wc_bites (M : Mem) : ∀ E, E ≠ .done 1 (2 ^ 26 - 262240) (txt "2 5 /A\n1 3 /B\n3 8 total\n") (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g5) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g5) M :=
  fun E ne => all_end (fine_g _ (by simp)) (by decide) M (s := 1) (o := txt "2 5 /A\n1 3 /B\n3 8 total\n") (m := txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") (w := 262240) (by decide +kernel) E (by rw [if_pos (by decide)]; exact ne)
/-- **`diff /A /B | cat` and `cmp NIX /B`**: the output of the real `diff`; one file that is not there; no other end -/
theorem two_bites (M : Mem) :
    (∀ E, E ≠ .done 0 (2 ^ 26 - 262480) (txt "1,3c1,2\n< a\n< a\n< b\n\\ No newline at end of file\n---\n> b\n> c\n\\ No newline at end of file\n") [] → ¬ Goes D2 P0 (code g6) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g6) M) ∧
    (∀ E, E ≠ .done 2 (2 ^ 26 - 196635) [] (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g7) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g7) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g6; (g.status, g.output, g.said, g.work)) = (0, txt "1,3c1,2\n< a\n< a\n< b\n\\ No newline at end of file\n---\n> b\n> c\n\\ No newline at end of file\n", [], 262480) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g7; (g.status, g.output, g.said, g.work)) = (2, [], txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 196635) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2 E (by rw [if_pos (by decide)]; exact ne)⟩
/-- **`diff -u /A /B | patch -o - /A`** gives `/B`; **`uuencode /B name`**; no other end -/
theorem patch_bites (M : Mem) :
    (∀ E, E ≠ .done 0 (2 ^ 26 - 328002) (txt "b\nc") [] → ¬ Goes D2 P0 (code g8) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g8) M) ∧
    (∀ E, E ≠ .done 0 (2 ^ 26 - 131126) (txt "begin 644 name\n#8@IC\n`\nend\n") [] → ¬ Goes D2 P0 (code g9) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g9) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g8; (g.status, g.output, g.said, g.work)) = (0, txt "b\nc", [], 328002) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g9; (g.status, g.output, g.said, g.work)) = (0, txt "begin 644 name\n#8@IC\n`\nend\n", [], 131126) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2 E (by rw [if_pos (by decide)]; exact ne)⟩
/-- **`grep b NIX /A`, `sed -n -e s/b/x/p /A /B`, `grep -q b NIX /A`**: the name in front of the line, though only one file is left, and the status 2; both files as one text; the status 0 of `-q`, though a file is not there; no other end -/
theorem given_bites (M : Mem) :
    (∀ E, E ≠ .done 2 (2 ^ 26 - 196658) (txt "/A:b\n") (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g10) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g10) M) ∧
    (∀ E, E ≠ .done 0 (2 ^ 26 - 196684) (txt "x\nx\n") [] → ¬ Goes D2 P0 (code g11) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g11) M) ∧
    (∀ E, E ≠ .done 0 (2 ^ 26 - 196653) [] (txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g12) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g12) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g10; (g.status, g.output, g.said, g.work)) = (2, txt "/A:b\n", txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 196658) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g11; (g.status, g.output, g.said, g.work)) = (0, txt "x\nx\n", [], 196684) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g12; (g.status, g.output, g.said, g.work)) = (0, [], txt "NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 196653) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2.2 E (by rw [if_pos (by decide)]; exact ne)⟩
/-- **`ls / /NIX` and `find | du`**: the list that is there, the message, the status 2; the sum of a list that comes through the pipe; no other end -/
theorem list_bites (M : Mem) :
    (∀ E, E ≠ .done 2 (2 ^ 26 - 196743) (txt "5 A\n3 B\ndir D/\n") (txt "/NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n") → ¬ Goes D2 P0 (code g13) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g13) M) ∧
    (∀ E, E ≠ .done 0 (2 ^ 26 - 196792) (txt "8 bytes in 2 files, 1 directories\n") [] → ¬ Goes D2 P0 (code g14) (fun g e => g = false ∧ e = E) false (eventB 5 0 (2 ^ 26) ++ code g14) M) := by
  have g : (let g := Shell.pipe (Prompt.world D2 helpText) none g13; (g.status, g.output, g.said, g.work)) = (2, txt "5 A\n3 B\ndir D/\n", txt "/NIX: not there, there twice, damaged or slow; several disks: 1:/PATH\n", 196743) ∧
    (let g := Shell.pipe (Prompt.world D2 helpText) none g14; (g.status, g.output, g.said, g.work)) = (0, txt "8 bytes in 2 files, 1 directories\n", [], 196792) := by decide +kernel
  exact ⟨fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.1 E (by rw [if_pos (by decide)]; exact ne), fun E ne => all_end (fine_g _ (by simp)) (by decide) M g.2 E (by rw [if_pos (by decide)]; exact ne)⟩
end Call
