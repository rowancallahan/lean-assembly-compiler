-- SPDX-License-Identifier: GPL-2.0-only
import Session
/-! # Theorems 2, 3 and 5 of TRUSTED_SCREEN.md, about the specification alone -/

/-! ## 2. A command line comes from keys only -/
/-- the lines that one block of keys gives; Enter came after it -/
def blockLines (s : Screen) (D : Disk) (b : List Event) : List Line := .typed (b.foldl edit []) :: answer s D (b.foldl edit [])
theorem press_block (s : Screen) (D : Disk) (b : List Event) (hb : 13 ∉ b) : ∀ a : List Line × Text, b.foldl (press s D) a = (a.1, b.foldl edit a.2) := by
  induction b with
  | nil => intro a; rfl
  | cons k b ih => intro a; simp at hb; simp only [List.foldl_cons]; rw [ih hb.2, press, if_neg (Ne.symm hb.1)]
theorem press_blocks (s : Screen) (D : Disk) (bs : List (List Event)) (hb : ∀ b ∈ bs, 13 ∉ b) : ∀ d : List Line,
    (bs.flatMap (· ++ [13])).foldl (press s D) (d, []) = (d ++ bs.flatMap (blockLines s D), []) := by
  induction bs with
  | nil => intro d; simp
  | cons b bs ih =>
    intro d
    rw [List.flatMap_cons, List.foldl_append, List.foldl_append, press_block s D b (hb b (by simp))]
    simp only [List.foldl_cons, List.foldl_nil, press, if_true]
    rw [ih (fun c hc => hb c (by simp [hc]))]; simp [blockLines]
/-- all keys, cut behind each Enter -/
theorem cut (ks : List Event) : ∃ (bs : List (List Event)) (l : List Event), ks = bs.flatMap (· ++ [13]) ++ l ∧ (∀ b ∈ bs, 13 ∉ b) ∧ 13 ∉ l := by
  induction ks with
  | nil => exact ⟨[], [], by simp⟩
  | cons k ks ih =>
    obtain ⟨bs, l, h1, h2, h3⟩ := ih
    by_cases hk : k = 13
    · exact ⟨[] :: bs, l, by simp [hk, h1], by simpa using h2, h3⟩
    · cases bs with
      | nil => exact ⟨[], k :: l, by simp [h1], by simp, by simp [h3, Ne.symm hk]⟩
      | cons b bs => exact ⟨(k :: b) :: bs, l, by simp [h1], by simp at h2 ⊢; exact ⟨⟨Ne.symm hk, h2.1⟩, h2.2⟩, h3⟩
/-- **Theorem 2.** Cut the keys behind each Enter: `bs` are the blocks, `l` is what came after the last one. The lines are, block by block, the line that `edit` makes of the block's keys and its answer; and the line being typed is what `edit` makes of `l`. -/
theorem session_blocks (s : Screen) (D : Disk) (ks : List Event) : ∃ (bs : List (List Event)) (l : List Event), ks = bs.flatMap (· ++ [13]) ++ l ∧ (∀ b ∈ bs, 13 ∉ b) ∧ 13 ∉ l ∧
    session s D ks = (bs.flatMap (blockLines s D), l.foldl edit []) := by
  obtain ⟨bs, l, h1, h2, h3⟩ := cut ks
  refine ⟨bs, l, h1, h2, h3, ?_⟩
  rw [session, h1, List.foldl_append, press_blocks s D bs h2, press_block s D l h3]; simp
def Line.isTyped : Line → Bool | .typed _ | .typing _ => true | _ => false
theorem fit_untyped (s : Screen) (ls : List Line) (h : ∀ l ∈ ls, l.isTyped = false) : ∀ n, ∀ l ∈ fit s n ls, l.isTyped = false := by
  induction ls with
  | nil => intro n l hl; simp [fit] at hl
  | cons a ls ih =>
    intro n l hl; rw [fit] at hl; split at hl
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact h _ (by simp)
      · exact ih (fun l hl => h l (by simp [hl])) _ l hl
    · simp at hl; subst hl; rfl
theorem outputLines_untyped (t : Text) : ∀ l, ∀ a ∈ outputLines l t, a.isTyped = false := by
  induction t with
  | nil => intro l a ha; rw [outputLines] at ha; split at ha <;> simp at ha; subst ha; rfl
  | cons b t ih =>
    intro l a ha; rw [outputLines] at ha; split at ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · rfl
      · exact ih _ a ha
    · exact ih _ a ha
/-- an answer, whatever the files and tools are, has no line that looks typed -/
theorem answer_untyped (s : Screen) (D : Disk) (l : Text) : ∀ a ∈ answer s D l, a.isTyped = false := by
  intro a ha; unfold answer at ha; split at ha
  · simp at ha; subst ha; rfl
  · split at ha
    · simp at ha; subst ha; rfl
    · simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · exact fit_untyped s _ (outputLines_untyped _ _) _ a ha
      · split at ha <;> simp at ha; subst ha; rfl
/-- **Theorem 2, in short.** The typed lines are what `edit` makes of the blocks of keys, in their order, and nothing else. -/
theorem typed_from_keys (s : Screen) (D : Disk) (ks : List Event) : ∃ (bs : List (List Event)) (l : List Event), ks = bs.flatMap (· ++ [13]) ++ l ∧ (∀ b ∈ bs, 13 ∉ b) ∧ 13 ∉ l ∧
    (session s D ks).1.filter Line.isTyped = bs.map fun b => .typed (b.foldl edit []) := by
  obtain ⟨bs, l, h1, h2, h3, h4⟩ := session_blocks s D ks
  refine ⟨bs, l, h1, h2, h3, ?_⟩
  rw [h4]; clear h1 h2 h4
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have : (answer s D (b.foldl edit [])).filter Line.isTyped = [] := List.filter_eq_nil_iff.2 fun a ha => by simp [answer_untyped s D _ a ha]
    rw [List.flatMap_cons, List.filter_append, ih, blockLines, List.filter_cons_of_pos rfl, this]; rfl

/-! ## 3. Its output is the tools' output -/
def Line.bytes : Line → Text | .output t ended => t ++ if ended then [10] else [] | _ => []
/-- cutting an output into lines loses nothing -/
theorem outputLines_bytes (t : Text) : ∀ l, (outputLines l t).flatMap Line.bytes = l ++ t := by
  induction t with
  | nil => intro l; rw [outputLines]; split <;> simp_all [Line.bytes]
  | cons b t ih => intro l; rw [outputLines]; split <;> simp_all [Line.bytes]
/-- what is shown of the lines `ls`: the first ones, and the number of all others with their bytes -/
theorem fit_counts (s : Screen) (ls : List Line) : ∀ n, ∃ a b, ls = a ++ b ∧ fit s n ls = a ++ if b = [] then [] else [.more b.length (b.map Line.size).sum] := by
  induction ls with
  | nil => intro n; exact ⟨[], [], rfl, rfl⟩
  | cons l ls ih =>
    intro n; rw [fit]; split
    · obtain ⟨a, b, h1, h2⟩ := ih (n - (l.rows s).length); exact ⟨l :: a, b, by simp [h1], by simp [h2]⟩
    · exact ⟨[], l :: ls, rfl, by simp⟩
theorem outputLines_size (t : Text) : ∀ l, ∀ a ∈ outputLines l t, a.size = a.bytes.length := by
  induction t with
  | nil => intro l a ha; rw [outputLines] at ha; split at ha <;> simp at ha; subst ha; simp [Line.size, Line.bytes]
  | cons b t ih =>
    intro l a ha; rw [outputLines] at ha; split at ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp [Line.size, Line.bytes]
      · exact ih _ a ha
    · exact ih _ a ha
theorem sizes (b : List Line) (h : ∀ a ∈ b, a.size = a.bytes.length) : (b.map Line.size).sum = (b.flatMap Line.bytes).length := by
  induction b with
  | nil => rfl
  | cons a b ih => simp [h a (by simp), ih fun a ha => h a (by simp [ha])]
/-- **Theorem 3.** A line that can be read, and whose commands run on the disk `D`, is answered with the output `out` of the last tool: its first lines `a` byte for byte, then, if there are others, their number and the number of their bytes; then the statuses that are not 0. -/
theorem answer_output (s : Screen) (D : Disk) (l : Text) (cs : List Command) (out said : Text) (h1 : parse l = some cs) (h2 : run D none cs = .ok (out, said)) :
    ∃ a b : List Line, (a ++ b).flatMap Line.bytes = out ∧ (∀ c ∈ a ++ b, ∃ t e, c = .output t e) ∧
      answer s D l = a ++ (if b = [] then [] else [.more b.length (b.flatMap Line.bytes).length]) ++ if said = [] then [] else [.message (txt "status:" ++ said)] := by
  have ho : ∀ (t : Text) (l : Text), ∀ c ∈ outputLines l t, ∃ t e, c = .output t e := by
    intro t; induction t with
    | nil => intro l a ha; rw [outputLines] at ha; split at ha <;> simp at ha; exact ⟨_, _, ha⟩
    | cons b t ih =>
      intro l a ha; rw [outputLines] at ha; split at ha
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨_, _, rfl⟩
        · exact ih _ a ha
      · exact ih _ a ha
  unfold answer; simp only [h1, h2]
  obtain ⟨a, b, h3, h4⟩ := fit_counts s (outputLines [] out) (s.rows - (((.typed l :: if said = [] then [] else [Line.message (txt "status:" ++ said)]).flatMap (Line.rows s)).length + 2))
  refine ⟨a, b, by rw [← h3, outputLines_bytes]; rfl, by rw [← h3]; exact ho out [], ?_⟩
  rw [h4, sizes b fun c hc => outputLines_size out [] c (by rw [h3]; simp [hc])]
/-- the other two answers: one message -/
theorem answer_unread (s : Screen) (D : Disk) (l : Text) (h : parse l = none) : answer s D l = [.message sayUsage] := by simp [answer, h]
theorem answer_error (s : Screen) (D : Disk) (l : Text) (cs : List Command) (e : Text) (h1 : parse l = some cs) (h2 : run D none cs = .error e) : answer s D l = [.message e] := by simp [answer, h1, h2]

/-! ## 5. Nothing is written over -/
/-- **Theorem 5.** More keys only add lines below those that are there. (The line being typed is not among them.) -/
theorem session_grows (s : Screen) (D : Disk) (ks more : List Event) : (session s D ks).1 <+: (session s D (ks ++ more)).1 := by
  have h : ∀ (ks : List Event) (a : List Line × Text), a.1 <+: (ks.foldl (press s D) a).1 := by
    intro ks; induction ks with
    | nil => intro a; exact List.prefix_rfl
    | cons k ks ih =>
      intro a; refine List.IsPrefix.trans ?_ (ih _)
      unfold press; split
      · exact List.prefix_append _ _
      · exact List.prefix_rfl
  rw [session, session, List.foldl_append]; exact h more _
