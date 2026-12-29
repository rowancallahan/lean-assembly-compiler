-- SPDX-License-Identifier: GPL-2.0-only
import Session
/-! # Theorems 2, 3 and 5 of TRUSTED_SCREEN.md, about the specification alone -/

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
      · unfold status at ha; split at ha <;> simp at ha; subst ha; rfl
/-! ## 2. A command line comes from keys only -/
/-- the keys `b`, none of them Enter, and then the line that they make: Ctrl-F and Ctrl-B change nothing in it -/
def lineOf (b : List Event) : Text := (b.filter fun k => k ≠ 6 ∧ k ≠ 2).foldl edit []
theorem press_page (s : Screen) (D : Disk) (a : List Line × Text × Paper) (k : Event) (h : k = 6 ∨ k = 2) : press s D a k = a ∨ ∃ j, press s D a k = (a.1 ++ a.2.2.sheet s j, a.2.1, { a.2.2 with page := j }) := by
  have h1 : k ≠ 13 := by rcases h with rfl | rfl <;> decide
  unfold press; dsimp only; rw [if_neg h1, if_pos h]
  generalize (if k = 6 then a.2.2.page + 1 else a.2.2.page - 1) = J
  by_cases q : J ≠ a.2.2.page ∧ J < (a.2.2.pages s).length
  · rw [if_pos q]; exact .inr ⟨J, rfl⟩
  · rw [if_neg q]; exact .inl rfl
theorem press_other (s : Screen) (D : Disk) (a : List Line × Text × Paper) (k : Event) (h1 : k ≠ 13) (h : ¬ (k = 6 ∨ k = 2)) : press s D a k = (a.1, edit a.2.1 k, a.2.2) := by unfold press; dsimp only; rw [if_neg h1, if_neg h]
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
theorem sheet_untyped (s : Screen) (p : Paper) (k : Nat) : ∀ a ∈ p.sheet s k, a.isTyped = false := by
  have sub : ∀ (n j : Nat) (ls : List Line), ∀ a ∈ (pages s n ls).getD j [], a ∈ ls := by
    intro n j; induction j with
    | zero => intro ls a h; rw [pages] at h; split at h <;> simp at h; exact h
    | succ j ih => intro ls a h; rw [pages] at h; split at h
                   · simp at h
                   · rw [List.getD_cons_succ] at h; exact List.mem_of_mem_drop (ih _ a h)
  intro a ha; unfold Paper.sheet at ha; rcases List.mem_append.1 ha with ha | ha
  · split at ha <;> simp at ha; subst ha; rfl
  · exact fit_untyped s _ (fun l hl => outputLines_untyped _ _ l (sub _ _ _ l hl)) _ a ha
/-- **Theorem 2.** Cut the keys behind each Enter: `bs` are the blocks, `l` is what came after the last one. The lines that look typed are what `edit` makes of the blocks, in their order, and nothing else; and the line being typed is what it makes of `l`. Whatever is in the files, and whatever pages are shown. -/
theorem typed_from_keys (s : Screen) (D : Disk) (ks : List Event) : ∃ (bs : List (List Event)) (l : List Event), ks = bs.flatMap (· ++ [13]) ++ l ∧ (∀ b ∈ bs, 13 ∉ b) ∧ 13 ∉ l ∧
    (session s D ks).1.filter Line.isTyped = (bs.map fun b => .typed (lineOf b)) ∧ (session s D ks).2.1 = lineOf l := by
  have none' : ∀ l : List Line, (∀ a ∈ l, a.isTyped = false) → l.filter Line.isTyped = [] := fun l h => List.filter_eq_nil_iff.2 fun a ha => by simp [h a ha]
  -- keys without Enter
  have block : ∀ (b : List Event), 13 ∉ b → ∀ a : List Line × Text × Paper, (b.foldl (press s D) a).1.filter Line.isTyped = a.1.filter Line.isTyped ∧ (b.foldl (press s D) a).2.1 = (b.filter fun k => k ≠ 6 ∧ k ≠ 2).foldl edit a.2.1 := by
    intro b; induction b with
    | nil => intro _ a; exact ⟨rfl, rfl⟩
    | cons k b ih =>
      intro h a; simp at h; have h1 : k ≠ 13 := Ne.symm h.1
      obtain ⟨i1, i2⟩ := ih h.2 (press s D a k); rw [List.foldl_cons, i1, i2]
      by_cases q : k = 6 ∨ k = 2
      · rw [List.filter_cons_of_neg (by simp; intro z; exact q.resolve_left z)]
        rcases press_page s D a k q with e | ⟨j, e⟩ <;> rw [e]
        · exact ⟨rfl, rfl⟩
        · dsimp only; rw [List.filter_append, none' _ (sheet_untyped s _ _), List.append_nil]; exact ⟨rfl, rfl⟩
      · rw [press_other s D a k h1 q, List.filter_cons_of_pos (by simp; exact ⟨fun z => q (.inl z), fun z => q (.inr z)⟩), List.foldl_cons]; exact ⟨rfl, rfl⟩
  have blocks : ∀ (bs : List (List Event)), (∀ b ∈ bs, 13 ∉ b) → ∀ a : List Line × Text × Paper, a.2.1 = [] →
      ((bs.flatMap (· ++ [13])).foldl (press s D) a).1.filter Line.isTyped = a.1.filter Line.isTyped ++ (bs.map fun b => .typed (lineOf b)) ∧ ((bs.flatMap (· ++ [13])).foldl (press s D) a).2.1 = [] := by
    intro bs; induction bs with
    | nil => intro _ a h; simp [h]
    | cons b bs ih =>
      intro h a ha
      obtain ⟨j1, j2⟩ := block b (h b (by simp)) a
      rw [List.flatMap_cons, List.foldl_append, List.foldl_append]
      generalize b.foldl (press s D) a = a1 at *
      have e : List.foldl (press s D) a1 [13] = (a1.1 ++ .typed a1.2.1 :: answer s D a1.2.1, [], paper s D a1.2.1) := rfl
      obtain ⟨i1, i2⟩ := ih (fun c hc => h c (by simp [hc])) _ (show (a1.1 ++ .typed a1.2.1 :: answer s D a1.2.1, ([] : Text), paper s D a1.2.1).2.1 = [] from rfl)
      rw [e, i1, i2]; refine ⟨?_, rfl⟩
      dsimp only; rw [List.filter_append, List.filter_cons_of_pos rfl, none' _ (answer_untyped s D _), j1, j2, ha]; simp [lineOf]
  obtain ⟨bs, l, h1, h2, h3⟩ := cut ks
  refine ⟨bs, l, h1, h2, h3, ?_⟩
  rw [session, h1, List.foldl_append]
  obtain ⟨b1, b2⟩ := blocks bs h2 ([], [], ⟨[], 0, 0⟩) rfl
  obtain ⟨c1, c2⟩ := block l h3 ((bs.flatMap (· ++ [13])).foldl (press s D) ([], [], ⟨[], 0, 0⟩))
  exact ⟨by rw [c1, b1]; simp, by rw [c2, b2]; rfl⟩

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
theorem answer_output (s : Screen) (D : Disk) (l : Text) (cs : List Command) (out said : Text) (h1 : parse l = some cs) (h2 : run D none (begin cs) = .ok (out, said)) :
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
  obtain ⟨a, b, h3, h4⟩ := fit_counts s (outputLines [] out) (room s l said)
  refine ⟨a, b, by rw [← h3, outputLines_bytes]; rfl, by rw [← h3]; exact ho out [], ?_⟩
  rw [status, h4, sizes b fun c hc => outputLines_size out [] c (by rw [h3]; simp [hc])]
/-- the other two answers: one message -/
theorem answer_unread (s : Screen) (D : Disk) (l : Text) (h : parse l = none) : answer s D l = [.message sayUsage] := by simp [answer, h]
theorem answer_error (s : Screen) (D : Disk) (l : Text) (cs : List Command) (e : Text) (h1 : parse l = some cs) (h2 : run D none (begin cs) = .error e) : answer s D l = [.message e] := by simp [answer, h1, h2]

/-- **Theorem 3, for the pages.** Page `k` of an output shows the lines `a` byte for byte. In front of it stands how many lines and bytes of the output are before them, unless it is the first page; behind them, if there are others, how many are left. -/
theorem page_output (s : Screen) (p : Paper) (k : Nat) (h : k < (p.pages s).length) :
    ∃ gone a b : List Line, (gone ++ a ++ b).flatMap Line.bytes = p.output ∧
      p.sheet s k = (if k = 0 then [] else [.before gone.length (gone.flatMap Line.bytes).length]) ++ a ++ (if b = [] then [] else [.more b.length (b.flatMap Line.bytes).length]) := by
  have sub : ∀ (n j : Nat) (ls r : List Line), (pages s n ls)[j]? = some r → ∃ g, ls = g ++ r := by
    intro n j; induction j with
    | zero => intro ls r h; rw [pages] at h; split at h <;> simp at h; exact ⟨[], h⟩
    | succ j ih => intro ls r h; rw [pages] at h; split at h
                   · simp at h
                   · rw [List.getElem?_cons_succ] at h; obtain ⟨g, e⟩ := ih _ r h
                     exact ⟨ls.take (max 1 (fitting s n ls)) ++ g, by rw [List.append_assoc, ← e, List.take_append_drop]⟩
  have hr := List.getElem?_eq_getElem h
  generalize (p.pages s)[k] = r at hr
  obtain ⟨gone, e⟩ := sub _ _ _ r hr
  obtain ⟨a, b, h3, h4⟩ := fit_counts s r p.rows
  have sz : ∀ c ∈ gone ++ r, c.size = c.bytes.length := fun c hc => outputLines_size p.output [] c (by rw [e]; exact hc)
  refine ⟨gone, a, b, by rw [List.append_assoc, ← h3, ← e, outputLines_bytes]; rfl, ?_⟩
  unfold Paper.sheet; dsimp only
  rw [List.getD_eq_getElem?_getD, hr, Option.getD_some, h4, e, List.length_append, Nat.add_sub_cancel, List.take_left, sizes gone fun c hc => sz c (by simp [hc]), sizes b fun c hc => sz c (by rw [h3]; simp [hc]), List.append_assoc]
/-- **Ctrl-F leaves nothing out**: if page `k` shows the lines `a`, the next one begins behind them; if it shows none, because the first line is higher than a page, it begins behind that one line. After the last page nothing is left. -/
theorem page_after (s : Screen) (n : Nat) (ls : List Line) (h : ls ≠ []) :
    ∃ a b, ls = a ++ b ∧ (∃ c, fit s n ls = a.take (fitting s n ls) ++ c) ∧ (a.length = fitting s n ls ∨ a.length = 1 ∧ fitting s n ls = 0) ∧ pages s n ls = ls :: pages s n b := by
  have fl : ∀ (ls : List Line) (n : Nat), fitting s n ls ≤ ls.length ∧ ∃ c, fit s n ls = ls.take (fitting s n ls) ++ c := by
    intro ls; induction ls with
    | nil => intro n; exact ⟨Nat.le_refl _, [], rfl⟩
    | cons l ls ih => intro n; rw [fitting, fit]; split
                      · obtain ⟨i1, c, i2⟩ := ih (n - (l.rows s).length); exact ⟨by simp; exact i1, c, by rw [i2]; rfl⟩
                      · exact ⟨Nat.zero_le _, _, rfl⟩
  obtain ⟨f1, c, f2⟩ := fl ls n
  have l1 := List.length_pos_iff.2 h
  refine ⟨ls.take (max 1 (fitting s n ls)), ls.drop (max 1 (fitting s n ls)), (List.take_append_drop _ _).symm, ⟨c, ?_⟩, ?_, by rw [pages, dif_neg h]⟩
  · rw [List.take_take, Nat.min_eq_left (Nat.le_max_right _ _)]; exact f2
  · rw [List.length_take]; omega

/-! ## 5. Nothing is written over -/
/-- **Theorem 5.** More keys only add lines below those that are there. (The line being typed is not among them.) -/
theorem session_grows (s : Screen) (D : Disk) (ks more : List Event) : (session s D ks).1 <+: (session s D (ks ++ more)).1 := by
  have h : ∀ (ks : List Event) (a : List Line × Text × Paper), a.1 <+: (ks.foldl (press s D) a).1 := by
    intro ks; induction ks with
    | nil => intro a; exact List.prefix_rfl
    | cons k ks ih =>
      intro a; refine List.IsPrefix.trans ?_ (ih _)
      by_cases h1 : k = 13
      · subst h1; exact List.prefix_append _ _
      by_cases q : k = 6 ∨ k = 2
      · rcases press_page s D a k q with e | ⟨j, e⟩ <;> rw [e]
        · exact List.prefix_rfl
        · exact List.prefix_append _ _
      · rw [press_other s D a k h1 q]; exact List.prefix_rfl
  rw [session, session, List.foldl_append]; exact h more _
