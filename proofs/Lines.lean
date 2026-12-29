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
  intro a ha; unfold Paper.sheet at ha; rcases List.mem_cons.1 ha with ha | ha
  · subst ha; rfl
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

/-- **Theorem 3, for the pages.** Page `k` of an output shows the lines `a` byte for byte. In front of them stands how many lines and bytes of the output are before them; behind them, if there are others, how many are left. -/
theorem page_output (s : Screen) (p : Paper) (k : Nat) (h : k < (p.pages s).length) :
    ∃ gone a b : List Line, (gone ++ a ++ b).flatMap Line.bytes = p.output ∧
      p.sheet s k = [.before gone.length (gone.flatMap Line.bytes).length] ++ a ++ (if b = [] then [] else [.more b.length (b.flatMap Line.bytes).length]) := by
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
  rw [List.getD_eq_getElem?_getD, hr, Option.getD_some, h4, e, List.length_append, Nat.add_sub_cancel, List.take_left, sizes gone fun c hc => sz c (by simp [hc]), sizes b fun c hc => sz c (by rw [h3]; simp [hc]), List.append_assoc]; rfl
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

/-! ## Lines that stand next to each other -/
def Line.isOutput : Line → Bool | .output _ _ => true | _ => false
/-- `out` is the output of a command line on the disk `D` -/
def Output (D : Disk) (out : Text) : Prop := ∃ l cs said, parse l = some cs ∧ run D none (begin cs) = .ok (out, said)
/-- wherever two lines of output stand next to each other in `ls`, they do so in one output too -/
def Beside (D : Disk) (ls : List Line) : Prop := ∀ u a b v, ls = u ++ a :: b :: v → a.isOutput = true → b.isOutput = true → ∃ out, Output D out ∧ ∃ g r, outputLines [] out = g ++ a :: b :: r
/-- a block that does not begin with output may stand under any other -/
theorem Beside.append {D : Disk} {x y : List Line} (hx : Beside D x) (hy : Beside D y) (h : ∀ a ∈ y.head?, a.isOutput = false) : Beside D (x ++ y) := by
  intro u a b v e ha hb
  rcases List.append_eq_append_iff.1 e with ⟨w, e1, e2⟩ | ⟨w, e1, e2⟩
  · exact hy w a b v e2 ha hb
  · cases w with
    | nil => exact hy [] a b v (by simpa using e2.symm) ha hb
    | cons c w =>
      simp only [List.cons_append, List.cons.injEq] at e2; obtain ⟨rfl, e2⟩ := e2
      cases w with
      | nil => simp only [List.nil_append] at e2; rw [h b (by rw [← e2]; rfl)] at hb; cases hb
      | cons d w => simp only [List.cons_append, List.cons.injEq] at e2; obtain ⟨rfl, _⟩ := e2; exact hx u a b w e1 ha hb
theorem Beside.one {D : Disk} (l : Line) : Beside D [l] := fun u a b v e _ _ => by have := congrArg List.length e; simp at this; omega
/-- a piece of an output, as far as it has room -/
theorem fit_beside {D : Disk} {out : Text} (h : Output D out) (s : Screen) (n : Nat) (g ls : List Line) (e : outputLines [] out = g ++ ls) : Beside D (fit s n ls) := by
  obtain ⟨a, b, e1, e2⟩ := fit_counts s ls n
  rw [e2]
  refine Beside.append (fun u x y v q _ _ => ⟨out, h, g ++ u, v ++ b, by rw [e, e1, q]; simp⟩) ?_ ?_ <;> split
  · intro u a b v e; simp at e
  · exact .one _
  · simp
  · intro a ha; simp at ha; subst ha; rfl
theorem drop_pages (s : Screen) (n : Nat) (j : Nat) : ∀ ls, ∃ m, (pages s n ls).getD j [] = ls.drop m := by
  induction j with
  | zero => intro ls; rw [pages]; split
            · rename_i q; exact ⟨0, by simp [q]⟩
            · exact ⟨0, rfl⟩
  | succ j ih => intro ls; rw [pages]; split
                 · rename_i q; exact ⟨0, by simp [q]⟩
                 · obtain ⟨m, e⟩ := ih (ls.drop (max 1 (fitting s n ls))); rw [List.getD_cons_succ, e, List.drop_drop]; exact ⟨_, rfl⟩
/-- **Theorem 3b, neighbours.** For every disk and all keys: if two lines of output stand next to each other on the screen, there is one command line in whose output they stand next to each other, in this order. Between lines that are no such neighbours there is always one with another bar: a typed one, a message, or how much is left out. -/
theorem neighbours (s : Screen) (D : Disk) (ks : List Event) : Beside D (session s D ks).1 := by
  have key : ∀ (ks : List Event) (a : List Line × Text × Paper), Beside D a.1 → (a.2.2.output = [] ∨ Output D a.2.2.output) → Beside D (ks.foldl (press s D) a).1 := by
    intro ks; induction ks with
    | nil => intro a h _; exact h
    | cons k ks ih =>
      intro a h hp; refine ih _ ?_ ?_
      · by_cases h1 : k = 13
        · subst h1
          show Beside D (a.1 ++ .typed a.2.1 :: answer s D a.2.1)
          have ans : Beside D (answer s D a.2.1) := by
            unfold answer; split
            · exact .one _
            · rename_i cs hc; split
              · exact .one _
              · rename_i out said hr
                refine Beside.append (fit_beside ⟨_, cs, said, hc, hr⟩ s _ [] _ rfl) ?_ ?_ <;> unfold status <;> split
                · intro u a b v e; simp at e
                · exact .one _
                · simp
                · intro a ha; simp at ha; subst ha; rfl
          refine Beside.append h (fun u x y v e hx hy => ?_) (by intro x hx; simp at hx; subst hx; rfl)
          cases u with
          | nil => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1] at hx; cases hx
          | cons c u => simp only [List.cons_append, List.cons.injEq] at e; exact ans u x y v e.2 hx hy
        by_cases q : k = 6 ∨ k = 2
        · rcases press_page s D a k q with e | ⟨j, e⟩ <;> rw [e]
          · exact h
          · refine Beside.append h (fun u x y v e hx hy => ?_) (by intro x hx; unfold Paper.sheet at hx; simp at hx; subst hx; rfl)
            unfold Paper.sheet at e; dsimp only at e
            cases u with
            | nil => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1] at hx; cases hx
            | cons c u =>
              simp only [List.cons_append, List.cons.injEq] at e
              obtain ⟨m, em⟩ := drop_pages s a.2.2.rows j (outputLines [] a.2.2.output)
              rcases hp with z | z
              · have : (a.2.2.pages s).getD j [] = [] := by unfold Paper.pages; rw [em, z]; simp [outputLines]
                rw [this] at e; simp [fit] at e
              · exact fit_beside z s _ ((outputLines [] a.2.2.output).take m) _ (by unfold Paper.pages; rw [em, List.take_append_drop]) u x y v e.2 hx hy
        · rw [press_other s D a k h1 q]; exact h
      · by_cases h1 : k = 13
        · subst h1
          show (paper s D a.2.1).output = [] ∨ Output D (paper s D a.2.1).output
          unfold paper; split
          · exact .inl rfl
          · rename_i cs hc; split
            · exact .inl rfl
            · rename_i out said hr; exact .inr ⟨_, cs, said, hc, hr⟩
        by_cases q : k = 6 ∨ k = 2
        · rcases press_page s D a k q with e | ⟨j, e⟩ <;> rw [e] <;> exact hp
        · rw [press_other s D a k h1 q]; exact hp
  exact key ks _ (fun u a b v e => by simp at e) (.inl rfl)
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
