-- SPDX-License-Identifier: GPL-2.0-only
import ShowRan
/-! # nano/next/step.lean: a pipeline ran, its output is seen, the script is at its end -/
namespace Show
open Script (le4 eventB w4_eq b4_eq)
open Brain (answer tell who nxt ce cp l4 w4 bODY rAW rES pAP sTA)
open Step (Typed)
open Call (code)
/-! ## The messages -/
theorem split_lines (a b : Text) (h : 10 ∉ a) : (a ++ 10 :: b).splitOn 10 = a :: b.splitOn 10 := by
  rw [Path.split_at, if_pos (by simp)]
  have tw : (a ++ 10 :: b).takeWhile (· != 10) = a ∧ (a ++ 10 :: b).dropWhile (· != 10) = 10 :: b := by
    induction a with
    | nil => simp
    | cons c a ih => simp only [List.mem_cons, not_or] at h; have := ih h.2; simp [Ne.symm h.1, this]
  rw [tw.1, tw.2]; rfl
theorem messages_nl (a b : Text) (h : 10 ∉ a) : Prompt.messages (a ++ 10 :: b) = (if a = [] then [] else [.old (.message a)]) ++ Prompt.messages b := by
  unfold Prompt.messages; rw [split_lines a b h, List.filter_cons]; by_cases q : a = [] <;> simp [q]
theorem messages_last (a : Text) (h : 10 ∉ a) : Prompt.messages a = if a = [] then [] else [.old (.message a)] := by
  unfold Prompt.messages; rw [Path.split_at, if_neg h]; by_cases q : a = [] <;> simp [q]
theorem says_eq (c : UInt64) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} (o : Text), Seg x i e l → l.length ≤ n → l.length ≤ 900000 → says n x c i e o = o ++ linesB c.toNat (Prompt.messages l) := by
  induction l using byLines with
  | nil => intro n x i e o h _ _; have : linesB c.toNat (Prompt.messages []) = [] := by rw [messages_last [] (by simp)]; rfl
           rw [this]; cases n <;> simp [says, h.nil]
  | more l hl ih =>
    intro n x i e o h hn hm
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, b, -, h2, h3, h4, h5, h6⟩ := line_step h hl
      have l1 := h.le; have l4 := h4.le
      have r : (if (i == lineEnd (len' x) x i e) = true then o else row x c 5 i (lineEnd (len' x) x i e) 0 o) = o ++ linesB c.toNat (if a = [] then [] else [.old (.message a)]) := by
        by_cases q : a = []
        · rw [if_pos (by rw [q] at h4; simpa using Seg.nil_eq h4), if_pos q]; simp [linesB]
        · have ne : ¬ i = lineEnd (len' x) x i e := fun z => q (List.length_eq_zero_iff.1 (by rw [← z] at l4; omega))
          rw [if_neg (by simpa using ne), if_neg q, row_is, Step.row_eq c 5 0 .message o h4 (by omega) hc rfl (by omega) (by decide)]
          unfold linesB; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true]; rfl
      rw [says, if_pos (h.pos hl)]; dsimp only; rw [r]
      rcases h6 with ⟨rfl, rfl⟩ | rfl
      · rw [messages_last l h2]
        have : ¬ lineEnd (len' x) x i e + 1 < e := by
          have q : lineEnd (len' x) x i e = e := UInt64.toNat_inj.1 (by omega)
          rw [q, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; have := h.le; have : (1 : UInt64).toNat = 1 := rfl; omega
        cases n <;> simp [says, this]
      · rw [messages_nl a b h2, linesB_append, ← List.append_assoc]
        have e5 : lineEnd (len' x) x i e + 1 = nextLine (lineEnd (len' x) x i e) e := by
          unfold nextLine; rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_append, List.length_cons] at l1; omega)]
        rw [e5]; exact ih b h3 n _ h5 (by simp at hn; omega) (by simp at hm; omega)
/-! ## Sizes: nothing here is longer than its numbers can say -/
theorem line_short (n : Nat) (hn : 45 ≤ n) (hn' : n ≤ 253) (l : Prompt.Line) : (linesB n [l]).length ≤ 3 * (cellsOf l).length + 510 := by
  rw [linesB_cons, List.length_append, Step.rows_len _ (by omega), Step.fold_rows _ (by omega)]
  simp only [linesB, List.flatMap_nil, List.length_nil, Nat.add_zero]; split
  · omega
  · have h1 := Nat.div_mul_le_self ((cellsOf l).length - 1) n; generalize ((cellsOf l).length - 1) / n = q at *
    have h2 : q * 45 ≤ q * n := Nat.mul_le_mul_left q hn
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm n q]; omega
theorem messages_short (n : Nat) (hn : 45 ≤ n) (hn' : n ≤ 253) (l : Text) : (linesB n (Prompt.messages l)).length ≤ 534 * l.length + 534 := by
  induction l using byLines with
  | nil => rw [messages_last [] (by simp)]; simp [linesB]
  | more l hl ih =>
    have one : ∀ a : Text, (linesB n (if a = [] then [] else [.old (.message a)])).length ≤ 534 * a.length := fun a => by
      split
      · simp [linesB]
      · rename_i q; have a1 := line_short n hn hn' (.old (.message a)); have a2 := Step.draw_short a 0; have := List.length_pos_iff.2 q
        have : (cellsOf (.old (.message a))).length = (draw 0 a).length := rfl; omega
    rcases lineCases l with y | ⟨a, b, rfl, y⟩
    · rw [messages_last l y]; have := one l; omega
    · rw [messages_nl a b y, linesB_append, List.length_append]; have := one a; have := ih b (by simp; omega); simp; omega
theorem quoted_short (w : Text) : (Prompt.quoted w).length ≤ w.length + 2 := by
  unfold Prompt.quoted; split; omega; dsimp only; split <;> simp <;> omega
theorem words_short (ws : List Text) : ([32].intercalate (ws.map Prompt.quoted) : Text).length ≤ 3 * Shell.size ws := by
  induction ws with
  | nil => simp [List.intercalate]
  | cons w ws ih =>
    have := quoted_short w; rw [List.map_cons, between]
    simp only [List.length_append]; split
    · simp [Shell.size]; omega
    · simp [Shell.size] at *; omega
theorem ran_short (l : List (List Text × Option Text)) : ((txt " | ").intercalate (l.map toolText)).length ≤ 3 * (code l).length := by
  induction l with
  | nil => simp [List.intercalate]
  | cons t l ih =>
    obtain ⟨ws, g⟩ := t; have a := words_short ws
    have b : (toolText (ws, g)).length ≤ 3 * (Shell.size ws + (Call.fileCode g).length) := by
      unfold toolText; cases g with
      | none => simp [Call.fileCode]; omega
      | some g => have := quoted_short g; simp only [Option.map_some, Option.getD_some, List.length_append, Call.fileCode, List.length_cons, List.length_nil, show (txt " < ").length = 3 from by decide]; omega
    rw [List.map_cons, between, Call.code_cons]; simp only [List.length_append, List.length_cons, Call.codeW_len]; split
    · simp; omega
    · simp only [List.length_append, show (txt " | ").length = 3 from by decide]; omega
/-! ## Event 8: a pipeline ran -/
/-- what `step` sees then -/
def ranSee (r : Shell.Ran) : Text := le4 r.output.length ++ (le4 (code r.tools).length ++ (code r.tools ++ r.said))
/-- what `call` gives fits -/
structure FitsR (r : Shell.Ran) : Prop where
  out : r.output.length ≤ 900000
  said : r.said.length ≤ 900000
  words : (code r.tools).length ≤ 60000
  plain : Plain' r.tools
/-- the typed line, if it is not among the rows yet -/
def firstL (t : St) : List Prompt.Line := if t.sign &&& 1 = 1 then [.old (.typed t.line)] else []
/-- the state when the output is wanted -/
def St.ran (t : St) (s : Screen) (r : Shell.Ran) (more : Nat) : St :=
  { t with page := (Prompt.room s r).toUInt8, sign := 0, last := r.output.length, top := 0, stat := r.status.toNat, left := more, line := [], msgs := Step.last t.size (linesB s.cols (Prompt.messages r.said)), grid := Step.last t.size (t.grid ++ linesB s.cols (firstL t ++ [.ran (Prompt.ranText r)])) }
theorem digits3 : ∀ b : UInt8, (digits b.toNat).length ≤ 3 := allBytes (by decide +kernel)
theorem last_short (z : Nat) (l : Text) : (Step.last z l).length ≤ z := by unfold Step.last; rw [List.length_drop]; omega
variable {x : List UInt8} {t : St} {d g v : UInt64}
theorem first_eq {k b : UInt8} {n : Nat} {see : Text} (h : Here x k b n t see d g v) (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) : first x 28 d = linesB s.cols (firstL t) := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have c0 := f.c0; have c1 := f.c1
  have e : (rd x 11 &&& 1 == 1) = decide (t.sign &&& 1 = 1) := by
    rw [h.sign, show (1 : UInt64) = (1 : UInt8).toUInt64 from rfl, ← UInt8.toUInt64_and, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u8c]
  unfold first firstL; rw [e]; by_cases q : t.sign &&& 1 = 1
  · rw [if_pos (by simpa using q), if_pos q, typed_row _ (by omega) (by omega) h.line f.line.2, h8, hc]; rfl
  · rw [if_neg (by simpa using q), if_neg q]; rfl
theorem shown_eq {s : Screen} {r : Shell.Ran} {left : Nat} (h : Here x 8 r.status left t (ranSee r) d g v) (f : Fit t) (fr : FitsR r) (hc : s.cols = t.cols.toNat) (hr : s.rows = t.rows.toNat) (hl : left < 2 ^ 32) :
    shown x (rd x 1) (l4 x 4) 28 d g (rd x 9 * (2 * rd x 8 + 4)) v = (Ask.seen (t.ran s r left)).bytes ∧ Fit (t.ran s r left) := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have c0 := f.c0; have c1 := f.c1; have r0 := f.r0; have rl := t.rows.toNat_lt; have z6 := f.z
  obtain ⟨o1, o2, o3, o4⟩ := fr
  obtain ⟨n1, s1⟩ := b4_eq h.see (by omega)
  obtain ⟨n2, s2⟩ := b4_eq s1 (by omega)
  obtain ⟨i, s3, s4⟩ := s2.append
  have ei : v + 8 + l4 x (v + 4) = i := UInt64.toNat_inj.1 (by
    have a := s3.le; have b := s4.le
    have : (l4 x (v + 4)).toNat = (code r.tools).length := n2
    rw [show v + 4 + 4 = v + 8 by rw [UInt64.add_assoc]; rfl] at a
    rw [UInt64.toNat_add, this]; omega)
  rw [show v + 4 + 4 = v + 8 by rw [UInt64.add_assoc]; rfl] at s3
  have lk : (l4 x v).toNat = r.output.length := n1
  -- the line that says what ran
  have R : (if (rd x 1 == 0) = true then ran 262144 x (v + 8) i 0 0 [] else dec 3 x (rd x 1) (puts (ran 262144 x (v + 8) i 0 0 []) "   status ")) = Prompt.ranText r := by
    have e := ran_eq r.tools s3 o4 o3
    have b1 : (rd x 1 == 0) = decide (r.status = 0) := by rw [h.byte, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, u8c]
    have e2 : Prompt.ranText r = (txt " | ").intercalate (r.tools.map toolText) ++ if r.status = 0 then [] else txt "   status " ++ digits r.status.toNat := rfl
    rw [b1, e, e2]; by_cases q : r.status = 0
    · rw [if_pos (by simpa using q), if_pos q, List.append_nil]
    · rw [if_neg (by simpa using q), if_neg q, dec_eq 3 x _ _ (by rw [h.byte]; have := r.status.toNat_lt; simp; omega) (by decide), h.byte, show ∀ o, puts o "   status " = o ++ txt "   status " from fun _ => rfl]; simp
  have rs : (Prompt.ranText r).length ≤ 180030 := by
    have a := ran_short r.tools
    have b := digits3 r.status
    have e2 : Prompt.ranText r = (txt " | ").intercalate (r.tools.map toolText) ++ if r.status = 0 then [] else txt "   status " ++ digits r.status.toNat := rfl
    rw [e2, List.length_append]; split
    · simp; omega
    · simp only [List.length_append, show (txt "   status ").length = 10 from by decide]; omega
  have U : rowB x (rd x 8) 7 0 (Prompt.ranText r) [] = linesB s.cols [.ran (Prompt.ranText r)] := by rw [text_row x _ 7 (by omega) (by omega) (.ran (Prompt.ranText r)) rfl rfl (by omega), h8, hc]; rfl
  have Y : says (len' x) x (rd x 8) i (len x) [] = linesB s.cols (Prompt.messages r.said) := by rw [says_eq _ (by omega) (by omega) r.said _ [] s4 s4.fuel o2, h8, hc]; rfl
  have lu : (linesB s.cols [.ran (Prompt.ranText r)]).length ≤ 5000000 := by
    have a := line_short s.cols (by omega) (by omega) (.ran (Prompt.ranText r)); have b := Step.draw_short (Prompt.ranText r) 0
    have : (cellsOf (.ran (Prompt.ranText r))).length = (draw 0 (Prompt.ranText r)).length := rfl; omega
  have ly := messages_short s.cols (by omega) (by omega) r.said
  have lf : (linesB s.cols (firstL t)).length ≤ 6000 := by
    unfold firstL; split
    · have a := line_short s.cols (by omega) (by omega) (.old (.typed t.line)); have b := Step.draw_short t.line 0
      have : (cellsOf (.old (.typed t.line))).length = (draw 0 t.line).length := rfl; have := f.line.2; omega
    · simp [linesB]
  have zz := h.zz
  have sz : t.size = s.rows * (2 * s.cols + 4) := by unfold St.size; rw [hc, hr]
  generalize hu : linesB s.cols [.ran (Prompt.ranText r)] = u at *
  generalize hy : linesB s.cols (Prompt.messages r.said) = y at *
  have nu := Parse.len_eq (x := u) (by omega); have ny := Parse.len_eq (x := y) (by omega)
  -- how many rows are left for the output
  have H : ((len u + len y) / (2 * rd x 8 + 4) + 2).toNat = ((.ran (Prompt.ranText r) :: Prompt.messages r.said).flatMap (Prompt.Line.rows s)).length + 2 := by
    have T := tall s (by omega) (.ran (Prompt.ranText r) :: Prompt.messages r.said)
    rw [show (Prompt.Line.ran (Prompt.ranText r) :: Prompt.messages r.said) = [.ran (Prompt.ranText r)] ++ Prompt.messages r.said from rfl, linesB_append, hu, hy, List.length_append] at T
    have e8 : (2 * rd x 8 + 4).toNat = 2 * s.cols + 4 := by rw [UInt64.toNat_add, UInt64.toNat_mul, h8, hc]; simp; omega
    have es : (len u + len y).toNat = u.length + y.length := by rw [UInt64.toNat_add, nu, ny]; omega
    rw [UInt64.toNat_add, UInt64.toNat_div, es, e8, T, Nat.mul_div_cancel_left _ (by omega)]
    have : ([Prompt.Line.ran (Prompt.ranText r)] ++ Prompt.messages r.said).flatMap (Prompt.Line.rows s) = (.ran (Prompt.ranText r) :: Prompt.messages r.said).flatMap (Prompt.Line.rows s) := rfl
    rw [this] at *
    have q : ((.ran (Prompt.ranText r) :: Prompt.messages r.said).flatMap (Prompt.Line.rows s)).length ≤ u.length + y.length := by rw [T]; exact Nat.le_mul_of_pos_left _ (by omega)
    show (_ + 2) % _ = _; omega
  have pg : (if (len u + len y) / (2 * rd x 8 + 4) + 2 < rd x 9 then rd x 9 - ((len u + len y) / (2 * rd x 8 + 4) + 2) else 0).toUInt8 = (Prompt.room s r).toUInt8 := by
    generalize (len u + len y) / (2 * rd x 8 + 4) + 2 = hh at *
    have r9 : (rd x 9).toNat = s.rows := by rw [h.rows, hr]; simp
    unfold Prompt.room; rw [← H]
    apply UInt8.toNat_inj.1
    by_cases q : hh < rd x 9
    · have q' := UInt64.lt_iff_toNat_lt.1 q
      rw [if_pos q, UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), r9]; simp
    · have q' : ¬ hh.toNat < (rd x 9).toNat := fun z => q (UInt64.lt_iff_toNat_lt.2 z)
      rw [if_neg q, show s.rows - hh.toNat = 0 by omega]; rfl
  generalize hR : rd x 9 * (2 * rd x 8 + 4) = z at *
  -- the messages that can still be seen
  have cut' : (if len y < z then 0 else len y - z).toNat = y.length - t.size := by
    by_cases q : len y < z
    · have := UInt64.lt_iff_toNat_lt.1 q; rw [if_pos q]; show 0 = _; omega
    · have : ¬ (len y).toNat < z.toNat := fun w => q (UInt64.lt_iff_toNat_lt.2 w)
      rw [if_neg q, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  have ylen : (Step.last t.size y).length = y.length - (y.length - t.size) := by unfold Step.last; rw [List.length_drop]
  have F : Fit (t.ran s r left) := by
    refine ⟨f.c0, f.c1, f.r0, f.z, o1, Nat.zero_le _, r.status.toNat_lt, hl, ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩, ?_, ?_⟩
    · show (Step.last t.size (linesB s.cols (Prompt.messages r.said))).length ≤ _; rw [hy, ylen]; omega
    · show (Step.last t.size _).length = t.size; exact Step.last_len _ _ (by rw [List.length_append, f.grid]; omega)
  refine ⟨?_, F⟩
  have E : rows x g z (Brain.app (len' u) u 0 (len u) (first x 28 d)) (Brain.app (len' y) y (if len y < z then 0 else len y - z) (len y) (w4 (len y - (if len y < z then 0 else len y - z)) (put (top x (if (len u + len y) / (2 * rd x 8 + 4) + 2 < rd x 9 then rd x 9 - ((len u + len y) / (2 * rd x 8 + 4) + 2) else 0) 0 (l4 x v) 0 (rd x 1) (l4 x 4)) 0))) = (t.ran s r left).bytes := by
    generalize (if len y < z then 0 else len y - z) = k at *
    have sk := (Seg.all y (by omega)).skip k (by omega)
    rw [cut', UInt64.zero_add] at sk
    have kl : (len y - k).toNat = (Step.last t.size y).length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), ylen]; omega
    rw [first_eq h f s hc, Script.app_all _ _ (by omega), ← hR, rows_eq h f (by simp only [List.length_append]; omega), Script.app_eq _ _ _ sk (by rw [List.length_drop]; have := (Seg.all y (by omega)).fuel; omega), w4_eq, put_eq, kl,
      top_eq h (t.ran s r left) rfl rfl pg rfl lk rfl (by rw [h.byte]; simp; rfl) h.n]
    unfold St.bytes St.tail
    have e1 : (t.ran s r left).line = [] := rfl
    have e2 : (t.ran s r left).msgs = Step.last t.size y := by rw [← hy]; rfl
    have e3 : (t.ran s r left).grid = Step.last t.size (t.grid ++ (linesB s.cols (firstL t) ++ u)) := by rw [← hu, ← linesB_append]; rfl
    rw [e1, e2, e3, show List.drop (y.length - t.size) y = Step.last t.size y from rfl]; simp
  unfold shown; dsimp only; rw [ei, R, U, Y, E]
  unfold Ask.bytes; dsimp only
  rw [show l4 x v = UInt64.ofNat (t.ran s r left).last from UInt64.toNat_inj.1 (by rw [lk, UInt64.toNat_ofNat']; show _ = r.output.length % _; omega)]; rfl
end Show
