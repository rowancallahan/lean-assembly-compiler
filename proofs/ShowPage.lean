-- SPDX-License-Identifier: GPL-2.0-only
import ShowRest
/-! # nano/next/step.lean: the output is seen, another page of it, a line more, the end of the script -/
namespace Show
open Script (le4 eventB w4_eq b4_eq)
open Brain (answer tell who nxt ce cp l4 w4 bODY rAW rES pAP sTA)
open Step (Typed rowsBytes)
variable {x : List UInt8} {t : St} {d g v : UInt64} {k b : UInt8} {n : Nat} {see : Text}
/-- the state when the output has been seen: its rows and the messages stand below -/
def St.seen (t : St) (s : Screen) (o : Text) : St := t.next 0 [] (linesB s.cols ((fit s t.page.toNat (outputLines [] o)).map .old) ++ t.msgs)
theorem output_is (h : Here x 9 b n t see d g v) (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hs : see.length ≤ 900000) :
    output x (d + 5) g (rd x 9 * (2 * rd x 8 + 4)) v = (Ask.goOn (t.seen s see) t.stat t.left).bytes := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have h10 : (rd x 10).toNat = t.page.toNat := by rw [h.page]; simp
  have c0 := f.c0; have c1 := f.c1; have rl := t.page.toNat_lt; have ml := f.msgs
  have O : out (len' x) x (rd x 8) v (len x) (rd x 10) [] = linesB s.cols ((fit s t.page.toNat (outputLines [] see)).map .old) := by
    rw [out_is, Step.out_eq s (rd x 8) (by omega) (by omega) (by omega) see (len' x) x v _ _ _ h.see h.see.fuel (by omega) (by omega), linesB_old, h10, h8, hc]; rfl
  have F : (linesB s.cols ((fit s t.page.toNat (outputLines [] see)).map .old)).length ≤ 200000 := by
    have z := Step.sizes_eq see
    have a := Step.fit_tall s (by omega) (outputLines [] see) t.page.toNat (by omega) (by omega)
    have b : (2 * s.cols + 4) * t.page.toNat ≤ 510 * 255 := Nat.mul_le_mul (by omega) (by omega)
    rw [linesB_old]; omega
  unfold output; dsimp only
  rw [O, cut_at h.msgs, w4_eq, put_eq, same_eq h, rows_eq h f (by rw [List.length_append]; omega)]
  have E : St.head { t with sign := (0 : UInt64).toUInt8, stat := 0, left := 0 } ++ [(0 : UInt64).toUInt8] ++ le4 (0 : UInt64).toNat ++ Step.last t.size (t.grid ++ (linesB s.cols ((fit s t.page.toNat (outputLines [] see)).map .old) ++ t.msgs)) = (t.seen s see).bytes := by
    unfold St.bytes St.tail St.seen St.next; simp [St.head]
  rw [E]; unfold Ask.bytes; dsimp only
  have num : ∀ {a : UInt64} {m : Nat}, a.toNat = m → a = UInt64.ofNat m := fun {a m} q => by rw [← q]; simp
  rw [← num h.stat, ← num h.left, num h.last]; rfl
theorem seen_fit (f : Fit t) (s : Screen) (o : Text) : Fit (t.seen s o) := next_fit f ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 0 _
/-! ## Another page -/
/-- the state knows the last output, and where its page begins -/
structure Paged (s : Screen) (p : Paper) (t : St) : Prop where
  few : p.output.length ≤ 900000
  last : t.last = p.output.length
  rows : t.page.toNat = p.rows
  top : p.output ≠ [] → ∃ a b, Step.Top s p.rows p.output p.page a b ∧ t.top = a.length
/-- the page that a key asks for -/
def goal (p : Paper) (k : UInt8) : Nat := if k = 6 then p.page + 1 else p.page - 1
def St.turned (t : St) (s : Screen) (p : Paper) (top : Nat) : St := { t.next t.sign t.line (linesB s.cols ((p.sheet s p.page).map .old)) with top := top }
theorem turn_is {p : Paper} (h : Here x 10 k n t p.output d g v) (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hk : k = 6 ∨ k = 2) (H : Paged s p t) (o0 : p.output ≠ []) :
    if goal p k ≠ p.page ∧ goal p k < (p.pages s).length then
      ∃ top, turn x (rd x 1) 28 d g (rd x 9 * (2 * rd x 8 + 4)) v = (Ask.key (t.turned s { p with page := goal p k } top) (cursor t.cols.toNat t.line)).bytes ∧ Fit (t.turned s { p with page := goal p k } top) ∧ Paged s { p with page := goal p k } (t.turned s { p with page := goal p k } top)
    else turn x (rd x 1) 28 d g (rd x 9 * (2 * rd x 8 + 4)) v = (Ask.key (t.next t.sign t.line []) (cursor t.cols.toNat t.line)).bytes := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have cols : s.cols = (rd x 8).toNat := by omega
  have c0 := f.c0; have c1 := f.c1; have rl := t.page.toNat_lt
  obtain ⟨few, ls, rs, tp⟩ := H
  obtain ⟨A, B, T, ta⟩ := tp o0
  have hn : (rd x 10).toNat = p.rows := by rw [h.page, ← rs]; simp
  have k6 : (rd x 1 == 6) = decide (k = 6) := by rw [h.byte]; rcases hk with rfl | rfl <;> decide
  have O := h.see; have OL := O.le; have sm := h.small
  have ln := congrArg List.length T.cut; rw [List.length_append] at ln
  have b0 := List.length_pos_iff.2 T.some
  have vb : v.toNat + p.output.length < 2 ^ 32 := by have := O.fuel; have := O.le; have e : (len x).toNat = x.length := Parse.len_eq (by omega); omega
  have ht := h.top
  have hp : (v + l4 x 16).toNat = v.toNat + A.length := by rw [UInt64.toNat_add, ht, ta]; omega
  have S2 : Seg x (v + l4 x 16) (len x) B := by have := O.skip (l4 x 16) (by omega); rw [ht, ta, T.cut, List.drop_left] at this; exact this
  unfold turn; dsimp only; rw [k6]
  generalize v + l4 x 16 = cur at *
  have none' : show1 x g (rd x 9 * (2 * rd x 8 + 4)) (line x 28 d) [] (same x (rd x 11)) = (Ask.key (t.next t.sign t.line []) (cursor t.cols.toNat t.line)).bytes := by
    rw [line_eq h, show_same h f f.line (by simp) (rd x 11), h.sign, u8]
  have T0 := T; rw [← hn] at T0
  -- a page that is another one
  have done' : ∀ {q : UInt64} {j : Nat} {A' B' : Text}, Step.Top s p.rows p.output j A' B' → j ≠ p.page → q.toNat = v.toNat + A'.length →
      (q == cur || decide (len x ≤ q)) = false ∧ ∃ top, show1 x g (rd x 9 * (2 * rd x 8 + 4)) (line x 28 d) (out (len' x) x (rd x 8) q (len x) (rd x 10) (early x (rd x 8) v q [])) (Show.top x (rd x 10) (rd x 11) (l4 x 12) (q - v) 0 0) = (Ask.key (t.turned s { p with page := j } top) (cursor t.cols.toNat t.line)).bytes ∧ Fit (t.turned s { p with page := j } top) ∧ Paged s { p with page := j } (t.turned s { p with page := j } top) := fun {q j A' B'} T' hj hq => by
    have l2 := congrArg List.length T'.cut; rw [List.length_append] at l2
    have b2 := List.length_pos_iff.2 T'.some
    refine ⟨?_, A'.length, ?_, ?_, ⟨few, ls, rs, fun _ => ⟨A', B', T', rfl⟩⟩⟩
    · rw [Bool.or_eq_false_iff]; refine ⟨?_, by rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le]; omega⟩
      rw [beq_eq_false_iff_ne]; intro z; rw [z] at hq
      have T'' := T'; rw [← hn] at T''
      rcases Nat.lt_or_gt_of_ne hj with y | y
      · have := T''.before (rd x 8) cols (by omega) (by omega) (p.page - j - 1) (by rw [show j + (p.page - j - 1) + 1 = p.page by omega]; exact T0); omega
      · have := T0.before (rd x 8) cols (by omega) (by omega) (j - p.page - 1) (by rw [show p.page + (j - p.page - 1) + 1 = j by omega]; exact T''); omega
    · have qv : q = v + UInt64.ofNat A'.length := UInt64.toNat_inj.1 (by rw [hq, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := A'.length) (by omega)]; omega)
      have sB : Seg x q (len x) B' := by
        have := O.skip (UInt64.ofNat A'.length) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), T'.cut, List.drop_left] at this; rw [qv]; exact this
      have sA : Seg x v q A' := (O.of_eq T'.cut).front sB
      have R : out (len' x) x (rd x 8) q (len x) (rd x 10) (early x (rd x 8) v q []) = linesB s.cols ((Paper.sheet s { p with page := j } j).map .old) := by
        rw [out_is, early_is, Step.out_eq s (rd x 8) cols (by omega) (by omega) B' (len' x) x q _ _ _ sB sB.fuel (by omega) (by omega), Step.early_eq _ _ sA (by omega) (by omega) (by omega), linesB_old,
          Step.sheet_eq (p := { p with page := j }) T', Step.rowsBytes_append, hn, ← cols]
        simp [rowsBytes, Line.bar]
      have big : (linesB s.cols ((Paper.sheet s { p with page := j } j).map .old)).length ≤ 2 ^ 30 := by
        have z := Step.sizes_eq B'
        have a := Step.fit_tall s (by omega) (outputLines [] B') p.rows (by omega) (by omega)
        have b : (2 * s.cols + 4) * p.rows ≤ 510 * 255 := Nat.mul_le_mul (by omega) (by omega)
        have l := Step.line_bytes s.cols (by omega) (by omega) (.before (outputLines [] A').length A'.length)
        have w := Step.sizes_eq A'
        have d1 := digits_len 6 (outputLines [] A').length (by omega); have d2 := digits_len 6 A'.length (by omega)
        have dr := Step.draw_short (digits (outputLines [] A').length ++ txt " lines before, " ++ digits A'.length ++ txt " bytes: Ctrl-B") 0
        simp only [List.length_append, show (txt " lines before, ").length = 15 by decide, show (txt " bytes: Ctrl-B").length = 14 by decide] at dr
        rw [Line.cells] at l
        rw [linesB_old, Step.sheet_eq (p := { p with page := j }) T', Step.rowsBytes_append, List.length_append]
        exact Nat.le_trans (Nat.add_le_add l a) (by omega)
      rw [R, line_eq h]
      rw [top_eq h (t.turned s { p with page := j } A'.length) rfl rfl (by rw [h.page, u8]; rfl) (by rw [h.sign, u8]; rfl) h.last (by rw [sA.size]; rfl) rfl rfl]
      exact show_eq h f f.line.1 f.line.2 big (t.turned s { p with page := j } A'.length) rfl rfl rfl rfl rfl
    · have q := next_fit f f.line t.sign (linesB s.cols ((Paper.sheet s { p with page := j } j).map .old))
      exact { q with top := by show A'.length ≤ _; omega }
  have pl := (List.getElem?_eq_some_iff.1 T.page).1
  rcases hk with rfl | rfl
  · simp only [goal, decide_true, if_true, stop_is]
    obtain ⟨a2, b2, n1, n2, n3, n4, n5⟩ := T0.next (rd x 8) cols (by omega) S2 (by omega)
    have l3 := n3.le; have l4 := S2.le; have l5 := congrArg List.length n2; rw [List.length_append] at l5
    by_cases z : b2 = []
    · rw [if_neg (fun y => by have := n5 z; rw [hn] at this; have := y.2; unfold Paper.pages at this; omega)]
      rw [if_pos (by rw [Bool.or_eq_true]; right; rw [decide_eq_true_eq, UInt64.le_iff_toNat_le]; rw [z] at l3; simp at l3; omega)]; exact none'
    · have N := n4 z; rw [hn] at N
      obtain ⟨u1, w⟩ := done' N (by omega) (q := Step.stop (len' x) x (rd x 8) cur (len x) (rd x 10) 0) (by rw [List.length_append]; omega)
      rw [if_pos ⟨by omega, (List.getElem?_eq_some_iff.1 N.page).1⟩, if_neg (by rw [u1]; simp)]; exact w
  · simp only [goal, show ((2 : UInt8) = 6) = False by decide, decide_false, Bool.false_eq_true, if_false, prior_is]
    have Z := Step.top_zero s (rd x 10).toNat p.output o0
    cases hp' : p.page with
    | zero =>
      rw [if_neg (by simp)]
      rw [hp'] at T; have A0 := (T.same (Step.top_zero s p.rows p.output o0)).1
      have ci : cur = v := UInt64.toNat_inj.1 (by rw [A0] at hp; simpa using hp)
      obtain ⟨a2, b2, _, n2, n3, _, _⟩ := Z.next (rd x 8) cols (by omega) O (by omega)
      have n2 := congrArg List.length n2; rw [List.length_append] at n2
      have : Step.prior (len' x) x (rd x 8) v cur (len x) (rd x 10) = cur := by
        have l3 := n3.le; have l5 := O.fuel; have : 0 < p.output.length := List.length_pos_iff.2 o0
        cases hf : len' x with
        | zero => omega
        | succ k => rw [Step.prior, if_neg (by rw [lt64, ci]; omega), ci]
      rw [this, if_pos (by simp)]; exact none'
    | succ J =>
      rw [hp'] at T0 done'
      obtain ⟨a', b', P1, P2⟩ := Step.prior_eq (rd x 8) cols (by omega) (by omega) O T0 (t := cur) (by omega) (len' x) (i := v) Z (by omega) (by simp) O.fuel
      rw [hn] at P1
      obtain ⟨u1, w⟩ := done' P1 (by omega) P2
      rw [if_pos ⟨by omega, (List.getElem?_eq_some_iff.1 P1.page).1⟩, if_neg (by rw [u1]; simp)]; exact w
/-! ## A line more, and the end of the script -/
/-- the state when the script goes on in the next line, and when it is over -/
def St.more (t : St) (s : Screen) : St := t.next 2 [] (linesB s.cols [.open' t.line])
def St.over (t : St) (s : Screen) (why : Text) : St := t.next 0 [] (linesB s.cols (firstL t ++ if why = [] then [] else [.old (.message why)]))
theorem goes_is (h : Here x k b n t see d g v) (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) :
    show1 x g (rd x 9 * (2 * rd x 8 + 4)) [] (row x (rd x 8) 8 28 d 0 []) (same x 2) = (Ask.key (t.more s) (cursor t.cols.toNat [])).bytes := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have c0 := f.c0; have c1 := f.c1; have ll := f.line.2
  have R : row x (rd x 8) 8 28 d 0 [] = linesB s.cols [.open' t.line] := by
    rw [row_is, Step.row_eq (rd x 8) 8 0 .goesOn [] h.line (by omega) (by omega) rfl (by omega) (by decide), h8, hc]
    unfold linesB; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; simp; rfl
  have big : (linesB s.cols [.open' t.line]).length ≤ 2 ^ 30 := by
    have a := line_short s.cols (by omega) (by omega) (.open' t.line); have b := Step.draw_short t.line 0
    have : (cellsOf (.open' t.line)).length = (draw 0 t.line).length := rfl; omega
  rw [R]; exact show_same h f (l := []) ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ big 2
theorem ends_is {why : Text} (h : Here x k b n t why d g v) (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hw : why.length ≤ 60000) :
    show1 x g (rd x 9 * (2 * rd x 8 + 4)) [] (if v < len x then row x (rd x 8) 5 v (len x) 0 (first x 28 d) else first x 28 d) (same x 0) = (Ask.key (t.over s why) (cursor t.cols.toNat [])).bytes := by
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have c0 := f.c0; have c1 := f.c1; have ll := f.line.2; have wl := h.see.le
  have R : (if v < len x then row x (rd x 8) 5 v (len x) 0 (first x 28 d) else first x 28 d) = linesB s.cols (firstL t ++ if why = [] then [] else [.old (.message why)]) := by
    rw [first_eq h f s hc, linesB_append]; by_cases q : why = []
    · rw [if_pos q, if_neg (by rw [UInt64.lt_iff_toNat_lt]; rw [q] at wl; simp at wl; omega)]; simp [linesB]
    · have := List.length_pos_iff.2 q
      rw [if_neg q, if_pos (by rw [UInt64.lt_iff_toNat_lt]; omega), row_is, Step.row_eq (rd x 8) 5 0 .message _ h.see (by omega) (by omega) rfl (by omega) (by decide), h8, hc]
      unfold linesB; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; simp; rfl
  have big : (linesB s.cols (firstL t ++ if why = [] then [] else [.old (.message why)])).length ≤ 2 ^ 30 := by
    rw [linesB_append, List.length_append]
    have a := line_short s.cols (by omega) (by omega) (.old (.typed t.line)); have b := Step.draw_short t.line 0
    have : (cellsOf (.old (.typed t.line))).length = (draw 0 t.line).length := rfl
    have a' := line_short s.cols (by omega) (by omega) (.old (.message why)); have b' := Step.draw_short why 0
    have : (cellsOf (.old (.message why))).length = (draw 0 why).length := rfl
    have z : (linesB s.cols []).length = 0 := by simp [linesB]
    unfold firstL; split <;> split <;> omega
  rw [R]; exact show_same h f (l := []) ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ big 0
end Show
