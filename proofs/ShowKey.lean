-- SPDX-License-Identifier: GPL-2.0-only
import ShowRows
/-! # nano/next/step.lean: how it puts its state together, and the picture when it wants a key -/
namespace Show
open Script (le4 eventB w4_eq)
open Brain (answer tell who nxt ce cp l4 w4 bODY rAW rES pAP sTA)
open Step (rowBytes last Typed)
theorem cut_is : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : Bytes), cut n x i e o = Script.cut n x i e o
  | 0, _, _, _, _ => rfl
  | n + 1, x, i, e, o => by rw [cut, Script.cut, cut_is n]
theorem cut_at {x : List UInt8} {i e : UInt64} {l : Text} (h : Seg x i e l) (o : Text) : cut (len' x) x i e o = o ++ l := by rw [cut_is]; exact Script.cut_eq _ _ _ h h.fuel
variable {x : List UInt8} {k b : UInt8} {n : Nat} {t : St} {see : Text} {d g v : UInt64}
/-- the numbers in front of the state -/
theorem top_eq (h : Here x k b n t see d g v) {u f l p s w : UInt64} (t' : St) (c : t'.cols = t.cols) (r : t'.rows = t.rows) (e1 : u.toUInt8 = t'.page) (e2 : f.toUInt8 = t'.sign) (e3 : l.toNat = t'.last) (e4 : p.toNat = t'.top) (e5 : s.toNat = t'.stat) (e6 : w.toNat = t'.left) :
    top x u f l p s w = t'.head := by
  unfold top St.head; simp only [w4_eq, put_eq, h.cols, h.rows, u8, e1, e2, e3, e4, e5, e6, c, r]; simp
theorem same_eq (h : Here x k b n t see d g v) (f : UInt64) : same x f = St.head { t with sign := f.toUInt8, stat := 0, left := 0 } := by
  unfold same; exact top_eq h { t with sign := f.toUInt8, stat := 0, left := 0 } rfl rfl (by rw [h.page, u8]) rfl h.last h.top rfl rfl
theorem line_eq (h : Here x k b n t see d g v) : line x 28 d = t.line := by unfold line; rw [cut_at h.line]; rfl
/-- the rows of the screen move up -/
theorem rows_eq (h : Here x k b n t see d g v) (f : Fit t) {r : Text} (hr : r.length ≤ 2 ^ 30) (o : Text) : rows x g (rd x 9 * (2 * rd x 8 + 4)) r o = o ++ last t.size (t.grid ++ r) := by
  have zz := h.zz; have gl := f.grid; have z6 := f.z; have vv := h.vv
  have ln := Parse.len_eq (x := r) (by omega)
  generalize rd x 9 * (2 * rd x 8 + 4) = z at zz vv ⊢
  have G := h.grid.le
  unfold rows; dsimp only
  by_cases q : r.length < t.size
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, ln, zz]; exact q)]
    have s1 := h.grid.skip (len r) (by rw [ln]; omega)
    rw [ln] at s1
    rw [Script.app_all _ _ (by omega), vv, cut_at s1, List.append_assoc]; congr 1
    unfold last; rw [List.length_append, gl, show t.size + r.length - t.size = r.length by omega, List.drop_append_of_le_length (by omega)]
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, ln, zz]; exact q)]
    have s1 := (Seg.all r (by omega)).skip (len r - z) (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), ln, zz, UInt64.zero_add] at s1
    rw [Script.app_eq _ _ o s1 (by rw [List.length_drop]; have := (Seg.all r (by omega)).fuel; omega)]; congr 1
    unfold last; rw [List.length_append, gl, List.drop_append, List.drop_eq_nil_of_le (as := t.grid) (by omega), List.nil_append]; congr 1; omega
/-- the line that is typed, with the cursor -/
def cursor (n : Nat) (l : Text) : Text := linesB n [.old (.typing l)]
theorem cursor_eq (y : List UInt8) (c : UInt64) (h0 : 0 < c.toNat) (hc : c.toNat ≤ 253) (l : Text) (hl : l.length ≤ 200) : rowB y c 3 95 l [] = cursor c.toNat l := by
  rw [rowB_row, row_is, Step.row_typing c 3 .typed [] (Seg.all l (by omega)) h0 hc rfl (by omega)]
  unfold cursor linesB; simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; congr 1
/-- **a key is wanted, and the picture is drawn**: `t'`: the state with the new numbers and the new line `l`; `r`: new rows -/
theorem show_eq (h : Here x k b n t see d g v) (f : Fit t) {l r : Text} (tl : Typed l) (hl : l.length ≤ 200) (hr : r.length ≤ 2 ^ 30) (t' : St) (c : t'.cols = t.cols) (rw' : t'.rows = t.rows) (e1 : t'.line = l) (e2 : t'.msgs = []) (e3 : t'.grid = last t.size (t.grid ++ r)) :
    show1 x g (rd x 9 * (2 * rd x 8 + 4)) l r t'.head = (Ask.key t' (cursor t.cols.toNat l)).bytes := by
  have hb : t'.bytes = t'.head ++ (l ++ 0 :: (le4 0 ++ last t.size (t.grid ++ r))) := by unfold St.bytes St.tail; rw [e1, e2, e3]; rfl
  have sz : t'.size = t.size := by unfold St.size; rw [c, rw']
  have c0 := f.c0; have c1 := f.c1
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have cu := cursor_eq x (rd x 8) (by omega) (by omega) l hl; rw [h8] at cu
  have ll : (last t.size (t.grid ++ r)).length = t.size := Step.last_len _ _ (by rw [List.length_append, f.grid]; omega)
  have zz := h.zz; have z6 := f.z
  have bl : t'.bytes.length = 25 + l.length + t.size := by rw [hb]; simp only [List.length_append, List.length_cons, head_len, ll, show (le4 0).length = 4 from rfl]; omega
  have e : rows x g (rd x 9 * (2 * rd x 8 + 4)) r (w4 0 (put (Brain.app (len' l) l 0 (len l) t'.head) 0)) = t'.bytes := by
    rw [rows_eq h f hr, w4_eq, Script.app_all _ _ (by omega), put_eq, hb]; simp
  have ze : UInt64.ofNat t'.size = rd x 9 * (2 * rd x 8 + 4) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat', zz, sz]; omega)
  have cl : (cursor t.cols.toNat l).length ≤ 3000 := by
    have := Step.line_bytes t.cols.toNat c0 c1 (.typing l); have := Step.typing_cells l tl; unfold cursor; rw [show linesB t.cols.toNat [.old (.typing l)] = Step.rowsBytes t.cols.toNat [.typing l] from linesB_old _ [.typing l]]; omega
  unfold show1; dsimp only; rw [cu, e]
  unfold Ask.bytes; dsimp only; rw [Script.app_all _ _ (by omega), ze]; rfl
/-! ## A key -/
/-- the state with a new typed line, or new rows, when a key is wanted next -/
def St.next (t : St) (sign : UInt8) (l r : Text) : St := { t with sign := sign, stat := 0, left := 0, line := l, msgs := [], grid := Step.last t.size (t.grid ++ r) }
theorem next_fit (f : Fit t) {l : Text} (tl : Typed l ∧ l.length ≤ 200) (s : UInt8) (r : Text) : Fit (t.next s l r) :=
  ⟨f.c0, f.c1, f.r0, f.z, f.last, f.top, (show 0 < 256 by decide), (show 0 < 2 ^ 32 by decide), tl, Nat.zero_le _, by show (Step.last t.size _).length = t.size; exact Step.last_len _ _ (by rw [List.length_append, f.grid]; omega)⟩
theorem show_same (h : Here x k b n t see d g v) (f : Fit t) {l r : Text} (tl : Typed l ∧ l.length ≤ 200) (hr : r.length ≤ 2 ^ 30) (s : UInt64) :
    show1 x g (rd x 9 * (2 * rd x 8 + 4)) l r (same x s) = (Ask.key (t.next s.toUInt8 l r) (cursor t.cols.toNat l)).bytes := by
  rw [same_eq h]; exact show_eq h f tl.1 tl.2 hr (t.next s.toUInt8 l r) rfl rfl rfl rfl rfl
/-- what it answers to a key -/
def onKey (t : St) (c : UInt8) : Ask :=
  if c = 13 then .script { t with sign := t.sign ||| 1 } else
  if c = 3 ∧ (t.sign ≠ 0 ∨ t.line ≠ []) then .forget (t.next 0 [] (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))])) else
  if (c = 6 ∨ c = 2) ∧ t.last ≠ 0 then .look t c else
  .key (t.next t.sign (edit t.line c) []) (cursor t.cols.toNat (edit t.line c))
theorem edit_ok {l : Text} (h : Typed l ∧ l.length ≤ 200) (c : UInt8) : Typed (edit l c) ∧ (edit l c).length ≤ 200 := Step.edit_ok _ c h
theorem typed_row (c : UInt64) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) {i e : UInt64} {l : Text} (h : Seg x i e l) (hl : l.length ≤ 200) (o : Text) : row x c 3 i e 0 o = o ++ linesB c.toNat [.old (.typed l)] := by
  rw [row_is, Step.row_eq c 3 0 .typed o h (by omega) hc rfl (by omega) (by decide)]
  unfold linesB; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; simp; rfl
theorem text_row (y : List UInt8) (c w : UInt64) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (l : Prompt.Line) {T : Text} (hw : w.toUInt8 = (barOf l).look) (hc' : cellsOf l = draw 0 T) (ht : T.length < 2 ^ 32) (o : Text) : rowB y c w 0 T o = o ++ linesB c.toNat [l] := by
  rw [rowB_row, row_is, Step.row_eq c w 0 (barOf l) o (Seg.all T ht) (by omega) hc hw ht (by decide)]
  unfold linesB; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true, hc']
theorem key_eq (h : Here x k b n t [] d g v) (f : Fit t) (c : UInt8) : key x c.toUInt64 28 d g (rd x 9 * (2 * rd x 8 + 4)) = (onKey t c).bytes := by
  have c0 := f.c0; have c1 := f.c1
  have h8 : (rd x 8).toNat = t.cols.toNat := by rw [h.cols]; simp
  have lx : len x = v := h.see.nil_eq.symm
  have al := h.all.le
  have ln : lenOf t.bytes = len x - 8 := UInt64.toNat_inj.1 (by
    have := size_le t f
    rw [lx, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 8 ≤ _; have : (8 : UInt64).toNat = 8 := rfl; omega)), lenOf, UInt64.toNat_ofNat']; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have f1 : (rd x 11 != 0) = decide (t.sign ≠ 0) := by rw [h.sign, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, u8c]
  have f2 : decide (28 < d) = decide (t.line ≠ []) := by
    have := h.line.le; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ne_eq, ← List.length_eq_zero_iff]; have : (28 : UInt64).toNat = 28 := rfl; omega
  have f3 : (l4 x 12 != 0) = decide (t.last ≠ 0) := by rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, ← UInt64.toNat_inj, h.last]; rfl
  have b28 : 28 ≤ t.bytes.length := by unfold St.bytes St.tail; simp only [List.length_append, head_len, List.length_cons]; have := f.grid; have := f.r0; have : t.size = t.rows.toNat * (2 * t.cols.toNat + 4) := rfl; have : 6 * (2 * t.cols.toNat + 4) ≤ t.rows.toNat * (2 * t.cols.toNat + 4) := Nat.mul_le_mul_right _ f.r0; omega
  have ce : ∀ m : UInt8, (c.toUInt64 == m.toUInt64) = decide (c = m) := fun m => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u8c]
  unfold key onKey; dsimp only
  simp only [show (c.toUInt64 == 13) = decide (c = 13) from ce 13, show (c.toUInt64 == 3) = decide (c = 3) from ce 3, show (c.toUInt64 == 6) = decide (c = 6) from ce 6, show (c.toUInt64 == 2) = decide (c = 2) from ce 2, show (c.toUInt64 == 8) = decide (c = 8) from ce 8, f1, f2, f3, decide_eq_true_eq]
  have all : Seg x 8 (len x) t.bytes := by rw [lx]; exact h.all
  have a12 : Seg x 12 (len x) (t.bytes.drop 4) := all.skip 4 (by show 4 ≤ _; omega)
  have a11 : cut (len' x) x 8 11 [] = [t.cols, t.rows, t.page] := by
    have q : Seg x 8 11 [t.cols, t.rows, t.page] := by
      obtain ⟨m, m1, m2⟩ := (all.of_eq (show t.bytes = [t.cols, t.rows, t.page] ++ t.bytes.drop 3 from rfl)).append
      rw [show (11 : UInt64) = m from UInt64.toNat_inj.1 (by have := m1.le; simp only [List.length_cons, List.length_nil] at this; have : (8 : UInt64).toNat = 8 := rfl; have : (11 : UInt64).toNat = 11 := rfl; omega)]; exact m1
    exact cut_at q _
  by_cases k13 : c = 13
  · rw [if_pos k13, if_pos k13]
    have e : cut (len' x) x 12 (len x) (put (cut (len' x) x 8 11 []) (rd x 11 ||| 1)) = St.bytes { t with sign := t.sign ||| 1 } := by
      rw [cut_at a12, a11, put_eq, h.sign, show (t.sign.toUInt64 ||| 1).toUInt8 = t.sign ||| 1 by simp]; rfl
    have e2 : d - 28 = lenOf t.line := UInt64.toNat_inj.1 (by rw [h.line.size, lenOf, UInt64.toNat_ofNat']; have := f.line.2; omega)
    rw [e, e2, ← ln]; rfl
  rw [if_neg k13, if_neg k13]
  by_cases k3 : c = 3 ∧ (t.sign ≠ 0 ∨ t.line ≠ [])
  · rw [if_pos (by simpa using k3), if_pos k3]
    have lr : (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))]).length ≤ 2 ^ 30 := by
      have a := Step.line_bytes t.cols.toNat c0 c1 (.typed t.line); have b := Step.line_bytes t.cols.toNat c0 c1 (.message (txt "forgotten"))
      have u := Step.draw_short t.line 0; have w := Step.draw_short (txt "forgotten") 0
      have e : linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))] = Step.rowsBytes t.cols.toNat [.typed t.line] ++ Step.rowsBytes t.cols.toNat [.message (txt "forgotten")] := by
        rw [← Step.rowsBytes_append]; exact linesB_old _ [.typed t.line, .message (txt "forgotten")]
      have := f.line.2; have : (txt "forgotten").length = 9 := by decide
      rw [e, List.length_append]; simp only [Line.cells] at a b; omega
    have e : rowB x (rd x 8) 5 0 (puts [] "forgotten") (row x (rd x 8) 3 28 d 0 []) = linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))] := by
      rw [typed_row _ (by omega) (by omega) h.line f.line.2, show puts [] "forgotten" = txt "forgotten" by decide, text_row x _ 5 (by omega) (by omega) (.old (.message (txt "forgotten"))) (by decide) rfl (by decide), h8, List.nil_append, ← linesB_append]; rfl
    have e3 : rows x g (rd x 9 * (2 * rd x 8 + 4)) (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))]) (w4 0 (put (same x 0) 0)) = (t.next 0 [] (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))])).bytes := by
      rw [rows_eq h f lr, w4_eq, put_eq, same_eq h]; unfold St.bytes St.tail St.next; simp [St.head]
    have := size_le _ (next_fit f (l := []) ⟨by unfold Typed; simp, by simp⟩ 0 (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))]))
    rw [e, e3]; rfl
  rw [if_neg (by simpa using k3), if_neg k3]
  by_cases k6 : (c = 6 ∨ c = 2) ∧ t.last ≠ 0
  · rw [if_pos (by simpa using k6), if_pos k6, cut_at all, ← ln, show l4 x 12 = UInt64.ofNat t.last from UInt64.toNat_inj.1 (by rw [h.last, UInt64.toNat_ofNat']; have := f.last; omega)]; rfl
  rw [if_neg (by simpa using k6), if_neg k6]
  -- the line
  have f2' : 28 < d ↔ t.line ≠ [] := decide_eq_decide.1 f2
  have E : (if c = 8 then line x 28 (if 28 < d then d - 1 else d) else if (decide (32 ≤ c.toUInt64) && decide (c.toUInt64 < 127) && decide (d - 28 < 200)) = true then put (line x 28 d) c.toUInt64 else line x 28 d) = edit t.line c := by
    unfold edit
    by_cases k8 : c = 8
    · rw [if_pos k8, if_pos k8]
      have q : Seg x 28 (if 28 < d then d - 1 else d) t.line.dropLast := by
        have hl := h.line
        by_cases h0 : t.line = []
        · rw [if_neg (fun z => f2'.1 z h0)]; rw [h0] at hl ⊢; exact hl
        · rw [if_pos (f2'.2 h0)]; rw [← List.dropLast_concat_getLast h0] at hl; exact (hl.snoc).2.2
      unfold line; rw [cut_at q]; rfl
    · rw [if_neg k8, if_neg k8, line_eq h]
      have hc : (decide (32 ≤ c.toUInt64) && decide (c.toUInt64 < 127) && decide (d - 28 < 200)) = decide (32 ≤ c ∧ c < 127 ∧ t.line.length < 200) := by
        rw [show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, show (127 : UInt64) = (127 : UInt8).toUInt64 from rfl]
        simp only [le8, lt8, UInt64.lt_iff_toNat_lt (a := d - 28), h.line.size]; simp [Bool.decide_and, Bool.and_assoc]
      rw [hc]; by_cases q : 32 ≤ c ∧ c < 127 ∧ t.line.length < 200
      · rw [if_pos (by simpa using q), if_pos q, put_eq, u8]
      · rw [if_neg (by simpa using q), if_neg q]
  rw [E, show_same h f (edit_ok f.line c) (by simp) (rd x 11), h.sign, u8]
end Show
