-- SPDX-License-Identifier: GPL-2.0-only
import Steps
import ProgramPaint
/-! # nano/paint.lean draws the picture of the specification -/
namespace Desk
/-- the 4 bytes of a colour, in the order of the screen: byte 76 of the input says if red comes first -/
def dots (x : List UInt8) (c : Colour) : List UInt8 := Paint.dot x c []
theorem dot_eq (x c o) : Paint.dot x c o = o ++ dots x c := by unfold dots Paint.dot; split <;> simp [put]
theorem fill_eq (x : List UInt8) (c : Colour) : ∀ n e o, e ≤ n → e < BIG → Paint.fill n x c (u e) o = o ++ (List.range' 0 e).flatMap fun _ => dots x c := by
  have k : ∀ e i, (List.range' i e).flatMap (fun _ => dots x c) = (List.range' 0 e).flatMap (fun _ => dots x c) := by intro e; induction e with | zero => intro i; rfl | succ e ih => intro i; rw [List.range'_succ, List.range'_succ, List.flatMap_cons, List.flatMap_cons, ih, ih (0 + 1)]
  intro n; induction n with
  | zero => intro e o h _; obtain rfl : e = 0 := by omega
            simp [Paint.fill]
  | succ n ih =>
    intro e o h hb; rw [Paint.fill, show (0 : UInt64) = u 0 from rfl]; simp only [u_lt (show 0 < BIG by decide) hb]
    by_cases c' : 0 < e
    · rw [if_pos c', show (1 : UInt64) = u 1 from rfl, u_sub hb (by omega), ih _ _ (by omega) (by omega), dot_eq, List.append_assoc]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [List.range'_succ, List.flatMap_cons, Nat.add_sub_cancel, k m (0 + 1)]
    · rw [if_neg c', show e = 0 by omega]; simp
theorem span_eq (x : List UInt8) (k a b s c : UInt64) : ∀ n i e o, i ≤ e → e - i ≤ n → e < BIG →
    Paint.span n x k a b s c (u i) (u e) o = o ++ (List.range' i (e - i)).flatMap fun j => dots x (Paint.pix x k a b s c (u e) (u j)) := by
  intro n; induction n with
  | zero => intro i e o h1 h2 _; rw [Paint.span, show e - i = 0 by omega]; simp
  | succ n ih =>
    intro i e o h1 h2 h3; rw [Paint.span]; simp only [u_lt (Nat.lt_of_le_of_lt h1 h3) h3]
    by_cases d : i < e
    · rw [if_pos d, show (1 : UInt64) = u 1 from rfl, u_add, ih _ _ _ (by omega) (by omega) h3, dot_eq, show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]
    · rw [if_neg d, show e - i = 0 by omega]; simp
/-- a line of `w` pixels -/
def drawn (x : List UInt8) (w : Nat) (f : Nat → Colour) : List UInt8 := (List.range' 0 w).flatMap fun a => dots x (f a)
theorem flat_congr {A B : Type} {l : List A} {F G : A → List B} (h : ∀ a ∈ l, F a = G a) : l.flatMap F = l.flatMap G := by
  induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem drawn_congr {x w} {f g : Nat → Colour} (h : ∀ a, a < w → f a = g a) : drawn x w f = drawn x w g := flat_congr fun a ha => by rw [h a (by simpa using ha)]
theorem drawn_add (x : List UInt8) (n m : Nat) (f : Nat → Colour) : drawn x (n + m) f = drawn x n f ++ drawn x m fun a => f (n + a) := by
  unfold drawn; rw [show List.range' 0 (n + m) = List.range' 0 n ++ (List.range' 0 m).map (n + ·) by rw [List.map_add_range', ← List.range'_append_1]; simp, List.flatMap_append, List.flatMap_map]
theorem drawn_split (x : List UInt8) (n m w : Nat) (f : Nat → Colour) (h : n + m = w) : drawn x w f = drawn x n f ++ drawn x m fun a => f (n + a) := by subst h; exact drawn_add x n m f
/-- a line that is letters, a line of a picture, .., or nothing -/
theorem line_eq (x : List UInt8) (C : Prop) [Decidable C] (k a b s c : UInt64) (w : Nat) (hw : w < 65536) (o : List UInt8) :
    (if C then Paint.span 65536 x k a b s c 0 (u w) o else Paint.fill 65536 x 0 (u w) o) = o ++ drawn x w fun i => if C then Paint.pix x k a b s c (u w) (u i) else 0 := by
  split
  · next h => rw [show (0 : UInt64) = u 0 from rfl, span_eq x k a b s c 65536 0 w o (Nat.zero_le _) (by omega) (by unfold BIG; omega), Nat.sub_zero]; simp only [drawn, if_pos h]
  · next h => rw [fill_eq x 0 65536 w o (by omega) (by unfold BIG; omega)]; simp only [drawn, if_neg h]

/-! ## The panes: what each draws. These are the program's own words, without its loops; for the clock, Clock.lean says it in plain ones -/
def pictureAt (x : List UInt8) (d s w h y i : UInt64) : Colour :=
  let p := Paint.past 5 x (d + 3) + 1; let b := Paint.num 5 x (d + 3) 0; let c := Paint.num 5 x p 0; let t := mid x (c * s) h
  if (rd x d == 80 && rd x (d + 1) == 54 && t ≤ y && (y - t) / s < c) = true then Paint.pix x 2 (Paint.past 5 x p + 5 + 3 * b * ((y - t) / s)) b s (mid x (b * s) w) w i else 0
def clockAt (x : List UInt8) (w h y i : UInt64) : Colour :=
  let a := l4 x 512; let g := rd x (a + 1); let t := mid x (3 * g) h
  if (t ≤ y && y < t + 2 * g) = true then Paint.pix x 3 a 0 ((y - t) / 2) (mid x (16 * rd x a) w) w i else if (t ≤ y && y < t + 3 * g) = true then Paint.pix x 4 a 0 (y - t - 2 * g) (mid x (10 * rd x a) w) w i else 0
def textAt (x : List UInt8) (d s w y i : UInt64) : Colour :=
  let g := rd x 529; let j := s % 4096 + y / g
  if j < l4 x d then Paint.pix x (if s < 4096 then 1 else 5) (l4 x (d + 4 + 4 * j) + s / 4096 * 40) (l4 x (d + 8 + 4 * j) - 1) (y % g) 65793 w i else 0
def namesAt (x : List UInt8) (s w h y i : UInt64) : Colour :=
  let g := rd x 529; let c := h / g; let j := y / g + (if s < c then 0 else s + 1 - c) + 1; let q := ent x j
  if j < l4 x 520 then Paint.pix x 1 (l4 x (q + 4)) (l4 x (q + 4) + l4 x (q + 8)) (y % g) (if j == s + 1 then 65792 else 65793) w i else 0
/-- what a pane draws in its room -/
def inner (x : List UInt8) (p : Pane) : Drawing := fun w h a b =>
  let q := ent x (u p.what); let k := l4 x q
  if (k == 0) = true then namesAt x (u p.pos) (u w) (u h) (u b) (u a) else if (k == 1) = true then clockAt x (u w) (u h) (u b) (u a) else
  if (k == 2) = true then pictureAt x (l4 x (q + 12)) (u (p.pos + 1)) (u w) (u h) (u b) (u a) else textAt x (l4 x (q + 12)) (u p.pos) (u w) (u b) (u a)
def title (x : List UInt8) (p : Pane) (w a b : Nat) : Colour := let q := ent x (u p.what); Paint.pix x 1 (l4 x (q + 4)) (l4 x (q + 4) + l4 x (q + 8)) (u b) 65793 (u w) (u a)
/-- pane `i` of a state, with its frame -/
def draws (x : List UInt8) (s : State) (i : Nat) : Drawing :=
  let p := s.tree.panes.getD i list; window (at' x 529) (if i = s.focus then bright else dim) (title x p) (inner x p)

theorem clock_eq (x : List UInt8) (w : Nat) (hw : w < 65536) (h y : UInt64) (o : List UInt8) : Paint.clock x (u w) h y o = o ++ drawn x w fun a => clockAt x (u w) h y (u a) := by
  unfold Paint.clock clockAt; dsimp only; split
  · rw [show (0 : UInt64) = u 0 from rfl, span_eq x _ _ _ _ _ 65536 0 w o (Nat.zero_le _) (by omega) (by unfold BIG; omega), Nat.sub_zero]; rfl
  · exact line_eq x _ _ _ _ _ _ w hw o
theorem inside_eq (x : List UInt8) (c : Colour) (q : Nat) (p : Pane) (w h y : Nat) (o : List UInt8) (hq : q < 1000) (hp : slice x q 4 = node 0 p.what p.pos) (pw : p.what < 256) (pp : p.pos < 65536) (hw : w < 65536) (hh : h < 65536) (hy : y < h) :
    Paint.inside x c (u q) (u w) (u h) (u y) o = o ++ drawn x w fun a => if y < at' x 529 then title x p w a y else if y < at' x 529 + 2 then c else inner x p w (h - at' x 529 - 2) a (y - at' x 529 - 2) := by
  have a := node_at (show At x q (node 0 p.what p.pos) from hp) (by decide) pw pp; have hg := at_lt x 529
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  unfold Paint.inside; simp only [show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_add]
  rw [rd_u x (B _ (by omega)), a.2.1, l2_u x (by unfold BIG; omega), a.2.2, show (529 : UInt64) = u 529 from rfl, rd_u x (by decide)]
  simp only [u_add, u_lt (B y (by omega)) (B (at' x 529) (by omega)), u_lt (B y (by omega)) (B (at' x 529 + 2) (by omega))]
  by_cases c1 : y < at' x 529
  · simp only [if_pos c1]; rw [show (0 : UInt64) = u 0 from rfl, span_eq x _ _ _ _ _ 65536 0 w o (Nat.zero_le _) (by omega) (B _ (by omega)), Nat.sub_zero]; rfl
  simp only [if_neg c1]
  by_cases c2 : y < at' x 529 + 2
  · simp only [if_pos c2]; rw [fill_eq x _ 65536 w o (by omega) (B _ (by omega))]; rfl
  simp only [if_neg c2]
  rw [u_sub (B h (by omega)) (by omega), u_sub (B _ (by omega)) (by omega), u_sub (B y (by omega)) (by omega), u_sub (B _ (by omega)) (by omega)]
  generalize h - at' x 529 - 2 = H; generalize y - at' x 529 - 2 = Y
  unfold inner; dsimp only; simp only [show u 1 = (1 : UInt64) from rfl, show u 2 = (2 : UInt64) from rfl]
  split
  · unfold Paint.names; dsimp only; rw [line_eq x _ _ _ _ _ _ w hw]; rfl
  split
  · exact clock_eq x w hw _ _ o
  split
  · unfold Paint.ppm; dsimp only; rw [line_eq x _ _ _ _ _ _ w hw]; rfl
  · unfold Paint.text; dsimp only; rw [line_eq x _ _ _ _ _ _ w hw]; rfl
theorem leaf_eq (x : List UInt8) (c : Colour) (q : Nat) (p : Pane) (w h y : Nat) (o : List UInt8) (hq : q < 1000) (hp : slice x q 4 = node 0 p.what p.pos) (pw : p.what < 256) (pp : p.pos < 65536) (hw : w < 65536) (hh : h < 65536) (hy : y < h) :
    Paint.leaf x c (u q) (u w) (u h) (u y) o = o ++ drawn x w fun a => window (at' x 529) c (title x p) (inner x p) w h a y := by
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  unfold Paint.leaf window; simp only [show (5 : UInt64) = u 5 from rfl, show (4 : UInt64) = u 4 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, u_lt (B w (by omega)) (B 5 (by omega)), u_lt (B y (by omega)) (B 2 (by omega)), u_le (B h (by omega)) (B (y + 2) (by omega)), Bool.or_eq_true, decide_eq_true_eq]
  by_cases d : (w < 5 ∨ y < 2) ∨ h ≤ y + 2
  · rw [if_pos d, fill_eq x _ 65536 w o (by omega) (B _ (by omega))]; congr 1; exact drawn_congr fun a _ => (if_pos (.inl (by omega))).symm
  · rw [if_neg d, u_sub (B w (by omega)) (by omega), u_sub (B h (by omega)) (by omega), u_sub (B y (by omega)) (by omega), fill_eq x _ 2 2 _ (by decide) (by decide), fill_eq x _ 2 2 _ (by decide) (by decide),
      inside_eq x c q p _ _ _ _ hq hp pw pp (by omega) (by omega) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, w = 2 + m + 2 := ⟨w - 4, by omega⟩
    rw [drawn_add, drawn_add, show 2 + m + 2 - 4 = m by omega]; simp only [← List.append_assoc]
    have e1 : ∀ k, (∀ a, a < 2 → (2 + m + 2 < 5 ∨ (y < 2 ∨ h ≤ y + 2)) ∨ (k + a < 2 ∨ 2 + m + 2 ≤ k + a + 2)) → (List.range' 0 2).flatMap (fun _ => dots x c) = drawn x 2 fun a => if (2 + m + 2 < 5 ∨ (y < 2 ∨ h ≤ y + 2)) ∨ (k + a < 2 ∨ 2 + m + 2 ≤ k + a + 2) then c
        else if y - 2 < at' x 529 then title x p m (k + a - 2) (y - 2) else if y - 2 < at' x 529 + 2 then c else inner x p m (h - 4 - at' x 529 - 2) (k + a - 2) (y - 2 - at' x 529 - 2) := fun k hk => drawn_congr (g := fun _ => _) fun a ha => (if_pos (hk a ha)).symm
    have e2 := e1 0 (fun a ha => by omega); simp only [Nat.zero_add] at e2
    rw [← e1 (2 + m) (fun a ha => by omega), ← e2]; congr 2
    refine drawn_congr fun a ha => ?_
    rw [if_neg (show ¬((2 + m + 2 < 5 ∨ (y < 2 ∨ h ≤ y + 2)) ∨ (2 + a < 2 ∨ 2 + m + 2 ≤ 2 + a + 2)) by omega), show 2 + a - 2 = a by omega]

/-! ## The rectangles -/
theorem picture_left (draw : Nat → Drawing) (A B : List Rect) (a b : Nat) (h : ∀ r ∈ B, r.has a b = false) : picture draw (A ++ B) a b = picture draw A a b := by
  unfold picture; rw [List.findIdx?_append]
  cases e : A.findIdx? (·.has a b) with
  | some i => have := (List.findIdx?_eq_some_iff_getElem.1 e).1; simp only [Option.some_or, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  | none => rw [List.findIdx?_eq_none_iff.2 (fun r hr => by simp [h r hr])]; rfl
theorem picture_right (draw : Nat → Drawing) (A B : List Rect) (a b : Nat) (h : ∀ r ∈ A, r.has a b = false) : picture draw (A ++ B) a b = picture (fun i => draw (A.length + i)) B a b := by
  unfold picture; rw [List.findIdx?_append, List.findIdx?_eq_none_iff.2 (fun r hr => by simp [h r hr])]
  cases e : B.findIdx? (·.has a b) with
  | some i => have k : (A ++ B)[A.length + i]? = B[i]? := by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              simp only [Option.none_or, Option.map_some, List.getD_eq_getElem?_getD, Nat.add_comm i, k]
  | none => rfl
theorem picture_congr (draw draw' : Nat → Drawing) (A : List Rect) (a b : Nat) (h : ∀ i, i < A.length → draw i = draw' i) : picture draw A a b = picture draw' A a b := by
  unfold picture; cases e : A.findIdx? (·.has a b) with | none => rfl | some i => simp only [h i (List.findIdx?_eq_some_iff_getElem.1 e).1]
theorem rects_out (t : Tree) (r : Rect) (a b : Nat) (h : r.has a b = false) : ∀ q ∈ t.rects r, q.has a b = false := by
  intro q hq; have := (rects_tiled t r).2 q hq; rw [Bool.eq_false_iff] at h ⊢; intro c; apply h; rw [has_iff] at c ⊢; omega
/-- **a line of the tree at `p`**: pixel after pixel the picture of its rectangles. `D q`: what the pane at `q` draws -/
theorem row_eq (x : List UInt8) (T : Nat) (hT : T < 1000) (t : Tree) : ∀ n p r y o, At x p t.bytes → t.nodes ≤ n → t.nodes ≤ 31 → p + 4 * t.nodes < 1000 → (∀ q ∈ t.panes, q.what < 256 ∧ q.pos < 65536) → r.w < 65536 → r.h < 65536 → y < r.h →
    Paint.row n x (u T) (u p) (u r.w) (u r.h) (u y) o =
      o ++ drawn x r.w fun a => picture (fun i => window (at' x 529) (if p + t.off i = T then bright else dim) (title x (t.panes.getD i list)) (inner x (t.panes.getD i list))) (t.rects r) (r.x + a) (r.y + y) := by
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  induction t with
  | pane q =>
    intro n p r y o h hn _ hp hs hw hh hy; cases n with
    | zero => simp [Tree.nodes] at hn
    | succ n =>
      have a : at' x p = 0 := by have := h.get 0 (by rw [Tree.bytes, node_len]; decide); simpa [Tree.bytes, node] using this
      simp only [Tree.nodes] at hp; have s := hs q (by simp [Tree.panes])
      rw [Paint.row, rd_u x (B _ (by omega)), a, if_pos (by decide), u_beq (B _ (by omega)) (B _ (by omega)), leaf_eq x _ p q r.w r.h y o (by omega) h s.1 s.2 hw hh hy]; refine congrArg (o ++ ·) ?_
      refine drawn_congr fun a ha => ?_
      have : ([r] : List Rect).findIdx? (·.has (r.x + a) (r.y + y)) = some 0 := by rw [List.findIdx?_cons, if_pos (by rw [has_iff]; omega)]
      unfold picture Tree.rects; rw [this]
      show _ = window (at' x 529) (if p = T then bright else dim) (title x q) (inner x q) r.w r.h (r.x + a - r.x) (r.y + y - r.y)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; simp only [decide_eq_true_eq]; rfl
  | beside l q hl hq =>
    intro n p r y o h hn h31 hp hs hw hh hy; simp only [Tree.nodes] at hn h31 hp; obtain ⟨a, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      rw [Paint.row, rd_u x (B _ (by omega)), a, if_neg (by decide)]; simp only [show (4 : UInt64) = u 4 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega)]
      rw [if_pos (by decide), u_div (B _ (by omega)) (by decide), u_sub (B _ (by omega)) (by omega), hl n _ ⟨r.x, r.y, r.w / 2, r.h⟩ y o b (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) (by dsimp only; omega) hh hy,
        hq n _ ⟨r.x + r.w / 2, r.y, r.w - r.w / 2, r.h⟩ y _ c (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) (by dsimp only; omega) hh hy, List.append_assoc]; refine congrArg (o ++ ·) ?_; dsimp only
      rw [drawn_split x (r.w / 2) (r.w - r.w / 2) r.w _ (by omega)]; refine congr (congrArg HAppend.hAppend (drawn_congr fun a ha => ?_)) (drawn_congr fun a ha => ?_) <;> dsimp only [Tree.rects]
      · rw [picture_left _ _ _ _ _ (rects_out q _ _ _ (by rw [Bool.eq_false_iff, ne_eq, has_iff]; dsimp only; omega))]
        refine picture_congr _ _ _ _ _ fun i hi => ?_
        rw [rects_count] at hi; simp only [Tree.off, if_pos hi, Tree.panes, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < l.panes.length from hi), Nat.add_assoc]
      · rw [picture_right _ _ _ _ _ (rects_out l _ _ _ (by rw [Bool.eq_false_iff, ne_eq, has_iff]; dsimp only; omega)), Nat.add_assoc r.x]
        refine picture_congr _ _ _ _ _ fun i hi => ?_
        rw [rects_count l]; simp only [Tree.off, if_neg (show ¬ l.count + i < l.count by omega), Nat.add_sub_cancel_left, Tree.panes, List.getD_eq_getElem?_getD, List.getElem?_append_right (show l.panes.length ≤ l.count + i from Nat.le_add_right _ _), show l.count + i - l.panes.length = i from Nat.add_sub_cancel_left .., Nat.add_assoc]
  | above l q hl hq =>
    intro n p r y o h hn h31 hp hs hw hh hy; simp only [Tree.nodes] at hn h31 hp; obtain ⟨a, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      rw [Paint.row, rd_u x (B _ (by omega)), a, if_neg (by decide)]; simp only [show (4 : UInt64) = u 4 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega)]
      rw [if_neg (by decide), u_div (B _ (by omega)) (by decide)]; simp only [u_lt (B y (by omega)) (B (r.h / 2) (by omega))]
      by_cases k : y < r.h / 2
      · rw [if_pos k, hl n _ ⟨r.x, r.y, r.w, r.h / 2⟩ y o b (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) hw (by dsimp only; omega) k]; refine congrArg (o ++ ·) ?_; dsimp only
        refine drawn_congr fun a ha => ?_; dsimp only [Tree.rects]
        rw [picture_left _ _ _ _ _ (rects_out q _ _ _ (by rw [Bool.eq_false_iff, ne_eq, has_iff]; dsimp only; omega))]
        refine picture_congr _ _ _ _ _ fun i hi => ?_
        rw [rects_count] at hi; simp only [Tree.off, if_pos hi, Tree.panes, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < l.panes.length from hi), Nat.add_assoc]
      · rw [if_neg k, u_sub (B _ (by omega)) (by omega), u_sub (B _ (by omega)) (by omega), hq n _ ⟨r.x, r.y + r.h / 2, r.w, r.h - r.h / 2⟩ (y - r.h / 2) o c (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) hw (by dsimp only; omega) (by dsimp only; omega)]; refine congrArg (o ++ ·) ?_; dsimp only
        refine drawn_congr fun a ha => ?_; dsimp only [Tree.rects]
        rw [picture_right _ _ _ _ _ (rects_out l _ _ _ (by rw [Bool.eq_false_iff, ne_eq, has_iff]; dsimp only; omega)), show r.y + r.h / 2 + (y - r.h / 2) = r.y + y by omega]
        refine picture_congr _ _ _ _ _ fun i hi => ?_
        rw [rects_count l]; simp only [Tree.off, if_neg (show ¬ l.count + i < l.count by omega), Nat.add_sub_cancel_left, Tree.panes, List.getD_eq_getElem?_getD, List.getElem?_append_right (show l.panes.length ≤ l.count + i from Nat.le_add_right _ _), show l.count + i - l.panes.length = i from Nat.add_sub_cancel_left .., Nat.add_assoc]
/-- the picture of a state, on a screen of `w` x `h` pixels -/
def shown (x : List UInt8) (w h : Nat) (s : State) : Nat → Nat → Colour := picture (draws x s) (s.tree.rects ⟨0, 0, w, h⟩)
/-- lines `y` to `y + n - 1` of a picture, as bytes for the screen -/
def linesOf (x : List UInt8) (w y n : Nat) (f : Nat → Nat → Colour) : List UInt8 := (List.range' y n).flatMap fun b => drawn x w fun a => f a b
theorem off_inj (t : Tree) (i j : Nat) (hi : i < t.count) (hj : j < t.count) : t.off i = t.off j ↔ i = j := by
  constructor
  · intro h; rcases Nat.lt_trichotomy i j with c | c | c
    · have := off_mono t i j c hj; omega
    · exact c
    · have := off_mono t j i c hi; omega
  · intro h; rw [h]
/-- **`paint` draws the lines that it is asked for, of the picture of the state** -/
theorem paint_is (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (ok : s.Ok (filesOf x)) (few : (filesOf x).count ≤ 256) (hw : w < 65536) (hh : h < 65536) (y n : Nat) (at96 : four x 96 = y) (at100 : four x 100 = n) (hn : n ≤ 100) (hy : y + n ≤ h) :
    Paint.m x = linesOf x w y n (shown x w h s) := by
  obtain ⟨_, fo, tree⟩ := H.parts ok; have c16 := ok.few; have nd := nodes_count s.tree; have fc := ok.focus; have o1 := off_lt s.tree s.focus fc
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  have loop : ∀ m k z o, z + m = y + n → m ≤ k → Paint.rows k x (u (160 + s.tree.off s.focus)) (u z) (u (y + n)) o = o ++ linesOf x w z m (shown x w h s) := by
    intro m; induction m with
    | zero => intro k z o h1 _; have e : linesOf x w z 0 (shown x w h s) = [] := rfl
              rw [e, List.append_nil]; cases k with
              | zero => rfl
              | succ k => rw [Paint.rows]; simp only [u_lt (B z (by omega)) (B (y + n) (by omega))]; rw [if_neg (by omega)]
    | succ m ih =>
      intro k z o h1 h2; cases k with
      | zero => omega
      | succ k =>
        rw [Paint.rows]; simp only [u_lt (B z (by omega)) (B (y + n) (by omega))]
        rw [if_pos (by omega), show (1 : UInt64) = u 1 from rfl, u_add, ih k (z + 1) _ (by omega) (by omega), show (64 : UInt64) = u 64 from rfl, show (68 : UInt64) = u 68 from rfl, show (160 : UInt64) = u 160 from rfl, l4_u x (by decide), l4_u x (by decide), H.wide, H.high,
          row_eq x (160 + s.tree.off s.focus) (by omega) s.tree 31 160 ⟨0, 0, w, h⟩ z o tree (by omega) (by omega) (by omega) (fun q hq => by have := ok.small q hq; omega) hw hh (by dsimp only; omega)]
        unfold linesOf; rw [List.range'_succ, List.flatMap_cons, List.append_assoc]; congr 2
        refine drawn_congr fun a ha => ?_; dsimp only; rw [Nat.zero_add, Nat.zero_add]; unfold shown; refine picture_congr _ _ _ _ _ fun i hi => ?_
        rw [rects_count] at hi; unfold draws; dsimp only; congr 1
        have := off_inj s.tree i s.focus hi fc
        by_cases e : i = s.focus
        · rw [if_pos e, if_pos (by rw [e])]
        · rw [if_neg e, if_neg (by omega)]
  unfold Paint.m; rw [show (144 : UInt64) = u 144 from rfl, rd_u x (by decide), fo, show (160 : UInt64) = u 160 from rfl, spot_eq tree (by omega) (by omega) fc, show (96 : UInt64) = u 96 from rfl, show (100 : UInt64) = u 100 from rfl, l4_u x (by decide), l4_u x (by decide), at96, at100, u_add, loop n 100 y [] rfl hn, List.nil_append]
end Desk
