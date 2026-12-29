-- SPDX-License-Identifier: GPL-2.0-only
import Walk
/-! # The state of nano/step.lean as bytes, and the phases that need no command -/
namespace Step
/-- `cols`, `rows` stay; `used`: rows of the line typed last; `phase`; the line, or its tape; what will be said about statuses; a text; rows of cells -/
structure St where
  (cols rows used phase : UInt8)
  (line said text grid : List UInt8)
def St.bytes (t : St) : List UInt8 := t.cols :: t.rows :: t.used :: t.phase :: (t.line ++ 0 :: (t.said ++ 0 :: (size4 t.text.length ++ t.text ++ t.grid)))
/-- the input block: an event and the state -/
def input (ev : List UInt8) (t : St) : List UInt8 := size4 ev.length ++ ev ++ t.bytes
/-- the output block: what is wanted, what belongs to it, the new state -/
def output (k : UInt8) (p : List UInt8) (t : St) : List UInt8 := k :: size4 p.length ++ p ++ t.bytes
/-- where everything is in the input -/
structure Here (x : List UInt8) (ev : List UInt8) (t : St) (s a d b g : UInt64) : Prop where
  small : x.length < 2 ^ 32
  ev : Seg x 4 s ev
  low : 4 ≤ s.toNat
  cols : rd x s = t.cols.toUInt64
  rows : rd x (s + 1) = t.rows.toUInt64
  used : rd x (s + 2) = t.used.toUInt64
  phase : rd x (s + 3) = t.phase.toUInt64
  line : Seg x a (argEnd (len' x) x a) t.line
  line0 : rd x (argEnd (len' x) x a) = 0
  dd : d = argEnd (len' x) x a + 1
  said : Seg x d (argEnd (len' x) x d) t.said
  said0 : rd x (argEnd (len' x) x d) = 0
  bb : b = argEnd (len' x) x d + 1
  both : Seg x a b (t.line ++ 0 :: (t.said ++ [0]))
  tsize : (size x b).toNat = t.text.length
  text : Seg x (b + 4) g t.text
  grid : Seg x g (len x) t.grid
  /-- all that is behind the line -/
  tail : Seg x (d - 1) (len x) (0 :: (t.said ++ 0 :: (size4 t.text.length ++ t.text ++ t.grid)))
theorem here {x ev t} (hx : x = input ev t) (h : x.length < 2 ^ 32) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) :
    Here x ev t (4 + size x 0) (4 + size x 0 + 4) (argEnd (len' x) x (4 + size x 0 + 4) + 1) (argEnd (len' x) x (argEnd (len' x) x (4 + size x 0 + 4) + 1) + 1)
      (argEnd (len' x) x (argEnd (len' x) x (4 + size x 0 + 4) + 1) + 1 + 4 + size x (argEnd (len' x) x (argEnd (len' x) x (4 + size x 0 + 4) + 1) + 1)) := by
  have h0 := (Seg.all x h).of_eq hx
  obtain ⟨e1, e2, _⟩ := file_at h0
  rw [UInt64.zero_add] at e1 e2
  generalize 4 + size x 0 = s at *
  have low := e1.le
  obtain ⟨_, c1, c2, c3⟩ := e2.cons
  obtain ⟨_, r1, r2, r3⟩ := c2.cons
  obtain ⟨_, u1, u2, u3⟩ := r2.cons
  obtain ⟨_, f1, f2, f3⟩ := u2.cons
  have a1 : s + 1 + 1 = s + 2 := by rw [UInt64.add_assoc]; rfl
  have a2 : s + 2 + 1 = s + 3 := by rw [UInt64.add_assoc]; rfl
  have a3 : s + 3 + 1 = s + 4 := by rw [UInt64.add_assoc]; rfl
  rw [a1] at u1 f1 f2 f3 u3; rw [a2] at f1 f2 f3; rw [a3] at f2
  obtain ⟨e, l1, l2⟩ := f2.append
  obtain ⟨_, z1, l3, _⟩ := l2.cons
  have q1 : argEnd (len' x) x (s + 4) = e := argEnd_eq t.line hl _ x _ e l1 z1 l1.fuel
  obtain ⟨e', m1, m2⟩ := l3.append
  obtain ⟨_, z2, m3, _⟩ := m2.cons
  have q2 : argEnd (len' x) x (e + 1) = e' := argEnd_eq t.said hs _ x _ e' m1 z2 m1.fuel
  obtain ⟨t1, t2, _⟩ := file_at (m3.of_eq rfl)
  rw [q1, q2]
  have ts : (size x (e' + 1)).toNat = t.text.length := by
    have := t1.size; rwa [UInt64.add_comm (e' + 1 + 4), UInt64.add_sub_cancel] at this
  have one : ∀ {p q : UInt64} {r : List UInt8}, Seg x p q (0 :: r) → Seg x p (p + 1) [0] := fun {p q r} hp => by
    obtain ⟨_, _, k3, k4⟩ := hp.cons
    refine ⟨h, ?_, by simp [k4], by have := k3.le; omega⟩
    rw [hp.2.1, k3.2.1]; rfl
  exact ⟨h, e1, by have := low; simp at this; omega, c1, r1, u1, f1, by rw [q1]; exact l1, by rw [q1]; exact z1, by rw [q1], by rw [q2]; exact m1, by rw [q2]; exact z2, by rw [q2],
    (Seg.join l1 (Seg.join (one l2) (Seg.join m1 (one m2)))).of_eq (by simp), ts, t1, t2, by rw [show e + 1 - 1 = e by simp]; exact l2⟩

/-- what stands in front of something that is known -/
theorem _root_.Seg.front {x i g e a b} (h : Seg x i e (a ++ b)) (h' : Seg x g e b) : Seg x i g a := by
  obtain ⟨k, k1, k2⟩ := h.append
  have : k = g := UInt64.toNat_inj.1 (by have := k2.le; have := h'.le; omega)
  rw [← this]; exact k1
/-! ## Writing -/
theorem p4_eq (x : List UInt8) (n : UInt64) (o : List UInt8) (h : n.toNat < 2 ^ 32) : p4 x n o = o ++ size4 n.toNat := by
  have : ∀ k : Nat, (n >>> k.toUInt64).toUInt8 = (n >>> k.toUInt64).toUInt8 := fun _ => rfl
  simp only [p4, put_eq, size4, List.append_assoc, List.cons_append, List.nil_append]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8]
theorem ask_eq (x : List UInt8) (k n : UInt64) (o : List UInt8) (h : n.toNat < 2 ^ 32) : ask x k n o = o ++ k.toUInt8 :: size4 n.toNat := by rw [ask, p4_eq _ _ _ h]; simp [put]
variable {x ev : List UInt8} {t : St} {s a d b g : UInt64}
theorem top_eq (h : Here x ev t s a d b g) (u f : UInt64) (o : List UInt8) : top x s u f o = o ++ [t.cols, t.rows, u.toUInt8, f.toUInt8] := by simp [top, put, h.cols, h.rows]
theorem cells_eq (h : Here x ev t s a d b g) (o : List UInt8) : cells x g o = o ++ t.grid := copy_all h.grid o
/-- the state in which the picture is shown next, with more rows -/
def St.finish (t : St) (new : List UInt8) : St := { t with used := 0, phase := 5, line := [], said := [], text := [], grid := t.grid ++ new }
theorem fresh_eq (h : Here x ev t s a d b g) : fresh x s g [] = output 4 [] (t.finish []) := by
  rw [fresh, ask_eq _ _ _ _ (by decide), top_eq h, p4_eq _ _ _ (by decide), cells_eq h]; simp [put, output, St.finish, St.bytes]
theorem finish_more (t : St) (k : UInt8) (p new r : List UInt8) : output k p (t.finish new) ++ r = output k p (t.finish (new ++ r)) := by simp [output, St.finish, St.bytes]
/-- the state after an output `out`: its pages have `n` rows, and the first one is shown -/
def St.close (t : St) (n : UInt8) (out new : List UInt8) : St := { t with used := n, phase := 5, line := [], said := [], text := size4 0 ++ out, grid := t.grid ++ new }
theorem close_eq (h : Here x ev t s a d b g) {i e n : UInt64} {tx : List UInt8} (hi : Seg x i e tx) (ht : tx.length < 2 ^ 31) : close x s g i e n = output 4 [] (t.close n.toUInt8 tx []) := by
  have e1 : (4 + (e - i)).toNat = (size4 0 ++ tx).length := by rw [UInt64.toNat_add, hi.size]; simp [size4]; omega
  rw [close, ask_eq _ _ _ _ (by decide), top_eq h, p4_eq _ (4 + (e - i)) _ (by rw [e1]; simp [size4]; omega), p4_eq _ _ _ (by decide), copy_all hi, cells_eq h, e1]; simp [put, output, St.close, St.bytes]
theorem close_more (t : St) (k n : UInt8) (p out new r : List UInt8) : output k p (t.close n out new) ++ r = output k p (t.close n out (new ++ r)) := by simp [output, St.close, St.bytes]
/-- characters that can be typed -/
def Typed (l : List UInt8) : Prop := ∀ c ∈ l, 32 ≤ c ∧ c < 127
theorem typed_len (l : Text) (h : Typed l) : ∀ p, (draw p l).length = l.length := by
  induction l with
  | nil => intro p; rfl
  | cons c l ih =>
    intro p; rw [draw_cons, List.length_append, ih fun e he => h e (by simp [he])]
    have hc := h c (by simp)
    have : (group p c (l.any (· ≠ 32))).length = 1 := by
      rw [group_length p c _ true]; unfold group
      by_cases q : c = 32
      · simp [q]
      · have : 32 < c := by rw [UInt8.lt_iff_toNat_lt]; have g : 32 ≤ c.toNat := UInt8.le_iff_toNat_le.1 hc.1; have q : ¬ c.toNat = 32 := fun z => q (UInt8.toNat_inj.1 z); show 32 < c.toNat; omega
        simp [this, hc.2]
    rw [this, List.length_cons]; omega
theorem typing_cells (l : Text) (h : Typed l) : (Line.typing l).cells.length = l.length + 1 := by
  have q := congrArg List.length (front_eq l)
  rw [typed_len _ (fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact h c hc; simp at hc; subst hc; decide)] at q
  show (front l ++ [_]).length = _; simp at q ⊢; exact q.symm
/-- the state's numbers are in range -/
structure Fit (t : St) : Prop where
  c0 : 45 ≤ t.cols.toNat
  c1 : t.cols.toNat ≤ 253
theorem Fit.c0' (f : Fit t) (h : Here x ev t s a d b g) : 45 ≤ (rd x s).toNat ∧ (rd x s).toNat ≤ 253 ∧ (rd x s).toNat = t.cols.toNat := by
  have := f.c0; have := f.c1; rw [h.cols, UInt8.toNat_toUInt64]; omega
theorem typed_row (f : Fit t) (h : Here x ev t s a d b g) (o : List UInt8) : row x (rd x s) 3 a (argEnd (len' x) x a) 0 o = o ++ rowsBytes t.cols.toNat [.typed t.line] := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  rw [row_eq _ 3 0 .typed o h.line (by omega) f2 rfl (by have := h.line.le; omega) (by decide), f3]; simp [rowsBytes, Line.bar, Line.cells]
/-- an error, or a message: some bytes of the input and a text, below rows `r` -/
theorem error_eq {f' K} (hf : Says f' K) (hK : Plain K ∧ K.any (· ≠ 32) = true) {i e w} (f : Fit t) (h : Here x ev t s a d b g) (o : List UInt8) (hw : Seg x i e w) :
    f' x (rd x s) (wide (len' x) x i e 0) (lead x (rd x s) i e o) = o ++ rowsBytes t.cols.toNat [.message (w ++ K)] := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  rw [message_eq hf hK.1 hK.2 _ o hw (by omega) f2, f3]; simp [rowsBytes, Line.bar, Line.cells]

/-! ## The phases -/
theorem fold_rows (n : Nat) (hn : 0 < n) (bar : Bar) (cs : List Cell) : (fold n bar cs).length = if cs.length = 0 then 1 else (cs.length - 1) / n + 1 := by
  fun_induction fold n bar cs with
  | case1 c h ih =>
    rw [List.length_cons, ih]; simp only [List.length_drop]
    rw [if_neg (by omega), if_neg (by omega), show c.length - 1 = (c.length - n - 1) + n by omega, Nat.add_div_right _ hn]
  | case2 c h => split <;> simp; exact .inr (by omega)
theorem row_len (n : Nat) (r : Row) (h : r.cells.length ≤ n) (hb : r.broken = true → r.cells.length = n) : (r.bytes n).length = 2 * n + 4 := by
  have two : ∀ l : List Duo, (l.flatMap fun d => [d.1, d.2]).length = 2 * l.length := by intro l; induction l with | nil => rfl | cons d l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  have : ((r.cells.map Cell.duo).flatMap fun d => [d.1, d.2]).length = 2 * r.cells.length := by rw [two, List.length_map]
  unfold Row.bytes; rw [List.length_append, List.length_append, this]; cases hr : r.broken
  · simp; omega
  · have := hb hr; simp; omega
theorem rows_len (n : Nat) (hn : 0 < n) (bar : Bar) (cs : List Cell) : (rowBytes n bar cs).length = (2 * n + 4) * (fold n bar cs).length := by
  unfold rowBytes; fun_induction fold n bar cs with
  | case1 c h ih => rw [List.flatMap_cons, List.length_append, ih, row_len _ _ (by simp; omega) (by simp; omega), List.length_cons]; grind
  | case2 c h => simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [row_len _ _ (by simp; omega) (by simp)]; simp
/-- the height of the typed line -/
theorem typed_hgt (f : Fit t) (h : Here x ev t s a d b g) (hl : Typed t.line) (hn : t.line.length ≤ 200) (sc : Screen) (hc : sc.cols = t.cols.toNat) :
    (hgt (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0)).toNat = ((Line.typed t.line).rows sc).length ∧ ((Line.typed t.line).rows sc).length ≤ 200 := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  have hz : (0 : UInt64).toNat = 0 := rfl
  have w := (wide_eq t.line (len' x) x a _ 0 h.line h.line.fuel (by simp; omega)).1
  rw [hz, Nat.zero_add, typed_len _ hl] at w
  have q := hgt_eq (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0) (by omega) .typed (draw 0 t.line) (by rw [w, typed_len _ hl]) (by rw [typed_len _ hl]; omega)
  rw [Line.rows, hc, ← f3]; refine ⟨q, ?_⟩
  show (fold _ .typed (draw 0 t.line)).length ≤ 200
  rw [fold_rows _ (by omega), typed_len _ hl]; split
  · omega
  · have : (t.line.length - 1) / (rd x s).toNat ≤ (t.line.length - 1) := Nat.div_le_self _ _; omega
/-- all from the line on, as it is -/
theorem still_all (h : Here x ev t s a d b g) : still x a (top x s (rd x (s + 2)) 5 (ask x 4 0 [])) = output 4 [] { t with phase := 5 } := by
  have T := h.tail; rw [show d - 1 = argEnd (len' x) x a by rw [h.dd]; simp] at T
  rw [still, copy_all (Seg.join h.line T), ask_eq _ _ _ _ (by decide), top_eq h, h.used]; simp [put, output, St.bytes]
/-- **A key**: the line is edited .. -/
theorem key_edit (h : Here x ev t s a d b g) {k : UInt8} (he : ev = [k]) (hk : k ≠ 13 ∧ k ≠ 6 ∧ k ≠ 2) (hl : t.line.length ≤ 200) (hs : t.said = []) : key x s a d b g = output 4 [] { t with phase := 5, line := edit t.line k } := by
  subst he
  have hk4 : rd x 4 = k.toUInt64 := h.ev.cons.2.1
  have hn : ¬ (k.toUInt64 == 13) = true := by simp [eqn, hk.1]
  have hn' : ¬ (k.toUInt64 == 6 || k.toUInt64 == 2) = true := by simp [eqn, hk.2.1, hk.2.2]
  have dd : d - 1 + 1 = argEnd (len' x) x a + 1 := by rw [h.dd]; simp
  have tail : ∀ (o l : List UInt8), still x (argEnd (len' x) x a + 1) (put (top x s (rd x (s + 2)) 5 (ask x 4 0 []) ++ l) 0) = output 4 [] { t with phase := 5, line := l } := fun _ l => by
    have T := h.tail.cons.2.2.1; rw [dd] at T
    rw [still, copy_all T, ask_eq _ _ _ _ (by decide), top_eq h, h.used]; simp [put, output, St.bytes]
  unfold key; simp only [hk4]; rw [if_neg hn, if_neg hn']
  by_cases h8 : k = 8
  · subst h8; rw [if_pos (by decide)]
    have hc : Seg x a (if a < argEnd (len' x) x a then argEnd (len' x) x a - 1 else argEnd (len' x) x a) t.line.dropLast := by
      have hline := h.line
      generalize argEnd (len' x) x a = e at *
      by_cases h0 : t.line = []
      · rw [h0] at hline ⊢; rw [if_neg hline.nil]; exact hline
      · rw [← List.dropLast_concat_getLast h0] at hline
        obtain ⟨g1, _, g3⟩ := hline.snoc; rw [if_pos g1]; exact g3
    rw [copy_all hc, tail []]; simp [edit]
  · rw [if_neg (by simp [eqn, h8])]
    have hs : (argEnd (len' x) x a - a).toNat = t.line.length := h.line.size
    have hc : (decide (32 ≤ k.toUInt64) && decide (k.toUInt64 < 127) && decide (argEnd (len' x) x a - a < 200)) = decide (32 ≤ k ∧ k < 127 ∧ t.line.length < 200) := by
      rw [show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, show (127 : UInt64) = (127 : UInt8).toUInt64 from rfl]
      simp only [le8, lt8, UInt64.lt_iff_toNat_lt (a := argEnd (len' x) x a - a), hs]; simp [Bool.decide_and, Bool.and_assoc]
    rw [hc, copy_all h.line]
    by_cases hp : 32 ≤ k ∧ k < 127 ∧ t.line.length < 200
    · rw [if_pos (by simpa using hp)]
      have := tail [] (t.line ++ [k]); rw [← List.append_assoc] at this
      rw [edit, if_neg h8, if_pos hp, ← this]; simp [put]
    · rw [if_neg (by simpa using hp), edit, if_neg h8, if_neg hp]; exact still_all h

/-- .. or ended: nothing to do, a line that cannot be read, or a tape -/
theorem key_enter (f : Fit t) (h : Here x ev t s a d b g) (he : ev = [13]) (hl : Typed t.line) (hn : t.line.length ≤ 200) (sc : Screen) (hc : sc.cols = t.cols.toNat) :
    (parse t.line = some [] → key x s a d b g = output 4 [] (t.finish (rowsBytes t.cols.toNat [.typed t.line]))) ∧
    (parse t.line = none → key x s a d b g = output 4 [] (t.finish (rowsBytes t.cols.toNat [.typed t.line, .message sayUsage]))) ∧
    (∀ cs, parse t.line = some cs → cs ≠ [] → ∃ is, Cmds is ∧ is ≠ [] ∧ cs = is.map ICmd.cmd ∧ tapeOf is = tape (len' x) x a 28 [] ∧
      key x s a d b g = output 4 [] { t with used := ((Line.typed t.line).rows sc).length.toUInt8, phase := 1, line := tapeOf is, said := [], text := [], grid := t.grid ++ rowsBytes t.cols.toNat [.typed t.line] }) := by
  subst he
  have hk4 : rd x 4 = 13 := h.ev.cons.2.1
  obtain ⟨p1, p2, p3⟩ := parse_scan h.line h.line0 (fun c hc => (hl c hc).1)
  have hacc : (scan (len' x) x a 28 &&& 1 == 0 && scan (len' x) x a 28 >>> 3 == 1) = acc (scan (len' x) x a 28) := rfl
  refine ⟨fun q => ?_, fun q => ?_, fun cs q hne => ?_⟩
  · unfold key; simp only [hk4]; rw [if_pos (by decide), if_pos (by simpa using p1.2 q), typed_row f h, fresh_eq h, finish_more]; rfl
  · have h28 : ¬ scan (len' x) x a 28 = 28 := fun z => by rw [p1.1 z] at q; simp at q
    have ha : acc (scan (len' x) x a 28) = false := by
      cases z : acc (scan (len' x) x a 28) with
      | false => rfl
      | true => obtain ⟨c, cs, _, k, _⟩ := p3 z; rw [k] at q; simp at q
    have hz : Seg x a a [] := Seg.none h.small (by have := h.line.le; omega)
    have hw : wide (len' x) x a a 0 = 0 := by cases len' x <;> simp [wide]
    unfold key; simp only [hk4, hacc, ha]
    rw [if_pos (by decide), if_neg (by simpa using h28), if_neg (by simp), typed_row f h, fresh_eq h, finish_more]
    have := error_eq sayU_eq plain_says.1 f h (output 4 [] (t.finish ([] ++ rowsBytes t.cols.toNat [.typed t.line]))) hz
    rw [hw] at this; rw [this, finish_more]; simp [rowsBytes]
  · have h28 : ¬ scan (len' x) x a 28 = 28 := fun z => by rw [p1.1 z] at q; simp at q; exact hne q
    have ha : acc (scan (len' x) x a 28) = true := by
      cases z : acc (scan (len' x) x a 28) with
      | true => rfl
      | false => rw [p2 z h28] at q; simp at q
    obtain ⟨c, is, k1, k2, k3⟩ := p3 ha
    obtain ⟨u1, u2⟩ := typed_hgt f h hl hn sc hc
    have hu : (hgt (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0)).toUInt8 = ((Line.typed t.line).rows sc).length.toUInt8 := by
      apply UInt8.toNat_inj.1; rw [← u1]; simp [Nat.toUInt8]
    refine ⟨c :: is, k1, by simp, by rw [k2] at q; simpa using q.symm, by rw [k3]; rfl, ?_⟩
    unfold key; simp only [hk4, hacc, ha]
    rw [if_pos (by decide), if_neg (by simpa using h28), if_pos trivial, k3, ask_eq _ _ _ _ (by decide), top_eq h, p4_eq _ _ _ (by decide), cells_eq h, typed_row f h, hu]
    simp [put, output, St.bytes]
/-- the picture: the last rows of all, the last of them the line being typed -/
def St.view (t : St) : List UInt8 :=
  let z := t.rows.toNat * (2 * t.cols.toNat + 4)
  let l := rowsBytes t.cols.toNat [.typing t.line]
  t.grid.drop (t.grid.length - z + l.length) ++ l
theorem show_eq (f : Fit t) (h : Here x ev t s a d b g) (hl : Typed t.line) (hn : t.line.length ≤ 200) (hr : 6 ≤ t.rows.toNat) (hg : t.rows.toNat * (2 * t.cols.toNat + 4) ≤ t.grid.length) (hs : t.said = []) :
    show1 x s a g = output 0 t.view { t with phase := 0, grid := t.grid.drop (t.grid.length - t.rows.toNat * (2 * t.cols.toNat + 4)) } := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  have hz : (0 : UInt64).toNat = 0 := rfl
  have w := (wide_eq t.line (len' x) x a _ 0 h.line h.line.fuel (by simp; omega)).1
  rw [hz, Nat.zero_add, typed_len _ hl] at w
  have w1 : (wide (len' x) x a (argEnd (len' x) x a) 0 + 1).toNat = t.line.length + 1 := by rw [add_nat _ _ (by rw [w]; simp; omega), w]; rfl
  have cl := typing_cells _ hl
  have q := hgt_eq (rd x s) _ (by omega) .typed (Line.typing t.line).cells (by rw [w1, cl]) (by rw [cl]; omega)
  have hrow : (rowsBytes t.cols.toNat [.typing t.line]).length = (2 * t.cols.toNat + 4) * (fold (rd x s).toNat .typed (Line.typing t.line).cells).length := by
    rw [f3]; simp only [rowsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact rows_len _ (by omega) _ _
  have hle : (fold (rd x s).toNat .typed (Line.typing t.line).cells).length ≤ 5 := by
    rw [fold_rows _ (by omega), cl, if_neg (by omega)]
    have : (t.line.length + 1 - 1) / (rd x s).toNat ≤ 200 / 45 := Nat.le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left f1 (by decide))
    omega
  rw [← q] at hrow hle
  have hrd : (rd x (s + 1)).toNat = t.rows.toNat := by rw [h.rows]; simp
  have r1 : (2 * (rd x s + 2)).toNat = 2 * t.cols.toNat + 4 := by rw [UInt64.toNat_mul, UInt64.toNat_add, f3]; simp; omega
  have rl : t.rows.toNat < 256 := t.rows.toNat_lt
  have zb : t.rows.toNat * (2 * t.cols.toNat + 4) ≤ 255 * 510 := Nat.mul_le_mul (by omega) (by omega)
  have z1 : (rd x (s + 1) * (2 * (rd x s + 2))).toNat = t.rows.toNat * (2 * t.cols.toNat + 4) := by rw [UInt64.toNat_mul, r1, hrd]; omega
  have hhb : (hgt (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0 + 1)).toNat * (2 * t.cols.toNat + 4) ≤ t.rows.toNat * (2 * t.cols.toNat + 4) := Nat.mul_le_mul_right _ (by omega)
  have h1 : (hgt (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0 + 1) * (2 * (rd x s + 2))).toNat = (rowsBytes t.cols.toNat [.typing t.line]).length := by rw [UInt64.toNat_mul, r1, hrow, Nat.mul_comm]; rw [Nat.mul_comm] at hhb; omega
  have hgl := h.grid.le
  -- the place of the last rows
  have i1 : len x - rd x (s + 1) * (2 * (rd x s + 2)) = g + (t.grid.length - t.rows.toNat * (2 * t.cols.toNat + 4)).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), z1, UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  have kn : (t.grid.length - t.rows.toNat * (2 * t.cols.toNat + 4)).toUInt64.toNat = t.grid.length - t.rows.toNat * (2 * t.cols.toNat + 4) := by simp [Nat.toUInt64]; omega
  have g1 := h.grid.skip _ (by rw [kn]; omega)
  rw [← i1, kn] at g1
  rw [Nat.mul_comm] at hrow
  have g2 := g1.skip (hgt (rd x s) (wide (len' x) x a (argEnd (len' x) x a) 0 + 1) * (2 * (rd x s + 2))) (by rw [h1, List.length_drop]; omega)
  rw [h1, List.drop_drop] at g2
  have row := fun o => row_typing (rd x s) 3 .typed o h.line (by omega) f2 rfl (by omega)
  have vl : t.view.length = t.rows.toNat * (2 * t.cols.toNat + 4) := by unfold St.view; simp only [List.length_append, List.length_drop]; omega
  have T : Seg x (argEnd (len' x) x a + 1) g (0 :: (size4 t.text.length ++ t.text)) := by
    have z := h.tail.cons.2.2.1; rw [show d - 1 + 1 = argEnd (len' x) x a + 1 by rw [h.dd]; simp, hs, List.nil_append, ← List.cons_append] at z
    exact z.front h.grid
  unfold show1; simp only []
  simp only [cells]; rw [ask_eq _ _ _ _ (by omega), copy_all g2, row, top_eq h, keep, copy_all h.line, copy_all T, copy_all g1, z1, f3, h.used]
  simp only [output, vl]
  simp [St.view, put, St.bytes, rowsBytes, Line.bar, Line.cells, hs]; rfl
end Step
