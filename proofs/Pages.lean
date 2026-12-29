-- SPDX-License-Identifier: GPL-2.0-only
import Runs
/-! # Ctrl-F and Ctrl-B: the pages of the last output, by the program and by the specification -/
namespace Step
/-- the text ends where a line ends -/
def Whole (a : Text) : Prop := a = [] ∨ ∃ u, a = u ++ [10]
theorem lines_join {a : Text} (h : Whole a) (b : Text) : outputLines [] (a ++ b) = outputLines [] a ++ outputLines [] b := by
  rcases h with rfl | ⟨u, rfl⟩
  · rfl
  · have : ∀ (u l : Text), outputLines l (u ++ 10 :: b) = outputLines l (u ++ [10]) ++ outputLines [] b := by
      intro u; induction u with
      | nil => intro l; simp [outputLines]
      | cons c u ih => intro l; rw [List.cons_append, List.cons_append, outputLines, outputLines]; split <;> rw [ih]; rfl
    rw [List.append_assoc]; exact this u []
theorem lines_none {b : Text} (h : outputLines [] b = []) : b = [] := by have := (sizes_eq b).1; rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm
theorem seg_tail {x i j e l b} (h : Seg x i e l) (h' : Seg x j e b) (q : b.length ≤ l.length) : ∃ a, l = a ++ b ∧ a.length = l.length - b.length := by
  have h1 := h.le; have h2 := h'.le
  refine ⟨l.take (l.length - b.length), ?_, by simp⟩
  have e1 := h.2.1; have e2 := h'.2.1
  have : l.drop (l.length - b.length) = b := by
    have z := congrArg (List.drop (l.length - b.length)) e1
    rw [List.drop_append_of_le_length (by omega), List.drop_drop, show i.toNat + (l.length - b.length) = j.toNat by omega, e2] at z
    exact (List.append_cancel_right z).symm
  rw [← this]; simp only [List.length_drop]; rw [show l.length - (l.length - (l.length - b.length)) = l.length - b.length by omega, List.take_append_drop]
/-- the first line of an output, as `output_step`, and the bytes `u` that it has -/
theorem output_split {x i e l} (h : Seg x i e l) (hl : l ≠ []) :
    ∃ a b q u, outputLines [] l = .output a q :: outputLines [] b ∧ b.length < l.length ∧ Seg x i (lineEnd (len' x) x i e) a ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e b ∧
      (lineEnd (len' x) x i e < e ↔ q = true) ∧ l.length = a.length + q.toNat + b.length ∧ l = u ++ b ∧ u ≠ [] ∧ (b ≠ [] → Whole u) := by
  obtain ⟨a, b, q, h1, h2, h3, h4, h5, h6⟩ := output_step h hl
  obtain ⟨u, u1, u2⟩ := seg_tail h h4 (by omega)
  refine ⟨a, b, q, u, h1, h2, h3, h4, h5, h6, u1, fun z => by rw [z] at u2; simp at u2; omega, fun hb => ?_⟩
  rcases lineCases l with y | ⟨v, w, y, y2⟩
  · rw [outputLines_last l y [] (by simpa using hl)] at h1; exact absurd (lines_none (List.cons.inj h1).2.symm) hb
  · rw [y, outputLines_nl v w y2] at h1; obtain ⟨z1, z2⟩ := List.cons.inj h1
    obtain ⟨z3, z4⟩ := Line.output.inj z1; subst z4
    have wl : w.length = b.length := by rw [← (sizes_eq w).1, ← (sizes_eq b).1, z2]
    have : u ++ b = (v ++ [10]) ++ w := by rw [← u1, y]; simp
    exact .inr ⟨v, (List.append_inj' this wl.symm).1⟩
theorem line_hgt (s : Screen) (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) {x i j a} {q : Bool} (h : Seg x i j a) (ha : a.length < 1000000) :
    (hgt c (wide (len' x) x i j 0 + (if q = true then 0 else 1))).toNat = (Line.rows s (.output a q)).length := by
  have hz : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨w1, w2, _⟩ := wide_eq a (len' x) x i _ 0 h h.fuel (by simp; omega)
  rw [hz] at w1 w2; simp only [Nat.zero_add] at w1
  have hcells : (Line.output a q).cells = draw 0 a ++ if (if q = true then 0 else 37 : UInt64) = 0 then [] else [⟨(if q = true then 0 else 37 : UInt64).toUInt8, true⟩] := by cases q <;> simp [Line.cells] <;> rfl
  have hlen : (wide (len' x) x i j 0 + (if q = true then 0 else 1)).toNat = (Line.output a q).cells.length := by
    rw [add_nat _ _ (by rw [w1]; cases q <;> simp <;> omega), w1, hcells]; cases q <;> simp
  have hh := hgt_eq c _ (by omega) .output (Line.output a q).cells hlen (by rw [← hlen, add_nat _ _ (by rw [w1]; cases q <;> simp <;> omega), w1]; cases q <;> simp <;> omega)
  rw [hh, Line.rows, hs]; rfl
/-- **where a page ends**: behind the lines that have room, or behind one line that has none -/
theorem stop_eq (s : Screen) (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) (l : Text) : ∀ (k : Nat) (x : List UInt8) (i e n f : UInt64), Seg x i e l → l.length ≤ k → l.length < 1000000 → (f = 0 ∨ f = 1) →
    ∃ a b, l = a ++ b ∧ Seg x (stop k x c i e n f) e b ∧ (b ≠ [] → Whole a) ∧ outputLines [] b = (outputLines [] l).drop (if f = 0 then max 1 (fitting s n.toNat (outputLines [] l)) else fitting s n.toNat (outputLines [] l)) ∧ (f = 0 → l ≠ [] → a ≠ []) := by
  induction l using byLines with
  | nil => intro k x i e n f h _ _ _; refine ⟨[], [], rfl, ?_, fun z => absurd rfl z, by simp [outputLines], fun _ z => absurd rfl z⟩
           cases k <;> simp [stop, h.nil, h]
  | more l hl ih =>
    intro k x i e n f h hk hm hf
    cases k with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ k =>
      obtain ⟨a, b, q, u, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := output_split h hl
      have hq : (lineEnd (len' x) x i e < e) = (q = true) := propext h5
      have hh := line_hgt s c hs h0 (q := q) h3 (by omega)
      rw [stop, if_pos (h.pos hl)]; simp only [hq]; rw [h1, fitting, ← hh]; simp only [UInt64.le_iff_toNat_le]
      generalize hgt c (wide (len' x) x i (lineEnd (len' x) x i e) 0 + (if q = true then 0 else 1)) = H at *
      by_cases y : H.toNat ≤ n.toNat
      · obtain ⟨a2, b2, i1, i2, i3, i4, i5⟩ := ih b h2 k x _ e (n - H) 1 h4 (by omega) (by omega) (.inr rfl)
        rw [if_pos y, if_pos y]
        refine ⟨u ++ a2, b2, by rw [h7, i1, List.append_assoc], i2, fun z => ?_, ?_, fun _ _ => by simp [h8]⟩
        · rcases i3 z with rfl | ⟨w, rfl⟩
          · rw [List.append_nil]; exact h9 (by rw [i1]; simpa using z)
          · exact .inr ⟨u ++ w, by simp⟩
        · rw [i4, if_neg (by decide), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 y)]
          have : ∀ m, (if f = 0 then max 1 (m + 1) else m + 1) = m + 1 := fun m => by split; omega; rfl
          rw [this, List.drop_succ_cons]
      · rw [if_neg y, if_neg y]
        rcases hf with rfl | rfl
        · rw [if_pos (by decide), if_pos rfl]; exact ⟨u, b, h7, h4, h9, by simp, fun _ _ => h8⟩
        · rw [if_neg (by decide), if_neg (by decide)]; exact ⟨[], l, rfl, h, fun _ => .inl rfl, by rw [h1]; rfl, fun z => absurd z (by decide)⟩

/-! ## The pages -/
theorem pages_next (s : Screen) (n : Nat) (j : Nat) : ∀ (ls r : List Line), (pages s n ls)[j]? = some r → r ≠ [] ∧ (pages s n ls)[j + 1]? = (if r.drop (max 1 (fitting s n r)) = [] then none else some (r.drop (max 1 (fitting s n r)))) := by
  have first : ∀ ls : List Line, (pages s n ls)[0]? = if ls = [] then none else some ls := fun ls => by rw [pages]; split <;> simp_all
  induction j with
  | zero => intro ls r h; rw [first] at h; split at h
            · cases h
            · rename_i q; cases h; refine ⟨q, ?_⟩; rw [pages, dif_neg q, List.getElem?_cons_succ, first]
  | succ j ih => intro ls r h; rw [pages] at h ⊢; split at h
                 · simp at h
                 · rename_i q; rw [dif_neg q]; rw [List.getElem?_cons_succ] at h ⊢; exact ih _ r h
/-- page `j` of the output `out` begins behind `a`; from there on it is `b` -/
structure Top (s : Screen) (n : Nat) (out : Text) (j : Nat) (a b : Text) : Prop where
  cut : out = a ++ b
  whole : Whole a
  page : (pages s n (outputLines [] out))[j]? = some (outputLines [] b)
theorem Top.some {out : Text} (T : Top s n out j a b) : b ≠ [] := fun q => (pages_next s n j _ _ T.page).1 (by rw [q]; rfl)
theorem top_zero (s : Screen) (n : Nat) (out : Text) (h : out ≠ []) : Top s n out 0 [] out := ⟨rfl, .inl rfl, by rw [pages, dif_neg fun q => h (lines_none q)]; rfl⟩
theorem Top.same {out : Text} (T : Top s n out j a b) (T' : Top s n out j a' b') : a = a' ∧ b = b' := by
  have q := T.page.symm.trans T'.page; have q := Option.some.inj q
  have l : b.length = b'.length := by rw [← (sizes_eq b).1, ← (sizes_eq b').1, q]
  exact List.append_inj' (T.cut.symm.trans T'.cut) l
/-- the next page: where `stop` says, if there is one -/
theorem Top.next {s : Screen} {n : UInt64} {out a b : Text} {j : Nat} (T : Top s n.toNat out j a b) (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) {x i e} (h : Seg x i e b) (hm : b.length < 1000000) :
    ∃ a2 b2, a2 ≠ [] ∧ b = a2 ++ b2 ∧ Seg x (stop (len' x) x c i e n 0) e b2 ∧ (b2 ≠ [] → Top s n.toNat out (j + 1) (a ++ a2) b2) ∧ (b2 = [] → (pages s n.toNat (outputLines [] out)).length = j + 1) := by
  obtain ⟨a2, b2, i1, i2, i3, i4, i5⟩ := stop_eq s c hs h0 b (len' x) x i e n 0 h h.fuel hm (.inl rfl)
  rw [if_pos rfl] at i4
  have P := (pages_next s n.toNat j _ _ T.page).2
  rw [← i4] at P
  refine ⟨a2, b2, i5 rfl T.some, i1, i2, fun z => ⟨by rw [T.cut, i1, List.append_assoc], ?_, by rw [P, if_neg fun q => z (lines_none q)]⟩, fun z => ?_⟩
  · rcases i3 z with rfl | ⟨w, rfl⟩
    · rw [List.append_nil]; exact T.whole
    · exact .inr ⟨a ++ w, by simp⟩
  · rw [z, if_pos (by simp [outputLines])] at P
    have p1 := List.getElem?_eq_none_iff.1 P
    obtain ⟨p2, _⟩ := List.getElem?_eq_some_iff.1 T.page; omega
theorem Top.before {s : Screen} {n : UInt64} {out : Text} (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) (hm : out.length < 1000000) (d : Nat) : ∀ {j a b A B}, Top s n.toNat out j a b → Top s n.toNat out (j + d + 1) A B → a.length < A.length := by
  have step : ∀ {j a b}, Top s n.toNat out j a b → (pages s n.toNat (outputLines [] out)).length ≠ j + 1 → ∃ a2 b2, a2 ≠ [] ∧ Top s n.toNat out (j + 1) (a ++ a2) b2 := fun {j a b} T l => by
    have hb : b.length < 1000000 := by have := congrArg List.length T.cut; simp at this; omega
    obtain ⟨a2, b2, h1, _, _, h4, h5⟩ := T.next c hs h0 (Seg.all b (by omega)) hb
    exact ⟨a2, b2, h1, h4 fun q => l (h5 q)⟩
  induction d with
  | zero => intro j a b A B T T'
            obtain ⟨p, _⟩ := List.getElem?_eq_some_iff.1 T'.page
            obtain ⟨a2, b2, h1, h2⟩ := step T (by omega)
            rw [← (h2.same T').1, List.length_append]; have := List.length_pos_iff.2 h1; omega
  | succ d ih => intro j a b A B T T'
                 obtain ⟨p, _⟩ := List.getElem?_eq_some_iff.1 T'.page
                 obtain ⟨a2, b2, h1, h2⟩ := step T (by omega)
                 have := ih h2 (by rw [show j + 1 + d + 1 = j + (d + 1) + 1 by omega]; exact T'); rw [List.length_append] at this; omega
/-- **the page before**: found from the first one on -/
theorem prior_eq {s : Screen} {n : UInt64} {out : Text} (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) (hm : out.length < 1000000) {x i0 e t A B J} (h : Seg x i0 e out) (T' : Top s n.toNat out (J + 1) A B) (ht : t.toNat = i0.toNat + A.length) (k : Nat) :
    ∀ {i j a b}, Top s n.toNat out j a b → j ≤ J → i.toNat = i0.toNat + a.length → b.length ≤ k → ∃ a b, Top s n.toNat out J a b ∧ (prior k x c i t e n).toNat = i0.toNat + a.length := by
  induction k with
  | zero => intro i j a b T _ _ q; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) T.some
  | succ k ih =>
    intro i j a b T hj hi hk
    have ln := congrArg List.length T.cut; rw [List.length_append] at ln
    have hle := h.le
    have hb : Seg x i e b := by
      have := h.skip (UInt64.ofNat a.length) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), T.cut, List.drop_left] at this
      rw [show i = i0 + UInt64.ofNat a.length from UInt64.toNat_inj.1 (by rw [hi, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := a.length) (by omega)]; omega)]; exact this
    obtain ⟨a2, b2, h1, h2, h3, h4, h5⟩ := T.next c hs h0 hb (by omega)
    obtain ⟨p, _⟩ := List.getElem?_eq_some_iff.1 T'.page
    have T2 := h4 fun q => by have := h5 q; omega
    have l3 := h3.le; have l4 := hb.le; have l5 := congrArg List.length h2; rw [List.length_append] at l5
    have l1 := List.length_pos_iff.2 h1
    rw [prior]
    by_cases q : j = J
    · subst q
      rw [if_neg (by rw [lt64, ht, ← (T2.same T').1, List.length_append]; omega)]; exact ⟨a, b, T, hi⟩
    · obtain ⟨d, hd⟩ : ∃ d, J + 1 = (j + 1) + d + 1 := ⟨J - j - 1, by omega⟩
      have := T2.before c hs h0 hm d (hd ▸ T')
      rw [if_pos (by rw [lt64, ht]; rw [List.length_append] at this; omega)]
      exact ih T2 (by omega) (by rw [List.length_append]; omega) (by omega)

/-! ## The key -/
/-- what the state keeps for the pages: nothing, or where the page shown last begins, and the output -/
structure Held (s : Screen) (p : Paper) (t : St) : Prop where
  few : p.output.length ≤ 900000
  text : t.text = [] ∧ p.output = [] ∨ (∃ a b, t.text = size4 a.length ++ p.output ∧ (p.output ≠ [] → Top s p.rows p.output p.page a b)) ∧ t.used.toNat = p.rows
/-- the lines of a page, from where it begins -/
theorem sheet_eq {s : Screen} {p : Paper} {j : Nat} {a b : Text} (T : Top s p.rows p.output j a b) (h0 : j = 0 ↔ a = []) :
    p.sheet s j = (if a = [] then [] else [.before (outputLines [] a).length a.length]) ++ fit s p.rows (outputLines [] b) := by
  have e : outputLines [] p.output = outputLines [] a ++ outputLines [] b := by rw [← lines_join T.whole, ← T.cut]
  unfold Paper.sheet Paper.pages; dsimp only
  rw [List.getD_eq_getElem?_getD, T.page, Option.getD_some, e, List.length_append, Nat.add_sub_cancel, List.take_left, (sizes_eq a).1]
  by_cases q : a = []
  · rw [if_pos (h0.2 q), if_pos q]
  · rw [if_neg fun z => q (h0.1 z), if_neg q]
variable {x ev : List UInt8} {t : St} {s a d b g : UInt64}
/-- a page is written: it begins at `q` -/
theorem page_eq (f : Fit t) (h : Here x ev t s a d b g) (hs : t.said = []) (sc : Screen) (hc : sc.cols = t.cols.toNat) {p : Paper} (few : p.output.length ≤ 900000) (hn : (rd x (s + 2)).toNat = p.rows) {i q : UInt64} (O : Seg x i g p.output) {j : Nat} {A B : Text}
    (T : Top sc p.rows p.output j A B) (h0 : j = 0 ↔ A = []) (hq : q.toNat = i.toNat + A.length) :
    out (len' x) x (rd x s) q g (rd x (s + 2)) (if q == i then cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b (top x s (rd x (s + 2)) 5 (ask x 4 0 []))))))
      else early x (rd x s) i q (cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b (top x s (rd x (s + 2)) 5 (ask x 4 0 []))))))))
    = output 4 [] { t with phase := 5, text := size4 A.length ++ p.output, grid := t.grid ++ rowsBytes t.cols.toNat (p.sheet sc j) } := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  have ln := congrArg List.length T.cut; rw [List.length_append] at ln
  have hle := O.le
  have ho : 4 + p.output.length = (size4 A.length ++ p.output).length := by simp [size4]; omega
  have sB : Seg x q g B := by
    have := O.skip (UInt64.ofNat A.length) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), T.cut, List.drop_left] at this
    rw [show q = i + UInt64.ofNat A.length from UInt64.toNat_inj.1 (by rw [hq, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := A.length) (by omega)]; omega)]; exact this
  have sA : Seg x i q A := (O.of_eq T.cut).front sB
  have w : cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b (top x s (rd x (s + 2)) 5 (ask x 4 0 [])))))) = output 4 [] { t with phase := 5, text := size4 A.length ++ p.output } := by
    have e1 : (4 + (g - i)).toNat = (size4 A.length ++ p.output).length := by rw [UInt64.toNat_add, O.size]; simp [size4]; omega
    have e2 : (q - i).toNat = A.length := sA.size
    rw [ask_eq _ _ _ _ (by decide), top_eq h, copy_all h.both, p4_eq _ (4 + (g - i)) _ (by rw [e1]; simp [size4]; omega), p4_eq _ _ _ (by rw [e2]; omega), copy_all O, cells_eq h, e1, e2, h.used, hs]
    simp [put, output, St.bytes, hs]
  have more : ∀ r1 r2 : List UInt8, output 4 [] { t with phase := 5, text := size4 A.length ++ p.output, grid := t.grid ++ r1 } ++ r2 = output 4 [] { t with phase := 5, text := size4 A.length ++ p.output, grid := t.grid ++ (r1 ++ r2) } := fun r1 r2 => by simp [output, St.bytes]
  have none' := more []
  simp only [List.append_nil, List.nil_append] at none'
  rw [w, out_eq sc (rd x s) (by rw [hc, f3]) (by omega) f2 B (len' x) x q g _ _ sB sB.fuel (by omega) (by rw [hn]; have := t.used.toNat_lt; rw [h.used] at hn; simp at hn; omega), hn, sheet_eq T h0, rowsBytes_append, f3]
  have qi : (q == i) = decide (A = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← sA.empty_iff]; exact eq_comm
  rw [qi]
  by_cases z : A = []
  · simp only [z, decide_true, if_true, rowsBytes, List.flatMap_nil, List.nil_append] at none' ⊢; rw [none']
  · simp only [z, decide_false, Bool.false_eq_true, if_false]
    rw [early_eq _ _ sA (by omega) f2 (by omega), none', more]; simp [rowsBytes, Line.bar, f3]
/-- **Ctrl-F and Ctrl-B**: the page that the specification says, below all that is there; or nothing -/
theorem turn_eq (f : Fit t) (h : Here x ev t s a d b g) {k : UInt8} (he : ev = [k]) (hk : k = 6 ∨ k = 2) (hs : t.said = []) (sc : Screen) (hc : sc.cols = t.cols.toNat) {p : Paper} (H : Held sc p t) :
    if (if k = 6 then p.page + 1 else p.page - 1) ≠ p.page ∧ (if k = 6 then p.page + 1 else p.page - 1) < (p.pages sc).length then
      ∃ t' : St, key x s a d b g = output 4 [] t' ∧ t' = { t with phase := 5, text := t'.text, grid := t.grid ++ rowsBytes t.cols.toNat (p.sheet sc (if k = 6 then p.page + 1 else p.page - 1)) } ∧
        Held sc { p with page := if k = 6 then p.page + 1 else p.page - 1 } t'
    else key x s a d b g = output 4 [] { t with phase := 5 } := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  subst he
  have hk4 : rd x 4 = k.toUInt64 := h.ev.cons.2.1
  have hu : (rd x (s + 2)).toNat = t.used.toNat := by rw [h.used]; simp
  have k6 : (k.toUInt64 == 6) = decide (k = 6) := by rcases hk with rfl | rfl <;> decide
  have go : key x s a d b g = turn x s a b g k.toUInt64 := by
    unfold key; simp only [hk4]; rcases hk with rfl | rfl <;> rfl
  rw [go]; unfold turn; dsimp only; rw [k6]
  have same : ∀ q : UInt64, (q == q || decide (g ≤ q)) = true := fun q => by simp
  have none' : p.output = [] → (p.pages sc).length = 0 := fun q => by unfold Paper.pages; rw [q, show outputLines [] [] = [] from by simp [outputLines], pages]; rfl
  -- without an output nothing happens
  by_cases o0 : p.output = []
  · have z : ¬ ((if k = 6 then p.page + 1 else p.page - 1) ≠ p.page ∧ (if k = 6 then p.page + 1 else p.page - 1) < (p.pages sc).length) := by rw [none' o0]; omega
    rw [if_neg z]
    have : (size x b).toNat < 5 := by
      rw [h.tsize]; rcases H.text with ⟨q, _⟩ | ⟨⟨a', _, q, _⟩, _⟩
      · rw [q]; decide
      · rw [q, o0]; simp [size4]
    rw [if_pos (c := size x b < 5) (by rw [lt64]; exact this), if_pos (same _)]; exact still_all h
  obtain ⟨⟨A, B, T1, T2⟩, T3⟩ := H.text.resolve_left fun q => o0 q.2
  have T := T2 o0
  have few := H.few
  have ln := congrArg List.length T.cut; rw [List.length_append] at ln
  have b0 := List.length_pos_iff.2 T.some
  have hn : (rd x (s + 2)).toNat = p.rows := by rw [hu, T3]
  have TX := h.text; rw [T1] at TX
  obtain ⟨S1, S2, _⟩ := file_at (f := A) (l := B) (TX.of_eq (by rw [T.cut]; simp))
  rw [show b + 4 + 4 = b + 8 by rw [UInt64.add_assoc]; rfl] at S1 S2
  have O : Seg x (b + 8) g p.output := (Seg.join S1 S2).of_eq T.cut.symm
  have big : ¬ size x b < 5 := by rw [lt64, h.tsize, T1]; simp [size4]; omega
  rw [if_neg big]
  have cu := S1.le; have cv := S2.le
  generalize b + 8 = i at *
  generalize hcur : i + size x (b + 4) = cur at *
  have cols : sc.cols = (rd x s).toNat := by rw [hc, f3]
  have T0 := T; rw [← hn] at T0
  have zero : ∀ {j A B}, Top sc p.rows p.output j A B → (j = 0 ↔ A = []) := fun {j A B} T' => by
    constructor
    · rintro rfl; exact (T'.same (top_zero sc p.rows p.output o0)).1
    · intro z; cases j with
      | zero => rfl
      | succ j => rw [← hn] at T'; have := (top_zero sc _ p.output o0).before (rd x s) cols (by omega) (by omega) j (by rw [show 0 + j + 1 = j + 1 by omega]; exact T'); rw [z] at this; simp at this
  have done' : ∀ {q : UInt64} {j : Nat} {A' B' : Text}, Top sc p.rows p.output j A' B' → j ≠ p.page → q.toNat = i.toNat + A'.length →
      (q == cur || decide (g ≤ q)) = false ∧ ∃ t' : St, out (len' x) x (rd x s) q g (rd x (s + 2)) (if q == i then cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b (top x s (rd x (s + 2)) 5 (ask x 4 0 []))))))
      else early x (rd x s) i q (cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b (top x s (rd x (s + 2)) 5 (ask x 4 0 [])))))))) = output 4 [] t' ∧
        t' = { t with phase := 5, text := t'.text, grid := t.grid ++ rowsBytes t.cols.toNat (p.sheet sc j) } ∧ Held sc { p with page := j } t' := fun {q j A' B'} T' hj hq => by
    have l2 := congrArg List.length T'.cut; rw [List.length_append] at l2
    have b2 := List.length_pos_iff.2 T'.some
    refine ⟨?_, _, page_eq f h hs sc hc few hn O T' (zero T') hq, rfl, few, .inr ⟨⟨A', B', rfl, fun _ => T'⟩, T3⟩⟩
    rw [Bool.or_eq_false_iff]; refine ⟨?_, by rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le]; omega⟩
    rw [beq_eq_false_iff_ne]; intro z; rw [z] at hq
    have T'' := T'; rw [← hn] at T''
    rcases Nat.lt_or_gt_of_ne hj with y | y
    · have := T''.before (rd x s) cols (by omega) (by omega) (p.page - j - 1) (by rw [show j + (p.page - j - 1) + 1 = p.page by omega]; exact T0); omega
    · have := T0.before (rd x s) cols (by omega) (by omega) (j - p.page - 1) (by rw [show p.page + (j - p.page - 1) + 1 = j by omega]; exact T''); omega
  rcases hk with rfl | rfl
  · simp only [decide_true, if_true]
    obtain ⟨a2, b2, n1, n2, n3, n4, n5⟩ := T0.next (rd x s) cols (by omega) S2 (by omega)
    have l3 := n3.le; have l5 := congrArg List.length n2; rw [List.length_append] at l5
    by_cases z : b2 = []
    · rw [if_neg (fun y => by have := n5 z; rw [hn] at this; have := y.2; unfold Paper.pages at this; omega)]
      rw [if_pos (by rw [Bool.or_eq_true]; right; rw [decide_eq_true_eq, UInt64.le_iff_toNat_le]; rw [z] at l3; simp at l3; omega)]; exact still_all h
    · have N := n4 z; rw [hn] at N
      obtain ⟨u1, t', u2, u3, u4⟩ := done' N (by omega) (q := stop (len' x) x (rd x s) cur g (rd x (s + 2)) 0) (by rw [List.length_append]; omega)
      rw [if_pos ⟨by omega, (List.getElem?_eq_some_iff.1 N.page).1⟩, if_neg (by rw [u1]; simp)]; exact ⟨t', u2, u3, u4⟩
  · simp only [show ((2 : UInt8) = 6) = False by decide, decide_false, Bool.false_eq_true, if_false]
    have Z := top_zero sc (rd x (s + 2)).toNat p.output o0
    cases hp : p.page with
    | zero =>
      rw [if_neg (by simp)]
      rw [hp] at T; have A0 := (zero T).1 rfl
      have ci : cur = i := UInt64.toNat_inj.1 (by rw [A0] at cu; simp at cu; omega)
      obtain ⟨a2, b2, _, n2, n3, _, _⟩ := Z.next (rd x s) cols (by omega) O (by omega)
      have n2 := congrArg List.length n2; rw [List.length_append] at n2
      have : prior (len' x) x (rd x s) i cur g (rd x (s + 2)) = cur := by
        have l3 := n3.le; have l4 := O.le; have l5 := O.fuel; have : 0 < p.output.length := List.length_pos_iff.2 o0
        cases hf : len' x with
        | zero => omega
        | succ k => rw [prior, if_neg (by rw [lt64, ci]; omega), ci]
      rw [this, if_pos (same _)]; exact still_all h
    | succ J =>
      rw [hp] at T0 done'
      obtain ⟨a', b', P1, P2⟩ := prior_eq (rd x s) cols (by omega) (by omega) O T0 (t := cur) (by omega) (len' x) (i := i) Z (by omega) (by simp) O.fuel
      rw [hn] at P1
      obtain ⟨u1, t', u2, u3, u4⟩ := done' P1 (by omega) P2
      rw [if_pos ⟨by omega, (List.getElem?_eq_some_iff.1 P1.page).1⟩, if_neg (by rw [u1]; simp)]; exact ⟨t', u2, u3, u4⟩
end Step
