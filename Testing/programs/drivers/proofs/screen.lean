/-! ## What the picture should be. A letter is a byte and the number of its colour. -/
/-- the text in rows of at most `c` letters; `l` is the row so far -/
def wrap (c : Nat) (l : List (UInt8 × UInt8)) : List (UInt8 × UInt8) → List (List (UInt8 × UInt8))
  | [] => [l]
  | b :: t => if b.1 = 10 then l :: wrap c [] t else if l.length = c then l :: wrap c [b] t else wrap c (l ++ [b]) t
/-- the letter in a cell of the screen, which shows the last `r` rows -/
def cell (c r : Nat) (text : List (UInt8 × UInt8)) (cx cy : Nat) : Option (UInt8 × UInt8) :=
  let all := wrap c [] text
  all[all.length - r + cy]?.bind (·[cx]?)
/-- channel `j` (0, 1, 2) of pixel (x, y), cells of `w` x `h`: the letter's colour over the one behind (number 16), in the parts of 255 that the font says -/
def pixel (w h : Nat) (colours font : List UInt8) (c r : Nat) (text : List (UInt8 × UInt8)) (x y j : Nat) : Nat :=
  let colour (k : Nat) := (colours.getD (3 * k + j) 0).toNat
  match cell c r text (x / w) (y / h) with
  | none => colour 16
  | some (b, k) =>
    let a := (font.getD ((b.toNat * h + y % h) * w + x % w) 0).toNat
    (colour 16 * (255 - a) + colour (k.toNat % 16) * a) / 255
/-- the question to the program: lines `y` to `y + n - 1` -/
def ask (c r w h : UInt8) (y n : Nat) (colours font : List UInt8) (text : List (UInt8 × UInt8)) : List UInt8 :=
  c :: r :: w :: h :: .ofNat (y / 256) :: .ofNat y :: .ofNat (n / 256) :: .ofNat n :: (colours ++ (font ++ text.flatMap fun b => [b.1, b.2]))

/-! ## Numbers and loops -/
theorem ad (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem mu (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h
theorem lt' (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
theorem eq' (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj]
theorem rd_nat (x : List UInt8) (p : UInt64) : (rd x p).toNat = (x.getD p.toNat 0).toNat := by rw [rd, UInt8.toNat_toUInt64]
theorem rd_lt (x : List UInt8) (p : UInt64) : (rd x p).toNat < 256 := by rw [rd_nat]; exact UInt8.toNat_lt _
/-- a loop from i up to e that appends something in each round -/
theorem loop (f : Nat → UInt64 → List UInt8 → List UInt8) (g : Nat → List UInt8) (e : UInt64) (h0 : ∀ i o, f 0 i o = o) (h1 : ∀ n i o, i.toNat < e.toNat → f (n + 1) i o = f n (i + 1) (o ++ g i.toNat))
    (h2 : ∀ n i o, ¬ i.toNat < e.toNat → f (n + 1) i o = o) (n : Nat) : ∀ i o, e.toNat ≤ i.toNat + n → f n i o = o ++ (List.range (e.toNat - i.toNat)).flatMap fun j => g (i.toNat + j) := by
  induction n with
  | zero => intro i o h; rw [h0, show e.toNat - i.toNat = 0 by omega]; simp
  | succ n ih =>
    intro i o h
    by_cases k : i.toNat < e.toNat
    · have := e.toNat_lt
      have e1 : (i + 1).toNat = i.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
      rw [h1 n i o k, ih _ _ (by omega), e1, show e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
      simp only [Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
    · rw [h2 n i o k, show e.toNat - i.toNat = 0 by omega]; simp
/-- blocks of the same length, one after another -/
theorem blocks (w : Nat) (f : Nat → List UInt8) (n : Nat) (hf : ∀ k, (f k).length = w) : ((List.range n).flatMap f).length = n * w ∧
    ∀ k j, k < n → j < w → ((List.range n).flatMap f).getD (k * w + j) 0 = (f k).getD j 0 := by
  induction n with
  | zero => exact ⟨by simp, fun k j h => by omega⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, hf, Nat.succ_mul], fun k j hk hj => ?_⟩
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases h : k < n
    · have : (k + 1) * w ≤ n * w := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      rw [List.getElem?_append_left (by rw [ih.1]; omega)]; exact ih.2 k j h hj
    · have : k = n := by omega
      subst this; rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]

/-! ## The program -/
section
variable (c r w h : UInt8) (y0 n0 : Nat) (colours font : List UInt8) (text : List (UInt8 × UInt8)) (hy : y0 < 65536) (hn : n0 < 65536) (hc : colours.length = 51) (hf : font.length = 256 * w.toNat * h.toNat)
  (c0 : 0 < c.toNat) (w0 : 0 < w.toNat) (h0 : 0 < h.toNat) (x : List UInt8) (hx : x = ask c r w h y0 n0 colours font text) (hl : x.length < 2 ^ 32)
/-- the text begins here -/
def F (w h : UInt8) : Nat := 59 + 256 * w.toNat * h.toNat
include hx in
theorem head_eq : (rd x 0).toNat = c.toNat ∧ (rd x 1).toNat = r.toNat ∧ (rd x 2).toNat = w.toNat ∧ (rd x 3).toNat = h.toNat ∧ (rd x 4).toNat = y0 / 256 % 256 ∧ (rd x 5).toNat = y0 % 256 ∧ (rd x 6).toNat = n0 / 256 % 256 ∧ (rd x 7).toNat = n0 % 256 := by
  subst hx; simp [rd_nat, ask]
include hx hc in
theorem colour_eq (i : Nat) (hi : i < 51) : x.getD (8 + i) 0 = colours.getD i 0 := by
  subst hx; simp only [ask, List.getD_eq_getElem?_getD]
  rw [show 8 + i = i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_left (by omega)]
include hx hc in
theorem font_eq (i : Nat) (hi : i < font.length) : x.getD (59 + i) 0 = font.getD i 0 := by
  subst hx; simp only [ask, List.getD_eq_getElem?_getD]
  rw [show 59 + i = (51 + i) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left, List.getElem?_append_left hi]
theorem pairs_get (t : List (UInt8 × UInt8)) : ∀ i (hi : i < t.length), (t.flatMap fun b => [b.1, b.2]).getD (2 * i) 0 = t[i].1 ∧ (t.flatMap fun b => [b.1, b.2]).getD (2 * i + 1) 0 = t[i].2 := by
  induction t with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi; cases i with
    | zero => simp
    | succ i => have := ih i (by simpa using hi); rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; simpa using this
theorem pairs_len (t : List (UInt8 × UInt8)) : (t.flatMap fun b => [b.1, b.2]).length = 2 * t.length := by induction t with | nil => rfl | cons b t ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
include hx hc hf in
theorem text_eq : x.length = F w h + 2 * text.length ∧ ∀ i (hi : i < text.length), x.getD (F w h + 2 * i) 0 = text[i].1 ∧ x.getD (F w h + 2 * i + 1) 0 = text[i].2 := by
  subst hx; refine ⟨by simp only [ask, F, List.length_cons, List.length_append, hc, hf, pairs_len]; omega, fun i hi => ?_⟩
  have := pairs_get text i hi
  have key : ∀ j, (ask c r w h y0 n0 colours font text).getD (F w h + j) 0 = (text.flatMap fun b => [b.1, b.2]).getD j 0 := by
    intro j; simp only [ask, F, List.getD_eq_getElem?_getD]
    rw [show 59 + 256 * w.toNat * h.toNat + j = (51 + (font.length + j)) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [Nat.add_assoc, key, key]; exact this

/-! ### The rows -/
def piece (text : List (UInt8 × UInt8)) (a b : Nat) : List (UInt8 × UInt8) := (text.drop a).take (b - a)
theorem piece_snoc (x : List (UInt8 × UInt8)) (a i : Nat) (h : a ≤ i) (hi : i < x.length) : piece x a (i + 1) = piece x a i ++ [x[i]] := by
  unfold piece; rw [show i + 1 - a = (i - a) + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]; simp [show a + (i - a) = i by omega]
theorem piece_len (x : List (UInt8 × UInt8)) (a i : Nat) (hi : i ≤ x.length) : (piece x a i).length = i - a := by simp [piece]; omega
/-- a word of the program's list as a row: place * 256 + length -/
def row (F : Nat) (text : List (UInt8 × UInt8)) (a : UInt64) : List (UInt8 × UInt8) := piece text ((a.toNat / 256 - F) / 2) ((a.toNat / 256 - F) / 2 + a.toNat % 256)
def Fits (F : Nat) (text : List (UInt8 × UInt8)) (a : UInt64) : Prop := ∃ i l, a.toNat = (F + 2 * i) * 256 + l ∧ l < 256 ∧ i + l ≤ text.length
include hx hc hf hl in
theorem rows_eq (cc : UInt64) (hcc : cc.toNat = c.toNat) (c0 : 0 < c.toNat) (n : Nat) : ∀ (s l : UInt64) (i : Nat) (b : Buf), s.toNat = F w h + 2 * i → l.toNat ≤ c.toNat → i + l.toNat ≤ text.length → text.length ≤ i + l.toNat + n → (∀ a ∈ b, Fits (F w h) text a) →
    (rows n x cc s l b).map (row (F w h) text) = b.map (row (F w h) text) ++ wrap c.toNat (piece text i (i + l.toNat)) (text.drop (i + l.toNat)) ∧ ∀ a ∈ rows n x cc s l b, Fits (F w h) text a := by
  obtain ⟨xl, tx⟩ := text_eq c r w h y0 n0 colours font text hc hf x hx
  have c8 := c.toNat_lt
  have push : ∀ (s l : UInt64) (i : Nat) (b : Buf), s.toNat = F w h + 2 * i → l.toNat ≤ c.toNat → i + l.toNat ≤ text.length → (∀ a ∈ b, Fits (F w h) text a) →
      (bpush b (s * 256 + l)).map (row (F w h) text) = b.map (row (F w h) text) ++ [piece text i (i + l.toNat)] ∧ ∀ a ∈ bpush b (s * 256 + l), Fits (F w h) text a := by
    intro s l i b hs h1 h2 h3
    have e : (s * 256 + l).toNat = (F w h + 2 * i) * 256 + l.toNat := by rw [ad _ _ (by rw [mu _ _ (by simp; omega)]; simp; omega), mu _ _ (by simp; omega), hs]; rfl
    refine ⟨?_, fun a ha => ?_⟩
    · rw [bpush, List.map_append, List.map_singleton, row, e, show ((F w h + 2 * i) * 256 + l.toNat) / 256 = F w h + 2 * i by omega, show ((F w h + 2 * i) * 256 + l.toNat) % 256 = l.toNat by omega, show (F w h + 2 * i - F w h) / 2 = i by omega]
    · rw [bpush, List.mem_append, List.mem_singleton] at ha; rcases ha with ha | rfl
      · exact h3 a ha
      · exact ⟨i, l.toNat, e, by omega, h2⟩
  induction n with
  | zero => intro s l i b hs h1 h2 h3 h4; rw [rows, List.drop_eq_nil_of_le (by omega), wrap]; exact push s l i b hs h1 h2 h4
  | succ n ih =>
    intro s l i b hs h1 h2 h3 h4
    have p := push s l i b hs h1 h2 h4
    have e2 : (2 * l).toNat = 2 * l.toNat := by rw [mu _ _ (by simp; omega)]; rfl
    have e : (s + 2 * l).toNat = F w h + 2 * (i + l.toNat) := by rw [ad _ _ (by rw [e2]; omega), e2, hs]; omega
    rw [rows]
    by_cases hi : i + l.toNat < text.length
    · rw [if_pos ((lt_len x _ (by omega)).2 (by omega)), List.drop_eq_getElem_cons hi, wrap, piece_len _ _ _ h2, show i + l.toNat - i = l.toNat by omega]
      have g : (rd x (s + 2 * l) == 10) = decide (text[i + l.toNat].1 = 10) := by
        rw [eq', rd_nat, e, (tx _ hi).1]; exact decide_eq_decide.2 (by rw [← UInt8.toNat_inj]; rfl)
      rw [g]
      by_cases hb : text[i + l.toNat].1 = 10
      · rw [if_pos (by simpa using hb), if_pos hb]
        have := ih (s + 2 * l + 2) 0 (i + l.toNat + 1) _ (by rw [ad _ _ (by rw [e]; simp; omega), e]; simp; omega) (by simp) (by simp; omega) (by simp; omega) p.2
        rw [p.1, List.append_assoc] at this
        rw [show piece text (i + l.toNat + 1) (i + l.toNat + 1 + (0 : UInt64).toNat) = [] by simp [piece]] at this; exact this
      · rw [if_neg (by simpa using hb), if_neg hb, eq', hcc]
        by_cases hq : l.toNat = c.toNat
        · rw [if_pos (by simpa using hq), if_pos hq]
          have := ih (s + 2 * l) 1 (i + l.toNat) _ e (by simp; omega) (by simp; omega) (by simp; omega) p.2
          rw [p.1, List.append_assoc, show (1 : UInt64).toNat = 1 from rfl, piece_snoc text _ _ (Nat.le_refl _) hi, show piece text (i + l.toNat) (i + l.toNat) = [] by simp [piece]] at this; exact this
        · rw [if_neg (by simpa using hq), if_neg hq]
          have e1 : (l + 1).toNat = l.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
          have := ih s (l + 1) i b hs (by omega) (by omega) (by omega) h4
          rw [e1, ← Nat.add_assoc, piece_snoc text _ _ (by omega) hi] at this; exact this
    · rw [if_neg (fun q => hi (by have := (lt_len x _ (by omega)).1 q; omega)), List.drop_eq_nil_of_le (by omega), wrap]; exact p

/-! ### The colours -/
/-- `a` parts of 255 of colour `k` over the one behind -/
def shade (colours : List UInt8) (k a j : Nat) : Nat := ((colours.getD (3 * 16 + j) 0).toNat * (255 - a) + (colours.getD (3 * k + j) 0).toNat * a) / 255
def px (colours : List UInt8) (k a : Nat) : List UInt8 := [.ofNat (shade colours k a 0), .ofNat (shade colours k a 1), .ofNat (shade colours k a 2), 0]
theorem shade_lt (colours : List UInt8) (k a j : Nat) (ha : a < 256) : shade colours k a j < 256 := by
  have b1 := (colours.getD (3 * 16 + j) 0).toNat_lt; have b2 := (colours.getD (3 * k + j) 0).toNat_lt
  have m1 : (colours.getD (3 * 16 + j) 0).toNat * (255 - a) ≤ 255 * (255 - a) := Nat.mul_le_mul_right _ (by omega)
  have m2 : (colours.getD (3 * k + j) 0).toNat * a ≤ 255 * a := Nat.mul_le_mul_right _ (by omega)
  unfold shade; omega
include hx hc in
theorem mx_eq (k a j : UInt64) (hk : k.toNat < 16) (ha : a.toNat < 256) (hj : j.toNat < 3) : (mx x k a j).toNat = shade colours k.toNat a.toNat j.toNat := by
  have r1 : (rd x (56 + j)).toNat = (colours.getD (3 * 16 + j.toNat) 0).toNat := by
    rw [rd_nat, ad _ _ (by simp; omega), show (56 : UInt64).toNat + j.toNat = 8 + (3 * 16 + j.toNat) by simp; omega, colour_eq c r w h y0 n0 colours font text hc x hx _ (by omega)]
  have r2 : (rd x (8 + k * 3 + j)).toNat = (colours.getD (3 * k.toNat + j.toNat) 0).toNat := by
    have e3 : (k * 3).toNat = k.toNat * 3 := by rw [mu _ _ (by simp; omega)]; rfl
    have e4 : (8 + k * 3).toNat = 8 + k.toNat * 3 := by rw [ad _ _ (by rw [e3]; simp; omega), e3]; rfl
    rw [rd_nat, ad _ _ (by rw [e4]; omega), e4, show 8 + k.toNat * 3 + j.toNat = 8 + (3 * k.toNat + j.toNat) by omega, colour_eq c r w h y0 n0 colours font text hc x hx _ (by omega)]
  have b1 := (colours.getD (3 * 16 + j.toNat) 0).toNat_lt; have b2 := (colours.getD (3 * k.toNat + j.toNat) 0).toNat_lt
  have m1 : (colours.getD (3 * 16 + j.toNat) 0).toNat * (255 - a.toNat) ≤ 255 * (255 - a.toNat) := Nat.mul_le_mul_right _ (by omega)
  have m2 : (colours.getD (3 * k.toNat + j.toNat) 0).toNat * a.toNat ≤ 255 * a.toNat := Nat.mul_le_mul_right _ (by omega)
  have s1 : (255 - a).toNat = 255 - a.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
  have p1 : (rd x (56 + j) * (255 - a)).toNat = (colours.getD (3 * 16 + j.toNat) 0).toNat * (255 - a.toNat) := by rw [mu _ _ (by rw [r1, s1]; omega), r1, s1]
  have p2 : (rd x (8 + k * 3 + j) * a).toNat = (colours.getD (3 * k.toNat + j.toNat) 0).toNat * a.toNat := by rw [mu _ _ (by rw [r2]; omega), r2]
  have p3 : (rd x (56 + j) * (255 - a) + rd x (8 + k * 3 + j) * a).toNat = (colours.getD (3 * 16 + j.toNat) 0).toNat * (255 - a.toNat) + (colours.getD (3 * k.toNat + j.toNat) 0).toNat * a.toNat := by rw [ad _ _ (by rw [p1, p2]; omega), p1, p2]
  rw [mx, UInt64.toNat_shiftRight, mu _ _ (by rw [p3]; simp only [UInt64.reduceToNat]; omega), p3, shade]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega
def Mixed (colours : List UInt8) (i : Nat) (u : UInt64) : Prop := ∀ o x, dot x o u = o ++ px colours (i / 256) (i % 256)
include hx hc in
theorem mix_eq (n : Nat) : ∀ (i : UInt64) (t : Buf), i.toNat + n = 4096 → t.length = i.toNat → (∀ k (h : k < t.length), Mixed colours k t[k]) →
    (mix n x i t).length = 4096 ∧ ∀ k (h : k < (mix n x i t).length), Mixed colours k (mix n x i t)[k] := by
  induction n with
  | zero => intro i t h1 h2 h3; rw [mix]; exact ⟨by omega, h3⟩
  | succ n ih =>
    intro i t h1 h2 h3
    rw [mix]
    have e1 : (i + 1).toNat = i.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
    refine ih _ _ (by omega) (by rw [bpush, List.length_append, h2, e1]; rfl) fun k hk => ?_
    simp only [bpush, List.length_append, List.length_singleton] at hk
    by_cases q : k < t.length
    · simp only [bpush, List.getElem_append_left q]; exact h3 k q
    · have : k = t.length := by omega
      subst this; simp only [bpush, List.getElem_concat_length]
      have k1 : (i >>> 8).toNat = i.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have k2 : (i &&& 255).toNat = i.toNat % 256 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod i.toNat 8
      have M := fun j hj => mx_eq c r w h y0 n0 colours font text hc x hx (i >>> 8) (i &&& 255) j (by omega) (by omega) hj
      have m0 := M 0 (by decide); have m1 := M 1 (by decide); have m2 := M 2 (by decide)
      rw [k1, k2] at m0 m1 m2; simp only [UInt64.reduceToNat] at m0 m1 m2
      have l0 := shade_lt colours (i.toNat / 256) (i.toNat % 256) 0 (by omega); have l1 := shade_lt colours (i.toNat / 256) (i.toNat % 256) 1 (by omega); have l2 := shade_lt colours (i.toNat / 256) (i.toNat % 256) 2 (by omega)
      have q1 : (mx x (i >>> 8) (i &&& 255) 1 * 256).toNat = shade colours (i.toNat / 256) (i.toNat % 256) 1 * 256 := by rw [mu _ _ (by rw [m1]; simp; omega), m1]; rfl
      have q2 : (mx x (i >>> 8) (i &&& 255) 2 * 65536).toNat = shade colours (i.toNat / 256) (i.toNat % 256) 2 * 65536 := by rw [mu _ _ (by rw [m2]; simp; omega), m2]; rfl
      have q3 : (mx x (i >>> 8) (i &&& 255) 0 + mx x (i >>> 8) (i &&& 255) 1 * 256).toNat = shade colours (i.toNat / 256) (i.toNat % 256) 0 + shade colours (i.toNat / 256) (i.toNat % 256) 1 * 256 := by rw [ad _ _ (by rw [m0, q1]; omega), m0, q1]
      intro o y
      have q4 : ∀ u : UInt64, u.toNat = shade colours (i.toNat / 256) (i.toNat % 256) 0 + shade colours (i.toNat / 256) (i.toNat % 256) 1 * 256 + shade colours (i.toNat / 256) (i.toNat % 256) 2 * 65536 → dot y o u = o ++ px colours (i.toNat / 256) (i.toNat % 256) := by
        intro u hu; simp only [dot, put, px, List.append_assoc, List.cons_append, List.nil_append]
        have t0 : u.toUInt8 = .ofNat (shade colours (i.toNat / 256) (i.toNat % 256) 0) := by apply UInt8.toNat_inj.1; simp [hu]; omega
        have t1 : (u >>> 8).toUInt8 = .ofNat (shade colours (i.toNat / 256) (i.toNat % 256) 1) := by apply UInt8.toNat_inj.1; simp [hu, Nat.shiftRight_eq_div_pow]; omega
        have t2 : (u >>> 16).toUInt8 = .ofNat (shade colours (i.toNat / 256) (i.toNat % 256) 2) := by apply UInt8.toNat_inj.1; simp [hu, Nat.shiftRight_eq_div_pow]; omega
        rw [t0, t1, t2]; rfl
      rw [h2]; exact q4 _ (by rw [ad _ _ (by rw [q3, q2]; omega), q3, q2])

/-! ### The lines -/
variable (t : Buf) (tl : t.length = 4096) (tm : ∀ k (h : k < t.length), Mixed colours k t[k])
/-- line `y` of a cell -/
def strip (w h : Nat) (colours font : List UInt8) (b : Option (UInt8 × UInt8)) (y : Nat) : List UInt8 :=
  (List.range w).flatMap fun i => match b with | none => px colours 0 0 | some (b, k) => px colours (k.toNat % 16) (font.getD ((b.toNat * h + y) * w + i) 0).toNat
include tl tm in
theorem dot_eq (y o : List UInt8) (i : UInt64) (hi : i.toNat < 4096) : dot y o (bget t i) = o ++ px colours (i.toNat / 256) (i.toNat % 256) := by
  rw [bget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact tm _ (by omega) o y
include hx hc hf hl tl tm in
theorem one_eq (s l y cx : UInt64) (i : Nat) (hs : s.toNat = F w h + 2 * i) (hb : i + l.toNat ≤ text.length) (hy : y.toNat < h.toNat) (hcx : cx.toNat < 256) (o : List UInt8) :
    one x t s l y cx o = o ++ strip w.toNat h.toNat colours font (piece text i (i + l.toNat))[cx.toNat]? y.toNat := by
  obtain ⟨-, -, e2, e3, -⟩ := head_eq c r w h y0 n0 colours font text x hx
  obtain ⟨xl, tx⟩ := text_eq c r w h y0 n0 colours font text hc hf x hx
  have w8 := w.toNat_lt; have h8 := h.toNat_lt
  rw [one]
  by_cases hq : cx.toNat < l.toNat
  · have g : (piece text i (i + l.toNat))[cx.toNat]? = some text[i + cx.toNat] := by
      simp only [piece]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    obtain ⟨t1, t2⟩ := tx (i + cx.toNat) (by omega)
    generalize text[i + cx.toNat] = p at g t1 t2
    obtain ⟨b, k⟩ := p
    have b8 := b.toNat_lt; have k8 := k.toNat_lt
    have c2 : (2 * cx).toNat = 2 * cx.toNat := by rw [mu _ _ (by simp; omega)]; rfl
    have p1 : (s + 2 * cx).toNat = F w h + 2 * (i + cx.toNat) := by rw [ad _ _ (by rw [c2]; omega), c2, hs]; omega
    have p2 : (s + 2 * cx + 1).toNat = F w h + 2 * (i + cx.toNat) + 1 := by rw [ad _ _ (by rw [p1]; simp; omega), p1]; rfl
    have r1 : (rd x (s + 2 * cx)).toNat = b.toNat := by rw [rd_nat, p1, t1]
    have r2 : (rd x (s + 2 * cx + 1)).toNat = k.toNat := by rw [rd_nat, p2, t2]
    have m1 : b.toNat * h.toNat ≤ 255 * h.toNat := Nat.mul_le_mul_right _ (by omega)
    have m2 : (b.toNat * h.toNat + y.toNat + 1) * w.toNat ≤ 256 * h.toNat * w.toNat := Nat.mul_le_mul_right _ (by omega)
    have m3 : 256 * h.toNat * w.toNat = 256 * w.toNat * h.toNat := by rw [Nat.mul_assoc, Nat.mul_comm h.toNat, Nat.mul_assoc]
    rw [Nat.succ_mul, m3] at m2
    have q1 : (rd x (s + 2 * cx) * rd x 3).toNat = b.toNat * h.toNat := by rw [mu _ _ (by rw [r1, e3]; omega), r1, e3]
    have q2 : (rd x (s + 2 * cx) * rd x 3 + y).toNat = b.toNat * h.toNat + y.toNat := by rw [ad _ _ (by rw [q1]; omega), q1]
    have q3 : ((rd x (s + 2 * cx) * rd x 3 + y) * rd x 2).toNat = (b.toNat * h.toNat + y.toNat) * w.toNat := by rw [mu _ _ (by rw [q2, e2]; unfold F at xl; omega), q2, e2]
    unfold F at xl
    have q4 : (59 + (rd x (s + 2 * cx) * rd x 3 + y) * rd x 2).toNat = 59 + (b.toNat * h.toNat + y.toNat) * w.toNat := by rw [ad _ _ (by rw [q3]; simp; omega), q3]; rfl
    have q5 : (59 + (rd x (s + 2 * cx) * rd x 3 + y) * rd x 2 + rd x 2).toNat = 59 + (b.toNat * h.toNat + y.toNat) * w.toNat + w.toNat := by rw [ad _ _ (by rw [q4, e2]; omega), q4, e2]
    have k1 : (rd x (s + 2 * cx + 1) &&& 15).toNat = k.toNat % 16 := by rw [UInt64.toNat_and, r2]; exact Nat.and_two_pow_sub_one_eq_mod k.toNat 4
    have k2 : ((rd x (s + 2 * cx + 1) &&& 15) * 256).toNat = k.toNat % 16 * 256 := by rw [mu _ _ (by rw [k1]; simp; omega), k1]; rfl
    rw [if_pos ((lt' _ _).2 hq), g]; dsimp only
    generalize 59 + (rd x (s + 2 * cx) * rd x 3 + y) * rd x 2 = q at q4 q5
    generalize (rd x (s + 2 * cx + 1) &&& 15) * 256 = kk at k2
    rw [loop (fun n q' o => ink n x t kk q' (q + rd x 2) o) (fun j => px colours (k.toNat % 16) (x.getD j 0).toNat) (q + rd x 2) (fun _ _ => rfl) ?_ ?_ 256 q o (by rw [q5, q4]; omega)]
    · rw [q5, q4, Nat.add_sub_cancel_left, strip]
      congr 1; rw [List.flatMap_def, List.flatMap_def]; congr 1; refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.1 hj
      rw [Nat.add_assoc, font_eq c r w h y0 n0 colours font text hc x hx _ (by omega)]
    · intro n j o hj
      have b1 := rd_lt x j
      have k3 : (kk + rd x j).toNat = k.toNat % 16 * 256 + (x.getD j.toNat 0).toNat := by rw [ad _ _ (by omega), k2, rd_nat]
      rw [rd_nat] at b1
      simp only [ink]; rw [if_pos ((lt' _ _).2 hj), dot_eq colours t tl tm x o _ (by omega), k3, show (k.toNat % 16 * 256 + (x.getD j.toNat 0).toNat) / 256 = k.toNat % 16 by omega, show (k.toNat % 16 * 256 + (x.getD j.toNat 0).toNat) % 256 = (x.getD j.toNat 0).toNat by omega]
    · intro n j o hj; simp only [ink]; rw [if_neg (fun q => hj ((lt' _ _).1 q))]
  · rw [if_neg (fun q => hq ((lt' _ _).1 q)), List.getElem?_eq_none (by rw [piece_len _ _ _ hb]; omega)]
    rw [loop (fun n q o => bare n x (bget t 0) q o) (fun _ => px colours 0 0) (rd x 2) (fun _ _ => rfl) ?_ ?_ 256 0 o (by rw [e2]; simp; omega), e2]
    · rfl
    · intro n j o hj; simp only [bare]; rw [if_pos ((lt' _ _).2 hj), dot_eq colours t tl tm x o 0 (by decide)]; rfl
    · intro n j o hj; simp only [bare]; rw [if_neg (fun q => hj ((lt' _ _).1 q))]
/-- one line of a row of the text -/
def across (cols w h : Nat) (colours font : List UInt8) (l : List (UInt8 × UInt8)) (y : Nat) : List UInt8 := (List.range cols).flatMap fun cx => strip w h colours font l[cx]? y
include hx hc hf hl tl tm in
theorem line_eq (s l y : UInt64) (i : Nat) (hs : s.toNat = F w h + 2 * i) (hb : i + l.toNat ≤ text.length) (hy : y.toNat < h.toNat) (o : List UInt8) :
    line 256 x t s l y 0 o = o ++ across c.toNat w.toNat h.toNat colours font (piece text i (i + l.toNat)) y.toNat := by
  obtain ⟨e0, -⟩ := head_eq c r w h y0 n0 colours font text x hx
  have c8 := c.toNat_lt
  rw [loop (fun n cx o => line n x t s l y cx o) (fun cx => strip w.toNat h.toNat colours font (piece text i (i + l.toNat))[cx]? y.toNat) (rd x 0) (fun _ _ => rfl) ?_ ?_ 256 0 o (by rw [e0]; simp; omega), e0]
  · simp only [across, UInt64.reduceToNat, Nat.sub_zero, Nat.zero_add]
  · intro n j o hj; simp only [line]; rw [if_pos ((lt' _ _).2 hj), one_eq c r w h y0 n0 colours font text hc hf x hx hl t tl tm s l y j i hs hb hy (by omega) o]
  · intro n j o hj; simp only [line]; rw [if_neg (fun q => hj ((lt' _ _).1 q))]
include hx hc hf hl tl tm h0 in
theorem go_eq (b : Buf) (hb : ∀ a ∈ b, Fits (F w h) text a) (bl : b.length < 2 ^ 32) (top e : UInt64) (ht : top.toNat < 2 ^ 33) (he : e.toNat < 2 ^ 20) (k : UInt64) (o : List UInt8) (hk : e.toNat ≤ k.toNat + 65536) :
    go 65536 x t b k top e o = o ++ (List.range (e.toNat - k.toNat)).flatMap fun j => across c.toNat w.toNat h.toNat colours font (((b.map (row (F w h) text))[top.toNat + (k.toNat + j) / h.toNat]?).getD []) ((k.toNat + j) % h.toNat) := by
  obtain ⟨-, -, -, e3, -⟩ := head_eq c r w h y0 n0 colours font text x hx
  obtain ⟨xl, -⟩ := text_eq c r w h y0 n0 colours font text hc hf x hx
  refine loop (fun n k o => go n x t b k top e o) (fun k => across c.toNat w.toNat h.toNat colours font (((b.map (row (F w h) text))[top.toNat + k / h.toNat]?).getD []) (k % h.toNat)) e (fun _ _ => rfl) ?_ ?_ 65536 k o hk
  · intro n k o hk
    have kd : (k / rd x 3).toNat = k.toNat / h.toNat := by rw [UInt64.toNat_div, e3]
    have km : (k % rd x 3).toNat = k.toNat % h.toNat := by rw [UInt64.toNat_mod, e3]
    have kl := Nat.div_le_self k.toNat h.toNat; have kr := Nat.mod_lt k.toNat h0
    have e2 : (top + k / rd x 3).toNat = top.toNat + k.toNat / h.toNat := by rw [ad _ _ (by rw [kd]; omega), kd]
    have es : (bsize b).toNat = b.length := by rw [bsize, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    simp only [go]; rw [if_pos ((lt' _ _).2 hk)]; congr 1
    by_cases q : top.toNat + k.toNat / h.toNat < b.length
    · rw [if_pos ((lt' _ _).2 (by omega)), bget, e2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem q]
      obtain ⟨i, l, a1, a2, a3⟩ := hb _ (List.getElem_mem q)
      simp only [Option.getD_some, Option.map_some]
      generalize b[top.toNat + k.toNat / h.toNat] = a at a1
      have d : (a / 256).toNat = F w h + 2 * i := by rw [UInt64.toNat_div, a1]; simp; omega
      have m : (a % 256).toNat = l := by rw [UInt64.toNat_mod, a1]; simp; omega
      have := line_eq c r w h y0 n0 colours font text hc hf x hx hl t tl tm (a / 256) (a % 256) (k % rd x 3) i d (by omega) (by omega) o
      rw [this, km, m, row, a1, show ((F w h + 2 * i) * 256 + l) / 256 = F w h + 2 * i by omega, show ((F w h + 2 * i) * 256 + l) % 256 = l by omega, show (F w h + 2 * i - F w h) / 2 = i by omega]
    · rw [if_neg (fun z => q (by have := (lt' _ _).1 z; omega)), List.getElem?_map, List.getElem?_eq_none (by omega)]
      have base := loop (fun n cx o => line n x t (0 / 256) (0 % 256) (k % rd x 3) cx o) (fun cx => strip w.toNat h.toNat colours font none (k.toNat % h.toNat)) (rd x 0) (fun _ _ => rfl) (by
        intro n j o hj; simp only [line]; rw [if_pos ((lt' _ _).2 hj), one, if_neg (by simp [lt'])]
        obtain ⟨-, -, e2, -⟩ := head_eq c r w h y0 n0 colours font text x hx
        have w8 := w.toNat_lt
        rw [loop (fun n q o => bare n x (bget t 0) q o) (fun _ => px colours 0 0) (rd x 2) (fun _ _ => rfl) ?_ ?_ 256 0 o (by rw [e2]; simp; omega), e2]
        · rfl
        · intro n j o hj; simp only [bare]; rw [if_pos ((lt' _ _).2 hj), dot_eq colours t tl tm x o 0 (by decide)]; rfl
        · intro n j o hj; simp only [bare]; rw [if_neg (fun q => hj ((lt' _ _).1 q))]) (by
        intro n j o hj; simp only [line]; rw [if_neg (fun q => hj ((lt' _ _).1 q))]) 256 0 o (by have := rd_lt x 0; simp; omega)
      refine base.trans ?_
      obtain ⟨e0, -⟩ := head_eq c r w h y0 n0 colours font text x hx
      rw [e0]; simp [across]
  · intro n k o hk; simp only [go]; rw [if_neg (fun q => hk ((lt' _ _).1 q))]
end
theorem wrap_len (c : Nat) (t : List (UInt8 × UInt8)) : ∀ l, (wrap c l t).length ≤ t.length + 1 := by
  induction t with
  | nil => intro l; simp [wrap]
  | cons b t ih =>
    intro l; have := ih []; have := ih [b]; have := ih (l ++ [b]); rw [wrap]
    split
    · simp only [List.length_cons]; omega
    · split <;> simp only [List.length_cons] <;> omega
/-- **The output is lines y to y + n - 1 of the picture,** 4 bytes for a pixel, each of the first three is `pixel`, the fourth is 0: for every size of a letter, every font, colours and text.
    (c columns, r rows, cells of w x h pixels.) -/
theorem screen_picture (c r w h : UInt8) (y0 n0 : Nat) (colours font : List UInt8) (text : List (UInt8 × UInt8)) (hy : y0 < 65536) (hn : n0 < 65536) (hc : colours.length = 51) (hf : font.length = 256 * w.toNat * h.toNat)
    (c0 : 0 < c.toNat) (w0 : 0 < w.toNat) (h0 : 0 < h.toNat) (ht : text.length < 2 ^ 30) :
    (m (ask c r w h y0 n0 colours font text)).length = n0 * (c.toNat * (w.toNat * 4)) ∧
    ∀ x y j, x < c.toNat * w.toNat → y < n0 → j < 4 →
      ((m (ask c r w h y0 n0 colours font text)).getD (y * (c.toNat * (w.toNat * 4)) + (x * 4 + j)) 0).toNat = if j = 3 then 0 else pixel w.toNat h.toNat colours font c.toNat r.toNat text x (y0 + y) j := by
  generalize hx : ask c r w h y0 n0 colours font text = z
  have hx := hx.symm
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := head_eq c r w h y0 n0 colours font text z hx
  obtain ⟨xl, -⟩ := text_eq c r w h y0 n0 colours font text hc hf z hx
  have c8 := c.toNat_lt; have r8 := r.toNat_lt; have w8 := w.toNat_lt; have h8 := h.toNat_lt
  have wh : w.toNat * h.toNat ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hl : z.length < 2 ^ 32 := by rw [xl, F, Nat.mul_assoc]; omega
  have hF : (59 + 256 * rd z 2 * rd z 3).toNat = F w h := by
    have a1 : (256 * rd z 2).toNat = 256 * w.toNat := by rw [mu _ _ (by rw [e2]; simp; omega), e2]; rfl
    have a2 : (256 * rd z 2 * rd z 3).toNat = 256 * w.toNat * h.toNat := by rw [mu _ _ (by rw [a1, e3, Nat.mul_assoc]; omega), a1, e3]
    rw [ad _ _ (by rw [a2, Nat.mul_assoc]; simp; omega), a2]; rfl
  obtain ⟨t1, t2⟩ := mix_eq c r w h y0 n0 colours font text hc z hx 4096 0 bnew rfl rfl (by simp [bnew])
  obtain ⟨b1, b2⟩ := rows_eq c r w h y0 n0 colours font text hc hf z hx hl (rd z 0) e0 c0 (len' z) (59 + 256 * rd z 2 * rd z 3) 0 0 bnew (by rw [hF]; rfl) (by simp) (by simp) (by simp [len', xl]; omega) (by simp [bnew])
  rw [m]
  generalize mix 4096 z 0 bnew = t at t1 t2
  generalize rows (len' z) z (rd z 0) (59 + 256 * rd z 2 * rd z 3) 0 bnew = b at b1 b2
  rw [show piece text 0 (0 + (0 : UInt64).toNat) = [] by simp [piece], show text.drop (0 + (0 : UInt64).toNat) = text by simp, bnew, List.map_nil, List.nil_append] at b1
  have bl : b.length = (wrap c.toNat [] text).length := by rw [← b1, List.length_map]
  have bb := wrap_len c.toNat text []
  have es : (bsize b).toNat = b.length := by rw [bsize, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have tp : (if rd z 1 < bsize b then bsize b - rd z 1 else 0).toNat = b.length - r.toNat := by
    by_cases q : r.toNat < b.length
    · have q' : rd z 1 < bsize b := (lt' _ _).2 (by omega)
      rw [if_pos q', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    · rw [if_neg (fun k => q (by have := (lt' _ _).1 k; omega))]; simp; omega
  have ey : (rd z 4 * 256 + rd z 5).toNat = y0 := by rw [ad _ _ (by rw [mu _ _ (by rw [e4]; simp; omega), e4, e5]; simp; omega), mu _ _ (by rw [e4]; simp; omega), e4, e5]; simp only [UInt64.reduceToNat]; omega
  have en1 : (rd z 6 * 256).toNat = n0 / 256 % 256 * 256 := by rw [mu _ _ (by rw [e6]; simp; omega), e6]; rfl
  have en2 : (rd z 4 * 256 + rd z 5 + rd z 6 * 256).toNat = y0 + n0 / 256 % 256 * 256 := by rw [ad _ _ (by rw [ey, en1]; omega), ey, en1]
  have en : (rd z 4 * 256 + rd z 5 + rd z 6 * 256 + rd z 7).toNat = y0 + n0 := by rw [ad _ _ (by rw [en2, e7]; omega), en2, e7]; omega
  rw [go_eq c r w h y0 n0 colours font text hc hf h0 z hx hl t t1 t2 b b2 (by omega) _ _ (by rw [tp]; omega) (by rw [en]; omega) _ [] (by rw [en, ey]; omega), en, ey, tp, bl, b1, Nat.add_sub_cancel_left, List.nil_append]
  have s4 : ∀ k a, (px colours k a).length = 4 := fun _ _ => rfl
  have s3 : ∀ p y, (strip w.toNat h.toNat colours font p y).length = w.toNat * 4 := fun p y => (blocks 4 _ w.toNat (by intro k; split <;> rfl)).1
  have s2 : ∀ l y, (across c.toNat w.toNat h.toNat colours font l y).length = c.toNat * (w.toNat * 4) := fun l y => (blocks _ _ c.toNat (fun k => s3 _ _)).1
  obtain ⟨g1, g2⟩ := blocks _ (fun j => across c.toNat w.toNat h.toNat colours font (((wrap c.toNat [] text)[(wrap c.toNat [] text).length - r.toNat + (y0 + j) / h.toNat]?).getD []) ((y0 + j) % h.toNat)) n0 (fun k => s2 _ _)
  refine ⟨g1, fun x y j hx hy hj => ?_⟩
  have x1 : x / w.toNat < c.toNat := (Nat.div_lt_iff_lt_mul w0).2 hx
  have x2 := Nat.mod_lt x w0
  have x3 : x * 4 + j = x / w.toNat * (w.toNat * 4) + (x % w.toNat * 4 + j) := by
    have := Nat.div_add_mod x w.toNat; rw [← Nat.mul_assoc, Nat.mul_comm (x / w.toNat)]; omega
  have x4 : x * 4 + j < c.toNat * (w.toNat * 4) := by rw [← Nat.mul_assoc]; omega
  rw [g2 y _ hy x4, x3, across, (blocks _ _ c.toNat (fun k => s3 _ _)).2 _ _ x1 (by omega), strip, (blocks 4 _ w.toNat (by intro k; split <;> rfl)).2 _ _ x2 hj, pixel, cell]
  dsimp only
  have pxj : ∀ k a, a < 256 → ((px colours k a).getD j 0).toNat = if j = 3 then 0 else shade colours k a j := by
    intro k a ha
    have l0 := shade_lt colours k a 0 ha; have l1 := shade_lt colours k a 1 ha; have l2 := shade_lt colours k a 2 ha
    match j, hj with
    | 0, _ => simp [px]; omega
    | 1, _ => simp [px]; omega
    | 2, _ => simp [px]; omega
    | 3, _ => simp [px]
  have back : ∀ q : Nat, ((colours.getD (3 * 16 + q) 0).toNat * (255 - 0) + (colours.getD (3 * 0 + q) 0).toNat * 0) / 255 = (colours.getD (3 * 16 + q) 0).toNat := fun q => by omega
  cases hr : (wrap c.toNat [] text)[(wrap c.toNat [] text).length - r.toNat + (y0 + y) / h.toNat]? with
  | none => simp only [Option.getD_none, List.getElem?_nil, Option.bind_none]; rw [pxj _ _ (by decide), shade, back]
  | some l =>
    simp only [Option.getD_some, Option.bind_some]
    cases hq : l[x / w.toNat]? with
    | none => simp only []; rw [pxj _ _ (by decide), shade, back]
    | some p => obtain ⟨p, k⟩ := p; simp only []; rw [pxj _ _ (UInt8.toNat_lt _), shade]
