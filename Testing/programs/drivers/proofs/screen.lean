/-! ## What the picture should be -/
/-- the text in rows of at most `c` letters; `l` is the row so far -/
def wrap (c : Nat) (l : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [l]
  | b :: t => if b = 10 then l :: wrap c [] t else if l.length = c then l :: wrap c [b] t else wrap c (l ++ [b]) t
/-- the last `r` rows -/
def shown (c r : Nat) (text : List UInt8) : List (List UInt8) := (wrap c [] text).drop ((wrap c [] text).length - r)
/-- the letter in a cell, if there is one -/
def cell (c r : Nat) (text : List UInt8) (cx cy : Nat) : Option UInt8 := (shown c r text)[cy]?.bind (·[cx]?)
/-- pixel (x, y): bit x mod 8, from the left, of line y mod 16 of the letter in cell (x / 8, y / 16); background where there is none -/
def pixel (font : List UInt8) (c r : Nat) (text : List UInt8) (x y : Nat) : Bool :=
  match cell c r text (x / 8) (y / 16) with
  | none => false
  | some b => (font.getD (b.toNat * 16 + y % 16) 0).toNat.testBit (7 - x % 8)

/-! ## The rows -/
def piece (x : List UInt8) (a b : Nat) : List UInt8 := (x.drop a).take (b - a)
theorem piece_snoc (x : List UInt8) (a i : Nat) (h : a ≤ i) (hi : i < x.length) : piece x a (i + 1) = piece x a i ++ [x[i]] := by
  unfold piece; rw [show i + 1 - a = (i - a) + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]
  simp [show a + (i - a) = i by omega]
theorem piece_len (x : List UInt8) (a i : Nat) (hi : i ≤ x.length) : (piece x a i).length = i - a := by simp [piece]; omega
/-- a word of the program's list as a row: place * 256 + length -/
def row (x : List UInt8) (a : UInt64) : List UInt8 := piece x (a.toNat / 256) (a.toNat / 256 + a.toNat % 256)
def Fits (x : List UInt8) (a : UInt64) : Prop := a.toNat / 256 + a.toNat % 256 ≤ x.length
theorem code_nat (s i : UInt64) (h : s.toNat ≤ i.toNat) (hd : i.toNat - s.toNat < 256) (hi : i.toNat < 2 ^ 32) :
    (s * 256 + (i - s)).toNat = s.toNat * 256 + (i.toNat - s.toNat) := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)]; simp only [UInt64.reduceToNat]; omega
theorem code_row (x : List UInt8) (s i : UInt64) (h : s.toNat ≤ i.toNat) (hd : i.toNat - s.toNat < 256) (hi : i.toNat ≤ x.length) (hx : x.length < 2 ^ 32) :
    row x (s * 256 + (i - s)) = piece x s.toNat i.toNat ∧ Fits x (s * 256 + (i - s)) := by
  unfold row Fits; rw [code_nat s i h hd (by omega)]
  rw [show (s.toNat * 256 + (i.toNat - s.toNat)) / 256 = s.toNat by omega, show s.toNat + (s.toNat * 256 + (i.toNat - s.toNat)) % 256 = i.toNat by omega]; exact ⟨rfl, hi⟩
theorem rows_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 32) (c : UInt64) (hc : 0 < c.toNat) (hc2 : c.toNat < 256) : ∀ (s i : UInt64) (b : Buf),
    s.toNat ≤ i.toNat → i.toNat ≤ x.length → x.length ≤ i.toNat + n → i.toNat - s.toNat ≤ c.toNat → (∀ a ∈ b, Fits x a) →
    (rows n x c s i b).map (row x) = b.map (row x) ++ wrap c.toNat (piece x s.toNat i.toNat) (x.drop i.toNat) ∧ ∀ a ∈ rows n x c s i b, Fits x a := by
  have push : ∀ (s i : UInt64) (b : Buf), s.toNat ≤ i.toNat → i.toNat ≤ x.length → i.toNat - s.toNat ≤ c.toNat → (∀ a ∈ b, Fits x a) →
      (bpush b (s * 256 + (i - s))).map (row x) = b.map (row x) ++ [piece x s.toNat i.toNat] ∧ ∀ a ∈ bpush b (s * 256 + (i - s)), Fits x a := by
    intro s i b h1 h2 h3 h4
    have k := code_row x s i h1 (by omega) h2 hx
    refine ⟨by rw [bpush, List.map_append, List.map_singleton, k.1], fun a ha => ?_⟩
    rw [bpush, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact h4 a ha
    · exact k.2
  induction n with
  | zero =>
    intro s i b h1 h2 h3 h4 h5
    rw [rows, List.drop_eq_nil_of_le (by omega), wrap]; exact push s i b h1 h2 h4 h5
  | succ n ih =>
    intro s i b h1 h2 h3 h4 h5
    have p := push s i b h1 h2 h4 h5
    rw [rows]
    by_cases hi : i.toNat < x.length
    · have e := suc x i hi (by omega)
      rw [if_pos ((lt_len x i (by omega)).2 hi), rd_at x i hi, drop_at x i hi (by omega), wrap]
      by_cases hb : x[i.toNat] = 10
      · rw [if_pos (by rw [hb]; rfl), if_pos hb]
        have q := ih (i + 1) (i + 1) _ (Nat.le_refl _) (by omega) (by omega) (by omega) p.2
        rw [p.1, List.append_assoc] at q
        rw [show piece x (i + 1).toNat (i + 1).toNat = [] by simp [piece]] at q; exact q
      · rw [if_neg (by simpa using fun q => hb ((u64_eq _ 10).1 q)), if_neg hb, piece_len x _ _ h2]
        have hs : (i - s == c) = decide (i.toNat - s.toNat = c.toNat) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h1)]
        rw [hs]
        by_cases hf : i.toNat - s.toNat = c.toNat
        · rw [if_pos (by simpa using hf), if_pos hf]
          have q := ih i (i + 1) _ (by omega) (by omega) (by omega) (by omega) p.2
          rw [p.1, List.append_assoc, e, piece_snoc x _ _ (Nat.le_refl _) hi, ← e] at q
          rw [show piece x i.toNat i.toNat = [] by simp [piece]] at q; exact q
        · rw [if_neg (by simpa using hf), if_neg hf]
          have q := ih s (i + 1) b (by omega) (by omega) (by omega) (by omega) h5
          rw [e, piece_snoc x _ _ h1 hi, ← e] at q; exact q
    · rw [if_neg (fun q => hi ((lt_len x i (by omega)).1 q)), List.drop_eq_nil_of_le (by omega), wrap]; exact p

/-! ## The lines -/
/-- the byte for column j of line y of a row -/
def dots (font : List UInt8) (r : List UInt8) (y j : Nat) : UInt8 := match r[j]? with | none => 0 | some b => font.getD (b.toNat * 16 + y) 0
theorem line_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 32) (s l y w : UInt64) (hs : s.toNat + l.toNat ≤ x.length) (hy : y.toNat < 16) (hw : w.toNat < 2 ^ 32) :
    ∀ (c : UInt64) (o : List UInt8), w.toNat ≤ c.toNat + n →
    line n x s l y w c o = o ++ (List.range' c.toNat (w.toNat - c.toNat)).map (dots (x.drop 2) (piece x s.toNat (s.toNat + l.toNat)) y.toNat) := by
  induction n with
  | zero => intro c o h; rw [line, show w.toNat - c.toNat = 0 by omega]; simp
  | succ n ih =>
    intro c o h
    rw [line]
    by_cases hc : c.toNat < w.toNat
    · have e : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [if_pos (UInt64.lt_iff_toNat_lt.2 hc), ih _ _ (by omega), e, show w.toNat - c.toNat = (w.toNat - (c.toNat + 1)) + 1 by omega, List.range'_succ, List.map_cons, put, List.append_assoc]
      congr 2
      rw [List.singleton_append]; congr 1
      unfold dots
      by_cases hl : c.toNat < l.toNat
      · have hsc : (s + c).toNat = s.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
        have g : (piece x s.toNat (s.toNat + l.toNat))[c.toNat]? = some x[s.toNat + c.toNat] := by
          simp only [piece]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        have hb := x[s.toNat + c.toNat].toNat_lt
        rw [if_pos (UInt64.lt_iff_toNat_lt.2 hl), g, rd_at x (s + c) (by omega)]
        simp only [hsc]
        rw [rd, u8, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
        simp only [UInt64.reduceToNat]
        congr 2; omega
      · rw [if_neg (fun q => hl (UInt64.lt_iff_toNat_lt.1 q)), List.getElem?_eq_none (by rw [piece_len _ _ _ hs]; omega)]; rfl
    · rw [if_neg (fun q => hc (UInt64.lt_iff_toNat_lt.1 q)), show w.toNat - c.toNat = 0 by omega]; simp
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 32) (b : Buf) (hb : ∀ a ∈ b, Fits x a) (hl : b.length < 2 ^ 33) (t e : UInt64) (ht : t.toNat < 2 ^ 33) (he : e.toNat < 2 ^ 13) :
    ∀ (k : UInt64) (o : List UInt8), e.toNat ≤ k.toNat + n → go n x b t e k o = o ++ (List.range' k.toNat (e.toNat - k.toNat)).flatMap fun k =>
      (List.range (rd x 0).toNat).map (dots (x.drop 2) (((b.map (row x))[t.toNat + k / 16]?).getD []) (k % 16)) := by
  have w8 : (rd x 0).toNat < 256 := by rw [rd, UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  induction n with
  | zero => intro k o h; rw [go, show e.toNat - k.toNat = 0 by omega]; simp
  | succ n ih =>
    intro k o h
    rw [go]
    by_cases hk : k.toNat < e.toNat
    · have e1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have e2 : (t + k / 16).toNat = t.toNat + k.toNat / 16 := by rw [UInt64.toNat_add, UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega
      have e3 : (bsize b).toNat = b.length := by rw [bsize, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [if_pos (UInt64.lt_iff_toNat_lt.2 hk)]
      simp only []
      rw [ih _ _ (by omega), e1, show e.toNat - k.toNat = (e.toNat - (k.toNat + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
      have key : ∀ a : UInt64, Fits x a → row x a = ((b.map (row x))[t.toNat + k.toNat / 16]?).getD [] →
          line 256 x (a / 256) (a % 256) (k % 16) (rd x 0) 0 o = o ++ (List.range (rd x 0).toNat).map (dots (x.drop 2) (((b.map (row x))[t.toNat + k.toNat / 16]?).getD []) (k.toNat % 16)) := by
        intro a hf hr
        have d : (a / 256).toNat = a.toNat / 256 := by rw [UInt64.toNat_div]; rfl
        have r : (a % 256).toNat = a.toNat % 256 := by rw [UInt64.toNat_mod]; rfl
        have y : (k % 16).toNat = k.toNat % 16 := by rw [UInt64.toNat_mod]; rfl
        rw [line_eq _ x hx _ _ _ _ (by rw [d, r]; exact hf) (by omega) (by omega) 0 o (by simp; omega), d, r, y, ← hr, List.range_eq_range']; rfl
      rw [key _ ?_ ?_, List.append_assoc]
      · by_cases hq : t.toNat + k.toNat / 16 < b.length
        · rw [if_pos (UInt64.lt_iff_toNat_lt.2 (by omega)), bget, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; exact hb _ (List.getElem_mem hq)
        · rw [if_neg (fun q => hq (by have := UInt64.lt_iff_toNat_lt.1 q; omega))]; simp [Fits]
      · by_cases hq : t.toNat + k.toNat / 16 < b.length
        · rw [if_pos (UInt64.lt_iff_toNat_lt.2 (by omega)), bget, e2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
        · rw [if_neg (fun q => hq (by have := UInt64.lt_iff_toNat_lt.1 q; omega)), List.getElem?_map, List.getElem?_eq_none (by omega)]; simp [row, piece]
    · rw [if_neg (fun q => hk (UInt64.lt_iff_toNat_lt.1 q)), show e.toNat - k.toNat = 0 by omega]; simp
theorem grid (w : Nat) (f : Nat → Nat → UInt8) (n : Nat) : ∀ a, ((List.range' a n).flatMap fun k => (List.range w).map (f k)).length = n * w ∧
    ∀ k j, k < n → j < w → ((List.range' a n).flatMap fun k => (List.range w).map (f k)).getD (k * w + j) 0 = f (a + k) j := by
  induction n with
  | zero => intro a; exact ⟨by simp, fun k j h => by omega⟩
  | succ n ih =>
    intro a
    have h := ih (a + 1)
    rw [List.range'_succ, List.flatMap_cons]
    refine ⟨by rw [List.length_append, h.1, List.length_map, List.length_range, Nat.succ_mul, Nat.add_comm], fun k j hk hj => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp; omega)]; simp [hj]
    | succ k =>
      rw [List.getElem?_append_right (by simp [Nat.succ_mul]; omega), List.length_map, List.length_range, show (k + 1) * w + j - w = k * w + j by rw [Nat.succ_mul]; omega,
        ← List.getD_eq_getElem?_getD, h.2 k j (by omega) hj, show a + 1 + k = a + (k + 1) by omega]
/-- **The output is the picture:** c * r * 16 bytes, and every pixel (x, y) of them is `pixel`, for every font and every text. (`c` columns, `r` rows; line y begins at byte y * c.) -/
theorem screen_picture (c r : UInt8) (font text : List UInt8) (hf : font.length = 4096) (hc : 0 < c.toNat) (ht : text.length < 2 ^ 31) :
    (m (c :: r :: (font ++ text))).length = r.toNat * 16 * c.toNat ∧ ∀ x y, x < 8 * c.toNat → y < 16 * r.toNat →
      ((m (c :: r :: (font ++ text))).getD (y * c.toNat + x / 8) 0).toNat.testBit (7 - x % 8) = pixel font c.toNat r.toNat text x y := by
  generalize hz : c :: r :: (font ++ text) = z
  have hl : z.length = 4098 + text.length := by rw [← hz]; simp [hf]; omega
  have c0 : (rd z 0).toNat = c.toNat := by rw [← hz]; simp [rd]
  have r0 : (rd z 1).toNat = r.toNat := by rw [← hz]; simp [rd]
  have hd : z.drop 4098 = text := by rw [← hz]; simp [← hf]
  have c8 := c.toNat_lt; have r8 := r.toNat_lt
  obtain ⟨h1, h2⟩ := rows_eq (len' z) z (by omega) (rd z 0) (by omega) (by omega) 4098 4098 bnew (Nat.le_refl _) (by simp; omega) (by simp [len']) (by simp) (by simp [bnew])
  have p0 : piece z (4098 : UInt64).toNat (4098 : UInt64).toNat = [] := by simp [piece]
  rw [p0, c0, show (4098 : UInt64).toNat = 4098 from rfl, hd, bnew, List.map_nil, List.nil_append] at h1
  have wl : ∀ (t l : List UInt8), (wrap c.toNat l t).length ≤ t.length + 1 := by
    intro t; induction t with
    | nil => intro l; simp [wrap]
    | cons b t ih => 
      intro l; have := ih []; have := ih [b]; have := ih (l ++ [b]); rw [wrap]
      split
      · simp only [List.length_cons]; omega
      · split <;> simp only [List.length_cons] <;> omega
  rw [m]
  generalize hb : rows (len' z) z (rd z 0) 4098 4098 bnew = b at h2
  rw [bnew] at hb; rw [hb] at h1
  have bl : b.length = (wrap c.toNat [] text).length := by rw [← h1, List.length_map]
  have bb := wl text []
  have e3 : (bsize b).toNat = b.length := by rw [bsize, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have tp : (if rd z 1 < bsize b then bsize b - rd z 1 else 0).toNat = b.length - r.toNat := by
    by_cases q : r.toNat < b.length
    · have q' : rd z 1 < bsize b := UInt64.lt_iff_toNat_lt.2 (by omega)
      rw [if_pos q', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    · rw [if_neg (fun k => q (by have := UInt64.lt_iff_toNat_lt.1 k; omega))]; simp; omega
  have en : (rd z 1 * 16).toNat = r.toNat * 16 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [go_eq _ z (by omega) b h2 (by omega) _ _ (by omega) (by omega) 0 [] (by simp; omega), tp, en, c0, h1, bl, List.nil_append]
  obtain ⟨g1, g2⟩ := grid c.toNat (fun k => dots (z.drop 2) (((wrap c.toNat [] text)[(wrap c.toNat [] text).length - r.toNat + k / 16]?).getD []) (k % 16)) (r.toNat * 16) 0
  refine ⟨g1, fun x y hx hy => ?_⟩
  have := g2 y (x / 8) (by omega) (by omega)
  simp only [Nat.zero_add] at this
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero, this, pixel, cell, shown, List.getElem?_drop, dots]
  cases h : (wrap c.toNat [] text)[(wrap c.toNat [] text).length - r.toNat + y / 16]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some, Option.bind_some]
    cases h' : l[x / 8]? with
    | none => simp
    | some b =>
      have := b.toNat_lt
      simp only []
      rw [show z.drop 2 = font ++ text by rw [← hz]; rfl, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
