-- uses: Text CellList Slice Same Block OptSpec Opts
/-! Several orders can be right, so there is no `spec` that says the output. The theorem says what a right answer is (`Answer`):
every word once; cycles that are in the input, reported exactly if there is no order; and each pair in order, except pairs into the
first word of a reported cycle. 119 is `w`. -/
def blank? (b : UInt8) : Bool := b == 32 || b == 9 || b == 10
/-- the words of a text -/
def tokens (l : List UInt8) : List (List UInt8) := (cells blank? [] l).filter (· ≠ [])
def pairs : List (List UInt8) → List (List UInt8 × List UInt8) | a :: b :: l => (a, b) :: pairs l | _ => []
/-- `o` has each word of `W` once, and for each pair the first word before the second -/
structure Order (W o : List (List UInt8)) : Prop where
  once : o.Nodup
  all : ∀ w, w ∈ o ↔ w ∈ W
  before : ∀ p ∈ pairs W, p.1 ≠ p.2 → o.idxOf p.1 < o.idxOf p.2
/-- `c` is a cycle of the input: each word of it comes after the next one, and the last after the first -/
def Loop (W c : List (List UInt8)) : Prop := c ≠ [] ∧ ∀ i, i < c.length →
  (c.getD ((i + 1) % c.length) [], c.getD i []) ∈ pairs W ∧ c.getD ((i + 1) % c.length) [] ≠ c.getD i []
structure Answer (W o : List (List UInt8)) (cys : List (List (List UInt8))) : Prop where
  once : o.Nodup
  all : ∀ w, w ∈ o ↔ w ∈ W
  loops : ∀ c ∈ cys, Loop W c
  before : ∀ p ∈ pairs W, p.1 ≠ p.2 → o.idxOf p.1 < o.idxOf p.2 ∨ ∃ c ∈ cys, c.head? = some p.2
  none : cys = [] ↔ ∃ o', Order W o'
/-- what stderr gets for a cycle -/
def line (c : List (List UInt8)) : List UInt8 := "tsort: cycle:".toUTF8.data.toList ++ c.flatMap (32 :: ·) ++ [10]
/-- the status: 0 without a cycle; else 1, or with `-w` the number of cycles, at most 124 -/
def code (w : Bool) (n : Nat) : UInt8 := UInt8.ofNat (if n = 0 then 0 else if w then min n 124 else 1)
theorem blank_eq (b : UInt8) : blank b.toUInt64 = if blank? b then 1 else 0 := allBytes (P := fun b => blank b.toUInt64 = if blank? b then 1 else 0) (by decide) b
/-- a loop that stops at the end or at the first byte that is not `p` -/
theorem while_eq (f : Nat → List UInt8 → UInt64 → UInt64 → UInt64) (p : UInt8 → Bool) (z : ∀ x i e, f 0 x i e = i) (stop : ∀ n x i e, ¬ i < e → f (n + 1) x i e = i)
    (step : ∀ n x i e (b : UInt8), i < e → rd x i = b.toUInt64 → f (n + 1) x i e = if p b then f n x (i + 1) e else i) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e l → l.length ≤ n →
    Seg x i (f n x i e) (l.takeWhile p) ∧ Seg x (f n x i e) e (l.dropWhile p) := by
  induction l with
  | nil => intro n x i e h _
           have : f n x i e = i := by cases n with | zero => exact z _ _ _ | succ n => exact stop _ _ _ _ h.nil
           rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    rw [step n x i e b g1 g2, List.takeWhile_cons, List.dropWhile_cons]
    cases p b with
    | false => exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
    | true =>
      obtain ⟨k1, k2⟩ := ih n x _ e g3 (by simpa using hn)
      exact ⟨Seg.join (a := [b]) ⟨h.1, h.2.1.trans (by rw [g3.2.1]; simp), g4.symm, by have := g3.le; omega⟩ k1, k2⟩
theorem blanks_eq {x i e l} (h : Seg x i e l) : Seg x (pastBlanks (len' x) x i e) e (l.dropWhile blank?) :=
  (while_eq pastBlanks blank? (fun _ _ _ => rfl) (fun n x i e h => by rw [pastBlanks, if_neg (by simp [h])]) (fun n x i e b h h' => by rw [pastBlanks, h', blank_eq]; cases blank? b <;> simp [h]) l _ x i e h h.fuel).2
theorem word_eq {x i e l} (h : Seg x i e l) : Seg x i (pastWord (len' x) x i e) (l.takeWhile (!blank? ·)) ∧ Seg x (pastWord (len' x) x i e) e (l.dropWhile (!blank? ·)) :=
  while_eq pastWord (!blank? ·) (fun _ _ _ => rfl) (fun n x i e h => by rw [pastWord, if_neg (by simp [h])]) (fun n x i e b h h' => by rw [pastWord, h', blank_eq]; cases blank? b <;> simp [h]) l _ x i e h h.fuel
theorem tokens_blanks (l : List UInt8) : tokens (l.dropWhile blank?) = tokens l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.dropWhile_cons]; split
                   · rename_i q; rw [ih]; simp [tokens, cells, q]
                   · rfl
theorem tokens_word (w r : List UInt8) (h : ∀ b ∈ w, ¬ blank? b) (h0 : w ≠ []) (hr : r = [] ∨ ∃ c t, r = c :: t ∧ blank? c) : tokens (w ++ r) = w :: tokens r := by
  rcases hr with rfl | ⟨c, t, rfl, hc⟩
  · simp [tokens, cells_all _ w h, cells, h0]
  · simp [tokens, cells_cut _ w c t h hc, cells, hc, h0]
/-- the word that starts at `i` is `w` -/
def At (x : List UInt8) (e i : UInt64) (w : List UInt8) : Prop := Seg x i (pastWord (len' x) x i e) w
theorem words1_eq (N : Nat) : ∀ (l : List UInt8) (n : Nat) (x : List UInt8) (i e : UInt64) (b : Buf), l.length ≤ N → l.length ≤ n → Seg x i e l →
    ∃ S : List UInt64, words1 n x i e b = b ++ S ∧ S.length = (tokens l).length ∧ ∀ k, k < S.length → At x e (S.getD k 0) ((tokens l).getD k []) := by
  induction N with
  | zero => intro l n x i e b hN _ h; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
            have j := blanks_eq h; refine ⟨[], ?_, rfl, by simp⟩
            cases n <;> simp [words1, j.nil]
  | succ N ih =>
    intro l n x i e b hN hn h
    have j := blanks_eq h
    rw [← tokens_blanks l]
    have dl : (l.dropWhile blank?).length ≤ l.length := (List.dropWhile_suffix _).length_le
    generalize hd : l.dropWhile blank? = d at *
    by_cases d0 : d = []
    · subst d0; refine ⟨[], ?_, rfl, by simp⟩; cases n <;> simp [words1, j.nil]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by have := List.length_pos_iff.2 d0; omega)
      obtain ⟨w1, w2⟩ := word_eq j
      have w0 : d.takeWhile (!blank? ·) ≠ [] := by
        cases hd' : d with
        | nil => exact absurd hd' d0
        | cons c t => have := List.head?_dropWhile_not blank? l; rw [hd, hd'] at this; simp only [List.head?_cons] at this; simp [List.takeWhile_cons, this]
      have cut := List.takeWhile_append_dropWhile (p := (!blank? ·)) (l := d)
      have rr : d.dropWhile (!blank? ·) = [] ∨ ∃ c t, d.dropWhile (!blank? ·) = c :: t ∧ blank? c := by
        have := List.head?_dropWhile_not (!blank? ·) d
        cases hr : d.dropWhile (!blank? ·) with
        | nil => exact .inl rfl
        | cons c t => rw [hr] at this; exact .inr ⟨c, t, rfl, by simpa using this⟩
      have tk := tokens_word _ _ (fun b hb => by have := List.all_eq_true.1 (List.all_takeWhile (p := (!blank? ·)) (l := d)) b hb; simpa using this) w0 rr
      rw [cut] at tk
      have wp := List.length_pos_iff.2 w0
      have cl := congrArg List.length cut; rw [List.length_append] at cl
      obtain ⟨S, s1, s2, s3⟩ := ih (d.dropWhile (!blank? ·)) n x _ e (bpush b (pastBlanks (len' x) x i e)) (by omega) (by omega) w2
      refine ⟨pastBlanks (len' x) x i e :: S, ?_, by rw [tk]; simp [s2], ?_⟩
      · rw [words1]; simp only [j.pos d0, if_true, s1]; simp [bpush]
      · rw [tk]; intro k hk; cases k with
        | zero => exact w1
        | succ k => exact s3 k (by simpa using hk)
/-- word number k; the number of the first word like it -/
def wd (W : List (List UInt8)) (k : Nat) : List UInt8 := W.getD k []
def fid (W : List (List UInt8)) (k : Nat) : Nat := W.idxOf (wd W k)
def u64 (k : Nat) : UInt64 := UInt64.ofNat k
theorem u64_nat {k : Nat} (h : k < 2 ^ 60) : (u64 k).toNat = k := by simp [u64]; omega
theorem u64_inj {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) : (u64 a = u64 b) = (a = b) := propext ⟨fun h => by rw [← u64_nat ha, ← u64_nat hb, h], fun h => by rw [h]⟩
/-- the buffer when the order so far is `E` -/
def buf (W : List (List UInt8)) (S : List UInt64) (E : List Nat) : Buf :=
  S ++ ((List.range W.length).map fun k => u64 (fid W k)) ++ ((List.range W.length).map fun k => if k ∈ E then 1 else 0) ++ E.map u64
theorem wd_mem {W k} (h : k < W.length) : wd W k ∈ W := by rw [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem fid_lt {W k} (h : k < W.length) : fid W k < W.length := List.idxOf_lt_length_iff.2 (wd_mem h)
theorem wd_idx {W w} (h : w ∈ W) : wd W (W.idxOf w) = w := by have := List.idxOf_lt_length_iff.2 h; rw [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; simp
theorem wd_fid {W k} (h : k < W.length) : wd W (fid W k) = wd W k := wd_idx (wd_mem h)
section
variable {W : List (List UInt8)} {S : List UInt64} (hS : S.length = W.length) (hN : W.length < 2 ^ 40)
include hS hN
theorem get1 (E) {k : Nat} (h : k < W.length) : bget (buf W S E) (u64 k) = S.getD k 0 := by
  rw [bget, u64_nat (by omega), buf]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hS, h]
theorem get2 (E) {k : Nat} {u : UInt64} (h : k < W.length) (hu : u.toNat = W.length + k) : bget (buf W S E) u = u64 (fid W k) := by
  rw [bget, hu, buf, List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega)]; simp [hS, h]
theorem get3 (E) {k : Nat} {u : UInt64} (h : k < W.length) (hu : u.toNat = W.length + W.length + k) : bget (buf W S E) u = if k ∈ E then 1 else 0 := by
  rw [bget, hu, buf, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]; simp [hS, h]
theorem set3 (E) {k : Nat} {u : UInt64} (h : k < W.length) (hu : u.toNat = W.length + W.length + k) : bpush (bset (buf W S E) u 1) (u64 k) = buf W S (E ++ [k]) := by
  rw [bset, bpush, hu, buf, List.append_assoc, List.set_append_right _ _ (by simp; omega), List.set_append_left _ _ (by simp; omega), buf]
  have : ((List.range W.length).map fun k => if k ∈ E then (1 : UInt64) else 0).set (W.length + W.length + k - (S ++ (List.range W.length).map fun k => u64 (fid W k)).length) 1 = (List.range W.length).map fun j => if j ∈ E ++ [k] then 1 else 0 := by
    rw [show W.length + W.length + k - (S ++ (List.range W.length).map fun k => u64 (fid W k)).length = k by simp; omega]
    apply List.ext_getElem?; intro j
    by_cases hj : j < W.length
    · by_cases q : k = j
      · subst q; simp [List.getElem?_set, h]
      · simp [List.getElem?_set, q, hj, Ne.symm q]
    · simp [List.getElem?_set, hj]
  rw [this]; simp
theorem size_buf (E) (hE : E.length ≤ W.length) : (bsize (buf W S E)).toNat = W.length + W.length + W.length + E.length := by
  rw [bsize_eq _ (by simp [buf]; omega)]; simp [buf]; omega
/-- a comes directly before k in a pair (numbers of first words) -/
def Pred (W : List (List UInt8)) (a k : Nat) : Prop := ∃ t, 2 * t + 1 < W.length ∧ fid W (2 * t) = a ∧ fid W (2 * t + 1) = k ∧ a ≠ k
theorem ready_eq (he : W.length % 2 = 0) (E) (x : List UInt8) (k : Nat) (hk : k < W.length) (n : Nat) : ∀ t, 2 * t ≤ W.length → W.length ≤ 2 * t + n →
    (ready n x (u64 k) (u64 (2 * t)) (u64 W.length) (buf W S E) = 1 ↔ ∀ s, t ≤ s → 2 * s + 1 < W.length → fid W (2 * s + 1) = k → fid W (2 * s) ≠ k → fid W (2 * s) ∈ E) := by
  induction n with
  | zero => intro t _ ht; simp only [ready, true_iff]; intro s h1 h2; omega
  | succ n ih =>
    intro t tb ht
    have lt : (u64 (2 * t) < u64 W.length) = (2 * t < W.length) := by rw [lt64, u64_nat (by omega), u64_nat (by omega)]
    rw [ready]
    by_cases q : 2 * t < W.length
    · rw [if_neg (by simp [lt, q])]
      have a1 : (u64 W.length + u64 (2 * t) + 1).toNat = W.length + (2 * t + 1) := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp; omega
      have a2 : (u64 W.length + u64 (2 * t)).toNat = W.length + 2 * t := by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have f1 := fid_lt (W := W) (k := 2 * t) q
      have f2 := fid_lt (W := W) (k := 2 * t + 1) (by omega)
      have a3 : (u64 W.length + u64 W.length + u64 (fid W (2 * t))).toNat = W.length + W.length + fid W (2 * t) := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      rw [get2 hS hN E (show 2 * t + 1 < W.length by omega) a1, get2 hS hN E q a2, get3 hS hN E f1 a3, show u64 (2 * t) + 2 = u64 (2 * (t + 1)) from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)]
      have ih := ih (t + 1) (by omega) (by omega)
      have e1 : (u64 (fid W (2 * t + 1)) == u64 k) = decide (fid W (2 * t + 1) = k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W (2 * t + 1) < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e2 : (u64 (fid W (2 * t)) != u64 k) = decide (fid W (2 * t) ≠ k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W (2 * t) < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e3 : ((if fid W (2 * t) ∈ E then 1 else 0 : UInt64) == 0) = decide (fid W (2 * t) ∉ E) := by by_cases r : fid W (2 * t) ∈ E <;> simp [r]
      simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq]
      split
      · rename_i r; simp only [show ((0 : UInt64) = 1) = False from by simp, false_iff]; intro all; exact r.2 (all t (Nat.le_refl _) (by omega) r.1.1 r.1.2)
      · rename_i r; rw [ih]
        refine ⟨fun h s h1 h2 h3 h4 => ?_, fun h s h1 => h s (by omega)⟩
        rcases Nat.lt_or_ge t s with p | p
        · exact h s p h2 h3 h4
        · obtain rfl : s = t := by omega
          exact Classical.byContradiction fun q => r ⟨⟨h3, h4⟩, q⟩
    · rw [if_pos (by simp [lt, q])]; simp only [true_iff]; intro s h1 h2; omega
/-- everything that must come before k is in the order -/
def Ready (W : List (List UInt8)) (E : List Nat) (k : Nat) : Prop := ∀ a, Pred W a k → a ∈ E
structure Sound (W : List (List UInt8)) (F E : List Nat) : Prop where
  nodup : E.Nodup
  good : ∀ k ∈ E, k < W.length ∧ fid W k = k
  order : ∀ u k v, E = u ++ k :: v → ∀ a, Pred W a k → a ∈ u ∨ k ∈ F
omit hS hN in
theorem Sound.len {F E} (h : Sound W F E) : E.length ≤ W.length := by
  have := h.nodup.length_le_of_subset (l₂ := List.range W.length) (fun k hk => List.mem_range.2 (h.good k hk).1); simpa using this
theorem pass_eq (F : List Nat) (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length ≤ len' x) (n : Nat) : ∀ (k : Nat) (E : List Nat), Sound W F E → k ≤ W.length → W.length ≤ k + n →
    ∃ E2, pass n x (u64 k) (u64 W.length) (buf W S E) = buf W S (E ++ E2) ∧ Sound W F (E ++ E2) ∧ (E2 = [] → ∀ i, k ≤ i → i < W.length → fid W i = i → i ∉ E → ¬ Ready W E i) := by
  induction n with
  | zero => intro k E h _ hn; exact ⟨[], by simp [pass], by simpa using h, fun _ i h1 h2 => by omega⟩
  | succ n ih =>
    intro k E h hk hn
    have lt : (u64 k < u64 W.length) = (k < W.length) := by rw [lt64, u64_nat (by omega), u64_nat (by omega)]
    rw [pass]
    by_cases q : k < W.length
    · rw [if_neg (by simp [lt, q])]
      have a1 : (u64 W.length + u64 k).toNat = W.length + k := by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have a2 : (u64 W.length + u64 W.length + u64 k).toNat = W.length + W.length + k := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have f1 := fid_lt (W := W) q
      have next : u64 k + 1 = u64 (k + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
      have rd := ready_eq hS hN he E x k q (len' x) 0 (by omega) (by omega)
      have rd : ready (len' x) x (u64 k) 0 (u64 W.length) (buf W S E) = 1 ↔ Ready W E k := by
        refine rd.trans ⟨fun h a ⟨t, t1, t2, t3, t4⟩ => ?_, fun h s _ h2 h3 h4 => h _ ⟨s, h2, rfl, h3, h4⟩⟩
        have := h t (Nat.zero_le _) t1 t3 (by rw [t2]; exact t4); rwa [t2] at this
      have e1 : (u64 (fid W k) == u64 k) = decide (fid W k = k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W k < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e3 : ((if k ∈ E then 1 else 0 : UInt64) == 0) = decide (k ∉ E) := by by_cases r : k ∈ E <;> simp [r]
      rw [get2 hS hN E q a1, get3 hS hN E q a2, set3 hS hN E q a2, next]
      have cond : (u64 (fid W k) == u64 k && (if k ∈ E then 1 else 0 : UInt64) == 0 && ready (len' x) x (u64 k) 0 (u64 W.length) (buf W S E) == 1) = true ↔ (fid W k = k ∧ k ∉ E) ∧ Ready W E k := by
        rw [Bool.and_eq_true, Bool.and_eq_true, e1, e3, beq_iff_eq, rd, decide_eq_true_eq, decide_eq_true_eq]
      by_cases r : (fid W k = k ∧ k ∉ E) ∧ Ready W E k
      · rw [if_pos (cond.2 r)]
        have h' : Sound W F (E ++ [k]) := by
          refine ⟨by rw [List.nodup_append]; exact ⟨h.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun q => r.1.2 (q ▸ ha)⟩, ?_, ?_⟩
          · intro j hj; rcases List.mem_append.1 hj with hj | hj
            · exact h.good j hj
            · simp at hj; subst hj; exact ⟨q, r.1.1⟩
          · intro u j v huv a ha
            rcases List.eq_nil_or_concat v with rfl | ⟨v', z, rfl⟩
            · obtain ⟨e1, e2⟩ := List.append_inj' huv rfl
              simp at e2; subst e2; subst e1; exact .inl (r.2 a ha)
            · have : E ++ [k] = (u ++ j :: v') ++ [z] := by rw [huv]; simp
              exact h.order u j v' (List.append_inj' this rfl).1 a ha
        obtain ⟨E2, p1, p2, _⟩ := ih (k + 1) (E ++ [k]) h' (by omega) (by omega)
        exact ⟨k :: E2, by rw [p1]; simp, by simpa using p2, by simp⟩
      · rw [if_neg (mt cond.1 r)]
        obtain ⟨E2, p1, p2, p3⟩ := ih (k + 1) E h (by omega) (by omega)
        refine ⟨E2, p1, p2, fun e i h1 h2 h3 h4 h5 => ?_⟩
        rcases Nat.lt_or_ge k i with p | p
        · exact p3 e i p h2 h3 h4 h5
        · obtain rfl : i = k := by omega
          exact r ⟨⟨h3, h4⟩, h5⟩
    · rw [if_pos (by simp [lt, q])]; exact ⟨[], by simp, by simpa using h, fun _ i h1 h2 => by omega⟩
theorem passes_eq (F : List Nat) (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length ≤ len' x) (n : Nat) : ∀ (E : List Nat), Sound W F E → W.length < E.length + n →
    ∃ E2, ∃ E', E' = E ++ E2 ∧ passes n x (u64 W.length) (buf W S E) = buf W S E' ∧ Sound W F E' ∧ ∀ i, i < W.length → fid W i = i → i ∉ E' → ¬ Ready W E' i := by
  induction n with
  | zero => intro E h hn; have := h.len; omega
  | succ n ih =>
    intro E h hn
    obtain ⟨E2, p1, p2, p3⟩ := pass_eq hS hN F he x hx (len' x) 0 E h (Nat.zero_le _) (by omega)
    have p1 : pass (len' x) x 0 (u64 W.length) (buf W S E) = buf W S (E ++ E2) := p1
    have l1 := h.len; have l2 := p2.len
    rw [passes]; simp only [p1]
    have sz : (bsize (buf W S (E ++ E2)) == bsize (buf W S E)) = decide (E2 = []) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, size_buf hS hN _ l1, size_buf hS hN _ l2, List.length_append]
      exact ⟨fun q => List.eq_nil_of_length_eq_zero (by omega), fun q => by subst q; simp⟩
    rw [sz]
    by_cases q : E2 = []
    · rw [if_pos (by simpa using q)]; refine ⟨E2, _, rfl, rfl, p2, ?_⟩
      subst q; simp only [List.append_nil]; exact fun i => p3 rfl i (Nat.zero_le _)
    · rw [if_neg (by simpa using q)]; have := List.length_pos_iff.2 q
      obtain ⟨E3, E', e, a, b, c⟩ := ih _ p2 (by simp only [List.length_append]; omega)
      exact ⟨E2 ++ E3, E', by rw [e, List.append_assoc], a, b, c⟩
theorem left_eq (E) (x : List UInt8) (n : Nat) : ∀ k, k ≤ W.length → W.length ≤ k + n → ∃ r, left n x (u64 k) (u64 W.length) (buf W S E) = u64 r ∧
    ((r = W.length ∧ ∀ i, k ≤ i → i < W.length → fid W i = i → i ∈ E) ∨ (r < W.length ∧ fid W r = r ∧ r ∉ E)) := by
  induction n with
  | zero => intro k h1 hn; exact ⟨W.length, by simp [left], .inl ⟨rfl, fun i h1 h2 => by omega⟩⟩
  | succ n ih =>
    intro k hk hn
    have lt : (u64 k < u64 W.length) = (k < W.length) := by rw [lt64, u64_nat (by omega), u64_nat (by omega)]
    rw [left]
    by_cases q : k < W.length
    · rw [if_neg (by simp [lt, q])]
      have a1 : (u64 W.length + u64 k).toNat = W.length + k := by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have a2 : (u64 W.length + u64 W.length + u64 k).toNat = W.length + W.length + k := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have f1 := fid_lt (W := W) q
      have next : u64 k + 1 = u64 (k + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
      have e1 : (u64 (fid W k) == u64 k) = decide (fid W k = k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W k < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e3 : ((if k ∈ E then 1 else 0 : UInt64) == 0) = decide (k ∉ E) := by by_cases r : k ∈ E <;> simp [r]
      rw [get2 hS hN E q a1, get3 hS hN E q a2, next, e1, e3]
      by_cases r : fid W k = k ∧ k ∉ E
      · rw [if_pos (by simp [r.1, r.2])]; exact ⟨k, rfl, .inr ⟨q, r.1, r.2⟩⟩
      · rw [if_neg (by simpa using r)]
        obtain ⟨t, t1, t2⟩ := ih (k + 1) (by omega) (by omega)
        refine ⟨t, t1, t2.imp (fun ⟨e, h⟩ => ⟨e, fun i h1 h2 h3 => ?_⟩) id⟩
        rcases Nat.lt_or_ge k i with p | p
        · exact h i p h2 h3
        · obtain rfl : i = k := by omega
          exact Classical.byContradiction fun c => r ⟨h3, c⟩
    · rw [if_pos (by simp [lt, q])]; exact ⟨W.length, rfl, .inl ⟨rfl, fun i h1 h2 => by omega⟩⟩
theorem pred_eq (he : W.length % 2 = 0) (E) (x : List UInt8) (k : Nat) (hk : k < W.length) (n : Nat) : ∀ t, 2 * t ≤ W.length → W.length ≤ 2 * t + n →
    ∃ a, pred n x (u64 k) (u64 (2 * t)) (u64 W.length) (buf W S E) = u64 a ∧ ((a < W.length ∧ fid W a = a ∧ Pred W a k ∧ a ∉ E) ∨
      (a = W.length ∧ ∀ s, t ≤ s → 2 * s + 1 < W.length → fid W (2 * s + 1) = k → fid W (2 * s) ≠ k → fid W (2 * s) ∈ E)) := by
  induction n with
  | zero => intro t _ ht; exact ⟨W.length, by simp [pred], .inr ⟨rfl, fun s h1 h2 => by omega⟩⟩
  | succ n ih =>
    intro t tb ht
    have lt : (u64 (2 * t) < u64 W.length) = (2 * t < W.length) := by rw [lt64, u64_nat (by omega), u64_nat (by omega)]
    rw [pred]
    by_cases q : 2 * t < W.length
    · rw [if_neg (by simp [lt, q])]
      have a1 : (u64 W.length + u64 (2 * t) + 1).toNat = W.length + (2 * t + 1) := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp; omega
      have a2 : (u64 W.length + u64 (2 * t)).toNat = W.length + 2 * t := by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have f1 := fid_lt (W := W) (k := 2 * t) q
      have f2 := fid_lt (W := W) (k := 2 * t + 1) (by omega)
      have a3 : (u64 W.length + u64 W.length + u64 (fid W (2 * t))).toNat = W.length + W.length + fid W (2 * t) := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      rw [get2 hS hN E (show 2 * t + 1 < W.length by omega) a1, get2 hS hN E q a2, get3 hS hN E f1 a3, show u64 (2 * t) + 2 = u64 (2 * (t + 1)) from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)]
      have ih := ih (t + 1) (by omega) (by omega)
      have e1 : (u64 (fid W (2 * t + 1)) == u64 k) = decide (fid W (2 * t + 1) = k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W (2 * t + 1) < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e2 : (u64 (fid W (2 * t)) != u64 k) = decide (fid W (2 * t) ≠ k) := by rw [Bool.eq_iff_iff]; simp [u64_inj (show fid W (2 * t) < 2 ^ 60 by omega) (show k < 2 ^ 60 by omega)]
      have e3 : ((if fid W (2 * t) ∈ E then 1 else 0 : UInt64) == 0) = decide (fid W (2 * t) ∉ E) := by by_cases r : fid W (2 * t) ∈ E <;> simp [r]
      simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq]
      split
      · rename_i r
        have ff : fid W (fid W (2 * t)) = fid W (2 * t) := by rw [fid, wd_fid (by omega)]; rfl
        exact ⟨_, rfl, .inl ⟨f1, ff, ⟨t, by omega, rfl, r.1.1, r.1.2⟩, r.2⟩⟩
      · rename_i r
        obtain ⟨a, h1, h2⟩ := ih
        refine ⟨a, h1, h2.imp id fun ⟨e, h⟩ => ⟨e, fun s s1 s2 s3 s4 => ?_⟩⟩
        rcases Nat.lt_or_ge t s with p | p
        · exact h s p s2 s3 s4
        · obtain rfl : s = t := by omega
          exact Classical.byContradiction fun q => r ⟨⟨s3, s4⟩, q⟩
    · rw [if_pos (by simp [lt, q])]; exact ⟨W.length, rfl, .inr ⟨rfl, fun s h1 h2 => by omega⟩⟩
theorem print_eq {x e} (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k)) (F E) (hE : Sound W F E) (n : Nat) : ∀ (k : Nat) (o : List UInt8), k ≤ E.length → E.length ≤ k + n →
    print n x (u64 (3 * W.length + k)) e (buf W S E) o = o ++ ((E.drop k).map (wd W)).flatMap (· ++ [10]) := by
  have l1 := hE.len
  have sz := size_buf hS hN E l1
  induction n with
  | zero => intro k o h1 h2; rw [List.drop_eq_nil_of_le (by omega)]; simp [print]
  | succ n ih =>
    intro k o h1 h2
    have lt : (u64 (3 * W.length + k) < bsize (buf W S E)) = (k < E.length) := by rw [lt64, u64_nat (by omega), sz]; simp; omega
    rw [print]
    by_cases q : k < E.length
    · rw [if_neg (by simp [lt, q])]
      have gk := (hE.good _ (List.getElem_mem q)).1
      have g4 : bget (buf W S E) (u64 (3 * W.length + k)) = u64 E[k] := by
        rw [bget, u64_nat (by omega), buf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        have ln : (S ++ (List.range W.length).map (fun k => u64 (fid W k)) ++ (List.range W.length).map (fun k => if k ∈ E then (1 : UInt64) else 0)).length = 3 * W.length := by simp; omega
        rw [ln, Nat.add_sub_cancel_left]; simp [q]
      have next : u64 (3 * W.length + k) + 1 = u64 (3 * W.length + (k + 1)) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
      simp only [g4, get1 hS hN E gk, copy_all (hw _ gk), next]
      rw [ih (k + 1) _ q (by omega), List.drop_eq_getElem_cons q]; simp only [List.map_cons, List.flatMap_cons, put]; simp
    · rw [if_pos (by simp [lt, q]), List.drop_eq_nil_of_le (by omega)]; simp
end
theorem firstLike_eq {W : List (List UInt8)} {S : List UInt64} {x i j e w} {b : Buf} (hN : W.length < 2 ^ 40) (hb : ∀ k, k < W.length → bget b (u64 k) = S.getD k 0) (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k))
    (h : Seg x i j w) (n : Nat) : ∀ k, w ∈ W.drop k → W.length ≤ k + n → firstLike n x i j (u64 k) e b = u64 (k + (W.drop k).idxOf w) := by
  induction n with
  | zero => intro k hm hn; rw [List.drop_eq_nil_of_le (by omega)] at hm; simp at hm
  | succ n ih =>
    intro k hm hn
    have q : k < W.length := by rcases Nat.lt_or_ge k W.length with q | q; · exact q
                                · rw [List.drop_eq_nil_of_le q] at hm; simp at hm
    have hc : W.drop k = wd W k :: W.drop (k + 1) := by rw [List.drop_eq_getElem_cons q, wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q]; rfl
    have next : u64 k + 1 = u64 (k + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
    rw [firstLike, hb k q, same_seg h (hw k q), next, hc]
    by_cases r : w = wd W k
    · simp [r]
    · rw [hc] at hm; have hm : w ∈ W.drop (k + 1) := (List.mem_cons.1 hm).resolve_left r
      rw [if_neg r, if_neg (by decide), ih (k + 1) hm (by omega), List.idxOf_cons, show (wd W k == w) = false by rw [Bool.eq_false_iff]; simpa using Ne.symm r]
      rw [if_neg (by decide)]; congr 1; omega
theorem firsts_eq {W : List (List UInt8)} {S : List UInt64} {x e} (hS : S.length = W.length) (hN : W.length < 2 ^ 40) (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k)) (hx : W.length ≤ len' x) (n : Nat) : ∀ k, k ≤ W.length → W.length ≤ k + n →
    firsts n x (u64 k) (u64 W.length) e (S ++ (List.range k).map fun k => u64 (fid W k)) = S ++ (List.range W.length).map fun k => u64 (fid W k) := by
  induction n with
  | zero => intro k h1 h2; obtain rfl : k = W.length := by omega
            rfl
  | succ n ih =>
    intro k h1 h2
    have lt : (u64 k < u64 W.length) = (k < W.length) := by rw [lt64, u64_nat (by omega), u64_nat (by omega)]
    rw [firsts]
    by_cases q : k < W.length
    · have hb : ∀ j, j < W.length → bget (S ++ (List.range k).map fun k => u64 (fid W k)) (u64 j) = S.getD j 0 := fun j hj => by
        rw [bget, u64_nat (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hS, hj]
      have next : u64 k + 1 = u64 (k + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
      have fl := firstLike_eq hN hb hw (hw k q) (len' x) 0 (by simpa using wd_mem q) (by omega)
      have fl : firstLike (len' x) x (S.getD k 0) (pastWord (len' x) x (S.getD k 0) e) 0 e (S ++ (List.range k).map fun k => u64 (fid W k)) = u64 (fid W k) := Eq.trans rfl (fl.trans (by simp [fid]))
      rw [if_pos (by rw [lt]; exact q), hb k q, fl, next, ← ih (k + 1) q (by omega), List.range_succ]; simp [bpush]
    · rw [if_neg (by rw [lt]; exact q)]; obtain rfl : k = W.length := by omega
      rfl
theorem zeros1_eq (n : Nat) (x : List UInt8) : ∀ (k : Nat) (b : Buf), k ≤ n → k < 2 ^ 60 → zeros1 n x (u64 k) b = b ++ List.replicate k 0 := by
  induction n with
  | zero => intro k b h _; obtain rfl : k = 0 := by omega
            simp [zeros1]
  | succ n ih =>
    intro k b h h'
    rw [zeros1]
    cases k with
    | zero => simp [u64]
    | succ k =>
      have : ¬ u64 (k + 1) = 0 := fun q => by have := congrArg UInt64.toNat q; rw [u64_nat h'] at this; simp at this
      have e : u64 (k + 1) - 1 = u64 k := UInt64.toNat_inj.1 (by rw [(pred_nat _ this).1, u64_nat h', u64_nat (by omega)]; rfl)
      rw [if_neg (by simpa using this), e, ih k _ (by omega) (by omega)]; simp [bpush, List.replicate_succ]
theorem mem_pairs (W : List (List UInt8)) : ∀ p, p ∈ pairs W ↔ ∃ t, 2 * t + 1 < W.length ∧ wd W (2 * t) = p.1 ∧ wd W (2 * t + 1) = p.2 := by
  intro p
  match W with
  | [] => simp [pairs]
  | [a] => simp [pairs]
  | a :: b :: l =>
    rw [pairs, List.mem_cons, mem_pairs l p]
    constructor
    · rintro (rfl | ⟨t, h1, h2, h3⟩)
      · exact ⟨0, by simp, rfl, rfl⟩
      · exact ⟨t + 1, by simp; omega, h2, h3⟩
    · rintro ⟨t, h1, h2, h3⟩
      cases t with
      | zero => exact .inl (Prod.ext h2.symm h3.symm)
      | succ t => exact .inr ⟨t, by simp at h1; omega, h2, h3⟩
theorem tokens_le (l : List UInt8) : (tokens l).length ≤ l.length := by
  have : ∀ (l p : List UInt8), ((cells blank? p l).filter (· ≠ [])).length ≤ l.length + if p = [] then 0 else 1 := fun l => by
    induction l with
    | nil => intro p; by_cases q : p = [] <;> simp [cells, q]
    | cons b l ih =>
      intro p; rw [cells]; split
      · have := ih []; rw [if_pos rfl] at this; by_cases q : p = [] <;> simp [q] at this ⊢ <;> omega
      · have := ih (p ++ [b]); rw [if_neg (by simp)] at this; simp only [List.length_cons]; omega
  have := this l []; simpa [tokens] using this
/-- different first words are different words -/
theorem wd_inj {W a b} (ha : fid W a = a) (hb : fid W b = b) (h : wd W a = wd W b) : a = b := by rw [← ha, ← hb, fid, fid, h]
/-- f applied i times -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, k => k
  | i + 1, k => iter f i (f k)
theorem iter_add (f : Nat → Nat) (i j k : Nat) : iter f (i + j) k = iter f j (iter f i k) := by
  induction i generalizing k with
  | zero => simp [iter]
  | succ i ih => rw [Nat.add_right_comm]; exact ih (f k)
theorem iter_last (f : Nat → Nat) (i k : Nat) : iter f (i + 1) k = f (iter f i k) := by rw [iter_add]; rfl
theorem iter_keeps {f : Nat → Nat} {P : Nat → Prop} (h : ∀ k, P k → P (f k)) (i k : Nat) (p : P k) : P (iter f i k) := by
  induction i generalizing k with
  | zero => exact p
  | succ i ih => exact ih _ (h _ p)
/-- after N steps among N numbers one is on a cycle -/
theorem on_cycle (f : Nat → Nat) (N k : Nat) (h : ∀ i, iter f i k < N) : ∃ p, 0 < p ∧ p ≤ N ∧ iter f p (iter f N k) = iter f N k := by
  have : ∃ i j, i < j ∧ j ≤ N ∧ iter f i k = iter f j k := by
    refine Classical.byContradiction fun c => ?_
    have nd : ((List.range (N + 1)).map fun i => iter f i k).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij e
      simp only [List.getElem_range] at e
      exact c ⟨i, j, hij, by simp at hj; omega, e⟩
    have := nd.length_le_of_subset (l₂ := List.range N) (fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (h i))
    simp at this; omega
  obtain ⟨i, j, h1, h2, h3⟩ := this
  refine ⟨j - i, by omega, by omega, ?_⟩
  have e : iter f N k = iter f (N - i) (iter f i k) := by rw [← iter_add]; congr 1; omega
  have back : iter f (j - i) (iter f i k) = iter f i k := by rw [← iter_add, show i + (j - i) = j by omega]; exact h3.symm
  rw [e, ← iter_add, Nat.add_comm, iter_add, back]
theorem least (f : Nat → Nat) (v p : Nat) : 0 < p → iter f p v = v → ∃ m, 0 < m ∧ m ≤ p ∧ iter f m v = v ∧ ∀ q, 0 < q → q < m → iter f q v ≠ v := by
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro h1 h2
    by_cases c : ∃ q, 0 < q ∧ q < p ∧ iter f q v = v
    · obtain ⟨q, q1, q2, q3⟩ := c
      obtain ⟨m, a, b, d, e⟩ := ih q q2 q1 q3
      exact ⟨m, a, by omega, d, e⟩
    · exact ⟨p, h1, Nat.le_refl _, h2, fun q a b d => c ⟨q, a, b, d⟩⟩
/-- the cycles as the program keeps them: numbers of words, each cycle followed by the number of words -/
def enc (N : Nat) (cys : List (List Nat)) : Buf := cys.flatMap fun c => c.map u64 ++ [u64 N]
def heads (cys : List (List Nat)) : List Nat := cys.map (·.headD 0)
structure Ring (W : List (List UInt8)) (c : List Nat) : Prop where
  ne : c ≠ []
  small : ∀ a ∈ c, a < W.length
  short : c.length ≤ W.length
  loop : Loop W (c.map (wd W))
theorem Sound.force {W F E v} (h : Sound W F E) (hv : v < W.length) (hf : fid W v = v) (nv : v ∉ E) : Sound W (F ++ [v]) (E ++ [v]) := by
  refine ⟨by rw [List.nodup_append]; exact ⟨h.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun q => nv (q ▸ ha)⟩, ?_, ?_⟩
  · intro j hj; rcases List.mem_append.1 hj with hj | hj
    · exact h.good j hj
    · simp at hj; subst hj; exact ⟨hv, hf⟩
  · intro u j w huw a ha
    rcases List.eq_nil_or_concat w with rfl | ⟨w', z, rfl⟩
    · obtain ⟨_, e2⟩ := List.append_inj' huw rfl
      simp at e2; subst e2; exact .inr (by simp)
    · have : E ++ [v] = (u ++ j :: w') ++ [z] := by rw [huw]; simp
      exact (h.order u j w' (List.append_inj' this rfl).1 a ha).imp id (fun q => List.mem_append.2 (.inl q))
section
variable {W : List (List UInt8)} {S : List UInt64} (hS : S.length = W.length) (hN : W.length < 2 ^ 40)
include hS hN
theorem ring_eq (x : List UInt8) (b : Buf) (f : Nat → Nat) (P : Nat → Prop) (v m : Nat) (hP : P v)
    (step : ∀ k, P k → pred (len' x) x (u64 k) 0 (u64 W.length) b = u64 (f k) ∧ P (f k) ∧ k < W.length)
    (hm : iter f m v = v) (min : ∀ q, 0 < q → q < m → iter f q v ≠ v) (n : Nat) : ∀ (j : Nat) (r : Buf), j < m → m - j ≤ n →
    ring n x (u64 (iter f j v)) (u64 v) (u64 W.length) b r = r ++ (List.range' j (m - j)).map (fun i => u64 (iter f i v)) := by
  induction n with
  | zero => intro j r h1 h2; omega
  | succ n ih =>
    intro j r h1 h2
    have pj := iter_keeps (fun k p => (step k p).2.1) j v hP
    obtain ⟨s1, s2, _⟩ := step _ pj
    have vW := (step v hP).2.2
    have nW := (step _ s2).2.2
    rw [ring, s1]
    have eq : (u64 (f (iter f j v)) == u64 v) = decide (j + 1 = m) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u64_inj (show f (iter f j v) < 2 ^ 60 by omega) (show v < 2 ^ 60 by omega), ← iter_last f]
      exact ⟨fun h => Classical.byContradiction fun c => min (j + 1) (by omega) (by omega) h, fun h => h ▸ hm⟩
    simp only [eq, decide_eq_true_eq]
    by_cases c : j + 1 = m
    · rw [if_pos c, show m - j = 1 by omega]; simp [bpush]
    · rw [if_neg c, ← iter_last f, ih (j + 1) _ (by omega) (by omega), show m - j = (m - (j + 1)) + 1 by omega, List.range'_succ]
      simp [bpush]
theorem walk_eq (x : List UInt8) (b : Buf) (f : Nat → Nat) (P : Nat → Prop)
    (step : ∀ k, P k → pred (len' x) x (u64 k) 0 (u64 W.length) b = u64 (f k) ∧ P (f k) ∧ k < W.length) (n : Nat) : ∀ (i k : Nat), P k → i ≤ n → i < 2 ^ 60 →
    walk n x (u64 k) (u64 i) (u64 W.length) b = u64 (iter f i k) := by
  induction n with
  | zero => intro i k _ h _; obtain rfl : i = 0 := by omega
            simp [walk, iter]
  | succ n ih =>
    intro i k p h hi
    rw [walk]
    cases i with
    | zero => simp [iter, show u64 0 = 0 from rfl]
    | succ i =>
      have nz : ¬ (u64 (i + 1) == 0) = true := by
        simp only [beq_iff_eq]; intro c; have := congrArg UInt64.toNat c; rw [u64_nat hi] at this; simp at this
      have sub : u64 (i + 1) - 1 = u64 i := UInt64.toNat_inj.1 (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, u64_nat hi]; simp), u64_nat hi, u64_nat (by omega)]; simp)
      rw [if_neg nz, (step k p).1, sub, ih i _ (step k p).2.1 (by omega) (by omega)]
      rfl
/-- a round from a word that is left when nothing is ready: the cycle it finds -/
theorem found (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length ≤ len' x) (E : List Nat) (stuck : ∀ i, i < W.length → fid W i = i → i ∉ E → ¬ Ready W E i)
    (k : Nat) (hk : k < W.length ∧ fid W k = k ∧ k ∉ E) (r : Buf) :
    ∃ v c, walk (len' x) x (u64 k) (u64 W.length) (u64 W.length) (buf W S E) = u64 v ∧ (v < W.length ∧ fid W v = v ∧ v ∉ E) ∧
      ring (len' x) x (u64 v) (u64 v) (u64 W.length) (buf W S E) r = r ++ c.map u64 ∧ c.headD 0 = v ∧ Ring W c := by
  let P : Nat → Prop := fun k => k < W.length ∧ fid W k = k ∧ k ∉ E
  let f : Nat → Nat := fun k => (pred (len' x) x (u64 k) 0 (u64 W.length) (buf W S E)).toNat
  have step : ∀ k, P k → pred (len' x) x (u64 k) 0 (u64 W.length) (buf W S E) = u64 (f k) ∧ P (f k) ∧ Pred W (f k) k := by
    intro k p
    obtain ⟨a, h1, h2⟩ := pred_eq hS hN he E x k p.1 (len' x) 0 (by omega) (by omega)
    have h1 : pred (len' x) x (u64 k) 0 (u64 W.length) (buf W S E) = u64 a := h1
    rcases h2 with ⟨a1, a2, a3, a4⟩ | ⟨_, h⟩
    · have : f k = a := by simp only [f, h1]; exact u64_nat (by omega)
      rw [this]; exact ⟨h1, ⟨a1, a2, a4⟩, a3⟩
    · exact absurd (fun b ⟨t, t1, t2, t3, t4⟩ => t2 ▸ h t (Nat.zero_le _) t1 t3 (by rw [t2]; exact t4)) (stuck k p.1 p.2.1 p.2.2)
  have step' : ∀ k, P k → pred (len' x) x (u64 k) 0 (u64 W.length) (buf W S E) = u64 (f k) ∧ P (f k) ∧ k < W.length :=
    fun k p => ⟨(step k p).1, (step k p).2.1, p.1⟩
  have keeps : ∀ i k, P k → P (iter f i k) := fun i k p => iter_keeps (fun a q => (step a q).2.1) i k p
  have w := walk_eq hS hN x (buf W S E) f P step' (len' x) W.length k hk hx (by omega)
  obtain ⟨p, p1, p2, p3⟩ := on_cycle f W.length k (fun i => (keeps i k hk).1)
  have pv := keeps W.length k hk
  generalize iter f W.length k = v at w p3 pv
  obtain ⟨m, m1, m2, m3, m4⟩ := least f v p p1 p3
  have rg := ring_eq hS hN x (buf W S E) f P v m pv step' m3 m4 (len' x) 0 r m1 (by omega)
  have rg : ring (len' x) x (u64 v) (u64 v) (u64 W.length) (buf W S E) r = r ++ (List.range' 0 (m - 0)).map (fun i => u64 (iter f i v)) := rg
  rw [Nat.sub_zero, ← List.range_eq_range'] at rg
  refine ⟨v, (List.range m).map (fun i => iter f i v), w, pv, by rw [rg, List.map_map]; rfl, ?_, ?_⟩
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [List.range_succ_eq_map]; simp [iter]
  · refine ⟨by simp; omega, fun a ha => ?_, by simp; omega, by simp; omega, fun i hi => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha; exact (keeps i v pv).1
    · simp only [List.length_map, List.length_range] at hi ⊢
      have gd : ∀ j, j < m → (((List.range m).map fun i => iter f i v).map (wd W)).getD j [] = wd W (iter f j v) := by
        intro j hj; simp [List.getD_eq_getElem?_getD, hj]
      have nx : (((List.range m).map fun i => iter f i v).map (wd W)).getD ((i + 1) % m) [] = wd W (f (iter f i v)) := by
        rw [gd _ (Nat.mod_lt _ m1), ← iter_last f]
        by_cases c : i + 1 < m
        · rw [Nat.mod_eq_of_lt c]
        · have : i + 1 = m := by omega
          rw [this, Nat.mod_self, m3]; rfl
      rw [nx, gd i hi]
      have pi := keeps i v pv
      obtain ⟨_, ps, t, t1, t2, t3, t4⟩ := step _ pi
      refine ⟨(mem_pairs W _).2 ⟨t, t1, by rw [← t2, wd_fid (by omega)], by rw [← t3, wd_fid t1]⟩, fun c => t4 ?_⟩
      exact wd_inj ps.2.1 pi.2.1 c
theorem rounds_eq (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length < len' x) (n : Nat) : ∀ (E : List Nat) (cys : List (List Nat)),
    Sound W (heads cys) E → (heads cys).Nodup → (∀ a ∈ heads cys, a ∈ E) → (∀ c ∈ cys, Ring W c) → W.length < E.length + n →
    ∃ E' all, rounds n x (u64 W.length) (buf W S E) (enc W.length cys) (u64 cys.length) = { b := buf W S E', r := enc W.length all, w := u64 all.length } ∧
      Sound W (heads all) E' ∧ (∀ i, i < W.length → fid W i = i → i ∈ E') ∧ (∀ c ∈ all, Ring W c) ∧ all.length ≤ W.length := by
  induction n with
  | zero => intro E cys h _ _ _ hn; have := h.len; omega
  | succ n ih =>
    intro E cys h nd sub rg hn
    obtain ⟨E2, E1, e, p1, p2, p3⟩ := passes_eq hS hN (heads cys) he x (Nat.le_of_lt hx) (len' x) E h (by have := h.len; omega)
    have sub1 : ∀ a ∈ heads cys, a ∈ E1 := fun a ha => by rw [e]; exact List.mem_append.2 (.inl (sub a ha))
    have cnt : cys.length ≤ W.length := by
      have := nd.length_le_of_subset (l₂ := E1) sub1
      have := p2.len; simp [heads] at *; omega
    obtain ⟨k, l1, l2⟩ := left_eq hS hN E1 x (len' x) 0 (Nat.zero_le _) (by omega)
    have l1 : left (len' x) x 0 (u64 W.length) (buf W S E1) = u64 k := l1
    rw [rounds]; simp only [p1, l1]
    rcases l2 with ⟨rfl, all⟩ | l2
    · rw [if_pos (by simp)]
      exact ⟨E1, cys, rfl, p2, fun i a b => all i (Nat.zero_le _) a b, rg, cnt⟩
    · have ne : ¬ (u64 k == u64 W.length) = true := by
        simp only [beq_iff_eq, u64_inj (show k < 2 ^ 60 by omega) (show W.length < 2 ^ 60 by omega)]; omega
      rw [if_neg ne]
      obtain ⟨v, c, w, pv, rr, hd, ring⟩ := found hS hN he x (Nat.le_of_lt hx) E1 p3 k l2 (enc W.length cys)
      have a2 : (u64 W.length + u64 W.length + u64 v).toNat = W.length + W.length + v := by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega
      have enc1 : bpush (enc W.length cys ++ c.map u64) (u64 W.length) = enc W.length (cys ++ [c]) := by simp [enc, bpush]
      have w1 : u64 cys.length + 1 = u64 (cys ++ [c]).length := by
        refine UInt64.toNat_inj.1 ?_
        rw [UInt64.toNat_add, u64_nat (by omega), u64_nat (by simp; omega)]; simp; omega
      have hs : heads (cys ++ [c]) = heads cys ++ [v] := by simp only [heads, List.map_append, List.map_cons, List.map_nil, hd]
      have vf : v ∉ heads cys := fun q => pv.2.2 (sub1 v q)
      simp only [w, rr]
      rw [set3 hS hN E1 pv.1 a2, enc1, w1]
      refine ih (E1 ++ [v]) (cys ++ [c]) (hs ▸ p2.force pv.1 pv.2.1 pv.2.2) ?_ ?_ ?_ (by rw [e]; simp; omega)
      · rw [hs, List.nodup_append]; exact ⟨nd, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun q => vf (q ▸ ha)⟩
      · rw [hs]; intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact List.mem_append.2 (.inl (sub1 a ha))
        · exact List.mem_append.2 (.inr ha)
      · intro d hd'
        rcases List.mem_append.1 hd' with q | q
        · exact rg d q
        · simp at q; subst q; exact ring
end
theorem ofNat_nat {k : Nat} (h : k < 2 ^ 64) : (u64 k).toNat = k := by simp [u64]; omega
theorem tokens_half (l : List UInt8) : 2 * (tokens l).length ≤ l.length + 1 := by
  have : ∀ (l p : List UInt8), 2 * ((cells blank? p l).filter (· ≠ [])).length ≤ l.length + if p = [] then 1 else 2 := fun l => by
    induction l with
    | nil => intro p; by_cases q : p = [] <;> simp [cells, q]
    | cons b l ih =>
      intro p; rw [cells]; split
      · have := ih []; rw [if_pos rfl] at this; by_cases q : p = [] <;> simp [q] at this ⊢ <;> omega
      · have := ih (p ++ [b]); rw [if_neg (by simp)] at this; simp only [List.length_cons]; split <;> omega
  have := this l []; simpa [tokens] using this
/-- inside a cycle: its words, and the end of the line -/
theorem tell_ring {W : List (List UInt8)} {S : List UInt64} {x e E} (hS : S.length = W.length) (hN : W.length < 2 ^ 40) (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k))
    (rest : Buf) : ∀ (c : List Nat) (pre : Buf) (n : Nat) (o : List UInt8), (∀ a ∈ c, a < W.length) → (pre ++ c.map u64 ++ u64 W.length :: rest).length < 2 ^ 63 → c.length < n →
    tell n x (u64 pre.length) (u64 W.length) e (buf W S E) (pre ++ c.map u64 ++ u64 W.length :: rest) o =
    tell (n - (c.length + 1)) x (u64 (pre.length + c.length + 1)) (u64 W.length) e (buf W S E) (pre ++ c.map u64 ++ u64 W.length :: rest)
      (o ++ (if c ≠ [] ∧ (pre = [] ∨ pre.getLast? = some (u64 W.length)) then "tsort: cycle:".toUTF8.data.toList else []) ++ (c.map (wd W)).flatMap (32 :: ·) ++ [10]) := by
  intro c
  induction c with
  | nil =>
    intro pre n o _ len hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [List.map_nil, List.append_nil, List.length_append, List.length_cons] at len ⊢
    have sz : (bsize (pre ++ u64 W.length :: rest)).toNat = (pre ++ u64 W.length :: rest).length := by
      unfold bsize; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; simp; omega
    have lt : u64 pre.length < bsize (pre ++ u64 W.length :: rest) := by rw [lt64, ofNat_nat (by omega), sz]; simp
    have g : bget (pre ++ u64 W.length :: rest) (u64 pre.length) = u64 W.length := by
      rw [bget, ofNat_nat (by omega)]; simp [List.getD_eq_getElem?_getD]
    have nx : u64 pre.length + 1 = u64 (pre.length + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, ofNat_nat (by omega), ofNat_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
    rw [tell, if_neg (by simp [lt]), g, if_pos (by simp), nx]
    simp [put]
  | cons a c ih =>
    intro pre n o small len hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have al := small a (by simp)
    have split : pre ++ (a :: c).map u64 ++ u64 W.length :: rest = (pre ++ [u64 a]) ++ c.map u64 ++ u64 W.length :: rest := by simp
    have split2 : pre ++ (a :: c).map u64 ++ u64 W.length :: rest = pre ++ u64 a :: (c.map u64 ++ u64 W.length :: rest) := by simp
    have len1 : pre.length < 2 ^ 63 := by rw [split2] at len; simp only [List.length_append, List.length_cons] at len; omega
    have sz : (bsize (pre ++ (a :: c).map u64 ++ u64 W.length :: rest)).toNat = (pre ++ (a :: c).map u64 ++ u64 W.length :: rest).length := by
      unfold bsize; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have lt : u64 pre.length < bsize (pre ++ (a :: c).map u64 ++ u64 W.length :: rest) := by
      rw [lt64, ofNat_nat (by omega), sz, split2]; simp
    have g : bget (pre ++ (a :: c).map u64 ++ u64 W.length :: rest) (u64 pre.length) = u64 a := by
      rw [bget, ofNat_nat (by omega), split2]; simp [List.getD_eq_getElem?_getD]
    have nx : u64 pre.length + 1 = u64 (pre.length + 1) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, ofNat_nat (by omega), ofNat_nat (by omega)]; simp only [UInt64.reduceToNat]; omega)
    have ne : ¬ (u64 a == u64 W.length) = true := by
      simp only [beq_iff_eq, u64_inj (show a < 2 ^ 60 by omega) (show W.length < 2 ^ 60 by omega)]; omega
    have first : (u64 pre.length == 0 || bget (pre ++ (a :: c).map u64 ++ u64 W.length :: rest) (u64 pre.length - 1) == u64 W.length)
        = decide (pre = [] ∨ pre.getLast? = some (u64 W.length)) := by
      rcases List.eq_nil_or_concat pre with rfl | ⟨q, z, rfl⟩
      · simp [show u64 0 = 0 from rfl]
      · have zz : ¬ (u64 (q.concat z).length == 0) = true := by
          simp only [beq_iff_eq]; intro c; have := congrArg UInt64.toNat c; rw [ofNat_nat (by omega)] at this; simp at this
        have sub : u64 (q.concat z).length - 1 = u64 q.length := UInt64.toNat_inj.1 (by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ofNat_nat (by omega)]; simp), ofNat_nat (by omega), ofNat_nat (by simp at len1; omega)]; simp)
        have g2 : bget (q.concat z ++ (a :: c).map u64 ++ u64 W.length :: rest) (u64 q.length) = z := by
          rw [bget, ofNat_nat (by simp at len1; omega)]; simp [List.getD_eq_getElem?_getD]
        rw [Bool.eq_false_iff.2 zz, sub, g2, Bool.false_or, Bool.eq_iff_iff]; simp
    have g1 : bget (buf W S E) (u64 a) = S.getD a 0 := get1 hS hN E al
    rw [tell, if_neg (by simpa using lt), g, if_neg ne, nx, g1]
    simp only [first, decide_eq_true_eq, copy_all (hw a al)]
    have e1 : pre.length + 1 = (pre ++ [u64 a]).length := by simp
    rw [e1, split, ih (pre ++ [u64 a]) n _ (fun b hb => small b (by simp [hb])) (by rw [← split]; exact len) (by simp at hn; omega)]
    have nf : ¬ (c ≠ [] ∧ (pre ++ [u64 a] = [] ∨ (pre ++ [u64 a]).getLast? = some (u64 W.length))) := by
      rintro ⟨_, h | h⟩
      · simp at h
      · simp at h; exact ne (by simpa using h)
    rw [if_neg nf]
    have e2 : (pre ++ [u64 a]).length + c.length + 1 = pre.length + (a :: c).length + 1 := by simp; omega
    have e3 : n - (c.length + 1) = n + 1 - ((a :: c).length + 1) := by simp
    rw [e2, e3]; congr 1
    by_cases q : pre = [] ∨ pre.getLast? = some (u64 W.length)
    · simp only [q, if_true, and_true, if_pos (List.cons_ne_nil a c), put, puts]; simp
    · simp only [q, if_false, and_false, put]; simp
theorem tell_eq {W : List (List UInt8)} {S : List UInt64} {x e E} (hS : S.length = W.length) (hN : W.length < 2 ^ 40) (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k)) :
    ∀ (cys : List (List Nat)) (pre : Buf) (n : Nat) (o : List UInt8), (∀ c ∈ cys, Ring W c) → (pre = [] ∨ pre.getLast? = some (u64 W.length)) →
    (pre ++ enc W.length cys).length < 2 ^ 63 → (enc W.length cys).length ≤ n →
    tell n x (u64 pre.length) (u64 W.length) e (buf W S E) (pre ++ enc W.length cys) o = o ++ cys.flatMap (fun c => line (c.map (wd W))) := by
  intro cys
  induction cys with
  | nil =>
    intro pre n o _ _ len _
    simp only [enc, List.flatMap_nil, List.append_nil] at len ⊢
    cases n with
    | zero => rfl
    | succ n =>
      have sz : (bsize pre).toNat = pre.length := by unfold bsize; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [tell, if_pos (by simp [lt64, sz, ofNat_nat (show pre.length < 2 ^ 64 by omega)])]
  | cons c cys ih =>
    intro pre n o rg pr len hn
    have split : pre ++ enc W.length (c :: cys) = pre ++ c.map u64 ++ u64 W.length :: enc W.length cys := by simp [enc]
    have split2 : pre ++ c.map u64 ++ u64 W.length :: enc W.length cys = (pre ++ c.map u64 ++ [u64 W.length]) ++ enc W.length cys := by simp
    have el : (enc W.length (c :: cys)).length = c.length + 1 + (enc W.length cys).length := by simp [enc]; omega
    have rc := rg c (by simp)
    rw [split, tell_ring hS hN hw _ c pre n o rc.small (by rw [← split]; exact len) (by omega), split2,
      show pre.length + c.length + 1 = (pre ++ c.map u64 ++ [u64 W.length]).length by simp; omega,
      ih _ _ _ (fun d hd => rg d (by simp [hd])) (.inr (by simp)) (by rw [← split2, ← split]; exact len) (by omega), if_pos ⟨rc.ne, pr⟩]
    simp [line, List.append_assoc]
theorem enc_length (N : Nat) (cys : List (List Nat)) (h : ∀ c ∈ cys, c.length ≤ N) : (enc N cys).length ≤ cys.length * (N + 1) := by
  induction cys with
  | nil => simp [enc]
  | cons c cys ih =>
    have e : (enc N (c :: cys)).length = c.length + 1 + (enc N cys).length := by simp [enc]; omega
    have := ih fun d hd => h d (by simp [hd])
    have := h c (by simp)
    rw [e, List.length_cons, Nat.succ_mul]; omega
/-- a cycle and an order exclude each other -/
theorem Loop.no_order {W c} (h : Loop W c) : ¬ ∃ o, Order W o := by
  rintro ⟨o, ho⟩
  have : ∀ (n i : Nat), i < c.length → o.idxOf (c.getD i []) = n → False := by
    intro n; induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i hi hn
      obtain ⟨h1, h2⟩ := h.2 i hi
      have := ho.before _ h1 h2
      exact ih _ (by rw [← hn]; exact this) _ (Nat.mod_lt _ (by omega)) rfl
  exact this _ 0 (List.length_pos_iff.2 h.1) rfl
/-- what the order of the program is -/
theorem answer {W E all} (h : Sound W (heads all) E) (every : ∀ i, i < W.length → fid W i = i → i ∈ E) (rg : ∀ c ∈ all, Ring W c) :
    Answer W (E.map (wd W)) (all.map fun c => c.map (wd W)) := by
  have hf : ∀ {w}, w ∈ W → fid W (W.idxOf w) = W.idxOf w := fun hw => by rw [fid, wd_idx hw]
  have once : (E.map (wd W)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact h.nodup.imp_of_mem fun ha hb q r => q (wd_inj (h.good _ ha).2 (h.good _ hb).2 r)
  have every' : ∀ w, w ∈ E.map (wd W) ↔ w ∈ W := by
    intro w; rw [List.mem_map]
    exact ⟨fun ⟨k, h1, h2⟩ => h2 ▸ wd_mem (h.good k h1).1, fun hw => ⟨W.idxOf w, every _ (List.idxOf_lt_length_iff.2 hw) (hf hw), wd_idx hw⟩⟩
  have loops : ∀ c ∈ all.map (fun c => c.map (wd W)), Loop W c := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact (rg d hd).loop
  have before : ∀ p ∈ pairs W, p.1 ≠ p.2 → (E.map (wd W)).idxOf p.1 < (E.map (wd W)).idxOf p.2 ∨ ∃ c ∈ all.map (fun c => c.map (wd W)), c.head? = some p.2 := by
    intro p hp ne
    obtain ⟨t, h1, h2, h3⟩ := (mem_pairs W p).1 hp
    have k1 := every _ (fid_lt (W := W) (k := 2 * t + 1) h1) (hf (wd_mem h1))
    obtain ⟨u, v, huv⟩ := List.append_of_mem k1
    have pr : Pred W (fid W (2 * t)) (fid W (2 * t + 1)) := ⟨t, h1, rfl, rfl, fun q => ne (by rw [← h2, ← h3, ← wd_fid (W := W) (k := 2 * t) (by omega), q, wd_fid h1])⟩
    rcases h.order u _ v huv _ pr with hu | forced
    · refine .inl ?_
      have nd := h.nodup; rw [huv, List.nodup_append] at nd
      have w1 : p.1 ∈ u.map (wd W) := List.mem_map.2 ⟨_, hu, by rw [wd_fid (by omega), h2]⟩
      have w2 : p.2 ∉ u.map (wd W) := fun q => by
        obtain ⟨k, q1, q2⟩ := List.mem_map.1 q
        have : k = fid W (2 * t + 1) := wd_inj (h.good k (by rw [huv]; simp [q1])).2 (h.good _ k1).2 (by rw [q2, wd_fid h1, h3])
        exact nd.2.2 k q1 _ (by simp) this
      rw [huv, List.map_append, List.idxOf_append, List.idxOf_append, if_pos w1, if_neg w2, List.map_cons, wd_fid h1, h3]
      have := List.idxOf_lt_length_iff.2 w1; simp at this ⊢; omega
    · refine .inr ?_
      obtain ⟨c, hc, hd⟩ := List.mem_map.1 forced
      refine ⟨c.map (wd W), List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
      cases c with
      | nil => exact absurd rfl (rg _ hc).ne
      | cons a r =>
        simp only [List.headD_cons] at hd
        rw [List.map_cons, List.head?_cons, hd, wd_fid h1, h3]
  refine ⟨once, every', loops, before, fun e => ?_, fun ⟨o', ho⟩ => ?_⟩
  · refine ⟨E.map (wd W), once, every', fun p hp ne => ?_⟩
    rcases before p hp ne with q | ⟨c, hc, _⟩
    · exact q
    · rw [e] at hc; simp at hc
  · cases hc : all.map (fun c => c.map (wd W)) with
    | nil => rfl
    | cons c r => exact absurd ⟨o', ho⟩ (loops c (by rw [hc]; simp)).no_order
/-- the right options are `-w` only and no operand (the launcher turns a file operand into stdin). With an even number of words the
program writes a right order, then the cycles to stderr, then the status; else, and for wrong options, nothing and status 1 -/
theorem tsort_correct (args : List (List UInt8)) (inp : List UInt8) (h : Fine args [] inp) :
    match only (options [119] [] [] args) with
    | some l => if (tokens inp).length % 2 = 0 then ∃ o cys, Answer (tokens inp) o cys ∧
        m (block args [] inp) = o.flatMap (· ++ [10]) ++ [0] ++ cys.flatMap line ++ [code (has 119 l) cys.length]
      else m (block args [] inp) = [0, 1]
    | none => m (block args [] inp) = [0, 1] := by
  have op := fun q => opt_eq (f := 0x77) (w := 0) (F := [119]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at (show ([] : List (List UInt8)).length = 0 from rfl) h
  have hb := (block_at h).1
  have hs := h.size
  generalize block args [] inp = x at *
  have h1 := (op 0).bad hb (by decide)
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  have wrong : (optOf x 0x77 0 0).ops ≠ argsEnd x → m x = [0, 1] := fun q => by rw [m, if_pos (by simpa using q)]; rfl
  match ho : options [119] [] [] args with
  | none => rw [ho] at h1; exact wrong fun q => by simpa using h1.1 q
  | some (l, o :: ops) => rw [ho] at h1; exact wrong fun q => by simpa using h1.1 q
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have flag := (op 119).flag
    simp only [show UInt8.toUInt64 119 = 119 from rfl] at flag
    simp only [only]
    have hl : inp.length < x.length := by
      have := hi.le; have := hi.2.1
      have a : 0 < (argsEnd x).toNat := by have := hb.le; simp at this; omega
      rw [this] at *; simp at *; omega
    have hx : (tokens inp).length ≤ len' x := by have := tokens_le inp; unfold len'; omega
    obtain ⟨S, s1, s2, s3⟩ := words1_eq inp.length inp (len' x) x (argsEnd x) (len x) [] (Nat.le_refl _) hi.fuel hi
    generalize hW : tokens inp = W at *
    have hN : W.length < 2 ^ 40 := by unfold len' at hx; omega
    have hw : ∀ k, k < W.length → At x (len x) (S.getD k 0) (wd W k) := fun k hk => s3 k (by omega)
    have sz : bsize S = u64 W.length := UInt64.toNat_inj.1 (by rw [bsize_eq _ (by omega), u64_nat (by omega), s2])
    have odd : (u64 W.length % 2 == 1) = decide (W.length % 2 = 1) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, u64_nat (show W.length < 2 ^ 60 by omega), UInt64.reduceToNat]
    rw [List.nil_append] at s1
    have n0 : ¬ ((optOf x 0x77 0 0).ops != argsEnd x) = true := by simp [h1]
    by_cases he : W.length % 2 = 0
    case neg =>
      rw [if_neg he, m, if_neg n0]
      simp only [show bnew = [] from rfl, s1, sz, odd, decide_eq_true_eq]
      rw [if_pos (show W.length % 2 = 1 by omega)]; rfl
    rw [if_pos he, m, if_neg n0]
    simp only [show bnew = [] from rfl, s1, sz, odd, decide_eq_true_eq]
    rw [if_neg (show ¬ W.length % 2 = 1 by omega)]
    have f0 := firsts_eq s2 hN hw hx (len' x) 0 (Nat.zero_le _) (by omega)
    have f0 : firsts (len' x) x 0 (u64 W.length) (len x) S = S ++ (List.range W.length).map (fun k => u64 (fid W k)) := by rw [List.range_zero, List.map_nil, List.append_nil] at f0; exact f0
    have b0 : zeros1 (len' x) x (u64 W.length) (firsts (len' x) x 0 (u64 W.length) (len x) S) = buf W S [] := by
      rw [f0, zeros1_eq _ _ _ _ hx (by omega), buf]; simp [List.map_const']
    obtain ⟨E, all, e1, e2, e3, e4, e5⟩ := rounds_eq s2 hN he x (by have := tokens_le inp; rw [hW] at this; unfold len'; omega) (len' x) [] [] ⟨by simp, by simp, by simp⟩ (by simp [heads]) (by simp [heads]) (by simp)
      (by have := tokens_le inp; rw [hW] at this; unfold len'; simp; omega)
    have e1 : rounds (len' x) x (u64 W.length) (buf W S []) [] 0 = { b := buf W S E, r := enc W.length all, w := u64 all.length } := e1
    rw [b0, e1]
    have l1 := e2.len
    have c3 : u64 W.length + u64 W.length + u64 W.length = u64 (3 * W.length + 0) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega)
    have pr := print_eq s2 hN hw (heads all) E e2 (len' x) 0 [] (Nat.zero_le _) (by omega)
    have el := enc_length W.length all (fun c hc => (e4 c hc).short)
    have W31 : W.length < 2 ^ 31 := by
      have := tokens_half inp; rw [hW] at this
      have : x.length < 2 ^ 32 := hs
      omega
    have el2 : (enc W.length all).length < 2 ^ 63 := by
      have : all.length * (W.length + 1) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have tl := tell_eq (E := E) s2 hN hw all [] 9223372036854775807 (o := put (List.drop 0 E |>.map (wd W) |>.flatMap (· ++ [10])) 0) e4 (.inl rfl) (by simpa using el2) (by omega)
    have tl : tell 9223372036854775807 x 0 (u64 W.length) (len x) (buf W S E) (enc W.length all) (put (List.flatMap (· ++ [10]) (E.map (wd W))) 0)
        = put (List.flatMap (· ++ [10]) (E.map (wd W))) 0 ++ all.flatMap (fun c => line (c.map (wd W))) := tl
    have pr : print (len' x) x (u64 W.length + u64 W.length + u64 W.length) (len x) (buf W S E) [] = (E.map (wd W)).flatMap (· ++ [10]) := by rw [c3, pr]; rfl
    simp only [pr, tl]
    refine ⟨_, _, answer e2 e3 e4, ?_⟩
    have z : (u64 all.length == 0) = decide (all.length = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, u64_nat (show all.length < 2 ^ 60 by omega), UInt64.reduceToNat]
    have lt : (u64 all.length < 124) = (all.length < 124) := by rw [lt64, u64_nat (by omega)]; rfl
    have st : (if (u64 all.length == 0) = true then 0 else if ((optOf x 0x77 0 119).val == 0) = true then 1 else if u64 all.length < 124 then u64 all.length else 124 : UInt64).toUInt8
        = code (has 119 l) all.length := by
      have v : ((optOf x 0x77 0 119).val == 0) = !has 119 l := by
        cases q : ((optOf x 0x77 0 119).val == 0) <;> cases r : has 119 l <;> simp [q, r] at flag ⊢
      simp only [z, v, decide_eq_true_eq, lt, code]
      by_cases a : all.length = 0
      · simp [a]
      rw [if_neg a, if_neg a]
      cases has 119 l
      · rfl
      simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      by_cases b : all.length < 124
      · rw [if_pos b, Nat.min_eq_left (by omega)]
        apply UInt8.toNat_inj.1; simp [u64]
      · rw [if_neg b, Nat.min_eq_right (by omega)]; rfl
    simp only [put, st, List.length_map, List.flatMap_map]; rfl
