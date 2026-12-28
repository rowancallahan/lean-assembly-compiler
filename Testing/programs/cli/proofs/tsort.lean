-- uses: Text CellList Slice Same Block
/-! Several orders can be right, so there is no `spec` that says the output. The theorem says what a right order is, and that the program writes one if there is one. -/
def blank? (b : UInt8) : Bool := b == 32 || b == 9 || b == 10
/-- the words of a text -/
def tokens (l : List UInt8) : List (List UInt8) := (cells blank? [] l).filter (· ≠ [])
def pairs : List (List UInt8) → List (List UInt8 × List UInt8) | a :: b :: l => (a, b) :: pairs l | _ => []
/-- `o` has each word of `W` once, and for each pair the first word before the second -/
structure Order (W o : List (List UInt8)) : Prop where
  once : o.Nodup
  all : ∀ w, w ∈ o ↔ w ∈ W
  before : ∀ p ∈ pairs W, p.1 ≠ p.2 → o.idxOf p.1 < o.idxOf p.2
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
structure Sound (W : List (List UInt8)) (E : List Nat) : Prop where
  nodup : E.Nodup
  good : ∀ k ∈ E, k < W.length ∧ fid W k = k
  order : ∀ u k v, E = u ++ k :: v → ∀ a, Pred W a k → a ∈ u
omit hS hN in
theorem Sound.len {E} (h : Sound W E) : E.length ≤ W.length := by
  have := h.nodup.length_le_of_subset (l₂ := List.range W.length) (fun k hk => List.mem_range.2 (h.good k hk).1); simpa using this
theorem pass_eq (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length ≤ len' x) (n : Nat) : ∀ (k : Nat) (E : List Nat), Sound W E → k ≤ W.length → W.length ≤ k + n →
    ∃ E2, pass n x (u64 k) (u64 W.length) (buf W S E) = buf W S (E ++ E2) ∧ Sound W (E ++ E2) ∧ (E2 = [] → ∀ i, k ≤ i → i < W.length → fid W i = i → i ∉ E → ¬ Ready W E i) := by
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
        have h' : Sound W (E ++ [k]) := by
          refine ⟨by rw [List.nodup_append]; exact ⟨h.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun q => r.1.2 (q ▸ ha)⟩, ?_, ?_⟩
          · intro j hj; rcases List.mem_append.1 hj with hj | hj
            · exact h.good j hj
            · simp at hj; subst hj; exact ⟨q, r.1.1⟩
          · intro u j v huv a ha
            rcases List.eq_nil_or_concat v with rfl | ⟨v', z, rfl⟩
            · obtain ⟨e1, e2⟩ := List.append_inj' huv rfl
              simp at e2; subst e2; subst e1; exact r.2 a ha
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
theorem passes_eq (he : W.length % 2 = 0) (x : List UInt8) (hx : W.length ≤ len' x) (n : Nat) : ∀ (E : List Nat), Sound W E → W.length < E.length + n →
    ∃ E', passes n x (u64 W.length) (buf W S E) = buf W S E' ∧ Sound W E' ∧ ∀ i, i < W.length → fid W i = i → i ∉ E' → ¬ Ready W E' i := by
  induction n with
  | zero => intro E h hn; have := h.len; omega
  | succ n ih =>
    intro E h hn
    obtain ⟨E2, p1, p2, p3⟩ := pass_eq hS hN he x hx (len' x) 0 E h (Nat.zero_le _) (by omega)
    have p1 : pass (len' x) x 0 (u64 W.length) (buf W S E) = buf W S (E ++ E2) := p1
    have l1 := h.len; have l2 := p2.len
    rw [passes]; simp only [p1]
    have sz : (bsize (buf W S (E ++ E2)) == bsize (buf W S E)) = decide (E2 = []) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, size_buf hS hN _ l1, size_buf hS hN _ l2, List.length_append]
      exact ⟨fun q => List.eq_nil_of_length_eq_zero (by omega), fun q => by subst q; simp⟩
    rw [sz]
    by_cases q : E2 = []
    · rw [if_pos (by simpa using q)]; refine ⟨_, rfl, p2, ?_⟩
      subst q; simp only [List.append_nil]; exact fun i => p3 rfl i (Nat.zero_le _)
    · rw [if_neg (by simpa using q)]; have := List.length_pos_iff.2 q
      exact ih _ p2 (by simp only [List.length_append]; omega)
theorem left_eq (E) (x : List UInt8) (n : Nat) : ∀ k, k ≤ W.length → W.length ≤ k + n → (left n x (u64 k) (u64 W.length) (buf W S E) = 1 ↔ ∃ i, k ≤ i ∧ i < W.length ∧ fid W i = i ∧ i ∉ E) := by
  induction n with
  | zero => intro k _ hn; simp only [left, show ((0 : UInt64) = 1) = False from by simp, false_iff]; rintro ⟨i, h1, h2, _⟩; omega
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
      rw [get2 hS hN E q a1, get3 hS hN E q a2, next]
      simp only [e1, e3, Bool.and_eq_true, decide_eq_true_eq]
      split
      · rename_i r; simp only [true_iff]; exact ⟨k, Nat.le_refl _, q, r⟩
      · rename_i r; rw [ih (k + 1) (by omega) (by omega)]
        refine ⟨fun ⟨i, h1, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, h1, h2, h3⟩ => ⟨i, ?_, h2, h3⟩⟩
        rcases Nat.lt_or_ge k i with p | p
        · exact p
        · obtain rfl : i = k := by omega
          exact absurd h3 r
    · rw [if_pos (by simp [lt, q])]; simp only [show ((0 : UInt64) = 1) = False from by simp, false_iff]; rintro ⟨i, h1, h2, _⟩; omega
theorem print_eq {x e} (hw : ∀ k, k < W.length → At x e (S.getD k 0) (wd W k)) (E) (hE : Sound W E) (n : Nat) : ∀ (k : Nat) (o : List UInt8), k ≤ E.length → E.length ≤ k + n →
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
theorem Sound.order_of {W E} (h : Sound W E) (all : ∀ i, i < W.length → fid W i = i → i ∈ E) : Order W (E.map (wd W)) := by
  have hf : ∀ {w}, w ∈ W → fid W (W.idxOf w) = W.idxOf w := fun hw => by rw [fid, wd_idx hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact h.nodup.imp_of_mem fun ha hb q r => q (wd_inj (h.good _ ha).2 (h.good _ hb).2 r)
  · intro w; rw [List.mem_map]
    exact ⟨fun ⟨k, h1, h2⟩ => h2 ▸ wd_mem (h.good k h1).1, fun hw => ⟨W.idxOf w, all _ (List.idxOf_lt_length_iff.2 hw) (hf hw), wd_idx hw⟩⟩
  · intro p hp ne
    obtain ⟨t, h1, h2, h3⟩ := (mem_pairs W p).1 hp
    have k1 := all _ (fid_lt (W := W) (k := 2 * t + 1) h1) (hf (wd_mem h1))
    obtain ⟨u, v, huv⟩ := List.append_of_mem k1
    have pr : Pred W (fid W (2 * t)) (fid W (2 * t + 1)) := ⟨t, h1, rfl, rfl, fun q => ne (by rw [← h2, ← h3, ← wd_fid (W := W) (k := 2 * t) (by omega), q, wd_fid h1])⟩
    have hu := h.order u _ v huv _ pr
    have nd := h.nodup; rw [huv, List.nodup_append] at nd
    have w1 : p.1 ∈ u.map (wd W) := List.mem_map.2 ⟨_, hu, by rw [wd_fid (by omega), h2]⟩
    have w2 : p.2 ∉ u.map (wd W) := fun q => by
      obtain ⟨k, q1, q2⟩ := List.mem_map.1 q
      have : k = fid W (2 * t + 1) := wd_inj (h.good k (by rw [huv]; simp [q1])).2 (h.good _ k1).2 (by rw [q2, wd_fid h1, h3])
      exact nd.2.2 k q1 _ (by simp) this
    rw [huv, List.map_append, List.idxOf_append, List.idxOf_append, if_pos w1, if_neg w2, List.map_cons, wd_fid h1, h3]
    have := List.idxOf_lt_length_iff.2 w1; simp at this ⊢; omega
/-- if every word that is left waits for another one that is left, there is no order -/
theorem no_order {W E} (h : ∀ i, i < W.length → fid W i = i → i ∉ E → ¬ Ready W E i) {i} (h1 : i < W.length) (h2 : fid W i = i) (h3 : i ∉ E) : ¬ ∃ o, Order W o := by
  rintro ⟨o, ho⟩
  have : ∀ (n i : Nat), i < W.length → fid W i = i → i ∉ E → o.idxOf (wd W i) = n → False := by
    intro n; induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i h1 h2 h3 hn
      obtain ⟨a, ha⟩ := Classical.not_forall.1 (h i h1 h2 h3)
      obtain ⟨⟨t, t1, t2, t3, t4⟩, ha⟩ := Classical.not_imp.1 ha
      have al : a < W.length := by rw [← t2]; exact fid_lt (by omega)
      have wa : wd W (2 * t) = wd W a := by rw [← t2, wd_fid (by omega)]
      have wi : wd W (2 * t + 1) = wd W i := by rw [← t3, wd_fid t1]
      have fa : fid W a = a := by rw [fid, ← wa]; exact t2
      have := ho.before (wd W a, wd W i) ((mem_pairs W _).2 ⟨t, t1, wa, wi⟩) (fun q => t4 (wd_inj fa h2 q))
      exact ih _ (by rw [← hn]; exact this) a al fa ha rfl
  exact this _ i h1 h2 h3 rfl
/-- with an even number of words: a right order, or status 1 and there is none; else status 1 -/
theorem tsort_correct (args : List (List UInt8)) (inp : List UInt8) (h : Fine args [] inp) :
    if args = [] ∧ (tokens inp).length % 2 = 0 then (∃ o, Order (tokens inp) o ∧ m (block args [] inp) = 0 :: o.flatMap (· ++ [10])) ∨ ((¬ ∃ o, Order (tokens inp) o) ∧ m (block args [] inp) = [1]) else m (block args [] inp) = [1] := by
  have hs := h.size; have hc := h.count
  have x1 : block args [] inp = args.length.toUInt8 :: (words args ++ inp) := by simp [block]
  by_cases ha : args = []
  · subst ha
    have x1 : block [] [] inp = 0 :: inp := by simpa [words] using x1
    generalize block [] [] inp = x at *
    have hi : Seg x 1 (len x) inp := ((Seg.all x hs).of_eq x1).cons.2.2.1
    have r0 : rd x 0 = 0 := ((Seg.all x hs).of_eq x1).cons.2.1
    have hx' : x.length = inp.length + 1 := by rw [x1]; rfl
    have hx : (tokens inp).length ≤ len' x := by have := tokens_le inp; unfold len'; omega
    obtain ⟨S, s1, s2, s3⟩ := words1_eq inp.length inp (len' x) x 1 (len x) [] (Nat.le_refl _) hi.fuel hi
    simp only [true_and]
    generalize hW : tokens inp = W at *
    have hN : W.length < 2 ^ 40 := by unfold len' at hx; omega
    have hw : ∀ k, k < W.length → At x (len x) (S.getD k 0) (wd W k) := fun k hk => s3 k (by omega)
    have sz : bsize S = u64 W.length := UInt64.toNat_inj.1 (by rw [bsize_eq _ (by omega), u64_nat (by omega), s2])
    have odd : (u64 W.length % 2 == 1) = decide (W.length % 2 = 1) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, u64_nat (show W.length < 2 ^ 60 by omega), UInt64.reduceToNat]
    rw [List.nil_append] at s1
    have n0 : ¬ (rd x 0 != 0) = true := by simp [r0]
    by_cases he : W.length % 2 = 0
    · rw [if_pos he, m, if_neg n0]
      simp only [show bnew = [] from rfl, s1, sz, odd, decide_eq_true_eq]
      rw [if_neg (show ¬ W.length % 2 = 1 by omega)]
      have f0 := firsts_eq s2 hN hw hx (len' x) 0 (Nat.zero_le _) (by omega)
      have f0 : firsts (len' x) x 0 (u64 W.length) (len x) S = S ++ (List.range W.length).map (fun k => u64 (fid W k)) := by rw [List.range_zero, List.map_nil, List.append_nil] at f0; exact f0
      have b0 : zeros1 (len' x) x (u64 W.length) (firsts (len' x) x 0 (u64 W.length) (len x) S) = buf W S [] := by
        rw [f0, zeros1_eq _ _ _ _ hx (by omega), buf]; simp [List.map_const']
      obtain ⟨E, e1, e2, e3⟩ := passes_eq s2 hN he x hx (len' x) [] ⟨by simp, by simp, by simp⟩ (by have := tokens_le inp; rw [hW] at this; unfold len'; simp; omega)
      rw [b0, e1]
      have lf := left_eq s2 hN E x (len' x) 0 (Nat.zero_le _) (by omega)
      have lf : left (len' x) x 0 (u64 W.length) (buf W S E) = 1 ↔ _ := lf
      by_cases q : ∃ i, 0 ≤ i ∧ i < W.length ∧ fid W i = i ∧ i ∉ E
      · rw [if_pos (by simpa using lf.2 q)]
        obtain ⟨i, _, i1, i2, i3⟩ := q
        exact .inr ⟨no_order e3 i1 i2 i3, rfl⟩
      · rw [if_neg (by simpa using mt lf.1 q)]
        have all : ∀ i, i < W.length → fid W i = i → i ∈ E := fun i h1 h2 => Classical.byContradiction fun h3 => q ⟨i, Nat.zero_le _, h1, h2, h3⟩
        refine .inl ⟨_, e2.order_of all, ?_⟩
        have c3 : u64 W.length + u64 W.length + u64 W.length = u64 (3 * W.length + 0) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, UInt64.toNat_add, u64_nat (by omega), u64_nat (by omega)]; omega)
        have l1 := e2.len
        rw [c3, print_eq s2 hN hw E e2 (len' x) 0 _ (Nat.zero_le _) (by omega)]; rfl
    · rw [if_neg he, m, if_neg n0]
      simp only [show bnew = [] from rfl, s1, sz, odd, decide_eq_true_eq]
      rw [if_pos (show W.length % 2 = 1 by omega)]; rfl
  · rw [if_neg (fun q => ha q.1)]
    generalize hxx : block args [] inp = x at *
    have r0 : rd x 0 = args.length.toUInt8.toUInt64 := ((Seg.all x hs).of_eq x1).cons.2.1
    have : ¬ args.length = 0 := fun q => ha (List.eq_nil_of_length_eq_zero q)
    rw [m, if_pos (by rw [r0]; simp; intro q; have := congrArg UInt64.toNat q; simp at this; omega)]; rfl
