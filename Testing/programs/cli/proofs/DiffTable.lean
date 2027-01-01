-- uses: DiffPath Cell
/-! ## The lines in the buffer `p` -/
/-- from place `n` on the buffer has the starts of the lines `L`, and then the end of the last one -/
def Starts (x : List UInt8) (p : Buf) (n : Nat) (L : List Line) : Prop := ∀ k (h : k < L.length), Seg x (p.getD (n + k) 0) (p.getD (n + k + 1) 0) L[k] ∧ L[k] ≠ []
theorem starts_eq {x e} (l : List UInt8) : ∀ (n : Nat) (i : UInt64) (b : Buf), Seg x i e l → l.length < n → ∃ q, starts n x i e b = b ++ q ∧ q.length = (cuts l).length + 1 ∧ q.getD 0 0 = i ∧ Starts x q 0 (cuts l) := by
  induction l using byLines with
  | nil =>
    intro n i b h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨[e], by rw [starts, if_neg h.nil]; rfl, rfl, h.nil_eq.symm, fun k h => by simp [cuts] at h⟩
  | more l hl ih =>
    intro n i b h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨c, d, h1, h5, c1, c2, c3⟩ := line_cut h hl
    have h4 : d.length < l.length := by have := congrArg List.length c2; have := List.length_pos_iff.2 c3; simp at *; omega
    obtain ⟨q, q1, q2, q3, q4⟩ := ih d h4 n _ (bpush b i) h5 (by omega)
    refine ⟨i :: q, by rw [starts, if_pos (h.pos hl), q1]; simp [bpush], by rw [c1]; simp [q2], rfl, fun k hk => ?_⟩
    cases k with
    | zero =>
      rw [show (i :: q).getD (0 + 0) 0 = i from rfl, show (i :: q).getD (0 + 0 + 1) 0 = q.getD 0 0 from rfl, q3]
      simp only [c1, List.getElem_cons_zero]; exact ⟨h1, c3⟩
    | succ k =>
      have := q4 k (by rw [c1] at hk; simpa using hk)
      simp only [c1, List.getElem_cons_succ]
      rw [Nat.zero_add] at this ⊢; exact this
/-- the buffer has the lines of both files -/
structure Lines (x : List UInt8) (p : Buf) (A B : List Line) : Prop where
  one : Starts x p 0 A
  two : Starts x p (A.length + 1) B
  few : A.length + B.length < 2 ^ 33
/-- what -b asks for stands behind all that -/
def folds (p : Buf) : Bool := p.getD (p.length - 1) 0 == 1
/-- the buffer has the lines of two files, and `A` and `B` are what is compared of them -/
def Both (x : List UInt8) (p : Buf) (A B : List Line) : Prop := ∃ A0 B0, Lines x p A0 B0 ∧ 0 < p.length ∧ p.length < 2 ^ 40 ∧ A = A0.map (key (folds p)) ∧ B = B0.map (key (folds p))
theorem Both.few {x p A B} (h : Both x p A B) : A.length + B.length < 2 ^ 33 := by
  obtain ⟨A0, B0, h, _, _, rfl, rfl⟩ := h; simpa using h.few
theorem space_byte : ∀ c : UInt8, (space c.toUInt64 == 1) = isSpace c := allBytes (by decide)
theorem blank_byte' : ∀ c : UInt8, (blank c.toUInt64 == 1) = isBlank c ∧ (blank c.toUInt64 == 0) = !isBlank c := allBytes (by decide)
theorem trimmed_eq {x i} (r : List UInt8) : ∀ (n : Nat) (e : UInt64), Seg x i e r.reverse → r.length < n → Seg x i (trimmed n x i e) (r.dropWhile isSpace).reverse := by
  induction r with
  | nil =>
    intro n e h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have : Seg x i e [] := h
    rw [trimmed, if_neg (by simp [this.nil])]; exact h
  | cons c r ih =>
    intro n e h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [List.reverse_cons] at h
    obtain ⟨h1, h2, h3⟩ := h.snoc
    rw [trimmed, h2, space_byte, List.dropWhile_cons]
    by_cases q : isSpace c = true
    · rw [if_pos (by simp [h1, q]), if_pos q]; exact ih n (e - 1) h3 (by simpa using hn)
    · rw [if_neg (by simp [q]), if_neg q, List.reverse_cons]; exact h
theorem skip_eq {x e} (l : List UInt8) : ∀ (n : Nat) (i : UInt64), Seg x i e l → l.length < n → Seg x (skip n x i e) e (l.dropWhile isBlank) := by
  induction l with
  | nil =>
    intro n i h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [skip, if_neg (by simp [h.nil])]; exact h
  | cons c l ih =>
    intro n i h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    rw [skip, h2, (blank_byte' c).1, List.dropWhile_cons]
    by_cases q : isBlank c = true
    · rw [if_pos (by simp [h1, q]), if_pos q]; exact ih n (i + 1) h3 (by simpa using hn)
    · rw [if_neg (by simp [q]), if_neg q]; exact h
theorem collapse_blank (c : UInt8) (l : List UInt8) (h : isBlank c = true) : collapse (c :: l) = 32 :: collapse (l.dropWhile isBlank) := by rw [collapse, if_pos h]
theorem collapse_other (c : UInt8) (l : List UInt8) (h : ¬ isBlank c = true) : collapse (c :: l) = c :: collapse l := by rw [collapse, if_neg h]
theorem collapse_nil (l : List UInt8) : collapse l = [] ↔ l = [] := by
  cases l with
  | nil => simp [collapse]
  | cons c l => rw [collapse]; split <;> simp
theorem alike_eq {x e d} (n : Nat) : ∀ (a b : List UInt8) (i j : UInt64), Seg x i e a → Seg x j d b → a.length < n → alike n x i e j d = if collapse a = collapse b then 1 else 0 := by
  induction n with
  | zero => intro a b i j _ _ h; omega
  | succ n ih =>
    intro a b i j h h' hn
    rw [alike]
    cases a with
    | nil =>
      cases b with
      | nil => rw [if_neg (by simp [h.nil]), if_neg (by simp [h.nil, h'.nil])]; simp
      | cons c b =>
        have := h'.cons.1
        rw [if_neg (by simp [h.nil]), if_pos (by simp [this]), if_neg (fun q => by rw [show collapse [] = [] by simp [collapse]] at q; have := (collapse_nil _).1 q.symm; cases this)]
    | cons c a =>
      obtain ⟨h1, h2, h3, _⟩ := h.cons
      cases b with
      | nil =>
        rw [if_neg (by simp [h'.nil]), if_pos (by simp [h1]), if_neg (fun q => by rw [show collapse [] = [] by simp [collapse]] at q; have := (collapse_nil _).1 q; cases this)]
      | cons c' b =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [if_pos (by simp [h1, g1]), h2, g2, (blank_byte' c).1, (blank_byte' c').1, (blank_byte' c).2]
        simp only [List.length_cons] at hn
        by_cases q : isBlank c = true ∧ isBlank c' = true
        · have la := dropWhile_le isBlank a
          have N : (1099511627776 : Nat) = 1099511627776 := rfl
          have fa : a.length < 1099511627776 := by have := h3.le; omega
          have fb : b.length < 1099511627776 := by have := g3.le; omega
          rw [if_pos (by simp [q.1, q.2]), ih _ _ _ _ (skip_eq a _ _ h3 fa) (skip_eq b _ _ g3 fb) (by omega), collapse_blank _ _ q.1, collapse_blank _ _ q.2]
          simp
        · rw [if_neg (by simpa using q)]
          by_cases same : c = c' ∧ ¬ isBlank c = true
          · obtain ⟨rfl, nb⟩ := same
            rw [if_pos (by simp [nb]), ih a b _ _ h3 g3 (by omega), collapse_other _ _ nb, collapse_other _ _ nb]
            simp
          · rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, u8c, Bool.not_eq_true']; intro r; exact same ⟨r.1, by simp [r.2]⟩), if_neg]
            intro r
            by_cases b1 : isBlank c = true
            · have b2 : ¬ isBlank c' = true := fun b2 => q ⟨b1, b2⟩
              rw [collapse_blank _ _ b1, collapse_other _ _ b2, List.cons.injEq] at r
              exact b2 (by rw [← r.1]; decide)
            · by_cases b2 : isBlank c' = true
              · rw [collapse_other _ _ b1, collapse_blank _ _ b2, List.cons.injEq] at r
                exact b1 (by rw [r.1]; decide)
              · rw [collapse_other _ _ b1, collapse_other _ _ b2, List.cons.injEq] at r
                exact same ⟨r.1, b1⟩
theorem equal_eq {x p A B} (h : Both x p A B) {a i j : UInt64} (ha : a.toNat = A.length) (hi : i.toNat < A.length) (hj : j.toNat < B.length) : (equal x p a i j == 1) = decide (A[i.toNat] = B[j.toNat]) := by
  obtain ⟨A0, B0, h, p0, pl, rfl, rfl⟩ := h
  simp only [List.length_map] at ha hi hj
  have hf := h.few
  have g : ∀ u : UInt64, bget p u = p.getD u.toNat 0 := fun _ => rfl
  have e1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
  have e2 : (a + 1 + j).toNat = A0.length + 1 + j.toNat := by rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
  have e3 : (a + 2 + j).toNat = A0.length + 1 + j.toNat + 1 := by rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; simp; omega
  have h1 := (h.one i.toNat hi).1; have h2 := (h.two j.toNat hj).1
  rw [Nat.zero_add] at h1
  have last : bget p (bsize p - 1) = p.getD (p.length - 1) 0 := by
    have : (bsize p).toNat = p.length := size_at p (by omega)
    rw [g, sub_nat _ _ (by rw [this]; simp; omega), this]; rfl
  have fl : (bget p (bsize p - 1) == 1) = folds p := by rw [last]; rfl
  rw [equal]
  simp only [g, e1, e2, e3, List.getElem_map]
  rw [← g, fl]
  by_cases q : folds p = true
  case neg =>
    replace q : folds p = false := Bool.eq_false_iff.2 q
    simp only [q, Bool.false_eq_true, if_false]
    rw [same_seg h1 h2]
    by_cases q : A0[i.toNat] = B0[j.toNat] <;> simp [q, key]
  case pos =>
    simp only [q, if_true]
    have fit : ∀ {s e : UInt64} {l : List UInt8}, Seg x s e l → l.reverse.length < 1099511627776 := fun h => by have := h.le; simp only [List.length_reverse]; omega
    have t1 := trimmed_eq A0[i.toNat].reverse 1099511627776 _ (h1.of_eq (List.reverse_reverse _).symm) (fit h1)
    have t2 := trimmed_eq B0[j.toNat].reverse 1099511627776 _ (h2.of_eq (List.reverse_reverse _).symm) (fit h2)
    rw [alike_eq 1099511627776 _ _ _ _ t1 t2 (by
      have le := h1.le
      have d := dropWhile_le isSpace A0[i.toNat].reverse
      rw [List.length_reverse] at d ⊢; omega)]
    simp only [key, if_true]
    by_cases q : collapse (A0[i.toNat].reverse.dropWhile isSpace).reverse = collapse (B0[j.toNat].reverse.dropWhile isSpace).reverse <;> simp [q]
theorem slide_eq {x p A B} (h : Both x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (n : Nat) : ∀ (i j : UInt64), A.length - i.toNat < n → i.toNat ≤ A.length → j.toNat ≤ B.length → Slid A B i.toNat j.toNat (slide n x p a b i j).toNat := by
  have hf := h.few
  induction n with
  | zero => intro i j h; omega
  | succ n ih =>
    intro i j hn hi hj
    rw [slide]
    by_cases q : i.toNat < A.length ∧ j.toNat < B.length
    · rw [if_pos (by simp [lt64, ha, hb, q.1, q.2]), equal_eq h ha q.1 q.2]
      have e1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have e2 : (j + 1).toNat = j.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      by_cases z : A[i.toNat]'q.1 = B[j.toNat]'q.2
      · rw [if_pos (by simpa using z)]
        have r := ih (i + 1) (j + 1) (by omega) (by omega) (by omega)
        rw [e1, e2] at r
        generalize (slide n x p a b (i + 1) (j + 1)).toNat = s at r
        obtain ⟨r1, r2, r3, r4, r5⟩ := r
        refine ⟨by omega, r2, by omega, fun t ht => ?_, fun h h' => ?_⟩
        · cases t with
          | zero => exact ⟨q.1, q.2, z⟩
          | succ t =>
            obtain ⟨t1, t2, t3⟩ := r4 t (by omega)
            refine ⟨by omega, by omega, ?_⟩
            simp only [show i.toNat + (t + 1) = i.toNat + 1 + t by omega, show j.toNat + (t + 1) = j.toNat + 1 + t by omega]; exact t3
        · have := r5 h (by omega)
          simp only [show j.toNat + (s - i.toNat) = j.toNat + 1 + (s - (i.toNat + 1)) by omega]; exact this
      · rw [if_neg (by simpa using z)]
        exact ⟨Nat.le_refl _, hi, by omega, fun t ht => by omega, fun h h' => by simpa using z⟩
    · rw [if_neg (by simp [lt64, ha, hb]; omega)]
      exact ⟨Nat.le_refl _, hi, by omega, fun t ht => by omega, fun h h' => absurd ⟨h, by omega⟩ q⟩
/-! ## The table -/
/-- where row `d` begins -/
def tri : Nat → Nat
  | 0 => 0
  | d + 1 => tri d + d + 1
theorem tri_two (d : Nat) : 2 * tri d = d * (d + 1) := by
  induction d with | zero => rfl | succ d ih => rw [tri, Nat.mul_add, Nat.mul_add, ih]; simp only [Nat.mul_add, Nat.add_mul]; omega
theorem tri_mono {c d : Nat} (h : c ≤ d) : tri c ≤ tri d := by induction h with | refl => exact Nat.le_refl _ | step _ ih => rw [tri]; omega
theorem tri_lt {c d : Nat} (h : c < d) : tri c + c + 1 ≤ tri d := by have := tri_mono (show c + 1 ≤ d from h); rwa [tri] at this
theorem tri_big {d : Nat} (h : d ≤ 2000) : tri d ≤ 2001000 := by have := tri_mono h; rwa [show tri 2000 = 2001000 by have := tri_two 2000; omega] at this
/-- the first `n` numbers of the table are there, and right -/
structure Table (A B : List Line) (t : Buf) (n : Nat) : Prop where
  size : t.length = n
  right : ∀ d k, k ≤ d → tri d + k < n → CellIs A B d k (t.getD (tri d + k) 0).toNat
theorem getD_left (t s : Buf) (i : Nat) (h : i < t.length) : (t ++ s).getD i 0 = t.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right (t s : Buf) (i : Nat) (h : t.length ≤ i) : (t ++ s).getD i 0 = s.getD (i - t.length) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
theorem Table.push {A B t d k v} (h : Table A B t (tri d + k)) (hk : k ≤ d) (hv : CellIs A B d k v.toNat) : Table A B (bpush t v) (tri d + k + 1) := by
  refine ⟨by simp [bpush, h.size], fun d' k' h1 h2 => ?_⟩
  by_cases q : tri d' + k' < tri d + k
  · rw [bpush, getD_left _ _ _ (by rw [h.size]; exact q)]; exact h.right d' k' h1 q
  · have : tri d' + k' = tri d + k := by omega
    have : d' = d := by
      rcases Nat.lt_trichotomy d' d with r | r | r
      · have := tri_lt r; omega
      · exact r
      · have := tri_lt r; omega
    subst this
    have : k' = k := by omega
    subst this
    rw [bpush, getD_right _ _ _ (by rw [h.size]; exact Nat.le_refl _), h.size, Nat.sub_self]; exact hv
theorem CellIs.le {A B d k v} (h : CellIs A B d k v) : v ≤ A.length + 1 := by rcases h.place with h | ⟨_, _, h, _⟩ <;> omega
theorem least_nat (p q : UInt64) : (least p q).toNat = min p.toNat q.toNat := by rw [least]; split <;> rename_i h <;> rw [lt64] at h <;> omega
theorem cell_eq {x p A B} (h : Both x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) {t : Buf} {o d k : UInt64} {D K : Nat} (hd : d.toNat = D) (hk : k.toNat = K) (hD : 0 < D ∧ D ≤ 2000) (hK : K ≤ D) (ho : o.toNat = tri (D - 1))
    (ht : Table A B t (tri D + K)) (hend : ¬ Near A B (D - 1) A.length B.length) : CellIs A B D K (cell x p t a b o d k).toNat := by
  have hf := h.few
  have tb := tri_big (show D - 1 ≤ 2000 by omega)
  have td : tri D = tri (D - 1) + D := by obtain ⟨E, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega); rfl
  -- the two numbers above
  obtain ⟨u, hu⟩ : ∃ u, u = (if k == 0 then 0 else bget t (o + k - 1) : UInt64) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (if k == d then 0 else bget t (o + k) : UInt64) := ⟨_, rfl⟩
  have u1 : K = 0 ∧ u.toNat = 0 ∨ 0 < K ∧ CellIs A B (D - 1) (K - 1) u.toNat := by
    by_cases q : K = 0
    · exact .inl ⟨q, by rw [hu, if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk, q]; rfl)]; rfl⟩
    · refine .inr ⟨by omega, ?_⟩
      have := ht.right (D - 1) (K - 1) (by omega) (by omega)
      rw [hu, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk]; exact q)]
      have e : (o + k - 1).toNat = tri (D - 1) + (K - 1) := by rw [sub_nat _ _ (by rw [add_nat _ _ (by omega)]; simp; omega), add_nat _ _ (by omega), ho, hk]; simp; omega
      show CellIs A B (D - 1) (K - 1) (t.getD (o + k - 1).toNat 0).toNat
      rw [e]; exact this
  have c1 : K = D ∧ c.toNat = 0 ∨ K < D ∧ CellIs A B (D - 1) K c.toNat := by
    by_cases q : K = D
    · exact .inl ⟨q, by rw [hc, if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk, hd, q])]; rfl⟩
    · refine .inr ⟨by omega, ?_⟩
      have := ht.right (D - 1) K (by omega) (by omega)
      rw [hc, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk, hd]; exact q)]
      have e : (o + k).toNat = tri (D - 1) + K := by rw [add_nat _ _ (by omega), ho, hk]
      show CellIs A B (D - 1) K (t.getD (o + k).toNat 0).toNat
      rw [e]; exact this
  refine cell_right hD.1 hK u1 c1 hend ?_
  have ul : u.toNat ≤ A.length + 1 ∧ (u.toNat ≠ 0 → 2 * K ≤ u.toNat + D) := by
    rcases u1 with ⟨_, h⟩ | ⟨h0, h⟩
    · omega
    · refine ⟨h.le, fun r => ?_⟩; rcases h.place with h | ⟨j, _, _, h⟩ <;> omega
  have cl : c.toNat ≤ A.length + 1 ∧ (c.toNat ≠ 0 → 2 * K ≤ c.toNat - 1 + D) := by
    rcases c1 with ⟨_, h⟩ | ⟨h0, h⟩
    · omega
    · refine ⟨h.le, fun r => ?_⟩; rcases h.place with h | ⟨j, _, _, h⟩ <;> omega
  clear u1 c1 hend ht
  rw [cell, ← hu, ← hc]
  simp only
  -- the larger of the two
  obtain ⟨g, hg⟩ : ∃ g, g = (if u == 0 then c else if u + 1 < c then c else u + 1 : UInt64) := ⟨_, rfl⟩
  have u0 : (u + 1).toNat = u.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
  have g1 : g.toNat = max (if u.toNat = 0 then 0 else u.toNat + 1) c.toNat := by
    rw [hg]
    by_cases q : u = 0
    · subst q; simp
    · have q' : u.toNat ≠ 0 := fun r => q (UInt64.toNat_inj.1 r)
      rw [if_neg (by simpa using q), if_neg q']
      split <;> rename_i r <;> rw [lt64, u0] at r <;> omega
  rw [← hg, start, ← g1]
  have k2 : (2 * k).toNat = 2 * K := by rw [UInt64.toNat_mul, hk]; simp; omega
  have ad : (a + d).toNat = A.length + D := by rw [add_nat _ _ (by omega), ha, hd]
  have bk : (b + 2 * k).toNat = B.length + 2 * K := by rw [add_nat _ _ (by omega), hb, k2]
  have cond : (g == 0 || decide (a + d < 2 * k) || decide (b + 2 * k < d)) = decide (g.toNat = 0 ∨ A.length + D < 2 * K ∨ B.length + 2 * K < D) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, lt64, k2, ad, bk, hd, ← UInt64.toNat_inj, or_assoc]; exact Iff.rfl
  simp only [cond, decide_eq_true_eq]
  by_cases q : g.toNat = 0 ∨ A.length + D < 2 * K ∨ B.length + 2 * K < D
  · rw [if_pos q, if_pos q]; exact .inl ⟨rfl, rfl⟩
  · rw [if_neg q, if_neg q]
    right
    have i1 : (least (g - 1) (least a (b + 2 * k - d))).toNat = min (g.toNat - 1) (min A.length (B.length + 2 * K - D)) := by
      rw [least_nat, least_nat, sub_nat _ _ (by simp; omega), sub_nat _ _ (by omega), ha, bk, hd]; rfl
    generalize least (g - 1) (least a (b + 2 * k - d)) = i at i1 ⊢
    have g2 : g.toNat ≤ A.length + 2 ∧ 2 * K ≤ g.toNat - 1 + D := by
      rw [g1] at q ⊢; by_cases r : u.toNat = 0
      · rw [if_pos r] at q ⊢; simp at q ⊢; omega
      · rw [if_neg r] at q ⊢; omega
    have j1 : (i + d - 2 * k).toNat = i.toNat + D - 2 * K := by rw [sub_nat _ _ (by rw [add_nat _ _ (by omega)]; omega), add_nat _ _ (by omega), hd, k2]
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [← hN]
    have sl := slide_eq h ha hb N i (i + d - 2 * k) (by omega) (by omega) (by omega)
    have s1 : (slide N x p a b i (i + d - 2 * k) + 1).toNat = (slide N x p a b i (i + d - 2 * k)).toNat + 1 := by rw [add_nat _ _ (by have := sl.inA; simp; omega)]; rfl
    refine ⟨i.toNat, by omega, ?_, by omega⟩
    rw [s1, Nat.add_sub_cancel, ← j1]; exact sl
/-- what comes out: the end is reached, first in this row; or row 2000 is done and it is not -/
def RowsAre (A B : List Line) (r : Rows) : Prop := 0 < r.d.toNat ∧ r.d.toNat ≤ 2000 ∧ ∃ n, Table A B r.t n ∧ tri r.d.toNat ≤ n ∧
  (r.ok = 1 ∧ Near A B r.d.toNat A.length B.length ∧ ¬ Near A B (r.d.toNat - 1) A.length B.length ∨ r.ok = 0 ∧ r.d.toNat = 2000 ∧ n = tri 2000 + 2001 ∧ ¬ Near A B 2000 A.length B.length)
theorem rows_eq {x p A B} (h : Both x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (n : Nat) : ∀ (o d k : UInt64) (t : Buf) (D K : Nat), d.toNat = D → k.toNat = K → 0 < D ∧ D ≤ 2000 → K ≤ D + 1 → o.toNat = tri (D - 1) → Table A B t (tri D + K) →
    ¬ Near A B (D - 1) A.length B.length → (∀ m, m < K → A.length + D = B.length + 2 * m → ¬ Near A B D A.length B.length) → (2001 - D) * 2003 + (D + 1 - K) < n → RowsAre A B (rows n x p a b o d k t) := by
  have hf := h.few
  induction n with
  | zero => intro o d k t D K _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro o d k t D K hd hk hD hK ho ht h1 h2 hn
    have tb := tri_big (show D - 1 ≤ 2000 by omega)
    have td : tri D = tri (D - 1) + D := by obtain ⟨E, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega); rfl
    rw [rows]
    by_cases q : K ≤ D
    · rw [if_pos (by rw [UInt64.le_iff_toNat_le]; omega)]
      have c := cell_eq h ha hb hd hk hD q ho ht h1
      simp only
      generalize cell x p t a b o d k = g at c ⊢
      have t' := ht.push q c
      have k2 : (2 * k).toNat = 2 * K := by rw [UInt64.toNat_mul, hk]; simp; omega
      have e1 : (a + d == b + 2 * k) = decide (A.length + D = B.length + 2 * K) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, add_nat _ _ (by omega), add_nat _ _ (by omega), k2, ha, hb, hd]
      have e2 : (g == a + 1) = decide (g.toNat = A.length + 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, add_nat _ _ (by simp; omega), ha]; rfl
      simp only [e1, e2, Bool.and_eq_true, decide_eq_true_eq]
      by_cases f : A.length + D = B.length + 2 * K ∧ g.toNat = A.length + 1
      · rw [if_pos f]
        refine ⟨by simp only [hd]; omega, by simp only [hd]; omega, _, t', by simp only [hd]; omega, .inl ⟨rfl, ?_, ?_⟩⟩
        · simp only [hd]; exact (c.mean _ _ (Nat.le_refl _) (Nat.le_refl _) f.1).2 (by omega)
        · simp only [hd]; exact h1
      · rw [if_neg f]
        refine ih o d (k + 1) _ D (K + 1) hd (by rw [add_nat _ _ (by simp; omega), hk]; rfl) hD (by omega) ho t' h1 (fun m hm hm' hn' => ?_) (by omega)
        by_cases r : m < K
        · exact h2 m r hm' hn'
        · have : m = K := by omega
          subst this
          have := (c.mean _ _ (Nat.le_refl _) (Nat.le_refl _) hm').1 hn'
          have := c.le
          exact f ⟨hm', by omega⟩
    · rw [if_neg (by rw [UInt64.le_iff_toNat_le]; omega)]
      have K1 : K = D + 1 := by omega
      subst K1
      have no : ¬ Near A B D A.length B.length := by
        intro hn'
        obtain ⟨e, e1, e2⟩ := hn'
        obtain ⟨m, m1, m2⟩ := e2.parity
        by_cases r : e = D
        · subst r; exact h2 m (by omega) m2 ⟨_, e1, e2⟩
        · exact h1 ⟨e, by omega, e2⟩
      by_cases r : D < 2000
      · rw [if_pos (by rw [lt64, hd]; exact r)]
        refine ih (o + d) (d + 1) 0 t (D + 1) 0 (by rw [add_nat _ _ (by simp; omega), hd]; rfl) rfl (by omega) (by omega) (by rw [add_nat _ _ (by omega), ho, hd]; simp; omega) (by rw [tri]; exact ht) (by simpa using no) (fun m hm => by omega) (by omega)
      · rw [if_neg (by rw [lt64, hd]; exact r)]
        have : D = 2000 := by omega
        subst this
        exact ⟨by simp only [hd]; omega, by simp only [hd]; omega, _, ht, by simp only [hd]; omega, .inr ⟨rfl, hd, rfl, no⟩⟩
theorem furthest_eq {t : Buf} {o d : UInt64} (ho : o.toNat + d.toNat < 2 ^ 60) (n : Nat) : ∀ (k q g : UInt64), d.toNat + 1 - k.toNat < n → k.toNat ≤ d.toNat + 1 → (g = 0 ∧ ∀ m, m < k.toNat → t.getD (o.toNat + m) 0 = 0) ∨ (g ≠ 0 ∧ q.toNat ≤ d.toNat ∧ g = t.getD (o.toNat + q.toNat) 0) →
    let r := furthest n t o d k q g
    (r.g = 0 ∧ ∀ m, m ≤ d.toNat → t.getD (o.toNat + m) 0 = 0) ∨ (r.g ≠ 0 ∧ r.k.toNat ≤ d.toNat ∧ r.g = t.getD (o.toNat + r.k.toNat) 0) := by
  induction n with
  | zero => intro k q g h; omega
  | succ n ih =>
    intro k q g hn hk h
    simp only [furthest]
    by_cases z : k.toNat ≤ d.toNat
    · rw [if_pos (by rw [UInt64.le_iff_toNat_le]; exact z)]
      have k1 : (k + 1).toNat = k.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have e : bget t (o + k) = t.getD (o.toNat + k.toNat) 0 := by show t.getD (o + k).toNat 0 = _; rw [add_nat _ _ (by omega)]
      rw [e]
      split
      · next c =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c
        exact ih _ _ _ (by omega) (by omega) (.inr ⟨c.1, z, rfl⟩)
      · next c =>
        refine ih _ _ _ (by omega) (by omega) ?_
        rcases h with ⟨rfl, h⟩ | h
        · refine .inl ⟨rfl, fun m hm => ?_⟩
          by_cases r : m < k.toNat
          · exact h m r
          · have : m = k.toNat := by omega
            subst this; simpa using c
        · exact .inr h
    · rw [if_neg (by rw [UInt64.le_iff_toNat_le]; exact z)]
      rcases h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, fun m hm => h2 m (by omega)⟩
      · exact .inr h
/-! ## The way back, and the marks -/
/-- the marks of a way: 1 for a line that goes, or that comes -/
def marksA : List Step → List UInt64
  | [] => []
  | .keep _ _ :: s => 0 :: marksA s
  | .swap d _ :: s => List.replicate d.length 1 ++ marksA s
def marksB : List Step → List UInt64
  | [] => []
  | .keep _ _ :: s => 0 :: marksB s
  | .swap _ a :: s => List.replicate a.length 1 ++ marksB s
theorem marksA_len (s) : (marksA s).length = (old s).length := by induction s with | nil => rfl | cons c s ih => cases c <;> simp [marksA, old, ih]
theorem marksB_len (s) : (marksB s).length = (new s).length := by induction s with | nil => rfl | cons c s ih => cases c <;> simp [marksB, new, ih]
/-- a line that goes, in front of a way -/
def addGone (l : Line) : List Step → List Step
  | .swap d a :: s => .swap (l :: d) a :: s
  | s => .swap [l] [] :: s
def addCome (l : Line) : List Step → List Step
  | .swap d a :: s => .swap d (l :: a) :: s
  | s => .swap [] [l] :: s
theorem addGone_is (l s) (h : tidy s) : old (addGone l s) = l :: old s ∧ new (addGone l s) = new s ∧ changes (addGone l s) = changes s + 1 ∧ tidy (addGone l s) ∧ marksA (addGone l s) = 1 :: marksA s ∧ marksB (addGone l s) = marksB s ∧ (Level id s → Level id (addGone l s)) := by
  match s, h with
  | [], _ => simp [addGone, old, new, changes, tidy, marksA, marksB, Level]
  | .keep k k' :: s, h => refine ⟨rfl, rfl, by simp [addGone, changes]; omega, ⟨.inl (by simp), .inr ⟨_, _, _, rfl⟩, h⟩, rfl, rfl, fun q => q⟩
  | .swap d a :: s, h => refine ⟨rfl, rfl, by simp [addGone, changes]; omega, ⟨.inl (by simp), h.2⟩, by simp [addGone, marksA, List.replicate_succ], rfl, fun q => q⟩
theorem addCome_is (l s) (h : tidy s) : old (addCome l s) = old s ∧ new (addCome l s) = l :: new s ∧ changes (addCome l s) = changes s + 1 ∧ tidy (addCome l s) ∧ marksA (addCome l s) = marksA s ∧ marksB (addCome l s) = 1 :: marksB s ∧ (Level id s → Level id (addCome l s)) := by
  match s, h with
  | [], _ => simp [addCome, old, new, changes, tidy, marksA, marksB, Level]
  | .keep k k' :: s, h => refine ⟨rfl, rfl, by simp [addCome, changes]; omega, ⟨.inr (by simp), .inr ⟨_, _, _, rfl⟩, h⟩, rfl, rfl, fun q => q⟩
  | .swap d a :: s, h => refine ⟨rfl, rfl, by simp [addCome, changes]; omega, ⟨.inr (by simp), h.2⟩, rfl, by simp [addCome, marksB, List.replicate_succ], fun q => q⟩
theorem ones_eq (n : Nat) : ∀ (k : UInt64) (f : Buf), k.toNat < n → ones n k f = f ++ List.replicate k.toNat 1 := by
  induction n with
  | zero => intro k f h; omega
  | succ n ih =>
    intro k f h; rw [ones]
    by_cases q : k = 0
    · subst q; simp
    · have : k.toNat ≠ 0 := fun r => q (UInt64.toNat_inj.1 r)
      rw [if_neg (by simpa using q), ih _ _ (by rw [sub_nat _ _ (by simp; omega)]; simp; omega), sub_nat _ _ (by simp; omega)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [hm]; simp [bpush, List.replicate_succ]
/-- the buffer with the marks of `s`, when `i` and `j` lines stand before it -/
def Marks (i j : Nat) (s : List Step) : Buf := List.replicate i 1 ++ (marksA s ++ (List.replicate j 1 ++ marksB s))
theorem back_eq {A B : List Line} {t : Buf} {m : Nat} (ht : Table A B t m) (hf : A.length + B.length < 2 ^ 33) {a : UInt64} (ha : a.toNat = A.length) (n : Nat) : ∀ (o d i j : UInt64) (D K : Nat) (s : List Step), d.toNat = D → D ≤ 2000 → tri D ≤ m → (0 < D → o.toNat = tri (D - 1)) → i.toNat + D = j.toNat + 2 * K → K ≤ D →
    Near A B D i.toNat j.toNat → old s = A.drop i.toNat → new s = B.drop j.toNat → tidy s → Level id s → i.toNat + j.toNat < n →
    ∃ s', back n t a o d i j (Marks i.toNat j.toNat s) = marksA s' ++ marksB s' ∧ old s' = A ∧ new s' = B ∧ tidy s' ∧ Level id s' ∧ changes s' ≤ D + changes s := by
  induction n with
  | zero => intro o d i j D K s _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro o d i j D K s hd hD hm ho hk hK hN h1 h2 h3 h4 hn
    have hb := hN.choose_spec.2.le
    rw [back]
    by_cases z : i.toNat = 0 ∧ j.toNat = 0
    · rw [if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj]; exact z)]
      exact ⟨s, by simp [Marks, z.1, z.2], by simpa [z.1] using h1, by simpa [z.2] using h2, h3, h4, by omega⟩
    rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj]; exact z)]
    have k1 : ((i + d - j) / 2).toNat = K := by rw [UInt64.toNat_div, sub_nat _ _ (by rw [add_nat _ _ (by omega)]; omega), add_nat _ _ (by omega), hd]; simp; omega
    generalize (i + d - j) / 2 = k at k1 ⊢
    have td : 0 < D → tri D = tri (D - 1) + D := fun h => by obtain ⟨E, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega); rfl
    have tb := tri_big (show D - 1 ≤ 2000 by omega)
    have d0 : 0 < d ↔ 0 < D := by rw [lt64, hd]; exact Iff.rfl
    have i0 : 0 < i ↔ 0 < i.toNat := by rw [lt64]; exact Iff.rfl
    have j0 : 0 < j ↔ 0 < j.toNat := by rw [lt64]; exact Iff.rfl
    have kk : 0 < k ↔ 0 < K := by rw [lt64, k1]; exact Iff.rfl
    have kd : k < d ↔ K < D := by rw [lt64, k1, hd]
    -- what the two tests say
    have t1 : 0 < D → 0 < j.toNat → K < D → (i < bget t (o + k) ↔ Near A B (D - 1) i.toNat (j.toNat - 1)) := by
      intro a1 a2 a3
      have c := ht.right (D - 1) K (by omega) (by have := td a1; omega)
      have e : (o + k).toNat = tri (D - 1) + K := by rw [add_nat _ _ (by have := ho a1; omega), ho a1, k1]
      rw [lt64, show bget t (o + k) = t.getD (o + k).toNat 0 from rfl, e]
      exact (c.mean _ _ hb.1 (by omega) (by omega)).symm
    have t2 : 0 < D → 0 < i.toNat → 0 < K → (i ≤ bget t (o + k - 1) ↔ Near A B (D - 1) (i.toNat - 1) j.toNat) := by
      intro a1 a2 a3
      have c := ht.right (D - 1) (K - 1) (by omega) (by have := td a1; omega)
      have e : (o + k - 1).toNat = tri (D - 1) + (K - 1) := by rw [sub_nat _ _ (by rw [add_nat _ _ (by have := ho a1; omega)]; simp; omega), add_nat _ _ (by have := ho a1; omega), ho a1, k1]; simp; omega
      rw [UInt64.le_iff_toNat_le, show bget t (o + k - 1) = t.getD (o + k - 1).toNat 0 from rfl, e, c.mean _ _ (by omega) hb.2 (by omega)]; omega
    have o' : 0 < D → 0 < D - 1 → (o + 1 - d).toNat = tri (D - 1 - 1) := by
      intro a1 a2
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 2 := ⟨D - 2, by omega⟩
      have := ho a1
      simp only [show E + 2 - 1 = E + 1 by omega, tri] at this tb ⊢
      rw [sub_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega)]; simp; omega
    have dm : 0 < D → (d - 1).toNat = D - 1 := fun a1 => by rw [sub_nat _ _ (by simp; omega), hd]; rfl
    have im : 0 < i.toNat → (i - 1).toNat = i.toNat - 1 := fun a1 => by rw [sub_nat _ _ (by simp; omega)]; rfl
    have jm : 0 < j.toNat → (j - 1).toNat = j.toNat - 1 := fun a1 => by rw [sub_nat _ _ (by simp; omega)]; rfl
    have dropA : (h : i.toNat - 1 < A.length) → 0 < i.toNat → A.drop (i.toNat - 1) = A[i.toNat - 1] :: A.drop i.toNat := fun h h0 => by rw [List.drop_eq_getElem_cons h, show i.toNat - 1 + 1 = i.toNat by omega]
    have dropB : (h : j.toNat - 1 < B.length) → 0 < j.toNat → B.drop (j.toNat - 1) = B[j.toNat - 1] :: B.drop j.toNat := fun h h0 => by rw [List.drop_eq_getElem_cons h, show j.toNat - 1 + 1 = j.toNat by omega]
    have rep : ∀ n, 0 < n → List.replicate n (1 : UInt64) = List.replicate (n - 1) 1 ++ [1] := fun n h => by rw [← List.replicate_succ']; congr 1; omega
    by_cases c1 : 0 < D ∧ 0 < j.toNat ∧ K < D ∧ Near A B (D - 1) i.toNat (j.toNat - 1)
    · obtain ⟨a1, a2, a3, a4⟩ := c1
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, d0, j0, kd, t1 a1 a2 a3]; exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩)]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := addCome_is (B[j.toNat - 1]'(by omega)) s h3
      have e : Marks i.toNat j.toNat s = Marks i.toNat (j.toNat - 1) (addCome (B[j.toNat - 1]'(by omega)) s) := by rw [Marks, Marks, g5, g6, rep _ a2]; simp
      rw [e]
      obtain ⟨s', r1, r2, r3, r4, r5, r6⟩ := ih (o + 1 - d) (d - 1) i (j - 1) (D - 1) K _ (dm a1) (by omega) (by have := td a1; omega) (o' a1) (by rw [jm a2]; omega) (by omega) (by rw [jm a2]; exact a4) (by rw [g1]; exact h1) (by rw [g2, h2, jm a2, dropB (by omega) a2]) g4 (g7 h4) (by rw [jm a2]; omega)
      rw [jm a2] at r1
      exact ⟨s', r1, r2, r3, r4, r5, by omega⟩
    rw [if_neg (by
      intro q; simp only [Bool.and_eq_true, decide_eq_true_eq, d0, j0, kd] at q
      exact c1 ⟨q.1.1.1, q.1.1.2, q.1.2, (t1 q.1.1.1 q.1.1.2 q.1.2).1 q.2⟩)]
    by_cases c2 : 0 < D ∧ 0 < i.toNat ∧ 0 < K ∧ Near A B (D - 1) (i.toNat - 1) j.toNat
    · obtain ⟨a1, a2, a3, a4⟩ := c2
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, d0, i0, kk, t2 a1 a2 a3]; exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩)]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := addGone_is (A[i.toNat - 1]'(by omega)) s h3
      have e : Marks i.toNat j.toNat s = Marks (i.toNat - 1) j.toNat (addGone (A[i.toNat - 1]'(by omega)) s) := by rw [Marks, Marks, g5, g6, rep _ a2]; simp
      rw [e]
      obtain ⟨s', r1, r2, r3, r4, r5, r6⟩ := ih (o + 1 - d) (d - 1) (i - 1) j (D - 1) (K - 1) _ (dm a1) (by omega) (by have := td a1; omega) (o' a1) (by rw [im a2]; omega) (by omega) (by rw [im a2]; exact a4) (by rw [g1, h1, im a2, dropA (by omega) a2]) (by rw [g2]; exact h2) g4 (g7 h4) (by rw [im a2]; omega)
      rw [im a2] at r1
      exact ⟨s', r1, r2, r3, r4, r5, by omega⟩
    rw [if_neg (by
      intro q; simp only [Bool.and_eq_true, decide_eq_true_eq, d0, i0, kk] at q
      exact c2 ⟨q.1.1.1, q.1.1.2, q.1.2, (t2 q.1.1.1 q.1.1.2 q.1.2).1 q.2⟩)]
    rcases hN.back hk z with q | q | ⟨a1, a2, a3, a4, a5, a6⟩
    · exact absurd q c1
    · exact absurd q c2
    · -- the line stays
      have aj : (a + j - 1).toNat = A.length + (j.toNat - 1) := by rw [sub_nat _ _ (by rw [add_nat _ _ (by omega)]; simp; omega), add_nat _ _ (by omega), ha]; simp; omega
      have la : i.toNat + (marksA s).length = A.length := by rw [marksA_len, h1, List.length_drop]; omega
      have e : bset (bset (Marks i.toNat j.toNat s) (i - 1) 0) (a + j - 1) 0 = Marks (i.toNat - 1) (j.toNat - 1) (.keep (A[i.toNat - 1]'a4) (B[j.toNat - 1]'a5) :: s) := by
        have b1 : bset (Marks i.toNat j.toNat s) (i - 1) 0 = List.replicate (i.toNat - 1) 1 ++ 0 :: (marksA s ++ (List.replicate (j.toNat - 1) 1 ++ [1] ++ marksB s)) :=
          bset_at (List.replicate (i.toNat - 1) 1) 1 _ 0 (by rw [Marks, rep _ a1, rep _ a2]; simp) (by rw [im a1]; simp)
        rw [b1, bset_at (List.replicate (i.toNat - 1) 1 ++ 0 :: (marksA s ++ List.replicate (j.toNat - 1) 1)) 1 (marksB s) 0 (by simp) (by rw [aj]; simp; omega)]
        simp [Marks, marksA, marksB]
      rw [e]
      obtain ⟨s', r1, r2, r3, r4, r5, r6⟩ := ih o d (i - 1) (j - 1) D K (.keep (A[i.toNat - 1]'a4) (B[j.toNat - 1]'a5) :: s) hd hD hm ho (by rw [im a1, jm a2]; omega) hK (by rw [im a1, jm a2]; exact a3) (by rw [old, h1, im a1, dropA a4 a1]) (by rw [new, h2, jm a2, dropB a5 a2]) h3 ⟨a6, h4⟩ (by rw [im a1, jm a2]; omega)
      rw [im a1, jm a2] at r1
      exact ⟨s', r1, r2, r3, r4, r5, r6⟩
