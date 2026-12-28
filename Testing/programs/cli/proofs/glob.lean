-- uses: Word Copy
/-- `Fits p t`: the pattern `p` describes exactly the text `t`. 42 is `*`, 63 is `?`. -/
inductive Fits : List UInt8 → List UInt8 → Prop
  | done : Fits [] []
  | star (a : List UInt8) {p t : List UInt8} : Fits p t → Fits (42 :: p) (a ++ t)
  | any (b : UInt8) {p t : List UInt8} : Fits p t → Fits (63 :: p) (b :: t)
  | char (c : UInt8) {p t : List UInt8} : c ≠ 42 → c ≠ 63 → Fits p t → Fits (c :: p) (c :: t)
/-- some piece of the line fits -/
def Has (p l : List UInt8) : Prop := ∃ a b c, l = a ++ b ++ c ∧ Fits p b
/-- a piece at the very front fits -/
def Front (p l : List UInt8) : Prop := ∃ b c, l = b ++ c ∧ Fits p b
theorem has_front (p l : List UInt8) : Has p l ↔ ∃ a r, l = a ++ r ∧ Front p r :=
  ⟨fun ⟨a, b, c, e, h⟩ => ⟨a, b ++ c, by rw [e, List.append_assoc], b, c, rfl, h⟩, fun ⟨a, _, e, b, c, e', h⟩ => ⟨a, b, c, by rw [e, e', List.append_assoc], h⟩⟩
theorem has_later (p a r : List UInt8) (h : Has p r) : Has p (a ++ r) := by
  obtain ⟨a', b, c, e, h⟩ := h; exact ⟨a ++ a', b, c, by simp [e], h⟩
theorem has_nil (l : List UInt8) : Has [] l := ⟨[], [], l, rfl, .done⟩
theorem front_star (p r : List UInt8) : Front (42 :: p) r ↔ Has p r := by
  constructor
  · rintro ⟨b, c, e, h⟩
    generalize hq : 42 :: p = q at h
    cases h with
    | star a h => cases hq; exact ⟨a, _, c, e, h⟩
    | any b h => simp at hq
    | char c h1 h2 h => simp at hq; exact absurd hq.1.symm h1
    | done => simp at hq
  · rintro ⟨a, b, c, e, h⟩; exact ⟨a ++ b, c, e, .star a h⟩
theorem has_star (p r : List UInt8) : Has (42 :: p) r ↔ Has p r := by
  constructor
  · intro h; obtain ⟨a, r', e, h⟩ := (has_front _ _).1 h; rw [e]; exact has_later p a r' ((front_star p r').1 h)
  · intro h; exact (has_front _ _).2 ⟨[], r, rfl, (front_star p r).2 h⟩
theorem has_cons (p : List UInt8) (b : UInt8) (r : List UInt8) : Has p (b :: r) ↔ Front p (b :: r) ∨ Has p r := by
  rw [has_front]
  constructor
  · rintro ⟨a, r', e, h⟩
    cases a with
    | nil => exact .inl (by simp at e; rw [e]; exact h)
    | cons a0 a => simp at e; exact .inr ((has_front _ _).2 ⟨a, r', e.2, h⟩)
  · rintro (h | h)
    · exact ⟨[], _, rfl, h⟩
    · obtain ⟨a, r', e, h⟩ := (has_front _ _).1 h; exact ⟨b :: a, r', by simp [e], h⟩
/-- one pattern character that is not a star, against the front -/
theorem front_cons (c : UInt8) (hc : c ≠ 42) (p r : List UInt8) : Front (c :: p) r ↔ ∃ b t, r = b :: t ∧ (c = 63 ∨ c = b) ∧ Front p t := by
  constructor
  · rintro ⟨x, y, e, h⟩
    generalize hq : c :: p = q at h
    cases h with
    | done => simp at hq
    | star a h => simp at hq; exact absurd hq.1 hc
    | any b h => simp at hq; exact ⟨b, _, e, .inl hq.1, _, y, rfl, hq.2 ▸ h⟩
    | char d h1 h2 h => simp at hq; exact ⟨d, _, e, .inr hq.1, _, y, rfl, hq.2 ▸ h⟩
  · rintro ⟨b, t, e, h, x, y, e', h'⟩
    by_cases h63 : c = 63
    · subst h63; exact ⟨b :: x, y, by rw [e, e']; rfl, .any b h'⟩
    · rcases h with h | h
      · exact absurd h h63
      · subst h; exact ⟨c :: x, y, by rw [e, e']; rfl, .char c hc h63 h'⟩
/-- a piece `g` without a star uses up as much text as it is long, and the first place where it fits is as good as any later one -/
theorem front_piece (g p r : List UInt8) (hg : 42 ∉ g) (h : Front (g ++ p) r) : g.length ≤ r.length ∧ Front p (r.drop g.length) := by
  induction g generalizing r with
  | nil => exact ⟨by simp, by simpa using h⟩
  | cons c g ih =>
    simp at hg
    obtain ⟨b, t, e, _, h⟩ := (front_cons c (Ne.symm hg.1) _ r).1 h
    obtain ⟨h1, h2⟩ := ih t (by simpa using hg.2) h
    subst e; exact ⟨by simp [h1], by simpa using h2⟩
theorem greedy (g p r : List UInt8) (hg : 42 ∉ g) (hp : p = [] ∨ ∃ p', p = 42 :: p') (hf : Front p (r.drop g.length) → Front (g ++ p) r) :
    Has (g ++ p) r ↔ Has p (r.drop g.length) := by
  constructor
  · intro h
    obtain ⟨a, r', e, h⟩ := (has_front _ _).1 h
    obtain ⟨h1, h2⟩ := front_piece g p r' hg h
    have : r.drop g.length = (a ++ r'.take g.length).drop g.length ++ r'.drop g.length := by
      rw [e, ← List.take_append_drop g.length r', ← List.append_assoc, List.drop_append_of_le_length (by simp; omega)]; simp
    rw [this]; exact has_later p _ _ ((has_front _ _).2 ⟨[], _, rfl, h2⟩)
  · intro h
    refine (has_front _ _).2 ⟨[], r, rfl, hf ?_⟩
    rcases hp with rfl | ⟨p', rfl⟩
    · exact ⟨[], _, rfl, .done⟩
    · exact (front_star _ _).2 ((has_star _ _).1 h)
def piece (x : List UInt8) (a b : UInt64) : List UInt8 := (x.drop a.toNat).take (b.toNat - a.toNat)
theorem piece_nil (x : List UInt8) (a b : UInt64) (h : b.toNat ≤ a.toNat) : piece x a b = [] := by unfold piece; rw [show b.toNat - a.toNat = 0 by omega]; rfl
theorem piece_cons (x : List UInt8) (hx : x.length < 2 ^ 64) (a b : UInt64) (h : a.toNat < b.toNat) (hb : b.toNat ≤ x.length) : piece x a b = x[a.toNat] :: piece x (a + 1) b := by
  unfold piece; rw [drop_at x a (by omega) hx, suc x a (by omega) hx, show b.toNat - a.toNat = (b.toNat - (a.toNat + 1)) + 1 by omega, List.take_succ_cons]
theorem piece_snoc (x : List UInt8) (hx : x.length < 2 ^ 64) (a i : UInt64) (h : a.toNat ≤ i.toNat) (hi : i.toNat < x.length) : piece x a (i + 1) = piece x a i ++ [x[i.toNat]] := by
  unfold piece; rw [suc x i hi hx, show i.toNat + 1 - a.toNat = (i.toNat - a.toNat) + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]
  simp [show a.toNat + (i.toNat - a.toNat) = i.toNat by omega]
section
variable (w s x : List UInt8) (h0 : 0 ∉ w) (hx : x = w ++ 0 :: s) (hl : x.length < 2 ^ 64) (hb : x.length + 1 < 2 ^ 64)
include h0 hx hl
/-- the pattern character at k -/
theorem pat (k : UInt64) (hk : k.toNat < w.length) : rd x k = w[k.toNat].toUInt64 ∧ w.drop k.toNat = w[k.toNat] :: w.drop (k + 1).toNat ∧ w[k.toNat] ≠ 0 := by
  have hw : w.length < x.length := by rw [hx]; simp
  refine ⟨?_, by rw [suc x k (by omega) hl]; exact List.drop_eq_getElem_cons hk, fun e => h0 (by rw [← e]; exact List.getElem_mem hk)⟩
  rw [rd_at x k (by omega)]; subst hx; rw [List.getElem_append_left hk]
include hb
theorem sg_eq (n : Nat) : ∀ k i e : UInt64, k.toNat ≤ w.length → w.length < k.toNat + n → i.toNat ≤ e.toNat → e.toNat ≤ x.length →
    (sg n x k i e = 0 ∧ ¬ Front (w.drop k.toNat) (piece x i e)) ∨
    ∃ g p, w.drop k.toNat = g ++ p ∧ 42 ∉ g ∧ (p = [] ∨ ∃ p', p = 42 :: p') ∧ (sg n x k i e).toNat = i.toNat + g.length + 1 ∧ i.toNat + g.length ≤ e.toNat ∧
      (Front p ((piece x i e).drop g.length) → Front (g ++ p) (piece x i e)) := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro k i e h1 h2; omega
  | succ n ih =>
    intro k i e h1 h2 h3 h4
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [sg]
    by_cases hk : k.toNat = w.length
    · have := (word_end w s x h0 hx hl k h1).2 hk
      right; refine ⟨[], [], by rw [List.drop_eq_nil_of_le (by omega)]; rfl, by simp, .inl rfl, ?_, by simpa using h3, fun h => by simpa using h⟩
      simp only [this]; simpa using i1
    · obtain ⟨p1, p2, p3⟩ := pat w s x h0 hx hl k (by omega)
      have k1 := suc x k (by omega) hl
      simp only [p1]; rw [if_neg (by simpa using fun q => p3 ((u64_eq _ 0).1 q))]
      by_cases h42 : w[k.toNat] = 42
      · right; refine ⟨[], w.drop k.toNat, rfl, by simp, .inr ⟨_, by rw [p2, h42]⟩, ?_, by simpa using h3, fun h => by simpa using h⟩
        rw [if_pos (by rw [h42]; rfl)]; simpa using i1
      · rw [if_neg (by simpa using fun q => h42 ((u64_eq _ 42).1 q)), p2]
        by_cases hi : i.toNat < e.toNat
        · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hi), rd_at x i (by omega), piece_cons x hl i e hi h4]
          have nxt : (w[k.toNat] = 63 ∨ w[k.toNat] = x[i.toNat]) → (sg n x (k + 1) (i + 1) e = 0 ∧ ¬ Front (w[k.toNat] :: w.drop (k + 1).toNat) (x[i.toNat] :: piece x (i + 1) e)) ∨
              ∃ g p, w[k.toNat] :: w.drop (k + 1).toNat = g ++ p ∧ 42 ∉ g ∧ (p = [] ∨ ∃ p', p = 42 :: p') ∧ (sg n x (k + 1) (i + 1) e).toNat = i.toNat + g.length + 1 ∧ i.toNat + g.length ≤ e.toNat ∧
                (Front p ((x[i.toNat] :: piece x (i + 1) e).drop g.length) → Front (g ++ p) (x[i.toNat] :: piece x (i + 1) e)) := by
            intro hc
            rcases ih (k + 1) (i + 1) e (by omega) (by omega) (by omega) h4 with ⟨r1, r2⟩ | ⟨g, p, r1, r2, r3, r4, r5, r6⟩
            · left; refine ⟨r1, fun h => r2 ?_⟩
              obtain ⟨b, t, e1, _, e2⟩ := (front_cons _ h42 _ _).1 h
              simp at e1; rw [e1.2]; exact e2
            · right; refine ⟨w[k.toNat] :: g, p, by rw [r1]; rfl, by simp [r2, Ne.symm h42], r3, by rw [r4, i1]; simp; omega, by simp; omega, fun h => ?_⟩
              exact (front_cons _ h42 _ _).2 ⟨_, _, rfl, hc, r6 (by simpa using h)⟩
          by_cases h63 : w[k.toNat] = 63
          · rw [if_pos (by rw [h63]; rfl)]; exact nxt (.inl h63)
          · rw [if_neg (by simpa using fun q => h63 ((u64_eq _ 63).1 q))]
            by_cases he : w[k.toNat] = x[i.toNat]
            · rw [if_pos (by rw [he]; simp)]; exact nxt (.inr he)
            · rw [if_neg (by simpa using fun q => he ((u64_eq _ _).1 q))]
              left; refine ⟨rfl, fun h => ?_⟩
              obtain ⟨b, t, e1, e2, _⟩ := (front_cons _ h42 _ _).1 h
              simp at e1; rcases e2 with e2 | e2
              · exact h63 e2
              · exact he (by rw [e2, e1.1])
        · rw [if_neg (fun q => hi (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x i e (by omega)]
          left; refine ⟨rfl, fun h => ?_⟩
          obtain ⟨b, t, e1, _⟩ := (front_cons _ h42 _ _).1 h; simp at e1
theorem fd_eq (n : Nat) (e : UInt64) (he : e.toNat ≤ x.length) : ∀ k i : UInt64, k.toNat ≤ w.length → i.toNat ≤ e.toNat → (w.length - k.toNat) + (e.toNat - i.toNat) < n →
    (fd n x k i e = 1 ↔ Has (w.drop k.toNat) (piece x i e)) := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro k i _ _ h; omega
  | succ n ih =>
    intro k i h1 h2 h3
    rw [fd]
    by_cases hk : k.toNat = w.length
    · have := (word_end w s x h0 hx hl k h1).2 hk
      simp only [this]; rw [List.drop_eq_nil_of_le (by omega)]; simpa using has_nil _
    · obtain ⟨p1, p2, p3⟩ := pat w s x h0 hx hl k (by omega)
      have k1 := suc x k (by omega) hl
      have p1' := p1
      simp only [p1]; rw [if_neg (by simpa using fun q => p3 ((u64_eq _ 0).1 q))]
      by_cases h42 : w[k.toNat] = 42
      · rw [if_pos (by rw [h42]; rfl), ih _ _ (by omega) h2 (by omega), p2, h42, has_star]
      · rw [if_neg (by simpa using fun q => h42 ((u64_eq _ 42).1 q))]
        rcases sg_eq w s x h0 hx hl hb (len' x) k i e h1 (by simp [len']; omega) h2 he with ⟨r1, r2⟩ | ⟨g, p, r1, r2, r3, r4, r5, r6⟩
        · rw [r1, if_pos (by rfl)]
          by_cases hi : i.toNat < e.toNat
          · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hi), ih _ _ h1 (by rw [suc x i (by omega) hl]; omega) (by rw [suc x i (by omega) hl]; omega)]
            rw [piece_cons x hl i e hi he] at r2 ⊢
            rw [has_cons]; exact ⟨.inr, fun h => h.resolve_left r2⟩
          · rw [if_neg (fun q => hi (UInt64.lt_iff_toNat_lt.1 q))]
            rw [piece_nil x i e (by omega)] at r2 ⊢
            refine ⟨fun h => by simp at h, fun h => absurd ?_ r2⟩
            obtain ⟨a, r, e1, h⟩ := (has_front _ _).1 h
            simp at e1; rw [e1.2] at h; exact h
        · have hq : ¬ sg (len' x) x k i e = 0 := fun q => by rw [q] at r4; simp at r4
          have hg : 0 < g.length := by
            rcases g with _ | ⟨c, g⟩
            · rw [p2] at r1; rcases r3 with rfl | ⟨p', rfl⟩ <;> simp at r1; exact absurd r1.1 h42
            · simp
          have hlen : g.length ≤ w.length - k.toNat := by have := congrArg List.length r1; simp at this; omega
          have q1 : (sg (len' x) x k i e - 1).toNat = i.toNat + g.length := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [r4]; simp)), r4]; simp
          have q2 : (sg (len' x) x k i e - 1 - i).toNat = g.length := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), q1]; omega
          have q3 : (k + (sg (len' x) x k i e - 1 - i)).toNat = k.toNat + g.length := by rw [UInt64.toNat_add, q2]; omega
          rw [if_neg (by simpa using hq), ih _ _ (by omega) (by omega) (by omega), q3, ← List.drop_drop, r1, greedy g p _ r2 r3 r6, List.drop_left]
          have : piece x (sg (len' x) x k i e - 1) e = (piece x i e).drop g.length := by
            unfold piece; rw [q1, List.drop_take, List.drop_drop, show e.toNat - (i.toNat + g.length) = e.toNat - i.toNat - g.length by omega]
          rw [this]
open Classical in
theorem go_eq (n : Nat) : ∀ (a i : UInt64) (o : List UInt8), a.toNat ≤ i.toNat → i.toNat ≤ x.length → w.length + 1 ≤ a.toNat → x.length < i.toNat + n →
    go n x a i o = o ++ ((linesOf (piece x a i) (x.drop i.toNat)).filter (fun l => decide (Has w l))).flatMap (· ++ [10]) := by
  have hw : w.length < x.length := by rw [hx]; simp
  have cpy : ∀ (a i : UInt64) (o : List UInt8), i.toNat ≤ x.length → cp (len' x) x a i o = o ++ piece x a i := fun a i o h => cp_eq _ x hl a i o h (by simp [len']; omega)
  have fdi : ∀ (a i : UInt64), a.toNat ≤ i.toNat → i.toNat ≤ x.length → w.length + 1 ≤ a.toNat → (fd (len' x) x 0 a i = 1 ↔ Has w (piece x a i)) := fun a i h1 h2 h3 => by
    simpa using fd_eq w s x h0 hx hl hb (len' x) i h2 0 a (by simp) h1 (by simp [len']; omega)
  induction n with
  | zero => intro a i o h1 h2 _ h3; omega
  | succ n ih =>
    intro a i o h1 h2 h3 h4
    rw [go]
    by_cases hi : i.toNat < x.length
    · have e := suc x i hi hl
      rw [if_pos ((lt_len x i hl).2 hi), rd_at x i hi, drop_at x i hi hl, linesOf]
      by_cases hc : x[i.toNat] = 10
      · rw [if_pos (by rw [hc]; rfl), if_pos hc, ih _ _ _ (Nat.le_refl _) (by omega) (by omega) (by omega), ih _ _ _ (Nat.le_refl _) (by omega) (by omega) (by omega), piece_nil x (i + 1) (i + 1) (Nat.le_refl _), cpy a i o h2]
        by_cases h : Has w (piece x a i)
        · rw [if_pos (by simpa using (fdi a i h1 h2 h3).2 h)]; simp [h, put]
        · rw [if_neg (by simpa using fun q => h ((fdi a i h1 h2 h3).1 q))]; simp [h]
      · rw [if_neg (by simpa using fun q => hc ((u64_eq _ 10).1 q)), if_neg hc, ih _ _ _ (by omega) (by omega) h3 (by omega), piece_snoc x hl a i h1 hi]
    · rw [if_neg (fun q => hi ((lt_len x i hl).1 q)), List.drop_eq_nil_of_le (by omega), linesOf]
      by_cases ha : a.toNat < i.toNat
      · have hne : piece x a i ≠ [] := by rw [piece_cons x hl a i ha h2]; simp
        rw [if_pos (UInt64.lt_iff_toNat_lt.2 ha), if_neg hne, cpy a i o h2]
        by_cases h : Has w (piece x a i)
        · rw [if_pos (by simpa using (fdi a i h1 h2 h3).2 h)]; simp [h, put]
        · rw [if_neg (by simpa using fun q => h ((fdi a i h1 h2 h3).1 q))]; simp [h]
      · rw [if_neg (fun q => ha (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x a i (by omega)]; simp
end
open Classical in
/-- **`glob p` prints exactly the lines with a piece that fits the pattern `p`, in order.** (The input block is the pattern, a 0 byte and then the text; the pattern has no 0 byte.) -/
theorem glob_lines (w s : List UInt8) (h0 : 0 ∉ w) (hl : (w ++ 0 :: s).length + 1 < 2 ^ 64) :
    m (w ++ 0 :: s) = ((linesOf [] s).filter (fun l => decide (Has w l))).flatMap (· ++ [10]) := by
  have hl' : (w ++ 0 :: s).length < 2 ^ 64 := by omega
  have hw : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0).toNat = w.length := wd_eq w s _ h0 rfl hl' _ 0 (by simp) (by simp [len'])
  have h1 : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0 + 1).toNat = w.length + 1 := by rw [UInt64.toNat_add, hw]; simp only [UInt64.reduceToNat]; simp at hl; omega
  rw [m, go_eq w s _ h0 rfl hl' hl _ _ _ [] (Nat.le_refl _) (by rw [h1]; simp) (by omega) (by rw [h1]; simp [len']), piece_nil _ _ _ (Nat.le_refl _), h1,
    show (w ++ 0 :: s).drop (w.length + 1) = s by simp [← List.drop_drop]]; rfl
