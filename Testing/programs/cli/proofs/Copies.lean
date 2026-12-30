-- uses: Reading Pat
/-! The repetitions of lib/Read.lean: a pattern a to c times is written out, by copying its numbers. -/
theorem after_eq {pre l l' : Buf} {p : UInt64} (hp : p.toNat = pre.length + l.length) (hl : (pre ++ l ++ l').length < 2 ^ 60) :
    ∃ k : UInt64, after p (pre ++ l ++ l') = pre ++ (l ++ (l' ++ [0, 0, k, 2])) ∧ k.toNat = l'.length := by
  refine ⟨bsize (pre ++ l ++ l') - p, by simp [after, bpush], ?_⟩
  rw [sub_nat _ _ (by rw [size_at _ hl]; simp; omega), size_at _ hl]; simp; omega
theorem orElse_eq {pre l l' : Buf} {p : UInt64} (hp : p.toNat = pre.length + l.length) (hl : (pre ++ l ++ l').length < 2 ^ 60) :
    ∃ k : UInt64, orElse p (pre ++ l ++ l') = pre ++ (l ++ (l' ++ [0, 0, k, 3])) ∧ k.toNat = l'.length := by
  refine ⟨bsize (pre ++ l ++ l') - p, by simp [orElse, bpush], ?_⟩
  rw [sub_nat _ _ (by rw [size_at _ hl]; simp; omega), size_at _ hl]; simp; omega
/-- the numbers of `t` stand behind `pre` and nothing behind them -/
def Has (t : St) (n : Nat) (pre b : Buf) : Prop := ∃ l, Code t l ∧ l.length = n ∧ b = pre ++ l
theorem Has.after {t u n m pre b} (h : ∃ l l', Code t l ∧ Code u l' ∧ l.length = n ∧ l'.length = m ∧ b = pre ++ l ++ l') {p : UInt64} (hp : p.toNat = pre.length + n) (hl : pre.length + n + m < 2 ^ 60) :
    Has (.seq false 0 t u) (n + m + 4) pre (after p b) := by
  obtain ⟨l, l', c1, c2, n1, n2, rfl⟩ := h
  obtain ⟨k, h1, h2⟩ := after_eq (pre := pre) (l := l) (l' := l') (p := p) (by omega) (by simp; omega)
  exact ⟨_, ⟨l, l', k, rfl, h2, c1, c2⟩, by simp; omega, h1⟩
theorem Has.orElse {t u n m pre b} (h : ∃ l l', Code t l ∧ Code u l' ∧ l.length = n ∧ l'.length = m ∧ b = pre ++ l ++ l') {p : UInt64} (hp : p.toNat = pre.length + n) (hl : pre.length + n + m < 2 ^ 60) :
    Has (.alt t u) (n + m + 4) pre (orElse p b) := by
  obtain ⟨l, l', c1, c2, n1, n2, rfl⟩ := h
  obtain ⟨k, h1, h2⟩ := orElse_eq (pre := pre) (l := l) (l' := l') (p := p) (by omega) (by simp; omega)
  exact ⟨_, ⟨l, l', k, rfl, h2, c1, c2⟩, by simp; omega, h1⟩
theorem dup_eq (l : Buf) : ∀ (n : Nat) (s r : Buf) (p q : UInt64), p.toNat = s.length → q.toNat = s.length + l.length → l.length ≤ n → (s ++ l).length < 2 ^ 60 → dup n p q (s ++ l ++ r) = s ++ l ++ r ++ l := by
  induction l with
  | nil => intro n s r p q h1 h2 _ _; cases n <;> simp [dup, UInt64.lt_iff_toNat_lt, h1, h2]
  | cons a l ih =>
    intro n s r p q h1 h2 hn hl
    simp only [List.length_append, List.length_cons] at h2 hn hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [dup, if_pos (by rw [lt64]; omega), bget_at s a (l ++ r) (by simp) h1]
    have := ih n (s ++ [a]) (r ++ [a]) (p + 1) q (by rw [add_nat _ _ (by simp; omega)]; simp [h1]) (by simp; omega) (by omega) (by simp; omega)
    simpa [bpush] using this
/-- the three ways of a copy: as it is, or nothing, any number of times -/
def way (g : UInt64) (t : St) : St := if g = 0 then t else if g = 1 then .alt t .empty else .star 0 t
def wayLen (g : UInt64) (n : Nat) : Nat := if g = 0 then n else if g = 1 then n + 5 else n + 3
theorem loose_eq {t n pre l} (g : UInt64) (h : Code t l) (hn : l.length = n) (hl : pre.length + n < 2 ^ 59) (hg : g = 1 → ∃ p : UInt64, p.toNat = pre.length + n) :
    ∃ l', Code (way g t) l' ∧ l'.length = wayLen g n ∧ loose g (pre ++ l) = pre ++ l' := by
  by_cases h0 : g = 0
  · subst h0; exact ⟨l, h, hn, rfl⟩
  · by_cases h1 : g = 1
    · subst h1
      have e : (bsize (pre ++ l)).toNat = pre.length + l.length := by rw [size_at _ (by simp; omega)]; simp
      obtain ⟨l', a1, a2, a3⟩ := Has.orElse (t := t) (u := .empty) (n := n) (m := 1) (pre := pre) (b := pre ++ l ++ [6]) ⟨l, [6], h, rfl, hn, rfl, rfl⟩ (p := bsize (pre ++ l)) (by omega) (by omega)
      exact ⟨l', a1, a2, a3⟩
    · refine ⟨l ++ [0, 0, 4], ?_, ?_, ?_⟩
      · simp only [way, if_neg h0, if_neg h1]; exact ⟨l, rfl, h⟩
      · simp only [wayLen, if_neg h0, if_neg h1]; simp [hn]
      · simp only [loose, beq_iff_eq, if_neg h0, if_neg h1]; simp [bpush]
/-- k copies, one after the other, behind the pattern `t0`; the original stands at p .. q - 1, in what does not change -/
theorem more_eq {t lt s1 s2 : _} {p q : UInt64} (ht : Code t lt) (hp : p.toNat = s1.length) (hq : q.toNat = s1.length + lt.length) (g : UInt64) (hlt : lt.length ≤ 65536) (n : Nat) :
    ∀ (k : UInt64) (t0 : St) (n0 : Nat) (pre l0 b : Buf) (i : Nat), k.toNat ≤ n → Code t0 l0 → l0.length = n0 → b = pre ++ l0 → s1 ++ lt ++ s2 = b → pre.length + n0 + k.toNat * (wayLen g lt.length + 4) < 2 ^ 58 → i = 0 →
      Has (chain t0 (way g t) k.toNat) (n0 + k.toNat * (wayLen g lt.length + 4)) pre (more n p q k g b) ∧ ∃ r, more n p q k g b = b ++ r := by
  induction n generalizing s2 with
  | zero => intro k t0 n0 pre l0 b i hk h0 hn hb _ _ _; rw [show k.toNat = 0 by omega, more]; exact ⟨⟨l0, h0, by omega, hb⟩, [], by simp⟩
  | succ n ih =>
    intro k t0 n0 pre l0 b i hk h0 hn hb hs hl _
    rw [more]
    by_cases k0 : k = 0
    · subst k0; rw [if_pos (by decide)]; exact ⟨⟨l0, h0, by simp [hn], hb⟩, [], by simp⟩
    · obtain ⟨e1, e2⟩ := pred_nat k k0
      rw [if_neg (by simpa using k0)]
      have hm : k.toNat * (wayLen g lt.length + 4) = (wayLen g lt.length + 4) + (k - 1).toNat * (wayLen g lt.length + 4) := by
        rw [e1]; conv => lhs; rw [show k.toNat = 1 + (k.toNat - 1) by omega, Nat.add_mul, Nat.one_mul]
      have hw : lt.length ≤ wayLen g lt.length := by unfold wayLen; split; omega; split <;> omega
      have hbl : b.length = pre.length + n0 := by rw [hb]; simp [hn]
      have hsl : (s1 ++ lt).length ≤ b.length := by rw [← hs]; simp
      have hsz : (bsize b).toNat = pre.length + n0 := by rw [size_at _ (by omega), hbl]
      have hd : dup 65536 p q b = b ++ lt := by rw [← hs]; exact dup_eq lt 65536 s1 s2 p q hp hq hlt (by omega)
      obtain ⟨l1, a1, a2, a3⟩ := loose_eq (pre := b) g ht rfl (by omega) (fun _ => ⟨bsize (b ++ lt), by rw [size_at _ (by simp; omega)]; simp⟩)
      obtain ⟨l2, b1, b2, b3⟩ := Has.after (t := t0) (u := way g t) (n := n0) (m := wayLen g lt.length) (pre := pre) (b := pre ++ l0 ++ l1) ⟨l0, l1, h0, a1, hn, a2, rfl⟩ (p := bsize b) hsz (by omega)
      simp only [hd, a3]
      rw [← hb] at b3
      have := ih (s2 := (after (bsize b) (b ++ l1)).drop (s1 ++ lt).length) (k - 1) _ (n0 + wayLen g lt.length + 4) pre l2 (after (bsize b) (b ++ l1)) 0 (by omega) b1 (by omega) b3 (by
        have : ∃ r, after (bsize b) (b ++ l1) = (s1 ++ lt) ++ r := ⟨s2 ++ (l1 ++ [0, 0, bsize (b ++ l1) - bsize b, 2]), by rw [← List.append_assoc, hs]; simp [after, bpush]⟩
        obtain ⟨r, hr⟩ := this; rw [hr, List.drop_left]) (by omega) rfl
      rw [show n0 + k.toNat * (wayLen g lt.length + 4) = n0 + wayLen g lt.length + 4 + (k - 1).toNat * (wayLen g lt.length + 4) by omega]
      have hc : chain t0 (way g t) k.toNat = chain (.seq false 0 t0 (way g t)) (way g t) (k - 1).toNat := by
        have : ∀ n (t0 u : St), chain t0 u (n + 1) = chain (.seq false 0 t0 u) u n := by
          intro n; induction n with
          | zero => intro t0 u; rfl
          | succ n ih => intro t0 u; rw [chain, ih, chain]
        rw [show k.toNat = (k - 1).toNat + 1 by omega, this]
      rw [hc]; refine ⟨this.1, ?_⟩
      obtain ⟨r, hr⟩ := this.2; rw [hr]; exact ⟨l1 ++ [0, 0, bsize (b ++ l1) - bsize b, 2] ++ r, by simp [after, bpush]⟩
/-- how many numbers a pattern of n - 4 numbers takes lo to hi times, and 4 -/
def roundsRoom (n lo : Nat) : Option Nat → Nat
  | none => lo * n + n + 3
  | some 0 => n + 10
  | some hi => lo * n + (hi - lo) * (n + 5)
theorem room_rep (p : Pat) (lo : Nat) (hi : Option Nat) : room (.rep p lo hi) = roundsRoom (room p) lo hi := by cases hi with | none => rfl | some h => cases h <;> rfl
/-- the numbers of nano for lo and hi -/
structure Bounds (a c : UInt64) (lo : Nat) (hi : Option Nat) : Prop where
  low : a.toNat = lo
  small : lo ≤ 2 ^ 40
  high : match hi with | none => c = 2199023255552 | some h => c.toNat = h ∧ h ≤ 2 ^ 40 ∧ lo ≤ h
theorem Bounds.fin {a c lo h} (q : Bounds a c lo (some h)) : (c == 2199023255552) = false := by
  have := q.high.1; have := q.high.2.1; rw [beq_eq_false_iff_ne]; intro r; subst r; simp at *; omega
theorem timesLen_eq {a c lo hi} (q : Bounds a c lo hi) (s : UInt64) (hs : s.toNat ≤ 2 ^ 17) : (timesLen s a c).toNat = roundsRoom s.toNat lo hi ∧ roundsRoom s.toNat lo hi ≤ 2 ^ 60 := by
  have m1 : ∀ (b : UInt64) (n k : UInt64), b.toNat ≤ 2 ^ 40 → k.toNat ≤ 2 ^ 18 → (b * k).toNat = b.toNat * k.toNat ∧ b.toNat * k.toNat ≤ 2 ^ 58 := by
    intro b n k h1 h2
    have := Nat.mul_le_mul h1 h2
    exact ⟨by rw [UInt64.toNat_mul]; omega, by omega⟩
  have s3 : (s + 5).toNat = s.toNat + 5 := add_nat _ _ (by simp; omega)
  have hl := q.small
  obtain ⟨e1, e2⟩ := m1 a 0 s (by rw [q.low]; exact hl) (by omega)
  rw [q.low] at e1 e2
  cases hi with
  | none =>
    have hc := q.high; simp only at hc; subst hc
    rw [timesLen, if_pos (by decide), add_nat _ _ (by rw [add_nat _ _ (by omega), e1]; simp; omega), add_nat _ _ (by omega), e1]; exact ⟨rfl, by simp only [roundsRoom]; omega⟩
  | some h =>
    obtain ⟨h1, h2, h3⟩ := q.high
    rw [timesLen, q.fin, if_neg (by decide)]
    cases h with
    | zero => rw [if_pos (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 h1), add_nat _ _ (by simp; omega)]; exact ⟨rfl, by simp only [roundsRoom]; omega⟩
    | succ h =>
      have e : (c - a).toNat = h + 1 - lo := by rw [sub_nat _ _ (by rw [q.low]; omega), q.low, h1]
      obtain ⟨e3, e4⟩ := m1 (c - a) 0 (s + 5) (by omega) (by omega)
      rw [if_neg (by rw [beq_iff_eq]; intro r; subst r; simp at h1), add_nat _ _ (by omega), e1, e3, e, s3]; rw [e, s3] at e4; exact ⟨rfl, by simp only [roundsRoom]; omega⟩
theorem way1 (t : St) : way 1 t = .alt t .empty := rfl
theorem way2 (t : St) : way 2 t = .star 0 t := rfl
theorem way0 (t : St) : way 0 t = t := rfl
/-- **a pattern lo to hi times** -/
theorem repeated_eq {t n pre b a c lo hi} {p : UInt64} (h : Has t n pre b) (hp : p.toNat = pre.length) (q : Bounds a c lo hi) (hs : pre.length + roundsRoom (n + 4) lo hi ≤ 65540) :
    Has (t.rounds lo hi) (roundsRoom (n + 4) lo hi - 4) pre (repeated p a c b) := by
  obtain ⟨l, h1, rfl, h3⟩ := h
  have hn : pre.length + l.length ≤ 65540 := by
    cases hi with
    | none => simp only [roundsRoom] at hs; omega
    | some h => cases h with
      | zero => simp only [roundsRoom] at hs; omega
      | succ h =>
        have := q.high.2.2; simp only [roundsRoom] at hs
        by_cases r : lo = 0
        · subst r; simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_mul, Nat.one_mul] at hs; omega
        · have := Nat.mul_le_mul_right (l.length + 4) (show 1 ≤ lo by omega); omega
  have hq : (bsize b).toNat = pre.length + l.length := by rw [h3, size_at _ (by simp; omega)]; simp
  -- the plain copies: lo in all
  have plain : ∀ lo', lo = lo' + 1 → pre.length + (l.length + 4) * lo ≤ 65540 → Has (chain t t lo') (l.length + lo' * (l.length + 4)) pre (more 65536 p (bsize b) (a - 1) 0 b) ∧ ∃ r, more 65536 p (bsize b) (a - 1) 0 b = pre ++ l ++ r := by
    intro lo' e hb
    have ea : (a - 1).toNat = lo' := by rw [sub_nat _ _ (by rw [q.low, e]; simp), q.low, e]; simp
    have hb' : (l.length + 4) * lo = lo' * (l.length + 4) + (l.length + 4) := by rw [e, Nat.mul_comm, Nat.add_mul, Nat.one_mul]
    have hk : lo' ≤ lo' * (l.length + 4) := Nat.le_mul_of_pos_right _ (by omega)
    have := more_eq (s1 := pre) (s2 := []) h1 hp hq 0 (by omega) 65536 (a - 1) t l.length pre l b 0 (by omega) h1 rfl h3 (by simp [h3]) (by rw [ea]; simp only [wayLen]; simp; omega) rfl
    rw [ea, way0] at this; refine ⟨this.1, ?_⟩; obtain ⟨r, hr⟩ := this.2; exact ⟨r, by rw [hr, h3]⟩
  cases hi with
  | none =>
    have hc := q.high; simp only at hc; subst hc
    simp only [repeated, beq_self_eq_true, if_true]
    simp only [roundsRoom] at hs ⊢
    cases lo with
    | zero =>
      have : a = 0 := UInt64.toNat_inj.1 q.low
      subst this; rw [if_pos (by decide), h3]
      obtain ⟨l', a1, a2, a3⟩ := loose_eq (pre := pre) 2 h1 rfl (by omega) (fun r => absurd r (by decide))
      exact ⟨l', a1, by rw [a2]; simp [wayLen], a3⟩
    | succ lo =>
      have hlo := q.low
      have hm : (lo + 1) * (l.length + 4) = lo * (l.length + 4) + (l.length + 4) := by rw [Nat.add_mul, Nat.one_mul]
      obtain ⟨⟨l0, b1, b2, b3⟩, r, b4⟩ := plain lo rfl (by rw [Nat.mul_comm]; omega)
      rw [if_neg (by rw [beq_iff_eq]; intro r; subst r; simp at hlo)]
      have := (more_eq (s1 := pre) (s2 := r) h1 hp hq 2 (by omega) 1 1 (chain t t lo) _ pre l0 _ 0 (by simp) b1 b2 b3 b4.symm (by simp only [wayLen]; simp; omega) rfl).1
      rw [way2] at this
      obtain ⟨l', c1, c2, c3⟩ := this
      exact ⟨l', c1, by rw [c2]; simp only [wayLen]; simp; omega, c3⟩
  | some h =>
    obtain ⟨d1, d2, d3⟩ := q.high
    have d4 : ¬ h < lo := by omega
    simp only [repeated, q.fin, Bool.false_eq_true, if_false]
    cases h with
    | zero =>
      obtain rfl : lo = 0 := by omega
      have : a = 0 := UInt64.toNat_inj.1 q.low
      have hc : c = 0 := UInt64.toNat_inj.1 d1
      subst this; subst hc; rw [if_pos (by decide), if_pos (by decide), h3]
      simp only [roundsRoom] at hs ⊢
      have hq' : (bsize (pre ++ l)).toNat = pre.length + l.length := by rw [← h3]; exact hq
      obtain ⟨l1, a1, a2, a3⟩ := Has.after (t := t) (u := .nothing) (m := 1) ⟨l, [7], h1, rfl, rfl, rfl, rfl⟩ hq' (by omega)
      rw [show bpush (pre ++ l) 7 = pre ++ l ++ [7] from rfl, a3]
      obtain ⟨l', b1, b2, b3⟩ := loose_eq (pre := pre) 1 a1 a2 (by omega) (fun _ => ⟨bsize (pre ++ l1), by rw [size_at _ (by simp; omega)]; simp [a2]⟩)
      exact ⟨l', b1, by rw [b2]; simp [wayLen], b3⟩
    | succ h =>
      simp only [roundsRoom] at hs ⊢
      cases lo with
      | zero =>
        have : a = 0 := UInt64.toNat_inj.1 q.low
        subst this; rw [if_pos (by decide), if_neg (by rw [beq_iff_eq]; intro r; subst r; simp at d1)]
        have ec : (c - 1).toNat = h := by rw [sub_nat _ _ (by rw [d1]; simp), d1]; simp
        obtain ⟨l1, a1, a2, a3⟩ := loose_eq (pre := pre) 1 h1 rfl (by omega) (fun _ => ⟨bsize (pre ++ l), by rw [size_at _ (by simp; omega)]; simp⟩)
        have a4 : ∃ r, loose 1 b = pre ++ l ++ r := ⟨[6, 0, 0, bsize (bpush b 6) - bsize b, 3], by rw [h3]; simp [loose, orElse, bpush]⟩
        obtain ⟨r, a4⟩ := a4
        rw [← h3] at a3
        simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hs ⊢
        have hm : (h + 1) * (l.length + 4 + 5) = h * (l.length + 4 + 5) + (l.length + 4 + 5) := by rw [Nat.add_mul, Nat.one_mul]
        have hk : h ≤ h * (l.length + 4 + 5) := Nat.le_mul_of_pos_right _ (by omega)
        have wl : wayLen 1 l.length + 4 = l.length + 4 + 5 := by simp [wayLen]
        have := (more_eq (s1 := pre) (s2 := r) h1 hp hq 1 (by omega) 65536 (c - 1) (way 1 t) _ pre l1 _ 0 (by omega) a1 a2 a3 a4.symm (by rw [ec, wl]; omega) rfl).1
        rw [ec, wl, way1] at this
        obtain ⟨l', c1, c2, c3⟩ := this
        exact ⟨l', c1, by omega, c3⟩
      | succ lo =>
        have hlo := q.low
        rw [if_neg (by rw [beq_iff_eq]; intro r; subst r; simp at hlo)]
        have hm : (lo + 1) * (l.length + 4) = lo * (l.length + 4) + (l.length + 4) := by rw [Nat.add_mul, Nat.one_mul]
        have eh : h + 1 - (lo + 1) = h - lo := by omega
        have ec : (c - a).toNat = h - lo := by rw [sub_nat _ _ (by omega), d1, hlo]; omega
        have hk : h - lo ≤ (h - lo) * (l.length + 4 + 5) := Nat.le_mul_of_pos_right _ (by omega)
        have wl : wayLen 1 l.length + 4 = l.length + 4 + 5 := by simp [wayLen]
        rw [eh] at hs ⊢
        obtain ⟨⟨l0, b1, b2, b3⟩, r, b4⟩ := plain lo rfl (by rw [Nat.mul_comm]; omega)
        have := (more_eq (s1 := pre) (s2 := r) h1 hp hq 1 (by omega) 65536 (c - a) (chain t t lo) _ pre l0 _ 0 (by omega) b1 b2 b3 b4.symm (by rw [ec, wl]; omega) rfl).1
        rw [ec, wl, way1] at this
        obtain ⟨l', c1, c2, c3⟩ := this
        have er : t.rounds (lo + 1) (some (h + 1)) = chain (chain t t lo) (.alt t .empty) (h - lo) := by simp only [St.rounds, if_neg d4]
        rw [er]; exact ⟨l', c1, by omega, c3⟩
