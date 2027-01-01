-- uses: GroupsWalk Copies Read
/-! Patterns in a buffer, a text in a buffer, and the match and its groups: for sed and expr. -/
def Pats : Nat → Buf → List (UInt64 × Pat) → Prop
  | _, b, [] => b = []
  | n, b, (z, p) :: ps => ∃ t l b', b = l ++ b' ∧ Code t l ∧ t.clean = p.build.clean ∧ z.toNat = n + l.length ∧ Pats (n + l.length) b' ps
theorem Pats.snoc {p l} (z : UInt64) (hl : Num p l) (ps : List (UInt64 × Pat)) : ∀ (n : Nat) (b : Buf), Pats n b ps → z.toNat = n + b.length + l.length → Pats n (b ++ l) (ps ++ [(z, p)]) := by
  induction ps with
  | nil => intro n b h hz; have h : b = [] := h; subst h; exact ⟨p.build, l, [], by simp, hl.1, rfl, by simpa using hz, rfl⟩
  | cons q ps ih =>
    obtain ⟨y, q⟩ := q
    intro n b h hz
    obtain ⟨t, l1, b', h1, h2, h3, h4, h6⟩ := h
    exact ⟨t, l1, b' ++ l, by rw [h1, List.append_assoc], h2, h3, h4, ih _ _ h6 (by rw [hz, h1]; simp; omega)⟩
/-! ### A pattern among all patterns -/
theorem Pats.open' {z P} (ps : List (UInt64 × Pat)) : ∀ {n b}, Pats n b ps → (z, P) ∈ ps → ∃ t pre l post, b = pre ++ (l ++ post) ∧ Code t l ∧ t.clean = P.build.clean ∧ z.toNat = n + pre.length + l.length ∧
    ∀ t' l', Code t' l' → t'.clean = P.build.clean → Pats n (pre ++ (l' ++ post)) ps := by
  induction ps with
  | nil => intro n b _ h; simp at h
  | cons a ps ih =>
    obtain ⟨y, Q⟩ := a
    intro n b ⟨t, l, b', h1, h2, h3, h4, h5⟩ h
    rcases List.mem_cons.1 h with h | h
    · cases h
      refine ⟨t, [], l, b', by simpa using h1, h2, h3, by simpa using h4, fun t' l' a1 a2 => ?_⟩
      have a3 := code_len _ _ a1; have a4 := code_len _ _ h2; have a5 := len_clean t'; have a6 := len_clean t; rw [a2] at a5; rw [h3] at a6
      have a3 : l'.length = l.length := by omega
      exact ⟨t', l', b', by simp, a1, a2, by rw [a3]; exact h4, by rw [a3]; exact h5⟩
    · obtain ⟨t', pre, l', post, a1, a2, a3, a4, a5⟩ := ih h5 h
      exact ⟨t', l ++ pre, l', post, by rw [h1, a1]; simp, a2, a3, by rw [a4]; simp; omega, fun t2 l2 b1 b2 => ⟨t, l, pre ++ (l2 ++ post), by simp, h2, h3, h4, a5 t2 l2 b1 b2⟩⟩
/-- a pattern of the list stands where the list says -/
theorem Pats.stands {z P ps N} (hN : N < 2 ^ 59) (hm : (z, P) ∈ ps) (hs : P.build.len ≤ 65536) : Stands (fun b => b.length = N ∧ Pats 0 b ps) P.build z.toNat := by
  refine ⟨fun b ⟨h1, h2⟩ => ?_, fun b h => by rw [h.1]; exact hN, hs⟩
  obtain ⟨t, pre, l, post, a1, a2, a3, a4, a5⟩ := h2.open' ps hm
  refine ⟨pre, l, post, t, a1, a2, a3, by omega, fun t' l' b1 b2 => ⟨?_, a5 t' l' b1 b2⟩⟩
  have c3 := code_len _ _ b1; have c4 := code_len _ _ a2; have c5 := len_clean t'; have c6 := len_clean t; rw [b2] at c5; rw [a3] at c6
  rw [← h1, a1]; simp only [List.length_append]; omega
theorem Pats.len {z P ps b} (h : Pats 0 b ps) (hm : (z, P) ∈ ps) : P.build.len ≤ z.toNat ∧ z.toNat ≤ b.length := by
  obtain ⟨t, pre, l, post, a1, a2, a3, a4, _⟩ := h.open' ps hm
  have c4 := code_len _ _ a2; have c5 := len_clean t; have c6 := len_clean P.build; rw [a3] at c5
  rw [a1]; simp only [List.length_append]; omega
theorem Text.zero {s e w} (h : Text s 0 e w) : ∃ r, s = w.map UInt8.toUInt64 ++ r ∧ e.toNat = w.length ∧ s.length < 2 ^ 59 := by
  obtain ⟨h0, u, r, h1, h2, h3⟩ := h
  have : u = [] := List.eq_nil_of_length_eq_zero h2.symm
  subst this; exact ⟨r, h1, by simpa using h3, h0⟩
theorem text_of {s r : Buf} {e : UInt64} {w : List UInt8} (h : s = w.map UInt8.toUInt64 ++ r) (he : e.toNat = w.length) (hs : s.length < 2 ^ 59) : Text s 0 e w := ⟨hs, [], r, h, rfl, by simpa using he⟩
def Dbl (b : Buf) (ps : List (UInt64 × Pat)) : Prop := ∃ H : UInt64, H.toNat ≤ 65536 ∧ b.length = 2 * H.toNat ∧ Pats 0 b (ps ++ ps.map fun a => (a.1 + H, a.2))
theorem Pats.append (ps qs : List (UInt64 × Pat)) (c : Buf) : ∀ {n b}, Pats n b ps → Pats (n + b.length) c qs → Pats n (b ++ c) (ps ++ qs) := by
  induction ps with
  | nil => intro n b h h'; have h : b = [] := h; subst h; exact h'
  | cons a ps ih =>
    obtain ⟨y, Q⟩ := a
    rintro n b ⟨t, l, b', rfl, h2, h3, h4, h5⟩ h'
    exact ⟨t, l, b' ++ c, by simp, h2, h3, h4, ih h5 (by simpa [Nat.add_assoc] using h')⟩
theorem Pats.shift (H : UInt64) (hH : H.toNat ≤ 65536) (ps : List (UInt64 × Pat)) : ∀ {n b}, Pats n b ps → n + b.length ≤ 65536 → Pats (n + H.toNat) b (ps.map fun a => (a.1 + H, a.2)) := by
  induction ps with
  | nil => intro n b h _; exact h
  | cons a ps ih =>
    obtain ⟨y, Q⟩ := a
    rintro n b ⟨t, l, b', rfl, h2, h3, h4, h5⟩ hl
    rw [List.length_append] at hl
    exact ⟨t, l, b', rfl, h2, h3, by show (y + H).toNat = _; rw [add_nat _ _ (by omega)]; omega, by rw [Nat.add_right_comm]; exact ih h5 (by omega)⟩
theorem Dbl.of {b ps} (h : Pats 0 b ps) (hl : b.length ≤ 65536) : Dbl (b ++ b) ps := by
  have hb : (bsize b).toNat = b.length := size_at b (by omega)
  refine ⟨bsize b, by omega, by rw [List.length_append]; omega, h.append _ _ _ ?_⟩
  have := h.shift (bsize b) (by omega) (by omega)
  rw [hb] at this; exact this (by omega)
/-- both copies of a pattern -/
theorem Dbl.stands {b ps z P} (h : Dbl b ps) (hm : (z, P) ∈ ps) : ∃ G : Buf → Prop, G b ∧ (∀ c, G c → c.length = b.length ∧ Dbl c ps) ∧ Stands G P.build z.toNat ∧ Stands G P.build (z.toNat + (bsize b / 2).toNat) ∧ z.toNat ≤ (bsize b / 2).toNat := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have hH : (bsize b / 2).toNat = H.toNat := by rw [UInt64.toNat_div, size_at _ (by omega), h2]; show 2 * H.toNat / 2 = _; omega
  have m1 : (z, P) ∈ ps ++ ps.map fun a => (a.1 + H, a.2) := List.mem_append_left _ hm
  have m2 : (z + H, P) ∈ ps ++ ps.map fun a => (a.1 + H, a.2) := List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩)
  have l1 := h3.len m1
  have l2 := h3.len m2
  have e : (z + H).toNat = z.toNat + H.toNat := add_nat _ _ (by omega)
  have s1 := Pats.stands (N := b.length) (by omega) m1 (by omega)
  have s2 := Pats.stands (N := b.length) (by omega) m2 (by omega)
  rw [e] at s2 l2
  exact ⟨_, ⟨rfl, h3⟩, fun c hc => ⟨hc.1, H, h1, by rw [hc.1]; exact h2, hc.2⟩, s1, by rw [hH]; exact s2, by omega⟩
theorem Dbl.first {z P b ps s i j e w a} (h : Dbl b ps) (hm : (z, P) ∈ ps) (ht : Text s i e w) (hj : j.toNat = i.toNat + a) (ha : a ≤ w.length) (hl : w.length < 2 ^ 39) :
    Dbl (first s z i j e b).b ps ∧ (first s z i j e b).b.length = b.length ∧
      match firstMatch P w a with
      | none => (_root_.first s z i j e b).k = 0
      | some (x, y) => (_root_.first s z i j e b).k ≠ 0 ∧ (e + 1 - (_root_.first s z i j e b).k).toNat = i.toNat + x ∧ (_root_.first s z i j e b).t.toNat = i.toNat + y ∧ a ≤ x ∧ x ≤ y ∧ y ≤ w.length := by
  obtain ⟨G, g1, g2, g3, _⟩ := h.stands hm
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := g3.opens b g1
  have sz := g3.size b g1
  have sm := g3.small
  have c1 := code_len _ _ h2; have c2 := len_clean t; rw [h3, len_clean] at c2
  have hb : Held t pre post z b := ⟨⟨l, h2, h1, h4, by omega⟩, by omega⟩
  obtain ⟨⟨T', k1, k2⟩, k3⟩ := first_eq h3 hb ht a hj ha hl
  obtain ⟨l', d1, d2, _⟩ := k1.code
  have := g2 _ (h5 T' l' d1 k2)
  rw [← d2] at this
  exact ⟨this.2, this.1, k3⟩
theorem Dbl.group {z P b ps s e w} {k i j : UInt64} (h : Dbl b ps) (hm : (z, P) ∈ ps) (ht : Text s 0 e w) (hw : w.length < 2 ^ 38) (hk : k.toNat ≤ 9) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ w.length) (hon : P.build.on w i.toNat j.toNat) :
    Dbl (_root_.group s e (bsize b / 2) z k i j b).b ps ∧ (_root_.group s e (bsize b / 2) z k i j b).b.length = b.length ∧ (_root_.group s e (bsize b / 2) z k i j b).place = P.group w k.toNat i.toNat j.toNat ∧ Inside w (_root_.group s e (bsize b / 2) z k i j b).place := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := h.stands hm
  obtain ⟨a1, a2, a3⟩ := group_eq ht hw (bsize b / 2) z k i j g1 g3 g4 g5 hk hij hj hon
  exact ⟨(g2 _ a1).2, (g2 _ a1).1, a2, a3⟩
