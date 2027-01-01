-- uses: SedRead
/-! The proof that tools/sed.lean runs a script as SedSpec says -/
/-! ## Running
### The line under work: the first numbers of a buffer. `Text s 0 e w`: they are `w` -/
theorem Text.zero {s e w} (h : Text s 0 e w) : ∃ r, s = w.map UInt8.toUInt64 ++ r ∧ e.toNat = w.length ∧ s.length < 2 ^ 59 := by
  obtain ⟨h0, u, r, h1, h2, h3⟩ := h
  have : u = [] := List.eq_nil_of_length_eq_zero h2.symm
  subst this; exact ⟨r, h1, by simpa using h3, h0⟩
theorem text_of {s r : Buf} {e : UInt64} {w : List UInt8} (h : s = w.map UInt8.toUInt64 ++ r) (he : e.toNat = w.length) (hs : s.length < 2 ^ 59) : Text s 0 e w := ⟨hs, [], r, h, rfl, by simpa using he⟩
theorem Text.none {s e w} (h : Text s 0 e w) : Text s 0 0 [] := by obtain ⟨r, h1, _, h3⟩ := h.zero; exact text_of (r := s) rfl rfl h3
theorem write_eq {r w out} (h : Text r 0 w out) (c : UInt64) (d : UInt8) (hc : c = d.toUInt64) (hl : out.length + 1 < 2 ^ 59) (w' : UInt64) (hw : w'.toNat = out.length + 1) : Text (write r w c) 0 w' (out ++ [d]) := by
  obtain ⟨t, h1, h2, h3⟩ := h.zero
  subst hc
  rw [write]
  by_cases q : w < bsize r
  · rw [if_pos q]
    rw [lt64, size_at _ (by omega)] at q
    cases t with
    | nil => rw [h1] at q; simp at q; omega
    | cons a t =>
      rw [bset_at _ a t _ h1 (by simpa using h2)]
      refine text_of (r := t) (by simp) (by simpa using hw) ?_
      have := congrArg List.length h1; simp at this ⊢; omega
  · rw [if_neg q]
    rw [lt64, size_at _ (by omega), h1] at q
    have : t = [] := by cases t with | nil => rfl | cons a t => simp at q; omega
    subst this
    exact text_of (r := []) (by rw [bpush_eq, h1]; simp) (by simpa using hw) (by rw [bpush_eq, h1]; simp; omega)
theorem load_eq {x j} (l : List UInt8) : ∀ (n : Nat) (i w : UInt64) (s : Buf) (out : List UInt8), Seg x i j l → l.length ≤ n → Text s 0 w out → out.length + l.length < 2 ^ 58 → ∀ w' : UInt64, w'.toNat = out.length + l.length → Text (load n x i j w s) 0 w' (out ++ l) := by
  induction l with
  | nil =>
    intro n i w s out h _ ht _ w' hw
    have : load n x i j w s = s := by cases n <;> simp [load, h.nil]
    obtain ⟨r, h1, h2, h3⟩ := ht.zero
    rw [this]; exact text_of (r := r) (by simpa using h1) (by simpa using hw) h3
  | cons c l ih =>
    intro n i w s out h hn ht hl w' hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    have hw0 : w.toNat = out.length := by have := ht.le; simpa using this.1.symm
    simp at hl hw hn
    rw [load, if_pos h1, h2]
    have := ih n (i + 1) (w + 1) _ (out ++ [c]) h3 hn (write_eq ht _ c rfl (by omega) _ (by rw [add_nat _ _ (by simp; omega), hw0]; rfl)) (by simp; omega) w' (by simp; omega)
    simpa using this
theorem carry_eq {s : Buf} {e : UInt64} {L : List UInt8} (hs : Text s 0 e L) (m : Nat) : ∀ (n : Nat) (p q w : UInt64) (r : Buf) (out : List UInt8), q.toNat = p.toNat + m → q.toNat ≤ L.length → m ≤ n → Text r 0 w out → out.length + m < 2 ^ 58 → ∀ w' : UInt64, w'.toNat = out.length + m →
    Text (carry n s p q w r) 0 w' (out ++ (L.drop p.toNat).take m) := by
  induction m with
  | zero =>
    intro n p q w r out hq hL _ ht _ w' hw
    have : carry n s p q w r = r := by cases n <;> simp [carry, UInt64.lt_iff_toNat_lt, hq]
    obtain ⟨t, h1, h2, h3⟩ := ht.zero
    rw [this]; exact text_of (r := t) (by simpa using h1) (by simpa using hw) h3
  | succ m ih =>
    intro n p q w r out hq hL hn ht hl w' hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hw0 : w.toNat = out.length := by have := ht.le; simpa using this.1.symm
    have hle := hs.le
    have hp : p.toNat < L.length := by omega
    have hg : bget s p = L[p.toNat].toUInt64 := hs.get p p.toNat (by simp) hp
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [carry, if_pos (by rw [lt64]; omega), hg]
    have := ih n (p + 1) q (w + 1) _ (out ++ [L[p.toNat]]) (by omega) hL (by omega) (write_eq ht _ _ rfl (by omega) _ (by rw [add_nat _ _ (by simp; omega), hw0]; rfl)) (by simp; omega) w' (by simp; omega)
    rw [p1] at this
    rw [List.drop_eq_getElem_cons hp, List.take_succ_cons]; simpa using this
theorem shown_eq {s : Buf} {e : UInt64} {L : List UInt8} (x : List UInt8) (hs : Text s 0 e L) (m : Nat) : ∀ (n : Nat) (p : UInt64) (o : List UInt8), L.length = p.toNat + m → m ≤ n → shown n x s p e o = o ++ L.drop p.toNat := by
  have he : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
  have hle := hs.le
  induction m with
  | zero =>
    intro n p o hq _
    have : shown n x s p e o = o := by cases n <;> simp [shown, UInt64.lt_iff_toNat_lt, hq, he]
    rw [this, List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ m ih =>
    intro n p o hq hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hp : p.toNat < L.length := by omega
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [shown, if_pos (by rw [lt64]; omega), hs.get p p.toNat (by simp) hp, ih n (p + 1) _ (by omega) (by omega), p1, put_eq, u8, List.drop_eq_getElem_cons hp]; simp
theorem line_eq {s : Buf} {e : UInt64} {L : List UInt8} (x : List UInt8) (hs : Text s 0 e L) (hl : L.length ≤ 2 ^ 38) (nl : Bool) (o : Out) : line x s e (oneIf nl) (oneIf o.owed) o.o = (o.add L nl).o := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  rw [line, ← hN, shown_eq x hs L.length N 0 _ (by simp) (by omega)]
  obtain ⟨o, w⟩ := o
  cases nl <;> cases w <;> simp [oneIf, Out.add, Out.close, put]
theorem owed_eq (o : Out) (L : List UInt8) (nl : Bool) : 1 - oneIf nl = oneIf (o.add L nl).owed := by cases nl <;> rfl
/-! ### The patterns stand twice in the buffer, the second time H numbers further on: `group` runs a part of a pattern in the second copy -/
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
/-- the new text; or it stopped because it is too long -/
theorem putNew_eq {x s e L j p q ps z P} {h : UInt64} (hs : Text s 0 e L) (hL : L.length < 2 ^ 38) (hpq : p.toNat ≤ q.toNat ∧ q.toNat ≤ L.length) (hz : (z, P) ∈ ps) (hon : P.build.on L p.toNat q.toNat) (ns : List New) :
    ∀ (n : Nat) (i w : UInt64) (b r : Buf) (out : List UInt8), NewIs x j i ns → j.toNat < 2 ^ 33 → j.toNat - i.toNat < n → Text r 0 w out → out.length < 2 ^ 57 → Dbl b ps → h = bsize b / 2 →
    let full := out ++ ns.flatMap (New.text P L p.toNat q.toNat)
    let d := putNew n x z h e i j p q w b s r
    Dbl d.b ps ∧ d.b.length = b.length ∧ (Text d.r 0 d.e full ∨ 2 ^ 38 ≤ d.e.toNat ∧ 2 ^ 38 ≤ full.length) := by
  induction ns with
  | nil =>
    intro n i w b r out h' _ _ ht _ hb _
    have h' : i = j := h'
    have : putNew n x z h e i j p q w b s r = { b := b, r := r, e := w, y := 1 } := by cases n <;> simp [putNew, h']
    rw [this]; exact ⟨hb, rfl, .inl (by simpa using ht)⟩
  | cons c ns ih =>
    intro n i w b r out hc hj hn ht ho hb hh
    have hw0 : w.toNat = out.length := by have := ht.le; simpa using this.1.symm
    have lt : i < j := by cases c <;> exact hc.1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [lt64] at lt
    rw [putNew]
    by_cases big : w < 274877906944
    · rw [if_pos (by simp [UInt64.lt_iff_toNat_lt, lt]; simpa [UInt64.lt_iff_toNat_lt] using big)]
      rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl] at big
      have w1 : (w + 1).toNat = out.length + 1 := by rw [add_nat _ _ (by simp; omega), hw0]; rfl
      have i1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have i2 : (i + 2).toNat = i.toNat + 2 := by rw [add_nat _ _ (by simp; omega)]; rfl
      obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
      -- a piece of the line
      have copy : ∀ p q : UInt64, p.toNat ≤ q.toNat → q.toNat ≤ L.length → Text (carry N s p q w r) 0 (w + (q - p)) (out ++ piece L (p.toNat, q.toNat)) ∧ (out ++ piece L (p.toNat, q.toNat)).length < 2 ^ 57 := by
        intro p q h1 h2
        have qp : (q - p).toNat = q.toNat - p.toNat := sub_nat _ _ h1
        exact ⟨carry_eq hs (q.toNat - p.toNat) N p q w r out (by omega) h2 (by omega) ht (by omega) _ (by rw [add_nat _ _ (by omega), hw0, qp]), by simp only [piece, List.length_append, List.length_take, List.length_drop]; omega⟩
      cases c with
      | byte c =>
        rcases hc.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h0, h2, h3⟩
        · simp only [beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, if_false]
          have := ih n (i + 1) (w + 1) b _ (out ++ [c]) h4 hj (by omega) (write_eq ht _ c h3 (by omega) _ w1) (by simp; omega) hb hh
          simpa [New.text] using this
        · simp only [h1, h0, show ((92 : UInt64) == 38) = false from rfl, show ((92 : UInt64) == 92) = true from rfl, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, if_true]
          have := ih n (i + 2) (w + 1) b _ (out ++ [c]) h3 hj (by omega) (write_eq ht _ c h2 (by omega) _ w1) (by simp; omega) hb hh
          simpa [New.text] using this
      | whole =>
        simp only [hc.2.1, show ((38 : UInt64) == 38) = true from rfl, if_true, ← hN]
        obtain ⟨c1, c2⟩ := copy p q hpq.1 hpq.2
        have := ih n (i + 1) (w + (q - p)) b _ _ hc.2.2 hj (by omega) c1 c2 hb hh
        simpa [New.text] using this
      | group k =>
        obtain ⟨_, h1, h2, h3, h4, h5⟩ := hc
        obtain ⟨g1, g2, g3, g4⟩ := hb.group (k := rd x (i + 1) - 48) hz hs hL (by omega) hpq.1 hpq.2 hon
        rw [← hh, h3] at g3
        rw [← hh] at g1 g2 g4
        simp only [h1, h2, show ((92 : UInt64) == 38) = false from rfl, show ((92 : UInt64) == 92) = true from rfl, show ((1 : UInt64) == 1) = true from rfl, Bool.false_eq_true, if_false, if_true, ← hN]
        generalize group s e h z (rd x (i + 1) - 48) p q b = g at *
        obtain ⟨c1, c2⟩ := copy g.p g.q g4.1 g4.2
        have := ih n (i + 2) (w + (g.q - g.p)) g.b _ _ h5 hj (by omega) c1 c2 g1 (by rw [hh, bsize, bsize, g2])
        rw [g2] at this
        have e1 : New.text P L p.toNat q.toNat (.group k) = piece L (g.p.toNat, g.q.toNat) := by rw [New.text, ← g3]; rfl
        rw [List.flatMap_cons, e1, ← List.append_assoc]; exact this
    · rw [if_neg (by simp [big])]
      rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl] at big
      exact ⟨hb, rfl, .inr ⟨by simpa using big, by simp; omega⟩⟩
/-! ### `s` -/
theorem firstMatch_in {P w a s t} (hw : w.length < 2 ^ 39) (ha : a ≤ w.length) (h : firstMatch P w a = some (s, t)) : a ≤ s ∧ s ≤ t ∧ t ≤ w.length := by
  have := (firstMatch_some P w a s t (by omega) ha).1 h; exact ⟨this.1, this.2.2.1.1, this.2.1⟩
/-- `change` from place a on; `out` is what has been written, `res` what the spec says about the rest -/
def ChangeIs (b : Buf) (ps : List (UInt64 × Pat)) (y : Bool) (out : List UInt8) (d : Done) (res : List UInt8 × Bool) : Prop :=
  Dbl d.b ps ∧ d.b.length = b.length ∧ (Text d.r 0 d.e (out ++ res.1) ∨ 2 ^ 38 ≤ d.e.toNat ∧ 2 ^ 38 ≤ (out ++ res.1).length) ∧ d.y = oneIf (y || res.2)
theorem ChangeIs.of {b b' ps y y' out out' d res res'} (h : ChangeIs b' ps y' out' d res') (h1 : b'.length = b.length) (h2 : out' ++ res'.1 = out ++ res.1) (h3 : (y' || res'.2) = (y || res.2)) : ChangeIs b ps y out d res := by
  obtain ⟨a1, a2, a3, a4⟩ := h; exact ⟨a1, by omega, by rw [← h2]; exact a3, by rw [← h3]; exact a4⟩
theorem take_app (L : List UInt8) (a q : Nat) (h : a ≤ q) : (L.drop a).take (q - a) ++ L.drop q = L.drop a := by
  have := List.take_append_drop (q - a) (L.drop a); rwa [List.drop_drop, Nat.add_sub_cancel' h] at this
theorem change_eq {x s e L i j z ps} (S : Subst) (hz : (z, S.pat) ∈ ps) (hs : Text s 0 e L) (hL : L.length < 2 ^ 38) (hj : j.toNat < 2 ^ 32) (hi : j.toNat - i.toNat < x.length) (hn : NewIs x j i S.new) (n : Nat) :
    ∀ (n' : Nat) (a : UInt64) (u : Bool) (k w : UInt64) (y : Bool) (b r : Buf) (out : List UInt8), Dbl b ps → b.length ≤ 131072 → a.toNat ≤ L.length → 2 * (L.length - a.toNat) + (if u then 0 else 1) < n → 2 * (L.length - a.toNat) + (if u then 0 else 1) < n' →
      Text r 0 w out → out.length ≤ 2 ^ 38 + a.toNat →
      ChangeIs b ps y out (change n x z i j (oneIf S.all) e a (oneIf u) k (oneIf y) w b s r) (S.on L n' a.toNat u k.toNat) := by
  have hle := hs.le
  have he : e.toNat = L.length := by simpa using hle.1.symm
  induction n with
  | zero => intro n' a u k w y b r out _ _ _ h; omega
  | succ n ih =>
    intro n' a u k w y b r out hp h6 ha h1 h2 ht ho
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n' ≠ 0 by omega)
    have hw0 : w.toNat = out.length := by have := ht.le; simpa using this.1.symm
    obtain ⟨f1, f2, f3⟩ := hp.first (a := a.toNat) hz hs (j := a) (by simp) ha (by omega)
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [change, Subst.on]
    simp only [← hN]
    generalize first s z 0 a e b = m at f1 f2 f3 ⊢
    have ea : (e - a).toNat = L.length - a.toNat := by rw [sub_nat _ _ (by omega), he]
    cases q : firstMatch S.pat L a.toNat with
    | none =>
      rw [q] at f3
      simp only [show m.k = 0 from f3, beq_self_eq_true, if_true]
      refine ⟨f1, f2, .inl ?_, by simp⟩
      have := carry_eq hs (L.length - a.toNat) N a e w r out (by omega) (by omega) (by omega) ht (by omega) (w + (e - a)) (by rw [add_nat _ _ (by omega), hw0, ea])
      rwa [List.take_of_length_le (by simp)] at this
    | some pq =>
      obtain ⟨p, q'⟩ := pq
      rw [q] at f3
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := f3
      rw [UInt64.toNat_zero, Nat.zero_add] at g2 g3
      simp only [beq_eq_false_iff_ne.2 g1, Bool.false_eq_true, if_false]
      generalize e + 1 - m.k = P at g2 ⊢
      generalize m.t = Q at g3 ⊢
      have c1 : ((oneIf u == 1 && P == a) && Q == a) = decide (u = true ∧ p = a.toNat ∧ q' = a.toNat) := by
        rw [Bool.eq_iff_iff]; simp only [oneIf_iff, Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, g2, g3, decide_eq_true_eq, and_assoc]
      simp only [c1, decide_eq_true_eq]
      by_cases q1 : u = true ∧ p = a.toNat ∧ q' = a.toNat
      · rw [if_pos q1, if_pos q1]
        obtain ⟨rfl, _, _⟩ := q1
        by_cases q2 : a.toNat < L.length
        · rw [if_pos (by rw [lt64]; omega), if_pos q2]
          have a1 : (a + 1).toNat = a.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
          have w1 := write_eq ht (bget s a) L[a.toNat] (hs.get a a.toNat (by simp) q2) (by omega) (w + 1) (by rw [add_nat _ _ (by simp; omega), hw0]; rfl)
          have := ih n' (a + 1) false k (w + 1) y m.b _ _ f1 (by omega) (by omega) (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) w1 (by simp; omega)
          rw [a1] at this
          refine this.of f2 ?_ rfl
          rw [List.drop_eq_getElem_cons q2, List.take_succ_cons, List.take_zero]; simp
        · rw [if_neg (by rw [lt64]; omega), if_neg q2]
          exact ⟨f1, f2, .inl (by simpa using ht), by simp⟩
      rw [if_neg q1, if_neg q1]
      have dec : 2 * (L.length - q') + 0 < 2 * (L.length - a.toNat) + (if u then 0 else 1) := by
        by_cases r1 : q' = a.toNat
        · have : u = false := by cases u; rfl; exact absurd ⟨rfl, by omega, r1⟩ q1
          subst this; simp; omega
        · split <;> omega
      by_cases q2 : 1 < k.toNat
      · rw [if_pos (by rw [lt64]; exact q2), if_pos q2]
        have wq : (w + (Q - a)).toNat = out.length + (q' - a.toNat) := by rw [add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega), hw0, g3]
        have t1 := carry_eq hs (q' - a.toNat) N a Q w r out (by omega) (by omega) (by omega) ht (by omega) _ wq
        have := ih n' Q true (k - 1) _ y m.b _ _ f1 (by omega) (by omega) (by simp only [if_true, g3]; omega) (by simp only [if_true, g3]; omega) t1 (by simp; omega)
        rw [sub_nat _ _ (by simp; omega), show (1 : UInt64).toNat = 1 from rfl, g3] at this
        exact this.of f2 (by simp) rfl
      · rw [if_neg (by rw [lt64]; exact q2), if_neg q2]
        have wp : (w + (P - a)).toNat = out.length + (p - a.toNat) := by rw [add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega), hw0, g2]
        have t1 := carry_eq hs (p - a.toNat) N a P w r out (by omega) (by omega) (by omega) ht (by omega) _ wp
        have on := (firstMatch_some S.pat L a.toNat p q' (by omega) ha).1 q
        rw [← best_build S.pat L _ a.toNat p q' rfl] at on
        obtain ⟨t0, t3, t2⟩ := putNew_eq (p := P) (q := Q) (h := bsize m.b / 2) hs hL (by omega) hz (by rw [g2, g3]; exact on.2.2.1) S.new (len' x) i _ m.b _ _ hn (by omega) (by unfold len'; omega) t1 (by simp; omega) f1 rfl
        simp only [g2, g3] at t2
        generalize putNew (len' x) x z (bsize m.b / 2) e i j P Q (w + (P - a)) m.b s (carry N s a P w r) = f at t0 t2 t3 ⊢
        have f3 : f.b.length = b.length := t3.trans f2
        have nt : S.new.flatMap (New.text S.pat L p q') = S.newText L p q' := rfl
        rw [nt] at t2
        by_cases big : f.e < 274877906944
        · rw [show (!decide (f.e < 274877906944)) = false by simp [big]]
          simp only [Bool.false_eq_true, if_false]
          rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl] at big
          have t2 := t2.resolve_right (by omega)
          have fl : f.e.toNat = (out ++ (L.drop a.toNat).take (p - a.toNat) ++ S.newText L p q').length := by have := t2.le; simpa using this.1.symm
          cases all : S.all with
          | true =>
            simp only [show (oneIf true == 1) = true from rfl, if_true]
            have := ih n' Q true k f.e true f.b f.r _ t0 (by omega) (by omega) (by simp only [if_true, g3]; omega) (by simp only [if_true, g3]; omega) t2 (by omega)
            rw [g3, all] at this
            exact this.of f3 (by simp) (by simp)
          | false =>
            simp only [show (oneIf false == 1) = false from rfl, Bool.false_eq_true, if_false]
            refine ⟨t0, f3, .inl ?_, by simp [oneIf]⟩
            have := carry_eq hs (L.length - q') N Q e f.e f.r _ (by omega) (by omega) (by omega) t2 (by omega) (f.e + (e - Q)) (by rw [add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega), fl]; omega)
            rw [g3, List.take_of_length_le (l := L.drop q') (i := L.length - q') (by simp)] at this
            simpa using this
        · rw [show (!decide (f.e < 274877906944)) = true by simp [big]]
          simp only [if_true]
          rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl] at big
          refine ⟨t0, f3, .inr ⟨by simp; omega, ?_⟩, by simp [oneIf]⟩
          have : 2 ^ 38 ≤ (out ++ (L.drop a.toNat).take (p - a.toNat) ++ S.newText L p q').length := by
            rcases t2 with t2 | t2
            · have := t2.le; simp only [UInt64.toNat_zero, Nat.zero_add] at this; omega
            · exact t2.2
          simp only [List.length_append] at this ⊢; omega
theorem apply_eq {x s e L i j z ps b r} (S : Subst) (k : UInt64) (hk : k.toNat = S.nth) (hz : (z, S.pat) ∈ ps) (hs : Text s 0 e L) (hL : L.length < 2 ^ 38) (hj : j.toNat < 2 ^ 32) (hi : j.toNat - i.toNat < x.length) (hn : NewIs x j i S.new)
    (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hr : Text r 0 0 []) : ChangeIs b ps false [] (change 1099511627776 x z i j (oneIf S.all) e 0 0 k 0 0 b s r) (S.apply L) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  rw [← hN, Subst.apply, ← hk]
  exact change_eq S hz hs hL hj hi hn N (2 * L.length + 2) 0 false k 0 false b r [] hp h6 (by simp) (by simp; omega) (by simp) hr (by simp)
/-! ### Is the command for this line? -/
theorem contains_first (P : Pat) (w : List UInt8) (h : w.length < 2 ^ 39) : decide (Contains P w) = (firstMatch P w 0).isSome := by
  have := firstMatch_none P w 0 (by omega) (Nat.zero_le _)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, contains_on, Option.isSome_iff_ne_none, ne_eq, this]
  constructor
  · intro ⟨s, j, h⟩ q; exact q s j (Nat.zero_le _) h
  · intro q; exact Classical.byContradiction fun r => q fun s t _ h => r ⟨s, t, h⟩
theorem meant_eq {ps b s e L t a h n} {o : Addr} (last : Bool) (ho : AddrNum ps (some o) t a) (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hs : Text s 0 e L) (hL : L.length < 2 ^ 39) (hh : h.toNat = n) :
    Dbl (meant t a h (oneIf last) e s b).b ps ∧ (meant t a h (oneIf last) e s b).b.length = b.length ∧ (meant t a h (oneIf last) e s b).ok = oneIf (o.means L n last) := by
  match o, ho with
  | .num k, ho =>
    obtain ⟨rfl, ho1⟩ := ho
    have : (h == a) = decide (n = k) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hh, ho1]
    rw [meant, if_pos (by decide), this]; exact ⟨hp, rfl, rfl⟩
  | .last, ho => have ho : t = 2 := ho; subst ho; exact ⟨hp, rfl, rfl⟩
  | .fits P, ho =>
    obtain ⟨rfl, ho1⟩ := ho
    obtain ⟨f1, f2, f3⟩ := hp.first (a := 0) (j := 0) ho1 hs rfl (Nat.zero_le _) hL
    rw [meant, if_neg (by decide), if_neg (by decide)]
    refine ⟨f1, f2, ?_⟩
    simp only [Addr.means, contains_first P L hL]
    cases q : firstMatch P L 0 with
    | none => rw [q] at f3; simp only [show (first s a 0 0 e b).k = 0 from f3]; rfl
    | some xy => rw [q] at f3; simp only [beq_eq_false_iff_ne.2 f3.1]; rfl
/-- after the command at j has been looked at: its row has a new first number, the rest of the table is as before -/
def TurnIs (x : List UInt8) (ps : List (UInt64 × Pat)) (b : Buf) (c : Cmd) (t1 m t2 : List UInt64) (y : Turn) (a : Bool × Range) : Prop :=
  Dbl y.b ps ∧ y.b.length = b.length ∧ y.ok = oneIf a.1 ∧ ∃ p', y.t = t1 ++ (p' :: m ++ t2) ∧ Row x ps c a.2 (p' :: m)
theorem num_lt {a h : UInt64} {n k : Nat} (h1 : h.toNat = n) (h2 : a.toNat = k) : (h < a ↔ n < k) ∧ (a < h ↔ k < n) ∧ (h ≤ a ↔ n ≤ k) ∧ (a ≤ h ↔ k ≤ n) ∧ (h ≠ a ↔ n ≠ k) := by
  refine ⟨by rw [lt64]; omega, by rw [lt64]; omega, by rw [UInt64.le_iff_toNat_le]; omega, by rw [UInt64.le_iff_toNat_le]; omega, by rw [ne_eq, ← UInt64.toNat_inj]; omega⟩
theorem chosen_eq {x ps c r b s e L h n j p' m t1 t2} (last : Bool) (hr : Row x ps c r (p' :: m)) (hj : j.toNat = t1.length) (hlt : t1.length + 12 < 2 ^ 60) (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hs : Text s 0 e L) (hL : L.length < 2 ^ 39) (hh : h.toNat = n) :
    TurnIs x ps b c t1 m t2 (chosen j h (oneIf last) e s b (t1 ++ (p' :: m ++ t2))) (c.chosen L n last r) := by
  obtain ⟨p, _, a, q, d, m', h1, h2, h3, h4, h5, h7, h8⟩ := hr
  cases h1
  have j1 : ∀ k : UInt64, k.toNat ≤ 12 → (j + k).toNat = t1.length + k.toNat := fun k hk => by rw [add_nat _ _ (by omega), hj]
  have g0 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) j = p' := bget_at t1 _ _ rfl hj
  have g1 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 1) = a := bget_at (t1 ++ [p']) _ (q :: d :: oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 1 (by decide)]; simp)
  have g2 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 2) = q := bget_at (t1 ++ [p', a]) _ (d :: oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 2 (by decide)]; simp)
  have g3 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 3) = d := bget_at (t1 ++ [p', a, q]) _ (oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 3 (by decide)]; simp)
  have set : ∀ k, bset (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) j k = t1 ++ (k :: a :: q :: d :: oneIf c.neg :: m' ++ t2) := fun k => bset_at t1 _ _ k rfl hj
  simp only [chosen, g0, g1, g2, g3, set]
  -- the row with another first number
  have new : ∀ r' k, RangeNum r' p k → (c.b = none → r' = .before) → Row x ps c r' (k :: a :: q :: d :: oneIf c.neg :: m') := fun r' k e1 e2 => ⟨p, _, a, q, d, m', rfl, h2, e1, e2, h5, h7, h8⟩
  obtain ⟨ca, cb, neg, act⟩ := c
  simp only at h2 h4 h5 h7 new
  cases ca with
  | none =>
    have h2 : p = 0 := h2
    subst h2
    have : r = .before := h4 (h7 rfl)
    subst this
    have h3 : p' = 0 := h3
    subst h3
    rw [if_pos (by decide)]
    exact ⟨hp, rfl, rfl, 0, rfl, new _ _ rfl fun _ => rfl⟩
  | some A =>
    have p0 : p = 1 ∨ p = 2 ∨ p = 3 := by match A, h2 with | .num _, h => exact .inl h.1 | .last, h => exact .inr (.inl h) | .fits _, h => exact .inr (.inr h.1)
    cases cb with
    | none =>
      have : r = .before := h4 rfl
      subst this
      have h3 : p' = p := h3
      subst h3
      have h5 : q = 0 := h5
      subst h5
      rw [if_neg (by rcases p0 with rfl | rfl | rfl <;> decide), if_pos (by decide)]
      obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh
      exact ⟨m1, m2, m3, _, rfl, new _ _ rfl fun _ => rfl⟩
    | some B =>
      have q0 : (q == 0) = false := by rw [h5.none_iff]; rfl
      have never : ∀ r', (some B = none → r' = Range.before) := fun _ h => by cases h
      cases r with
      | over =>
        obtain ⟨rfl, rfl⟩ := h3
        rw [if_neg (by decide), q0, if_neg (by decide), if_pos (by decide)]
        exact ⟨hp, rfl, rfl, 9, rfl, new _ _ ⟨rfl, rfl⟩ (never _)⟩
      | inside =>
        obtain ⟨rfl, _⟩ := h3
        have b1 : (p + 4 == 0) = false ∧ ¬ (7 < p + 4) ∧ 3 < p + 4 := by rcases p0 with rfl | rfl | rfl <;> decide
        have over : RangeNum A.after p (if p + 4 == 5 then 9 else p + 4 - 4) := by
          match A, h2 with
          | .num _, h => rw [h.1]; exact ⟨rfl, rfl⟩
          | .last, h => have h : p = 2 := h; rw [h]; exact rfl
          | .fits _, h => rw [h.1]; exact rfl
        have stay : RangeNum .inside p (p + 4) := ⟨rfl, by rcases p0 with rfl | rfl | rfl <;> decide⟩
        simp only [b1.1, q0, Bool.false_eq_true, if_false, if_neg b1.2.1, if_pos b1.2.2]
        match B, h5 with
        | .num k, h5 =>
          obtain ⟨rfl, h51⟩ := h5
          obtain ⟨n1, _, n3, _⟩ := num_lt hh h51
          rw [if_pos (by decide)]
          refine ⟨hp, rfl, ?_, ?_⟩
          · simp only [Cmd.chosen, oneIf, decide_eq_true_eq, n3]
          · by_cases z : n < k
            · simp only [Cmd.chosen, if_pos (n1.2 z), if_pos z]; exact ⟨_, rfl, new _ _ stay (never _)⟩
            · simp only [Cmd.chosen, if_neg fun h => z (n1.1 h), if_neg z]; exact ⟨_, rfl, new _ _ over (never _)⟩
        | .last, h5 =>
          have h5' : q = 2 := h5
          obtain ⟨m1, m2, m3⟩ := meant_eq last h5 hp h6 hs hL hh
          rw [if_neg (by rw [h5']; decide)]
          refine ⟨m1, m2, rfl, ?_⟩
          simp only [m3, oneIf_iff, Cmd.chosen]
          cases (Addr.last).means L n last
          · exact ⟨_, rfl, new _ _ stay (never _)⟩
          · exact ⟨_, rfl, new _ _ over (never _)⟩
        | .fits P, h5 =>
          have h5' : q = 3 := h5.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h5 hp h6 hs hL hh
          rw [if_neg (by rw [h5']; decide)]
          refine ⟨m1, m2, rfl, ?_⟩
          simp only [m3, oneIf_iff, Cmd.chosen]
          cases (Addr.fits P).means L n last
          · exact ⟨_, rfl, new _ _ stay (never _)⟩
          · exact ⟨_, rfl, new _ _ over (never _)⟩
      | before =>
        have h3 : p' = p := h3
        subst h3
        have b1 : (p' == 0) = false ∧ ¬ (7 < p') ∧ ¬ (3 < p') := by rcases p0 with rfl | rfl | rfl <;> decide
        have pas : (q == 1 && decide (d ≤ h)) = B.passed n := by
          match B, h5 with
          | .num k, h5 => obtain ⟨rfl, h51⟩ := h5; rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_and]; simp only [Addr.passed, (num_lt hh h51).2.2.2.1]
          | .last, h5 => rw [show q = 2 from h5]; rfl
          | .fits _, h5 => rw [h5.1]; rfl
        have stay : RangeNum .before p' p' := rfl
        have goon : RangeNum .inside p' (p' + 4) := ⟨rfl, by rcases p0 with rfl | rfl | rfl <;> decide⟩
        simp only [b1.1, q0, Bool.false_eq_true, if_false, if_neg b1.2.1, if_neg b1.2.2, pas]
        match A, h2 with
        | .num k, h2 =>
          obtain ⟨rfl, h21⟩ := h2
          obtain ⟨n1, _, _, _, n5⟩ := num_lt hh h21
          have st : (decide (h < a) || q == 1 && h != a && decide (d < h)) = !(Addr.num k).starts L n last B := by
            have e1 : (h != a) = !(n == k) := by rw [bne]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, hh, h21]
            have e2 : (q == 1 && decide (d < h)) = !B.reaches n := by
              match B, h5 with
              | .num k, h5 =>
                obtain ⟨rfl, h51⟩ := h5
                rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_and, Bool.eq_iff_iff]; simp only [Addr.reaches, decide_eq_true_eq, (num_lt hh h51).2.1, Bool.not_eq_true', decide_eq_false_iff_not]; omega
              | .last, h5 => rw [show q = 2 from h5]; rfl
              | .fits _, h5 => rw [h5.1]; rfl
            have e3 : (q == 1 && h != a && decide (d < h)) = ((h != a) && (q == 1 && decide (d < h))) := by cases (q == 1) <;> cases (h != a) <;> rfl
            rw [e3, e2, e1, Addr.starts]
            generalize B.reaches n = z
            by_cases k1 : n = k
            · subst k1; simp [n1]
            · by_cases k2 : n < k
              · simp [n1, k1, k2]; omega
              · have : k < n := by omega
                simp [n1, k1, k2, this]
          rw [if_pos (by decide), st]
          simp only [Cmd.chosen]
          cases (Addr.num k).starts L n last B
          · exact ⟨hp, rfl, rfl, _, rfl, new _ _ stay (never _)⟩
          · refine ⟨hp, rfl, rfl, ?_⟩
            simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
            cases B.passed n
            · exact ⟨5, rfl, new _ _ goon (never _)⟩
            · exact ⟨9, rfl, new _ _ ⟨rfl, rfl⟩ (never _)⟩
        | .last, h2 =>
          have h2' : p' = 2 := h2
          obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh
          rw [if_neg (by rw [h2']; decide)]
          simp only [Cmd.chosen, Addr.starts]
          rw [m3]
          rcases Bool.eq_false_or_eq_true ((Addr.last).means L n last) with q1 | q1 <;> rcases Bool.eq_false_or_eq_true (B.passed n) with q2 | q2 <;> simp only [q1, q2, oneIf_iff, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_true, if_false]
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ goon (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
        | .fits P, h2 =>
          have h2' : p' = 3 := h2.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh
          rw [if_neg (by rw [h2']; decide)]
          simp only [Cmd.chosen, Addr.starts]
          rw [m3]
          rcases Bool.eq_false_or_eq_true ((Addr.fits P).means L n last) with q1 | q1 <;> rcases Bool.eq_false_or_eq_true (B.passed n) with q2 | q2 <;> simp only [q1, q2, oneIf_iff, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_true, if_false]
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ goon (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
theorem textOut_eq (x : List UInt8) (e : UInt64) : ∀ (t : List UInt8) (n : Nat) (i : UInt64) (o : List UInt8), TextIs x e i t → t.length < n → textOut n x i e o = o ++ t := by
  intro t; induction t with
  | nil =>
    intro n i o h hn
    have h : i = e := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    subst h
    rw [textOut, if_neg (by rw [lt64]; omega)]; simp
  | cons c t ih =>
    intro n i o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨lt, h⟩ := h
    simp only [List.length_cons] at hn
    rw [textOut, if_pos lt]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [if_neg (by simpa using h1), h2, ih n _ _ h3 (by omega)]; simp [put]
    · rw [if_pos (by simp [h1]), h2, ih n _ _ h3 (by omega)]; simp [put]
theorem takeWhile_nl (L : List UInt8) : (L.takeWhile (· ≠ 10)).length < L.length ↔ 10 ∈ L := by
  induction L with
  | nil => simp
  | cons c L ih =>
    by_cases q : c = 10
    · simp [q]
    · rw [List.takeWhile_cons_of_pos (by simpa using q)]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, ih, List.mem_cons]
      exact ⟨.inr, fun h => h.resolve_left (fun e => q e.symm)⟩
theorem upToNl_eq (x : List UInt8) {s : Buf} {e : UInt64} {L : List UInt8} (hs : Text s 0 e L) (hL : L.length < 2 ^ 38) : ∀ (m : Nat) (n : Nat) (p : UInt64), p.toNat + m = L.length → m ≤ n →
    (upToNl n x s p e).toNat = p.toNat + ((L.drop p.toNat).takeWhile (· ≠ 10)).length := by
  have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
  intro m; induction m with
  | zero =>
    intro n p hp _
    have : ¬ p < e := by rw [lt64]; omega
    have d : L.drop p.toNat = [] := List.drop_eq_nil_of_le (by omega)
    cases n with
    | zero => simp [upToNl, d]
    | succ n => rw [upToNl, if_neg this, d]; simp; omega
  | succ m ih =>
    intro n p hp hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have lt : p.toNat < L.length := by omega
    have g : bget s p = L[p.toNat].toUInt64 := hs.get p p.toNat (by simp) lt
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [upToNl, if_pos (by rw [lt64]; omega), g, List.drop_eq_getElem_cons lt]
    simp only [is8 10 10 rfl, decide_eq_true_eq]
    by_cases q : L[p.toNat] = 10
    · rw [if_pos q, List.takeWhile_cons_of_neg (by simpa using q)]; simp
    · rw [if_neg q, List.takeWhile_cons_of_pos (by simpa using q), ih n (p + 1) (by omega) (by omega), p1]; simp; omega
/-! ### All commands for one line -/
def End.code : End → UInt64
  | .on => 0
  | .d => 1
  | .q => 2
  | .long => 3
  | .next false _ => 4
  | .next true _ => 5
  | .again => 6
/-- one byte, as the program and as `visible` write it -/
theorem visible_eq (c : UInt8) (o : List UInt8) :
    let v := c.toUInt64
    let l : UInt64 := if v == 92 then 92 else if v == 7 then 97 else if v == 8 then 98 else if v == 12 then 102 else if v == 10 then 110 else if v == 13 then 114 else if v == 9 then 116 else if v == 11 then 118 else 0
    let w : UInt64 := if l != 0 then 2 else if 32 ≤ v && v ≤ 126 then 1 else 4
    (if (l != 0) = true then put (put o 92) l else if (w == 1) = true then put o v else put (put (put (put o 92) (48 + v / 64)) (48 + v / 8 % 8)) (48 + v % 8)) = o ++ visible c ∧ w.toNat = (visible c).length := by
  intro v l w
  have k : (if (l != 0) = true then [92, l.toUInt8] else if (w == 1) = true then [v.toUInt8] else [92, (48 + v / 64).toUInt8, (48 + v / 8 % 8).toUInt8, (48 + v % 8).toUInt8]) = visible c ∧ w.toNat = (visible c).length := by
    revert c; exact allBytes (by decide)
  refine ⟨?_, k.2⟩
  rw [← k.1]
  split
  · simp [put]
  split <;> simp [put]
theorem listed_eq {s : Buf} {e : UInt64} {L : List UInt8} (x : List UInt8) (hs : Text s 0 e L) : ∀ (t : List UInt8) (n : Nat) (p col : UInt64) (o : List UInt8), t = L.drop p.toNat → p.toNat ≤ L.length → t.length < n → col.toNat ≤ 69 →
    listed n x s p e col o = o ++ listing col.toNat t ++ [10] := by
  have he : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
  have hle := hs.le
  intro t; induction t with
  | nil =>
    intro n p col o ht hp hn _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have : L.length ≤ p.toNat := List.drop_eq_nil_iff.1 ht.symm
    rw [listed, if_neg (by rw [lt64]; omega)]; simp [listing, put]
  | cons c t ih =>
    intro n p col o ht hp hn hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have lt : p.toNat < L.length := by
      have := congrArg List.length ht; simp at this; omega
    have d := List.drop_eq_getElem_cons lt
    rw [d, List.cons.injEq] at ht
    obtain ⟨hc0, ht⟩ := ht
    have g : bget s p = c.toUInt64 := hc0 ▸ hs.get p p.toNat (by simp) lt
    have p1 : (p + 1).toNat = p.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [listed, if_pos (by rw [lt64]; omega)]
    simp only [g]
    have key := visible_eq c
    dsimp only at key
    generalize (if (c.toUInt64 == 92) = true then (92 : UInt64) else if (c.toUInt64 == 7) = true then 97 else if (c.toUInt64 == 8) = true then 98 else if (c.toUInt64 == 12) = true then 102 else if (c.toUInt64 == 10) = true then 110 else if (c.toUInt64 == 13) = true then 114 else if (c.toUInt64 == 9) = true then 116 else if (c.toUInt64 == 11) = true then 118 else 0) = l at key ⊢
    generalize (if (l != 0) = true then (2 : UInt64) else if (decide (32 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 126)) = true then 1 else 4) = w at key ⊢
    have wl := (key []).2
    have v4 : (visible c).length ≤ 4 := by unfold visible; repeat' split
                                           all_goals simp
    have cw : (col + w).toNat = col.toNat + (visible c).length := by rw [add_nat _ _ (by omega), wl]
    have c69 : (69 < col + w) ↔ 69 < col.toNat + (visible c).length := by rw [lt64, cw]; rfl
    rw [listing]
    by_cases q : 69 < col.toNat + (visible c).length
    · simp only [if_pos (c69.2 q), if_pos q]
      rw [(key _).1, ih n (p + 1) w _ (by rw [p1]; exact ht) (by omega) (by simpa using hn) (by omega), wl]
      simp [put]
    · simp only [if_neg (fun h => q (c69.1 h)), if_neg q]
      rw [(key _).1, ih n (p + 1) (col + w) _ (by rw [p1]; exact ht) (by omega) (by simpa using hn) (by omega), cw]
      simp
/-- `textIn` appends the text without its backslashes -/
theorem textIn_eq (x : List UInt8) (e : UInt64) : ∀ (t : List UInt8) (n : Nat) (i w : UInt64) (b : Buf) (out : List UInt8), TextIs x e i t → t.length < n → Text b 0 w out → out.length + t.length < 2 ^ 59 →
    Text (textIn n x i e w b).b 0 (textIn n x i e w b).w (out ++ t) := by
  intro t; induction t with
  | nil =>
    intro n i w b out h hn ht _
    have h : i = e := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    subst h
    rw [textIn, if_neg (by rw [lt64]; omega)]; simpa using ht
  | cons c t ih =>
    intro n i w b out h hn ht hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_cons] at hn hl
    have w1 : (w + 1).toNat = out.length + 1 := by
      have := ht.le; simp only [UInt64.toNat_zero, Nat.zero_add] at this; rw [add_nat _ _ (by simp; omega), ← this.1]; rfl
    rw [textIn, if_pos h1]
    rcases h2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [if_neg (by rw [beq_iff_eq]; exact a1)]
      have := ih n (i + 1) (w + 1) _ _ a3 (by omega) (write_eq ht _ c a2 (by omega) _ w1) (by simp; omega)
      rwa [List.append_assoc] at this
    · rw [if_pos (by rw [a1]; rfl)]
      have := ih n (i + 2) (w + 1) _ _ a3 (by omega) (write_eq ht _ c a2 (by omega) _ w1) (by simp; omega)
      rwa [List.append_assoc] at this
/-- the state `y` of the program after the commands of a line, and what `runLine` gives; `t1` stands before these commands in the table -/
def LineIs (x : List UInt8) (ps : List (UInt64 × Pat)) (m : Nat) (t1 t2 : List UInt64) (y : State) (a : List (Cmd × Range) × List UInt8 × Out × End) : Prop :=
  Dbl y.b ps ∧ y.b.length = m ∧ (∃ t', y.t = t1 ++ t' ∧ Rows x ps a.1 t' ∧ t'.length = t2.length) ∧ y.o = a.2.2.1.o ∧ y.w = oneIf a.2.2.1.owed ∧ y.c = a.2.2.2.code ∧
    (y.c ≠ 3 → Text y.s 0 y.e a.2.1 ∧ a.2.1.length < 2 ^ 38 ∧ Text y.r 0 0 [] ∧ Text y.k 0 y.he a.2.2.1.hold ∧ a.2.2.1.hold.length < 2 ^ 38 ∧
      Text y.aq 0 y.an a.2.2.1.waiting ∧ a.2.2.1.waiting.length < 2 ^ 38) ∧
    (∀ more rest, a.2.2.2 = End.next more rest → y.jr.toNat + 12 * rest = t1.length + t2.length)
/-- the first `skip` commands stay as they are -/
theorem runLine_skip (n : Nat) (last nl : Bool) (skip : Nat) : ∀ (cs : List (Cmd × Range)) (w : List UInt8) (o : Out),
    runLine n last nl skip cs w o = (cs.take skip ++ (runLine n last nl 0 (cs.drop skip) w o).1, (runLine n last nl 0 (cs.drop skip) w o).2) := by
  induction skip with
  | zero => intro cs w o; rfl
  | succ k ih =>
    intro cs w o
    cases cs with
    | nil => simp [runLine]
    | cons c cs => simp only [runLine, ih cs w o, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
theorem Rows.split {x ps} (cs) : ∀ {l}, Rows x ps cs l → ∀ m, m ≤ cs.length → Rows x ps (cs.take m) (l.take (12 * m)) ∧ Rows x ps (cs.drop m) (l.drop (12 * m)) ∧ (l.take (12 * m)).length = 12 * m := by
  induction cs with
  | nil => intro l h m hm; have h : l = [] := h; subst h; have : m = 0 := by simpa using hm
           subst this; exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro l ⟨l1, l2, h1, h2, h3, h4⟩ m hm
    cases m with
    | zero => exact ⟨rfl, ⟨l1, l2, h1, h2, h3, h4⟩, rfl⟩
    | succ m =>
      obtain ⟨a1, a2, a3⟩ := ih h4 m (by simpa using hm)
      have e : 12 * (m + 1) = l1.length + 12 * m := by omega
      rw [h1, e, List.take_length_add_append, List.drop_length_add_append]
      exact ⟨⟨l1, _, rfl, h2, h3, a1⟩, a2, by rw [List.length_append, a3]⟩
/-- the byte after `y` -/
theorem yMap_eq {x z e e2} (c : UInt8) : ∀ (a b : List UInt8) (n : Nat) (i k : UInt64), a.length = b.length → a.length < n → YIs x z e i a → YIs x z e2 k b →
    yMap n x z i e k c.toUInt64 c.toUInt64 = (translate (a.zip b) c).toUInt64 := by
  intro a; induction a with
  | nil =>
    intro b n i k _ _ h _
    have h : i = e := h
    have : ¬ i < e := by rw [h, lt64]; omega
    cases n <;> simp [yMap, translate, this]
  | cons a0 a ih =>
    intro b n i k hl hn h hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    cases b with
    | nil => simp at hl
    | cons b0 b =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨_, k2, k3⟩ := hk
      rw [yMap, if_pos h1, h2, k2, is8 c.toUInt64 c rfl, List.zip_cons_cons, translate]
      simp only [decide_eq_true_eq]
      split
      · rfl
      · exact ih b n _ _ (by simpa using hl) (by simp at hn; omega) h3 k3
/-- `y` changes the line in place -/
theorem yLine_eq {x z e e2 i k} {a b : List UInt8} (hl : a.length = b.length) (ha : YIs x z e i a) (hb : YIs x z e2 k b) (hx : a.length < len' x) {last : UInt64} (rest : List UInt64) :
    ∀ (suf pre : List UInt8) (n : Nat) (p : UInt64), p.toNat = pre.length → last.toNat = pre.length + suf.length → suf.length ≤ n →
      yLine n x z i e k (pre.map UInt8.toUInt64 ++ (suf.map UInt8.toUInt64 ++ rest)) p last = pre.map UInt8.toUInt64 ++ ((suf.map (translate (a.zip b))).map UInt8.toUInt64 ++ rest) := by
  intro suf; induction suf with
  | nil =>
    intro pre n p hp hq _
    have : ¬ p < last := by rw [lt64]; simp at hq; omega
    cases n <;> simp [yLine, this]
  | cons c suf ih =>
    intro pre n p hp hq hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    have lt : p < last := by rw [lt64]; simp at hq; omega
    rw [yLine, if_pos lt]
    have g : bget (pre.map UInt8.toUInt64 ++ ((c :: suf).map UInt8.toUInt64 ++ rest)) p = c.toUInt64 :=
      bget_at (pre.map UInt8.toUInt64) _ (suf.map UInt8.toUInt64 ++ rest) (by simp) (by simpa using hp)
    simp only [g]
    rw [yMap_eq c a b (len' x) i k hl hx ha hb]
    rw [bset_at (pre.map UInt8.toUInt64) c.toUInt64 (suf.map UInt8.toUInt64 ++ rest) _ (by simp) (by simpa using hp)]
    have p1 : (p + 1).toNat = (pre ++ [translate (a.zip b) c]).length := by
      have := last.toNat_lt; rw [add_nat _ _ (by simp at hq ⊢; omega), hp]; simp
    have := ih (pre ++ [translate (a.zip b) c]) n (p + 1) p1 (by simp at hq ⊢; omega) (by simpa using hn)
    simpa [List.append_assoc] using this
theorem commands_len {x ps N} {h : UInt64} (hh : h.toNat = N) (hx : x.length < 2 ^ 32) (last nl : Bool) (K : Nat) : ∀ (cs : List (Cmd × Range)), cs.length ≤ K → ∀ (n : Nat) (j e : UInt64) (t1 t2 : List UInt64) (b s r : Buf) (L : List UInt8) (o : Out), Rows x ps cs t2 → j.toNat = t1.length → (t1 ++ t2).length < 2 ^ 59 → cs.length < n → Dbl b ps → b.length ≤ 131072 →
    Text s 0 e L → L.length < 2 ^ 38 → Text r 0 0 [] → ∀ (hb : Buf) (he : UInt64), Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → ∀ (aq : Buf) (an : UInt64), Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 →
    LineIs x ps b.length t1 t2 (commands n x j h (oneIf last) (oneIf nl) e he (oneIf o.owed) b (t1 ++ t2) s r hb o.o aq an) (runLine N last nl 0 cs L o) := by
  induction K with
  | zero =>
    intro cs hK n j e t1 t2 b s r L o hr hj hl hn hp h6 hs hL ht hb he hh' hhl aq an ha hal
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hr : t2 = [] := hr
    subst hr
    rw [commands, if_neg (by rw [lt64, size_at _ (by omega), hj]; simp)]
    exact ⟨hp, rfl, ⟨[], rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
  | succ K ih =>
    intro cs hK n j e t1 t2 b s r L o hr hj hl hn hp h6 hs hL ht hb he hh' hhl aq an ha hal
    cases cs with
    | nil =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hr : t2 = [] := hr
      subst hr
      rw [commands, if_neg (by rw [lt64, size_at _ (by omega), hj]; simp)]
      exact ⟨hp, rfl, ⟨[], rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
    | cons cr cs =>
    obtain ⟨c, rg⟩ := cr
    have hK : cs.length ≤ K := by simpa using hK
    obtain ⟨l1, l2, h1, h2, h3, h4⟩ := hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    subst h1
    obtain ⟨p', m, rfl⟩ : ∃ p' m, l1 = p' :: m := by cases l1 with | nil => simp at h2 | cons a l => exact ⟨a, l, rfl⟩
    simp only [List.length_append, List.length_cons] at hl h2
    obtain ⟨c1, c2, c3, q', c4, c5⟩ := chosen_eq (t2 := l2) last h3 hj (by omega) hp h6 hs (by omega) hh
    rw [commands, if_pos (by rw [lt64, size_at _ (by simp; omega), hj]; simp)]
    simp only
    generalize chosen j h (oneIf last) e s b (t1 ++ (p' :: m ++ l2)) = y at c1 c2 c3 c4
    obtain ⟨r', hr'⟩ : ∃ r', r' = (c.chosen L N last rg).2 := ⟨_, rfl⟩
    obtain ⟨yes, hy⟩ : ∃ yes, yes = (c.chosen L N last rg).1 := ⟨_, rfl⟩
    rw [← hy] at c3
    rw [← hr'] at c5
    have rl : runLine N last nl 0 ((c, rg) :: cs) L o = (let go := fun w o => let e := runLine N last nl 0 cs w o; ((c, r') :: e.1, e.2)
        if yes = c.neg then (match c.act with
          | .block m => let e := runLine N last nl m cs L o; ((c, r') :: e.1, e.2)
          | _ => go L o) else match c.act with
        | .block _ => go L o
        | .d => ((c, r') :: cs, L, o, .d)
        | .q => ((c, r') :: cs, L, o, .q)
        | .p => go L (o.add L nl)
        | .eq => go L (o.add (digits N) true)
        | .h => go L { o with hold := L }
        | .hMore => if tooLong ≤ (o.hold ++ 10 :: L).length then ((c, r') :: cs, L, o, .long) else go L { o with hold := o.hold ++ 10 :: L }
        | .g => go o.hold o
        | .gMore => if tooLong ≤ (L ++ 10 :: o.hold).length then ((c, r') :: cs, L, o, .long) else go (L ++ 10 :: o.hold) o
        | .x => go o.hold { o with hold := L }
        | .next => ((c, r') :: cs, L, o, .next false cs.length)
        | .nextMore => ((c, r') :: cs, L, o, .next true cs.length)
        | .y m => go (L.map (translate m)) o
        | .firstDel => if 10 ∈ L then ((c, r') :: cs, (L.dropWhile (· ≠ 10)).drop 1, o, .again) else ((c, r') :: cs, L, o, .d)
        | .list => go L (o.add (listing 0 L) true)
        | .first => go L (o.add (L.takeWhile (· ≠ 10)) (decide (10 ∈ L) || nl))
        | .app tx => if tooLong ≤ (o.waiting ++ tx ++ [10]).length then ((c, r') :: cs, L, o, .long) else go L { o with waiting := o.waiting ++ tx ++ [10] }
        | .ins tx => go L (o.add tx true)
        | .chg tx => ((c, r') :: cs, L, if c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false then o else o.add tx true, .d)
        | .s s => if tooLong ≤ (s.apply L).1.length then ((c, r') :: cs, L, o, .long) else
          go (s.apply L).1 (if (s.apply L).2 && s.show' then o.add (s.apply L).1 nl else o)) := by subst hr'; subst hy; rfl
    rw [rl]
    -- the numbers of the row
    have c5' := c5
    obtain ⟨p, _, a, q, d, m', k1, _, _, _, _, _, k8⟩ := c5'
    cases k1
    have lm : m'.length = 7 := by simp at h2; omega
    have j1 : ∀ k : UInt64, k.toNat ≤ 12 → (j + k).toNat = t1.length + k.toNat := fun k hk => by rw [add_nat _ _ (by omega), hj]
    have g4 : bget y.t (j + 4) = oneIf c.neg := bget_at (t1 ++ [q', a, q, d]) _ (m' ++ l2) (by rw [c4]; simp) (by rw [j1 4 (by decide)]; simp)
    -- the next commands
    have next := fun (e : UInt64) (b s r : Buf) (L : List UInt8) (o : Out) (hd : Dbl b ps) (h6' : b.length = y.b.length) hs hL ht (hb : Buf) (he : UInt64) (hh' : Text hb 0 he o.hold) (hhl : o.hold.length < 2 ^ 38) (aq : Buf) (an : UInt64) (ha : Text aq 0 an o.waiting) (hal : o.waiting.length < 2 ^ 38) => ih cs hK n (j + 12) e (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) l2 b s r L o h4 (by rw [j1 12 (by decide)]; simp [lm]) (by simp [lm]; omega) (by simpa using hn) hd (by omega) hs hL ht hb he hh' hhl aq an ha hal
    have tt : (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) ++ l2 = y.t := by rw [c4]; simp
    rw [tt] at next
    have wrap : ∀ {y' : State} {b' : Buf} {res}, b'.length = y.b.length → LineIs x ps b'.length (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) l2 y' res → LineIs x ps b.length t1 (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2) y' ((c, r') :: res.1, res.2) := by
      intro y' b' res e0 ⟨e1, e2, ⟨t', e3, e4, e5⟩, e6, e7, e8, e9, e10⟩
      have e10' : ∀ more rest, res.2.2.2 = End.next more rest → y'.jr.toNat + 12 * rest = t1.length + (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2).length := fun mo re h => by
        have := e10 mo re h; simp only [List.length_append, List.length_cons, lm] at this ⊢; omega
      exact ⟨e1, by omega, ⟨_ ++ t', by rw [e3, List.append_assoc], ⟨_, t', rfl, by simp [lm], c5, e4⟩, by simp [e5]⟩, e6, e7, e8, e9, e10'⟩
    have k9 : (oneIf yes == oneIf c.neg) = decide (yes = c.neg) := by cases yes <;> cases c.neg <;> rfl
    simp only [c3, g4, k9, decide_eq_true_eq]
    have g5 : ∀ k rest, m' = k :: rest → bget y.t (j + 5) = k := fun k rest hk => bget_at (t1 ++ [q', a, q, d, oneIf c.neg]) _ (rest ++ l2) (by rw [c4, hk]; simp) (by rw [j1 5 (by decide)]; simp)
    obtain ⟨code, rest, m'e, rl6, rc⟩ := k8.letter
    have g55 := g5 _ _ m'e
    by_cases skip : yes = c.neg
    · rw [if_pos skip, if_pos skip, g55]
      cases hact : c.act with
      | block m =>
        obtain rfl : code = 123 := rc.2 ⟨m, hact⟩
        rw [hact] at k8
        obtain ⟨s0, z1, z2, z3⟩ := k8
        have g6 : bget y.t (j + 6) = s0 := bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 123]) _ (m'.drop 2 ++ l2) (by rw [c4, z1]; simp) (by rw [j1 6 (by decide)]; simp)
        simp only [show ((123 : UInt64) == 123) = true from rfl, if_true, g6]
        have jn : (j + 12 + s0).toNat = t1.length + 12 + 12 * m := by
          have e12 : (j + 12).toNat = t1.length + 12 := by rw [j1 12 (by decide)]; rfl
          rw [add_nat _ _ (by rw [e12, z2]; simp; omega), e12, z2]
        rw [runLine_skip]
        have tl1 : (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')).length = t1.length + 12 := by simp [lm]
        by_cases fit : m ≤ cs.length
        · obtain ⟨s1, s2, s3⟩ := Rows.split cs h4 m fit
          have ll : l2.length = (l2.take (12 * m)).length + (l2.drop (12 * m)).length := by rw [← List.length_append, List.take_append_drop]
          have IH := ih (cs.drop m) (by simp; omega) n (j + 12 + s0) e (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m') ++ l2.take (12 * m)) (l2.drop (12 * m)) y.b s r L o s2
            (by rw [jn, List.length_append, tl1, s3]) (by rw [List.append_assoc, List.take_append_drop, List.length_append]; simp [lm]; omega) (by simp at hn ⊢; omega) c1 (by omega) hs hL ht hb he hh' hhl aq an ha hal
          have back : t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m') ++ l2.take (12 * m) ++ l2.drop (12 * m) = y.t := by rw [← tt, List.append_assoc, List.take_append_drop]
          rw [back] at IH
          obtain ⟨e1, e2, ⟨t', e3, e4, e5⟩, e6, e7, e8, e9, e10⟩ := IH
          refine ⟨e1, by omega, ⟨(q' :: a :: q :: d :: oneIf c.neg :: m') ++ (l2.take (12 * m) ++ t'), by rw [e3]; simp, ⟨_, _, rfl, by simp [lm], c5, Rows.append _ _ s1 e4⟩, by simp only [List.cons_append, List.length_cons, List.length_append]; omega⟩, e6, e7, e8, e9, fun mo re h => by
            have := e10 mo re h; simp only [List.length_append, List.length_cons, lm] at this ⊢; omega⟩
        · have : cs.take m = cs := List.take_of_length_le (by omega)
          have d0 : cs.drop m = [] := List.drop_of_length_le (by omega)
          rw [this, d0]
          have l2l := Rows.length _ h4
          have big : ¬ j + 12 + s0 < bsize y.t := by
            rw [lt64, jn, size_at _ (by rw [← tt]; simp [lm]; omega), ← tt]; simp [lm, l2l]; omega
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp only [List.length_cons] at hn; omega)
          rw [commands, if_neg big]
          exact ⟨c1, c2, ⟨_, c4, ⟨_, l2, rfl, by simp [lm], c5, by simpa [runLine] using h4⟩, by simp⟩, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
      | _ =>
        have ne : code ≠ 123 := fun q => by obtain ⟨_, w⟩ := rc.1 q; rw [hact] at w; cases w
        simp only [beq_eq_false_iff_ne.2 ne, Bool.false_eq_true, if_false, UInt64.add_zero]
        exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal)
    rw [if_neg skip, if_neg skip]
    have mine : ∃ t', y.t = t1 ++ t' ∧ Rows x ps ((c, r') :: cs) t' ∧ t'.length = (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2).length := ⟨_, c4, ⟨_, l2, rfl, by simp [lm], c5, h4⟩, by simp⟩
    generalize hact : c.act = act at k8 ⊢
    cases act with
    | block m =>
      obtain ⟨s0, z1, _⟩ := k8
      rw [g5 _ _ z1, if_pos (by decide)]
      exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal)
    | d => have k8 : m' = _ := k8; rw [g5 _ _ k8, if_neg (by decide), if_pos (by decide)]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
    | q => have k8 : m' = _ := k8; rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
    | p =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), line_eq x hs (by omega), owed_eq o L nl]
      exact wrap rfl (next e y.b s r L (o.add L nl) c1 rfl hs hL ht hb he hh' hhl aq an ha hal)
    | eq =>
      have k8 : m' = _ := k8
      have : put (dec 20 x h (if oneIf o.owed == 1 then put o.o 10 else o.o)) 10 = (o.add (digits N) true).o := by
        rw [dec20, hh]; obtain ⟨o, w⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), this]
      exact wrap rfl (next e y.b s r L (o.add (digits N) true) c1 rfl hs hL ht hb he hh' hhl aq an ha hal)
    | h =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have cp := carry_eq hs L.length 1099511627776 0 e 0 hb [] (by simpa using el) (by omega) (by omega) hh'.none (by simp; omega) e (by simpa using el)
      simp only [List.nil_append, UInt64.toNat_zero, List.drop_zero, List.take_length] at cp
      exact wrap rfl (next e y.b s r L { o with hold := L } c1 rfl hs hL ht _ _ cp hL aq an ha hal)
    | g =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : he.toNat = o.hold.length := by have := hh'.le; simpa using this.1.symm
      have cp := carry_eq hh' o.hold.length 1099511627776 0 he 0 s [] (by simpa using el) (by omega) (by omega) hs.none (by simp; omega) he (by simpa using el)
      simp only [List.nil_append, UInt64.toNat_zero, List.drop_zero, List.take_length] at cp
      exact wrap rfl (next he y.b _ r o.hold o c1 rfl cp hhl ht hb he hh' hhl aq an ha hal)
    | x =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      exact wrap rfl (next he y.b hb r o.hold { o with hold := L } c1 rfl hh' hhl ht s e hs hL aq an ha hal)
    | hMore =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have eh : he.toNat = o.hold.length := by have := hh'.le; simpa using this.1.symm
      have a1 : (he + 1).toNat = o.hold.length + 1 := by rw [add_nat _ _ (by simp; omega), eh]; rfl
      have f1 : (he + 1 + e).toNat = o.hold.length + 1 + L.length := by rw [add_nat _ _ (by omega), a1, el]
      have len : he + 1 + e < 274877906944 ↔ ¬ tooLong ≤ (o.hold ++ 10 :: L).length := by
        rw [lt64, f1, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl, show tooLong = 2 ^ 38 from rfl]; simp; omega
      dsimp only
      by_cases big : tooLong ≤ (o.hold ++ 10 :: L).length
      · rw [if_pos (by rw [decide_eq_false (fun h => len.1 h big)]; rfl), if_pos big]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => by cases h⟩
      · rw [if_neg (by rw [decide_eq_true (len.2 big)]; decide), if_neg big]
        have small : (o.hold ++ 10 :: L).length < 2 ^ 38 := Nat.lt_of_not_le big
        have wr := write_eq hh' 10 10 rfl (by omega) (he + 1) (by simpa using a1)
        have cp := carry_eq hs L.length 1099511627776 0 e (he + 1) _ (o.hold ++ [10]) (by simpa using el) (by omega) (by omega) wr (by simp; omega) (he + 1 + e) (by simpa using f1)
        simp only [UInt64.toNat_zero, List.drop_zero, List.take_length, List.append_assoc, List.singleton_append] at cp
        exact wrap rfl (next e y.b s r L { o with hold := o.hold ++ 10 :: L } c1 rfl hs hL ht _ _ cp small aq an ha hal)
    | gMore =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have eh : he.toNat = o.hold.length := by have := hh'.le; simpa using this.1.symm
      have a1 : (e + 1).toNat = L.length + 1 := by rw [add_nat _ _ (by simp; omega), el]; rfl
      have f1 : (e + 1 + he).toNat = L.length + 1 + o.hold.length := by rw [add_nat _ _ (by omega), a1, eh]
      have len : e + 1 + he < 274877906944 ↔ ¬ tooLong ≤ (L ++ 10 :: o.hold).length := by
        rw [lt64, f1, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl, show tooLong = 2 ^ 38 from rfl]; simp; omega
      dsimp only
      by_cases big : tooLong ≤ (L ++ 10 :: o.hold).length
      · rw [if_pos (by rw [decide_eq_false (fun h => len.1 h big)]; rfl), if_pos big]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => by cases h⟩
      · rw [if_neg (by rw [decide_eq_true (len.2 big)]; decide), if_neg big]
        have small : (L ++ 10 :: o.hold).length < 2 ^ 38 := Nat.lt_of_not_le big
        have wr := write_eq hs 10 10 rfl (by omega) (e + 1) (by simpa using a1)
        have cp := carry_eq hh' o.hold.length 1099511627776 0 he (e + 1) _ (L ++ [10]) (by simpa using eh) (by omega) (by omega) wr (by simp; omega) (e + 1 + he) (by simpa using f1)
        simp only [UInt64.toNat_zero, List.drop_zero, List.take_length, List.append_assoc, List.singleton_append] at cp
        exact wrap rfl (next (e + 1 + he) y.b _ r (L ++ 10 :: o.hold) o c1 rfl cp small ht hb he hh' hhl aq an ha hal)
    | first =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have tw : (L.takeWhile (· ≠ 10)).length ≤ L.length := (List.takeWhile_sublist _).length_le
      have up := upToNl_eq x hs hL L.length 1099511627776 0 (by simp) (by omega)
      simp only [UInt64.toNat_zero, List.drop_zero, Nat.zero_add] at up
      generalize upToNl 1099511627776 x s 0 e = u at up ⊢
      have lt : (u < e) = (10 ∈ L) := by
        rw [lt64, up, el]; exact propext (takeWhile_nl L)
      have nl1 : (if u < e then 1 else oneIf nl : UInt64) = oneIf (decide (10 ∈ L) || nl) := by
        simp only [lt]; by_cases q : 10 ∈ L
        · simp [q, oneIf]
        · simp [q]
      dsimp only
      have part : Text s 0 u (L.takeWhile (· ≠ 10)) := by
        obtain ⟨rest, r1, _, r3⟩ := hs.zero
        have eq : s = (L.takeWhile (· ≠ 10)).map UInt8.toUInt64 ++ ((L.dropWhile (· ≠ 10)).map UInt8.toUInt64 ++ rest) := by
          rw [← List.append_assoc, ← List.map_append, List.takeWhile_append_dropWhile]; exact r1
        exact text_of eq up r3
      rw [nl1, line_eq x part (by omega), owed_eq o (L.takeWhile (· ≠ 10))]
      exact wrap rfl (next e y.b s r L (o.add (L.takeWhile (· ≠ 10)) (decide (10 ∈ L) || nl)) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal)
    | next =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      refine ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun mo re h => ?_⟩
      cases h
      have := Rows.length _ h4
      show (j + 12).toNat + 12 * cs.length = _
      rw [j1 12 (by decide)]; simp only [List.length_append, List.length_cons, lm, this, show (12 : UInt64).toNat = 12 from rfl]; omega
    | nextMore =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      refine ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun mo re h => ?_⟩
      cases h
      have := Rows.length _ h4
      show (j + 12).toNat + 12 * cs.length = _
      rw [j1 12 (by decide)]; simp only [List.length_append, List.length_cons, lm, this, show (12 : UInt64).toNat = 12 from rfl]; omega
    | firstDel =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have up := upToNl_eq x hs hL L.length 1099511627776 0 (by simp) (by omega)
      simp only [UInt64.toNat_zero, List.drop_zero, Nat.zero_add] at up
      generalize upToNl 1099511627776 x s 0 e = u at up ⊢
      have lt : (u < e) = (10 ∈ L) := by rw [lt64, up, el]; exact propext (takeWhile_nl L)
      dsimp only
      by_cases q : 10 ∈ L
      case neg =>
        have nu : ¬ u < e := by rw [lt]; exact q
        rw [if_pos (by simp [nu]), if_neg q]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
      have yu : u < e := by rw [lt]; exact q
      rw [if_neg (by simp [yu]), if_pos q]
      rw [lt64] at yu
      have u1 : (u + 1).toNat = u.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have fv : (e - (u + 1)).toNat = L.length - (u.toNat + 1) := by rw [sub_nat _ _ (by omega), u1, el]
      have rest : (L.dropWhile (· ≠ 10)).drop 1 = L.drop (u.toNat + 1) := by
        have : L.drop (L.takeWhile (· ≠ 10)).length = L.dropWhile (· ≠ 10) := by
          conv => lhs; arg 2; rw [← List.takeWhile_append_dropWhile (p := (· ≠ 10)) (l := L)]
          exact List.drop_left
        rw [← this, List.drop_drop, up]
      have cp := carry_eq hs (L.length - (u.toNat + 1)) 1099511627776 (u + 1) e 0 r [] (by omega) (by omega) (by omega) ht (by simp; omega) (e - (u + 1)) (by simpa using fv)
      rw [List.nil_append, u1, List.take_of_length_le (by simp), ← rest] at cp
      exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨cp, by simp only [rest, List.length_drop]; omega, hs.none, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
    | app tx =>
      obtain ⟨ts, te, k8, t1x, t2x⟩ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have g6 : bget y.t (j + 6) = ts ∧ bget y.t (j + 7) = te := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 97]) _ ([te, 0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 97, ts]) _ ([0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp)⟩
      have ti := textIn_eq x te tx (len' x) ts an aq o.waiting t1x (by unfold len'; exact t2x) ha (by simp at hal ⊢; omega)
      rw [g6.1, g6.2]
      dsimp only
      generalize textIn (len' x) x ts te an aq = w at ti ⊢
      have wl : w.w.toNat = (o.waiting ++ tx).length := by have := ti.le; simpa using this.1.symm
      have w1 : (w.w + 1).toNat = (o.waiting ++ tx).length + 1 := by rw [add_nat _ _ (by simp at hal ⊢; simp [wl]; omega), wl]; rfl
      have len : (o.waiting ++ tx ++ [10]).length < tooLong ↔ w.w + 1 < 274877906944 := by
        rw [lt64, w1, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl]; simp [tooLong]; omega
      by_cases big : tooLong ≤ (o.waiting ++ tx ++ [10]).length
      · rw [if_pos (by rw [decide_eq_false (fun h => by have := len.2 h; omega)]; rfl), if_pos big]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => by cases h⟩
      · have small : (o.waiting ++ tx ++ [10]).length < 2 ^ 38 := Nat.lt_of_not_le big
        rw [if_neg (by rw [decide_eq_true (len.1 (Nat.lt_of_not_le big))]; decide), if_neg big]
        have wr := write_eq ti 10 10 rfl (by simp at small ⊢; omega) (w.w + 1) w1
        exact wrap rfl (next e y.b s r L { o with waiting := o.waiting ++ tx ++ [10] } c1 rfl hs hL ht hb he (by exact hh') hhl _ _ wr small)
    | ins tx =>
      obtain ⟨ts, te, k8, t1x, t2x⟩ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have g6 : bget y.t (j + 6) = ts ∧ bget y.t (j + 7) = te := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 105]) _ ([te, 0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 105, ts]) _ ([0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp)⟩
      have : ∀ o : Out, put (textOut (len' x) x ts te (if oneIf o.owed == 1 then put o.o 10 else o.o)) 10 = (o.add tx true).o := fun o => by
        rw [textOut_eq x te tx (len' x) ts _ t1x (by unfold len'; exact t2x)]
        obtain ⟨o, w, hd⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
      rw [g6.1, g6.2, this]
      exact wrap rfl (next e y.b s r L (o.add tx true) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal)
    | chg tx =>
      obtain ⟨ts, te, k8, t1x, t2x⟩ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have g6 : bget y.t (j + 6) = ts ∧ bget y.t (j + 7) = te ∧ bget y.t (j + 2) = q ∧ bget y.t j = q' := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 99]) _ ([te, 0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 99, ts]) _ ([0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp),
          bget_at (t1 ++ [q', a]) _ ([d, oneIf c.neg, 99, ts, te, 0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 2 (by decide)]; simp),
          bget_at t1 _ ([a, q, d, oneIf c.neg, 99, ts, te, 0, 0, 0, 0] ++ l2) (by simp) hj⟩
      have cnd : (q != 0 && oneIf c.neg == 0 && decide (3 < q') && decide (q' < 8)) = decide (c.b.isSome ∧ c.neg = false ∧ r' = .inside) := by
        obtain ⟨p, p'', a', q'', d', m'', w1, w2, w3, w4, w5, w6, _⟩ := c5
        simp only [List.cons.injEq] at w1
        obtain ⟨rfl, rfl, rfl, rfl, _⟩ := w1
        have q0 : (q != 0) = c.b.isSome := by rw [bne, w5.none_iff]; cases c.b <;> rfl
        have n0 : (oneIf c.neg == 0) = !c.neg := by cases c.neg <;> rfl
        rw [q0, n0, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        cases hb' : c.b with
        | none => simp
        | some b2 =>
          simp only [Option.isSome_some, true_and, and_assoc]
          refine and_congr_right fun _ => ?_
          have pv : p = 1 ∨ p = 2 ∨ p = 3 := by
            cases ha' : c.a with
            | none => rw [w6 ha'] at hb'; cases hb'
            | some a2 =>
              rw [ha'] at w2
              cases a2 with
              | num => exact .inl w2.1
              | last => exact .inr (.inl w2)
              | fits => exact .inr (.inr w2.1)
          cases hr : r' with
          | before => rw [hr] at w3; have w3 : q' = p := w3; subst w3; rcases pv with rfl | rfl | rfl <;> decide
          | inside => rw [hr] at w3; obtain ⟨w3, _⟩ := w3; subst w3; rcases pv with rfl | rfl | rfl <;> decide
          | over => rw [hr] at w3; obtain ⟨w3, _⟩ := w3; subst w3; exact iff_of_false (by decide) (by simp)
      have two : (q == 2) = c.b.any Addr.isLast := by
        obtain ⟨p, p'', a', q'', d', m'', w1, w2, w3, w4, w5, w6, _⟩ := c5
        simp only [List.cons.injEq] at w1
        obtain ⟨rfl, rfl, rfl, rfl, _⟩ := w1
        cases hb' : c.b with
        | none => rw [hb'] at w5; have w5 : q = 0 := w5; subst w5; rfl
        | some b2 =>
          rw [hb'] at w5
          cases b2 with
          | num => obtain ⟨w5, _⟩ := w5; subst w5; rfl
          | last => have w5 : q = 2 := w5; subst w5; rfl
          | fits => obtain ⟨w5, _⟩ := w5; subst w5; rfl
      have cnd2 : (q != 0 && oneIf c.neg == 0 && decide (3 < q') && decide (q' < 8) && !(q == 2 && oneIf last == 1)) = decide (c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false) := by
        rw [cnd, two, oneIf_iff, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
      dsimp only
      rw [g6.1, g6.2.1, g6.2.2.1, g6.2.2.2, cnd2]
      by_cases quiet_ : c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false
      · rw [if_pos (decide_eq_true quiet_), if_pos quiet_]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
      · rw [if_neg (by simpa only [decide_eq_true_eq] using quiet_), if_neg quiet_]
        have : put (textOut (len' x) x ts te (if oneIf o.owed == 1 then put o.o 10 else o.o)) 10 = (o.add tx true).o := by
          rw [textOut_eq x te tx (len' x) ts _ t1x (by unfold len'; exact t2x)]
          obtain ⟨o, w, hd⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
        rw [this]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ => ⟨hs, hL, ht, hh', hhl, ha, hal⟩, fun _ _ h => by cases h⟩
    | list =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have : listed 1099511627776 x s 0 e 0 (if (oneIf o.owed == 1) = true then put o.o 10 else o.o) = (o.add (listing 0 L) true).o := by
        obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
        rw [← hN, listed_eq x hs L N 0 0 _ (by simp) (by simp) (by omega) (by decide)]
        obtain ⟨o, w, hd⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
      rw [this]
      exact wrap rfl (next e y.b s r L (o.add (listing 0 L) true) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal)
    | y m =>
      obtain ⟨ys, ye, z, e2, ya, yb, k8, ym, yl, y1, y2, y3⟩ := k8
      have g : bget y.t (j + 6) = ys ∧ bget y.t (j + 7) = ye ∧ bget y.t (j + 8) = z := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 121]) _ ([ye, z, 0, 0, 0] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 121, ys]) _ ([z, 0, 0, 0] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 121, ys, ye]) _ ([0, 0, 0] ++ l2) (by simp) (by rw [j1 8 (by decide)]; simp)⟩
      obtain ⟨n1, n2, n3⟩ := g
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), n1, n2, n3]
      obtain ⟨rest, r1, r2, r3⟩ := hs.zero
      have run := yLine_eq (x := x) yl y1 y2 (by unfold len'; exact y3) (last := e) rest L [] 1099511627776 0 rfl (by simpa using r2) (by have := hs.le; omega)
      have ts : Text (yLine 1099511627776 x z ys ye (ye + 1) s 0 e) 0 e (L.map (translate m)) := by
        rw [r1]
        simp only [List.map_nil, List.nil_append] at run
        rw [run, ← ym]
        refine text_of (r := rest) rfl (by simpa using r2) ?_
        rw [r1] at r3; simpa using r3
      dsimp only
      exact wrap rfl (next e y.b _ r (L.map (translate m)) o c1 rfl ts (by simpa using hL) ht hb he (by exact hh') hhl aq an ha hal)
    | s S =>
      obtain ⟨z, i, e2, k, k8, z1, z2, z3, z4, z5⟩ := k8
      have g : bget y.t (j + 6) = z ∧ bget y.t (j + 7) = i ∧ bget y.t (j + 8) = e2 ∧ bget y.t (j + 9) = k ∧ bget y.t (j + 10) = oneIf S.all ∧ bget y.t (j + 11) = oneIf S.show' := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115]) _ ([i, e2, k, oneIf S.all, oneIf S.show'] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115, z]) _ ([e2, k, oneIf S.all, oneIf S.show'] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115, z, i]) _ ([k, oneIf S.all, oneIf S.show'] ++ l2) (by simp) (by rw [j1 8 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115, z, i, e2]) _ ([oneIf S.all, oneIf S.show'] ++ l2) (by simp) (by rw [j1 9 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115, z, i, e2, k]) _ ([oneIf S.show'] ++ l2) (by simp) (by rw [j1 10 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, 115, z, i, e2, k, oneIf S.all]) _ l2 (by simp) (by rw [j1 11 (by decide)]; simp)⟩
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := g
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), n1, n2, n3, n4, n5, n6]
      obtain ⟨d1, d2, d3, d4⟩ := apply_eq (r := r) S k z5 z1 hs hL z3 z4 z2 c1 (by omega) ht
      generalize change 1099511627776 x z i e2 (oneIf S.all) e 0 0 k 0 0 y.b s r = D at d1 d2 d3 d4 ⊢
      rw [List.nil_append] at d3
      simp only [Bool.false_or] at d4
      have len : D.e < 274877906944 ↔ ¬ tooLong ≤ (S.apply L).1.length := by
        rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl, show tooLong = 2 ^ 38 from rfl]
        rcases d3 with d3 | d3
        · have := d3.le; simp only [UInt64.toNat_zero, Nat.zero_add] at this; omega
        · omega
      by_cases big : tooLong ≤ (S.apply L).1.length
      · have : (!decide (D.e < 274877906944)) = true := by rw [decide_eq_false (fun h => len.1 h big)]; rfl
        simp only [this, if_true, if_pos big]
        exact ⟨d1, by show D.b.length = _; omega, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => by cases h⟩
      · have : (!decide (D.e < 274877906944)) = false := by rw [decide_eq_true (len.2 big)]; rfl
        simp only [this, Bool.false_eq_true, if_false, if_neg big, d4, oneIf_iff]
        have small : (S.apply L).1.length < 2 ^ 38 := Nat.lt_of_not_le big
        have d3 := d3.resolve_right (by omega)
        cases both : (S.apply L).2 && S.show'
        · simp only [Bool.false_eq_true, if_false]; exact wrap d2 (next D.e D.b D.r s _ o d1 d2 d3 small hs.none hb he hh' hhl aq an ha hal)
        · simp only [if_true]; rw [line_eq x d3 (by omega), owed_eq o _ nl]; exact wrap d2 (next D.e D.b D.r s (S.apply L).1 (o.add (S.apply L).1 nl) d1 d2 d3 small hs.none hb he hh' hhl aq an ha hal)
theorem commands_eq {x ps N} {h : UInt64} (hh : h.toNat = N) (hx : x.length < 2 ^ 32) (last nl : Bool) (cs : List (Cmd × Range)) : ∀ (n : Nat) (j e : UInt64) (t1 t2 : List UInt64) (b s r : Buf) (L : List UInt8) (o : Out), Rows x ps cs t2 → j.toNat = t1.length → (t1 ++ t2).length < 2 ^ 59 → cs.length < n → Dbl b ps → b.length ≤ 131072 →
    Text s 0 e L → L.length < 2 ^ 38 → Text r 0 0 [] → ∀ (hb : Buf) (he : UInt64), Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → ∀ (aq : Buf) (an : UInt64), Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 →
    LineIs x ps b.length t1 t2 (commands n x j h (oneIf last) (oneIf nl) e he (oneIf o.owed) b (t1 ++ t2) s r hb o.o aq an) (runLine N last nl 0 cs L o) :=
  commands_len hh hx last nl cs.length cs (Nat.le_refl _)
/-! ### All lines of all files -/
def enc (fs : List (List UInt8)) : List UInt8 := fs.flatMap fun f => size4 f.length ++ f
theorem enc_cons (f fs) : enc (f :: fs) = size4 f.length ++ f ++ enc fs := by simp [enc]
theorem enc_len (f fs) : (enc (f :: fs)).length = 4 + f.length + (enc fs).length := by simp [enc, size4]; omega
/-- the files from the first one on that is not empty -/
def filled (fs : List (List UInt8)) : List (List UInt8) := fs.dropWhile (· = [])
theorem filled_rows (fs) : (filled fs).flatMap lines = fs.flatMap lines ∧ (filled fs).flatten = fs.flatten ∧ (enc (filled fs)).length ≤ (enc fs).length ∧ (∀ f gs, filled fs = f :: gs → f ≠ []) := by
  induction fs with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _, fun f gs h => by cases h⟩
  | cons f fs ih =>
    by_cases q : f = []
    · subst q
      have : filled ([] :: fs) = filled fs := by simp [filled]
      rw [this, enc_len]; exact ⟨by rw [ih.1]; simp [lines_nil], by rw [ih.2.1]; simp, by have := ih.2.2.1; omega, ih.2.2.2⟩
    · have : filled (f :: fs) = f :: fs := by simp [filled, q]
      rw [this]; exact ⟨rfl, rfl, Nat.le_refl _, fun g gs h => by cases h; exact q⟩
theorem file_size {x i e f l} (h : Seg x i e (size4 f.length ++ f ++ l)) : (size x i).toNat = f.length := by
  have := (file_at h).1.size; rwa [UInt64.add_comm, UInt64.add_sub_cancel] at this
theorem nextFile_eq {x} (fs : List (List UInt8)) : ∀ (n : Nat) (i : UInt64), Seg x i (len x) (enc fs) → fs.length < n → Seg x (nextFile n x i) (len x) (enc (filled fs)) := by
  induction fs with
  | nil => intro n i h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega); rw [nextFile, if_neg (by simp [Seg.nil h])]; exact h
  | cons f fs ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [enc_cons] at h
    obtain ⟨h1, h2, h3⟩ := file_at h
    have hs := file_size h
    have : (size x i == 0) = decide (f = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hs, ← List.length_eq_zero_iff]; rfl
    rw [nextFile, this]
    by_cases q : f = []
    · subst q
      have z : size x i = 0 := UInt64.toNat_inj.1 (by rw [hs]; rfl)
      rw [z, UInt64.add_zero] at h2
      rw [if_pos (by simp [h3]), show filled ([] :: fs) = filled fs by simp [filled]]
      exact ih n _ h2 (by simpa using hn)
    · rw [if_neg (by simp [q]), show filled (f :: fs) = f :: fs by simp [filled, q], enc_cons]; exact h
theorem last_line {l a b : List UInt8} (h : (l = a ∧ b = []) ∨ l = a ++ 10 :: b) (ha : 10 ∉ a) (hb : b = []) (hl : l ≠ []) : (l.getLast? = some 10) ↔ 10 ∈ l := by
  subst hb
  rcases h with ⟨rfl, _⟩ | rfl
  · exact ⟨fun q => List.mem_of_getLast? q, fun q => absurd q ha⟩
  · simp
theorem lines_isEmpty (l : List UInt8) : (lines l).isEmpty = l.isEmpty := by
  by_cases q : l = []
  · subst q; rfl
  · have := lines_ne q; cases h : lines l with | nil => exact absurd h this | cons a t => cases l with | nil => exact absurd rfl q | cons => rfl
/-- the texts of `a`, which wait in `aq`, come out behind the line -/
theorem flush_eq {aq : Buf} {an : UInt64} (x : List UInt8) (O : Out) (h : Text aq 0 an O.waiting) (hl : O.waiting.length < 2 ^ 38) :
    (if (an != 0) = true then shown 1099511627776 x aq 0 an (if (oneIf O.owed == 1) = true then put O.o 10 else O.o) else O.o) = O.flush.o ∧ (if (an != 0) = true then 0 else oneIf O.owed) = oneIf O.flush.owed ∧ O.flush.waiting = [] ∧ O.flush.hold = O.hold := by
  have al : an.toNat = O.waiting.length := by have := h.le; simpa using this.1.symm
  have z : (an != 0) = !decide (O.waiting = []) := by
    rw [bne, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, al]; exact List.length_eq_zero_iff
  obtain ⟨o, w, hd, wt⟩ := O
  simp only at h hl z ⊢
  by_cases q : wt = []
  · simp [z, q, Out.flush]
  · obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    simp only [z, q, decide_false, Bool.not_false, if_true, Out.flush, if_false, ← hN]
    rw [shown_eq x h wt.length N 0 _ (by simp) (by omega)]
    cases w <;> simp [oneIf, Out.close, put]
/-- which line the next cycle starts with (`pw`) and which lines follow it: md 0 the next line, 1 the next one behind `w0` (`N`), 2 `w0` again (`D`) -/
def Starts (md : UInt64) (w0 : List UInt8) (R : List (List UInt8)) (pw : List UInt8) (ws : List (List UInt8)) : Prop :=
  md = 0 ∧ R = pw :: ws ∨ md = 1 ∧ (∃ a, R = a :: ws ∧ pw = w0 ++ 10 :: a) ∨ md = 2 ∧ R = ws ∧ pw = w0
/-- what the program writes from here: the rest of the output and the status -/
def Answer (quiet ended' : Bool) (d skip : Nat) (cs : List (Cmd × Range)) (N : Nat) (pw : List UInt8) (ws : List (List UInt8)) (o : Out) : List UInt8 :=
  if tooLong ≤ pw.length then o.o ++ [4] else (run quiet ended' d skip cs N pw ws o).2 ++ [(run quiet ended' d skip cs N pw ws o).1]
theorem go_eq {x ps} (hx' : x.length < 2 ^ 32) (quiet ended' : Bool) (n : Nat) : ∀ (l : List UInt8) (fs : List (List UInt8)) (i e f h : UInt64) (N : Nat) (cs : List (Cmd × Range)) (b t s r : Buf) (o : Out) (hb : Buf) (he : UInt64) (aq : Buf) (an rj md sp lt lf dc : UInt64) (w0 : List UInt8) (skip : Nat),
    Seg x i e l → Seg x f (len x) (enc fs) → (∀ g gs, fs = g :: gs → g ≠ []) → l.length + (enc fs).length + 2 * dc.toNat + (if md = 2 then 1 else 0) < n →
    (∀ w ∈ lines l ++ fs.flatMap lines, w.length < 2 ^ 38) →
    (l ++ fs.flatten ≠ [] → ended' = decide ((l ++ fs.flatten).getLast? = some 10)) → h.toNat = N → N + l.length + (enc fs).length + dc.toNat + (if md = 2 then 1 else 0) < 2 ^ 40 → Rows x ps cs t → t.length < 2 ^ 50 → Dbl b ps → b.length ≤ 131072 →
    Text r 0 0 [] → Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 →
    rj.toNat = 12 * skip → skip ≤ cs.length → (md = 0 → Text s 0 0 []) → (md ≠ 0 → Text s 0 sp w0 ∧ w0.length < 2 ^ 38) →
    (md = 0 → lines l ++ fs.flatMap lines = [] → go n x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc = o.o ++ [0]) ∧
    ∀ pw ws, Starts md w0 (lines l ++ fs.flatMap lines) pw ws → (md = 2 → skip = 0 ∧ lt = oneIf ws.isEmpty ∧ lf = oneIf (!ws.isEmpty || ended')) →
      go n x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc = Answer quiet ended' dc.toNat skip cs N pw ws o := by
  induction n with
  | zero => intro l fs i e f h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip _ _ _ h; omega
  | succ n ih =>
    intro l fs i e f h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip hl hf hne hn hsmall hend hh hN hr ht hp h6 hrr hbh hhl haq hal hrj hsk hm0 hm1
    by_cases q : l = [] ∧ md ≠ 2
    · -- the next file
      obtain ⟨q, q2⟩ := q
      subst q
      have c2 : ¬ (md == 2 || decide (i < e)) = true := by simp [q2, hl.nil]
      cases fs with
      | nil =>
        have g : go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc = o.o ++ [0] := by
          rw [go, if_neg c2, if_neg (Seg.nil hf)]; simp [put]
        refine ⟨fun _ _ => g, fun pw ws st _ => ?_⟩
        rcases st with ⟨_, r⟩ | ⟨_, a, r, _⟩ | ⟨m, _⟩
        · cases r
        · cases r
        · exact absurd m q2
      | cons g gs =>
        have hf' := hf
        rw [enc_cons] at hf'
        obtain ⟨h1, h2, h3⟩ := file_at hf'
        obtain ⟨r1, r2, r3, r4⟩ := filled_rows gs
        have el := enc_len g gs
        have hx := hf'.le
        have cnt : gs.length < len' x := by
          have : ∀ gs : List (List UInt8), gs.length ≤ (enc gs).length := by intro gs; induction gs with | nil => exact Nat.le_refl _ | cons a gs ih => rw [enc_len]; simp; omega
          have := this gs; unfold len'; rw [← enc_cons] at hx; omega
        have step : go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc = go n x (oneIf quiet) (f + 4) (f + 4 + size x f) (nextFile (len' x) x (f + 4 + size x f)) h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc := by
          rw [go, if_neg c2, if_pos h3]
        have := ih g (filled gs) (f + 4) _ _ h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip h1 (nextFile_eq gs _ _ h2 cnt) r4 (by simp at hn ⊢; omega) (by rw [r1]; simpa [lines_nil] using hsmall) (by rw [r2]; simpa using hend) hh (by simp at hN ⊢; omega) hr ht hp h6 hrr hbh hhl haq hal hrj hsk hm0 hm1
        rw [r1, ← step] at this
        simpa [lines_nil] using this
    -- a cycle
    have line : ∀ pw ws, Starts md w0 (lines l ++ fs.flatMap lines) pw ws → (md = 2 → skip = 0 ∧ lt = oneIf ws.isEmpty ∧ lf = oneIf (!ws.isEmpty || ended')) →
        go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc = Answer quiet ended' dc.toNat skip cs N pw ws o := by
      intro pw ws st h2
      have hle := hl.le
      have wsmall : ∀ w ∈ ws, w.length < 2 ^ 38 := by
        intro w hw
        apply hsmall
        rcases st with ⟨_, r⟩ | ⟨_, ⟨_, r, _⟩⟩ | ⟨_, r, _⟩
        · rw [r]; exact List.mem_cons_of_mem _ hw
        · rw [r]; exact List.mem_cons_of_mem _ hw
        · rw [r]; exact hw
      -- where the rest of the input is, and the line that stands in the buffer
      have ready : ∃ (i1 le : UInt64) (s2 : Buf) (l' : List UInt8), lines l' ++ fs.flatMap lines = ws ∧ Seg x i1 e l' ∧ l'.length ≤ l.length ∧ (md ≠ 2 → l'.length < l.length) ∧
          (l' ++ fs.flatten ≠ [] → ended' = decide ((l' ++ fs.flatten).getLast? = some 10)) ∧ le.toNat = pw.length ∧
          go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc =
            (if (!decide (le < 274877906944)) = true then put o.o 4 else
              let y := commands 1125899906842624 x rj h (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) le he (oneIf o.owed) b t s2 r hb o.o aq an
              let c := y.c
              let w1 := y.w
              let e1 := y.e
              let s1 := y.s
              let he1 := y.he
              if c == 3 then put y.o 4 else
              let more : UInt64 := if (c == 4 || c == 5) && oneIf ws.isEmpty == 0 then 1 else 0
              let p : UInt64 := if oneIf quiet == 0 && (c == 0 || c == 2 || c == 4) then 1 else 0
              let o := if p == 1 then line x s1 e1 (oneIf (!ws.isEmpty || ended')) w1 y.o else y.o
              let w := if p == 1 then 1 - oneIf (!ws.isEmpty || ended') else w1
              let an1 : UInt64 := y.an
              let aq1 := y.aq
              let fl : UInt64 := if an1 != 0 && c != 6 then 1 else 0
              let o := if fl == 1 then shown 1099511627776 x aq1 0 an1 (if w == 1 then put o 10 else o) else o
              let w := if fl == 1 then 0 else w
              if c == 2 then put (if w == 1 then put o 10 else o) 0 else
              if (c == 4 || c == 5) && more == 0 then put o 0 else
              if c == 6 then
                if dc == 0 then put o 4 else go n x (oneIf quiet) i1 e f h he1 w y.b y.t s1 y.r y.k o aq1 an1 0 2 e1 (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) (dc - 1)
              else
              let md1 : UInt64 := if c == 5 then 1 else 0
              let rj1 : UInt64 := if more == 1 then y.jr else 0
              go n x (oneIf quiet) i1 e f (h + 1) he1 w y.b y.t s1 y.r y.k o aq1 0 rj1 md1 e1 0 0 dc) ∧
          (pw.length < 2 ^ 38 → Text s2 0 le pw) := by
        by_cases m2 : md = 2
        · obtain ⟨s0, l1, l2⟩ := h2 m2
          have st2 : lines l ++ fs.flatMap lines = ws ∧ pw = w0 := by
            rcases st with ⟨m, _⟩ | ⟨m, _⟩ | ⟨_, a, c⟩
            · rw [m2] at m; exact absurd m (by decide)
            · rw [m2] at m; exact absurd m (by decide)
            · exact ⟨a, c⟩
          obtain ⟨st2, rfl⟩ := st2
          obtain ⟨t1, t2⟩ := hm1 (by rw [m2]; decide)
          have sl : sp.toNat = pw.length := by have := t1.le; simpa using this.1.symm
          refine ⟨i, sp, s, l, st2, hl, Nat.le_refl _, fun h => absurd m2 h, hend, sl, ?_, fun _ => t1⟩
          rw [go]
          simp only [m2, beq_self_eq_true, Bool.true_or, if_true, show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, l1, l2]
        have ln : l ≠ [] := fun z => q ⟨z, m2⟩
        obtain ⟨a, d, l1, l2, l3, l4, l5, l6⟩ := line_step hl ln
        have hx := l4.le
        generalize hj : lineEnd (len' x) x i e = j at l4 l5
        generalize hi1 : nextLine j e = i1 at l5
        have st' : (md = 0 ∧ pw = a ∨ md = 1 ∧ pw = w0 ++ 10 :: a) ∧ ws = lines d ++ fs.flatMap lines := by
          rw [l1, List.cons_append] at st
          rcases st with ⟨m, r⟩ | ⟨m, a', r, c⟩ | ⟨m, _⟩
          · cases r; exact ⟨.inl ⟨m, rfl⟩, rfl⟩
          · cases r; exact ⟨.inr ⟨m, c⟩, rfl⟩
          · exact absurd m m2
        obtain ⟨st1, rfl⟩ := st'
        have lastR : (lines d ++ fs.flatMap lines).isEmpty = (d.isEmpty && fs.isEmpty) := by
          cases fs with
          | nil => simp [lines_isEmpty]
          | cons g gs =>
            have := lines_ne (hne g gs rfl)
            cases hh : lines g with
            | nil => exact absurd hh this
            | cons => simp [hh]
        have e1 : (if (i1 == e && !decide (f < len x)) = true then (1 : UInt64) else 0) = oneIf (lines d ++ fs.flatMap lines).isEmpty := by
          have a1 : (i1 == e) = d.isEmpty := by rw [Bool.eq_iff_iff, beq_iff_eq, l5.empty_iff, List.isEmpty_iff]
          have a2 : (!decide (f < len x)) = fs.isEmpty := by
            cases fs with
            | nil => simp [Seg.nil hf]
            | cons g gs => rw [enc_cons] at hf; simp [(file_at hf).2.2]
          rw [a1, a2, lastR]; rfl
        have e2 : (if (oneIf (lines d ++ fs.flatMap lines).isEmpty == 1 && j == e) = true then (0 : UInt64) else 1) = oneIf (!(lines d ++ fs.flatMap lines).isEmpty || ended') := by
          rw [oneIf_iff, lastR]
          cases hc : (d.isEmpty && fs.isEmpty) with
          | false => rfl
          | true =>
            have ⟨d1, d2⟩ : d = [] ∧ fs = [] := by simpa using hc
            subst d2
            have := hend (by simp [ln])
            have k := lineEnd_iff hl
            rw [hj] at k
            have k2 := last_line l6 l2 d1 ln
            simp at this
            rw [this]
            by_cases z : 10 ∈ l
            · have : j ≠ e := fun h => k.1 h z
              simp [beq_eq_false_iff_ne.2 this, k2.2 z, oneIf]
            · have hz : ¬ l.getLast? = some 10 := fun h => z (k2.1 h)
              simp [k.2 z, hz, oneIf]
        have endd : d ++ fs.flatten ≠ [] → ended' = decide ((d ++ fs.flatten).getLast? = some 10) := by
          intro hd
          rw [hend (by simp [ln])]
          obtain ⟨u, hu⟩ : ∃ u, l ++ fs.flatten = u ++ (d ++ fs.flatten) := by
            rcases l6 with ⟨rfl, rfl⟩ | rfl
            · exact ⟨l, by simp⟩
            · exact ⟨a ++ [10], by simp⟩
          rw [hu, List.getLast?_append]
          cases k : (d ++ fs.flatten).getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 k) hd
          | some c => rfl
        have size : (j - i).toNat = a.length := by simpa using l4.size
        have al : a.length < 2 ^ 32 := by have := l4.le; have := l4.fuel; unfold len' at this; omega
        have m2' : (md == 2) = false := beq_eq_false_iff_ne.2 m2
        have lt : i < e := hl.pos ln
        rcases st1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hs := hm0 m
          have le : ((0 : UInt64) + (j - i)).toNat = pw.length := by rw [UInt64.zero_add, size]
          have ld := load_eq pw (len' x) i 0 s [] l4 l4.fuel hs (by simp; omega) (j - i) (by simpa using size)
          rw [List.nil_append] at ld
          refine ⟨i1, 0 + (j - i), load (len' x) x i j 0 s, d, rfl, l5, by omega, fun _ => by omega, endd, le, ?_, fun _ => by rw [UInt64.zero_add]; exact ld⟩
          rw [go]
          simp only [m2', decide_eq_true lt, Bool.or_true, if_true, Bool.false_eq_true, if_false, hj, hi1, m, show ((0 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl, e1, e2]
        · obtain ⟨t1, t2⟩ := hm1 (by rw [m]; decide)
          have sl : sp.toNat = w0.length := by have := t1.le; simpa using this.1.symm
          have s1 : (sp + 1).toNat = w0.length + 1 := by rw [add_nat _ _ (by simp; omega), sl]; rfl
          have le : (sp + 1 + (j - i)).toNat = (w0 ++ 10 :: a).length := by rw [add_nat _ _ (by omega), s1, size]; simp; omega
          have wr := write_eq t1 10 10 rfl (by omega) (sp + 1) s1
          refine ⟨i1, sp + 1 + (j - i), load (len' x) x i j (sp + 1) (write s sp 10), d, rfl, l5, by omega, fun _ => by omega, endd, le, ?_, fun small => ?_⟩
          · rw [go]
            simp only [m2', decide_eq_true lt, Bool.or_true, if_true, Bool.false_eq_true, if_false, hj, hi1, m, show ((1 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, show ((1 : UInt64) == 1) = true from rfl, e1, e2]
          · have ld := load_eq a (len' x) i (sp + 1) (write s sp 10) (w0 ++ [10]) l4 l4.fuel wr (by simp at small ⊢; omega) (sp + 1 + (j - i)) (by simpa [le] using by omega)
            simpa using ld
      obtain ⟨i1, le, s2, l', rfl, sg, ll, ls, endd, lep, eq, tx⟩ := ready
      rw [eq, Answer]
      have big : (!decide (le < 274877906944)) = decide (tooLong ≤ pw.length) := by
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, lt64, lep]
        show ¬ pw.length < 2 ^ 38 ↔ 2 ^ 38 ≤ pw.length
        omega
      rw [big]
      by_cases tl : tooLong ≤ pw.length
      · rw [if_pos (by simpa using tl), if_pos tl]; simp [put]
      rw [if_neg (by simpa using tl), if_neg tl]
      have small : pw.length < 2 ^ 38 := Nat.lt_of_not_le tl
      have ld := tx small
      simp only
      obtain ⟨NN, hNN⟩ : ∃ NN, NN = 1125899906842624 := ⟨_, rfl⟩
      rw [← hNN]
      -- the commands, from the row rj on
      have tl12 := Rows.length _ hr
      obtain ⟨s1', s2', s3'⟩ := Rows.split cs hr skip hsk
      have cm := commands_eq (x := x) hh hx' (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') (cs.drop skip) NN rj le (t.take (12 * skip)) (t.drop (12 * skip)) b s2 r pw o s2'
        (by rw [s3', hrj]) (by rw [List.take_append_drop]; omega) (by simp; omega) hp h6 ld small hrr hb he hbh hhl aq an haq hal
      rw [List.take_append_drop] at cm
      have rr : runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') skip cs pw o =
          (cs.take skip ++ (runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o).1,
           (runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o).2) := runLine_skip _ _ _ _ _ _ _
      rw [run]
      simp only []
      rw [rr]
      generalize commands NN x rj h (oneIf (lines l' ++ fs.flatMap lines).isEmpty) (oneIf (!(lines l' ++ fs.flatMap lines).isEmpty || ended')) le he (oneIf o.owed) b t s2 r hb o.o aq an = y at cm ⊢
      generalize runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o = R at cm ⊢
      obtain ⟨cs', w, o', E⟩ := R
      obtain ⟨c1, c2, ⟨t', c3, c4, c5⟩, c6, c7, c8, c9, c10⟩ := cm
      simp only at c1 c4 c6 c7 c8 c9 c10 ⊢
      have rows : Rows x ps (cs.take skip ++ cs') y.t := by rw [c3]; exact Rows.append _ _ s1' c4
      have tlen : y.t.length = t.length := by rw [c3, List.length_append, c5, ← List.length_append, List.take_append_drop]
      have cnt : (cs.take skip ++ cs').length = cs.length := by have := Rows.length _ rows; omega
      have hz : (h + 1).toNat = N + 1 := by rw [add_nat _ _ (by simp; omega), hh]; rfl
      have qz : (oneIf quiet == 0) = !quiet := by cases quiet <;> rfl
      have ez : (oneIf (lines l' ++ fs.flatMap lines).isEmpty == 0) = !(lines l' ++ fs.flatMap lines).isEmpty := by cases (lines l' ++ fs.flatMap lines).isEmpty <;> rfl
      simp only [c8, qz, ez, c6, c7]
      generalize hw : lines l' ++ fs.flatMap lines = ws at *
      have ifb : ∀ c : Bool, ((if c = true then (1 : UInt64) else 0) == 1) = c := by intro c; cases c <;> rfl
      by_cases lg : E = .long
      · subst lg; rw [if_pos (by decide)]; simp [put]
      obtain ⟨T, hw38, R1, H1, H2, Q1, Q2⟩ := c9 (by rw [c8]; cases E with
        | long => exact absurd rfl lg
        | next m _ => cases m <;> simp [End.code]
        | _ => simp [End.code])
      -- the line written without being asked for
      obtain ⟨O, hO⟩ : ∃ O : Out, O = (if quiet then o' else o'.add w (!ws.isEmpty || ended')) := ⟨_, rfl⟩
      have kw : O.waiting = o'.waiting := by subst hO; cases quiet <;> rfl
      have kh : O.hold = o'.hold := by subst hO; cases quiet <;> rfl
      have p1 : (if (!quiet) = true then line x y.s y.e (oneIf (!ws.isEmpty || ended')) (oneIf o'.owed) o'.o else o'.o) = O.o := by
        rw [hO]; cases quiet
        · exact line_eq x T (by omega) _ _
        · rfl
      have p2 : (if (!quiet) = true then 1 - oneIf (!ws.isEmpty || ended') else oneIf o'.owed) = oneIf O.owed := by
        rw [hO]; cases quiet
        · exact owed_eq _ _ _
        · rfl
      obtain ⟨f1, f2, f3, f4⟩ := flush_eq x O (by rw [kw]; exact Q1) (by rw [kw]; exact Q2)
      obtain ⟨g1, g2, g3, g4⟩ := flush_eq x o' Q1 Q2
      have tn : (y.t).length < 2 ^ 50 := by omega
      -- the next cycle, when a line is read for it
      have next : ∀ (O' : Out) (an' md' sp' rj' : UInt64) (w1 : List UInt8) (sk : Nat), Text y.aq 0 an' O'.waiting → O'.waiting.length < 2 ^ 38 → O'.hold = o'.hold →
          rj'.toNat = 12 * sk → sk ≤ cs.length → md' ≠ 2 → (md' = 0 → Text y.s 0 0 []) → (md' ≠ 0 → Text y.s 0 sp' w1 ∧ w1.length < 2 ^ 38) →
          (md' = 0 → ws = [] → go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq an' rj' md' sp' 0 0 dc = O'.o ++ [0]) ∧
          ∀ pw2 ws2, Starts md' w1 ws pw2 ws2 → go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq an' rj' md' sp' 0 0 dc = Answer quiet ended' dc.toNat sk (cs.take skip ++ cs') (N + 1) pw2 ws2 O' := by
        intro O' an' md' sp' rj' w1 sk ha hal' hh' hr' hsk' md2 m0 m1
        have fuel : l'.length + (enc fs).length + 2 * dc.toNat + (if md' = 2 then 1 else 0) < n := by
          rw [if_neg md2]
          by_cases m : md = 2
          · rw [if_pos m] at hn; omega
          · have := ls m; rw [if_neg m] at hn; omega
        have room : N + 1 + l'.length + (enc fs).length + dc.toNat + (if md' = 2 then 1 else 0) < 2 ^ 40 := by
          rw [if_neg md2]
          by_cases m : md = 2
          · rw [if_pos m] at hN; omega
          · have := ls m; rw [if_neg m] at hN; omega
        have := ih l' fs i1 e f (h + 1) (N + 1) (cs.take skip ++ cs') y.b y.t y.s y.r O' y.k y.he y.aq an' rj' md' sp' 0 0 dc w1 sk sg hf hne fuel (hw ▸ wsmall) endd hz room rows tn c1 (by omega) R1 (by rw [hh']; exact H1) (by rw [hh']; exact H2) ha hal' hr' (by omega) m0 m1
        rw [hw] at this
        exact ⟨this.1, fun pw2 ws2 st => this.2 pw2 ws2 st (fun h => absurd h md2)⟩
      -- nothing is left over: the next line is read
      have onward : ∀ (O' : Out), Text y.aq 0 0 O'.waiting → O'.waiting = [] → O'.hold = o'.hold →
          go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq 0 0 0 y.e 0 0 dc =
          (match ws with
            | [] => (0, O'.o)
            | a :: r => run quiet ended' dc.toNat 0 (cs.take skip ++ cs') (N + 1) a r O').2 ++ [(match ws with
            | [] => ((0 : UInt8), O'.o)
            | a :: r => run quiet ended' dc.toNat 0 (cs.take skip ++ cs') (N + 1) a r O').1] := by
        intro O' ha hw' hh'
        have := next O' 0 0 y.e 0 [] 0 ha (by rw [hw']; simp) hh' rfl (Nat.zero_le _) (by decide) (fun _ => T.none) (fun h => absurd rfl h)
        obtain ⟨t1, t2⟩ := this
        have short : ∀ a r, ws = a :: r → ¬ tooLong ≤ a.length := by
          intro a r q
          have := wsmall a (by rw [q]; exact List.mem_cons_self)
          show ¬ 2 ^ 38 ≤ a.length; omega
        clear next eq rr ez hO p1 p2 st h2
        revert t1 t2 short
        clear wsmall hw
        cases ws with
        | nil => intro t1 _ _; exact t1 rfl rfl
        | cons a r =>
          intro _ t2 short
          rw [t2 a r (.inl ⟨rfl, rfl⟩), Answer, if_neg (short a r rfl)]
      have short : ∀ a r, ws = a :: r → ¬ tooLong ≤ a.length := by
        intro a r q
        have := wsmall a (by rw [q]; exact List.mem_cons_self)
        show ¬ 2 ^ 38 ≤ a.length; omega
      cases E with
      | long => exact absurd rfl lg
      | on =>
        simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        rw [p1, p2, f1, f2, onward O.flush (by rw [f3]; exact Q1.none) f3 (f4.trans kh), ← hO]
      | d =>
        simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        rw [g1, g2, onward o'.flush (by rw [g3]; exact Q1.none) g3 g4]
      | q =>
        simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        rw [p1, p2, f1, f2, ← hO]
        simp only [oneIf_iff, Out.close]
        generalize O.flush = F
        obtain ⟨F, W, _, _⟩ := F
        cases W <;> simp [put]
      | next more rest =>
        have jr := c10 more rest rfl
        have tt : (t.take (12 * skip)).length + (t.drop (12 * skip)).length = 12 * cs.length := by rw [← List.length_append, List.take_append_drop]; exact tl12
        rw [tt] at jr
        have jr' : y.jr.toNat = 12 * (cs.length - rest) := by omega
        have sk' : (cs.take skip ++ cs').length - rest = cs.length - rest := by rw [cnt]
        cases hws : ws with
        | nil =>
          cases more <;>
          · simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_nil, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
            rw [hws] at p1 p2 hO
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or] at p1 p2 hO
            first
              | (rw [p1, p2, f1, ← hO]; rfl)
              | (rw [g1]; rfl)
        | cons a r =>
          rw [hws] at p1 p2 hO next
          simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or] at p1 p2 hO
          cases more with
          | false =>
            simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_cons, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
            rw [p1, p2, f1, f2, ← hO]
            have := next O.flush 0 0 y.e y.jr [] (cs.length - rest) (by rw [f3]; exact Q1.none) (by rw [f3]; simp) (f4.trans kh) jr' (by omega) (by decide) (fun _ => T.none) (fun h => absurd rfl h)
            rw [this.2 a r (.inl ⟨rfl, rfl⟩), Answer, if_neg (short a r hws), sk']
          | true =>
            simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_cons, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
            rw [g1, g2]
            have := next o'.flush 0 1 y.e y.jr w (cs.length - rest) (by rw [g3]; exact Q1.none) (by rw [g3]; simp) g4 jr' (by omega) (by decide) (fun h => absurd h (by decide)) (fun _ => ⟨T, hw38⟩)
            rw [this.2 (w ++ 10 :: a) r (.inr (.inl ⟨rfl, a, rfl, rfl⟩)), Answer, sk']
            split <;> rfl
      | again =>
        simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        cases hd : dc.toNat with
        | zero =>
          have : dc = 0 := UInt64.toNat_inj.1 hd
          subst this
          simp [put]
        | succ k =>
          have nz : ¬ (dc == 0) = true := by
            rw [beq_iff_eq]; intro z; rw [z] at hd; simp at hd
          have d1 : (dc - 1).toNat = k := by rw [sub_nat _ _ (by simp; omega), hd]; rfl
          rw [if_neg nz]
          have fuel : l'.length + (enc fs).length + 2 * (dc - 1).toNat + (if (2 : UInt64) = 2 then 1 else 0) < n := by
            rw [if_pos rfl, d1]
            have : (0 : Nat) ≤ if md = 2 then 1 else 0 := Nat.zero_le _
            omega
          have := ih l' fs i1 e f h N (cs.take skip ++ cs') y.b y.t y.s y.r o' y.k y.he y.aq y.an 0 2 y.e (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) (dc - 1) w 0 sg hf hne fuel (hw ▸ wsmall) endd hh (by
            rw [if_pos rfl, d1]
            have : (0 : Nat) ≤ if md = 2 then 1 else 0 := Nat.zero_le _
            omega) rows tn c1 (by omega) R1 H1 H2 Q1 Q2 rfl (Nat.zero_le _) (fun h => absurd h (by decide)) (fun _ => ⟨T, hw38⟩)
          rw [hw] at this
          rw [this.2 w ws (.inr (.inr ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨rfl, rfl, rfl⟩), Answer, if_neg (show ¬ tooLong ≤ w.length by show ¬ 2 ^ 38 ≤ w.length; omega), d1]
    refine ⟨fun z hR => ?_, line⟩
    have : lines l ≠ [] := lines_ne (fun h => q ⟨h, by rw [z]; decide⟩)
    exact absurd (List.append_eq_nil_iff.1 hR).1 this
