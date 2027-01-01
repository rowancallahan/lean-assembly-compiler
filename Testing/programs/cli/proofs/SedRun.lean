-- uses: SedRead
/-! The proof that tools/sed.lean runs a script as SedSpec says -/
/-! ## Running
### The line under work: the first numbers of a buffer. `Text s 0 e w`: they are `w` -/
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
def LastIs (ps : List (UInt64 × Pat)) (lp : UInt64) : Option Pat → Prop
  | none => lp = 4611686018427387904
  | some P => (lp, P) ∈ ps
theorem notE {ps b z P} (h : Dbl b ps) (h6 : b.length ≤ 131072) (hm : (z, P) ∈ ps) : z ≠ 4611686018427387904 := by
  obtain ⟨H, _, _, hp⟩ := h
  have := (Pats.len hp (List.mem_append_left _ hm)).2
  intro q; subst q; simp at this; omega
theorem meant_eq {ps b s e L t a h n} {o : Addr} (last : Bool) (ho : AddrNum ps (some o) t a) (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hs : Text s 0 e L) (hL : L.length < 2 ^ 39) (hh : h.toNat = n) (lp : UInt64) (l : Option Pat) (hl : LastIs ps lp l) :
    Dbl (meant t a h (oneIf last) e s b lp).b ps ∧ (meant t a h (oneIf last) e s b lp).b.length = b.length ∧ (meant t a h (oneIf last) e s b lp).ok = oneIf (o.means L n last l) := by
  match o, ho with
  | .num k, ho =>
    obtain ⟨rfl, ho1⟩ := ho
    have : (h == a) = decide (n = k) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hh, ho1]
    rw [meant, if_pos (by decide), this]; exact ⟨hp, rfl, rfl⟩
  | .last, ho => have ho : t = 2 := ho; subst ho; exact ⟨hp, rfl, rfl⟩
  | .fits P, ho =>
    obtain ⟨rfl, ho1⟩ := ho
    obtain ⟨f1, f2, f3⟩ := hp.first (a := 0) (j := 0) ho1 hs rfl (Nat.zero_le _) hL
    have ne := notE hp h6 ho1
    rw [meant, if_neg (by decide), if_neg (by decide)]
    simp only [beq_eq_false_iff_ne.2 ne, Bool.false_eq_true, if_false]
    refine ⟨f1, f2, ?_⟩
    simp only [Addr.means, contains_first P L hL]
    cases q : firstMatch P L 0 with
    | none => rw [q] at f3; simp only [show (first s a 0 0 e b).k = 0 from f3]; rfl
    | some xy => rw [q] at f3; simp only [beq_eq_false_iff_ne.2 f3.1]; rfl
  | .same, ho =>
    obtain ⟨rfl, rfl⟩ := ho
    rw [meant, if_neg (by decide), if_neg (by decide)]
    simp only [beq_self_eq_true, if_true]
    cases l with
    | none =>
      have hl : lp = 4611686018427387904 := hl
      subst hl
      simp only [beq_self_eq_true, if_true]
      exact ⟨hp, by trivial, rfl⟩
    | some P =>
      have hl : (lp, P) ∈ ps := hl
      simp only [beq_eq_false_iff_ne.2 (notE hp h6 hl), Bool.false_eq_true, if_false]
      obtain ⟨f1, f2, f3⟩ := hp.first (a := 0) (j := 0) hl hs rfl (Nat.zero_le _) hL
      refine ⟨f1, f2, ?_⟩
      simp only [Addr.means, contains_first P L hL]
      cases q : firstMatch P L 0 with
      | none => rw [q] at f3; simp only [show (first s lp 0 0 e b).k = 0 from f3]; rfl
      | some xy => rw [q] at f3; simp only [beq_eq_false_iff_ne.2 f3.1]; rfl
/-- after the command at j has been looked at: its row has a new first number, the rest of the table is as before -/
def TurnIs (x : List UInt8) (ps : List (UInt64 × Pat)) (b : Buf) (c : Cmd) (t1 m t2 : List UInt64) (y : Turn) (a : Bool × Range) : Prop :=
  Dbl y.b ps ∧ y.b.length = b.length ∧ y.ok = oneIf a.1 ∧ ∃ p', y.t = t1 ++ (p' :: m ++ t2) ∧ Row x ps c a.2 (p' :: m)
theorem num_lt {a h : UInt64} {n k : Nat} (h1 : h.toNat = n) (h2 : a.toNat = k) : (h < a ↔ n < k) ∧ (a < h ↔ k < n) ∧ (h ≤ a ↔ n ≤ k) ∧ (a ≤ h ↔ k ≤ n) ∧ (h ≠ a ↔ n ≠ k) := by
  refine ⟨by rw [lt64]; omega, by rw [lt64]; omega, by rw [UInt64.le_iff_toNat_le]; omega, by rw [UInt64.le_iff_toNat_le]; omega, by rw [ne_eq, ← UInt64.toNat_inj]; omega⟩
theorem chosen_eq {x ps c r b s e L h n j p' m t1 t2} (last : Bool) (hr : Row x ps c r (p' :: m)) (hj : j.toNat = t1.length) (hlt : t1.length + 12 < 2 ^ 60) (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hs : Text s 0 e L) (hL : L.length < 2 ^ 39) (hh : h.toNat = n) (lp : UInt64) (l : Option Pat) (hl : LastIs ps lp l) :
    TurnIs x ps b c t1 m t2 (chosen j h (oneIf last) e s b (t1 ++ (p' :: m ++ t2)) lp) (c.chosen L n last r l) := by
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
    have p0 : p = 1 ∨ p = 2 ∨ p = 3 := by match A, h2 with | .num _, h => exact .inl h.1 | .last, h => exact .inr (.inl h) | .fits _, h => exact .inr (.inr h.1) | .same, h => exact .inr (.inr h.1)
    cases cb with
    | none =>
      have : r = .before := h4 rfl
      subst this
      have h3 : p' = p := h3
      subst h3
      have h5 : q = 0 := h5
      subst h5
      rw [if_neg (by rcases p0 with rfl | rfl | rfl <;> decide), if_pos (by decide)]
      obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh lp l hl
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
          | .same, h => rw [h.1]; exact rfl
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
          obtain ⟨m1, m2, m3⟩ := meant_eq last h5 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h5']; decide)]
          refine ⟨m1, m2, rfl, ?_⟩
          simp only [m3, oneIf_iff, Cmd.chosen]
          cases (Addr.last).means L n last l
          · exact ⟨_, rfl, new _ _ stay (never _)⟩
          · exact ⟨_, rfl, new _ _ over (never _)⟩
        | .fits P, h5 =>
          have h5' : q = 3 := h5.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h5 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h5']; decide)]
          refine ⟨m1, m2, rfl, ?_⟩
          simp only [m3, oneIf_iff, Cmd.chosen]
          cases (Addr.fits P).means L n last l
          · exact ⟨_, rfl, new _ _ stay (never _)⟩
          · exact ⟨_, rfl, new _ _ over (never _)⟩
        | .same, h5 =>
          have h5' : q = 3 := h5.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h5 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h5']; decide)]
          refine ⟨m1, m2, rfl, ?_⟩
          simp only [m3, oneIf_iff, Cmd.chosen]
          cases (Addr.same).means L n last l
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
          | .same, h5 => rw [h5.1]; rfl
        have stay : RangeNum .before p' p' := rfl
        have goon : RangeNum .inside p' (p' + 4) := ⟨rfl, by rcases p0 with rfl | rfl | rfl <;> decide⟩
        simp only [b1.1, q0, Bool.false_eq_true, if_false, if_neg b1.2.1, if_neg b1.2.2, pas]
        match A, h2 with
        | .num k, h2 =>
          obtain ⟨rfl, h21⟩ := h2
          obtain ⟨n1, _, _, _, n5⟩ := num_lt hh h21
          have st : (decide (h < a) || q == 1 && h != a && decide (d < h)) = !(Addr.num k).starts L n last l B := by
            have e1 : (h != a) = !(n == k) := by rw [bne]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, hh, h21]
            have e2 : (q == 1 && decide (d < h)) = !B.reaches n := by
              match B, h5 with
              | .num k, h5 =>
                obtain ⟨rfl, h51⟩ := h5
                rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_and, Bool.eq_iff_iff]; simp only [Addr.reaches, decide_eq_true_eq, (num_lt hh h51).2.1, Bool.not_eq_true', decide_eq_false_iff_not]; omega
              | .last, h5 => rw [show q = 2 from h5]; rfl
              | .fits _, h5 => rw [h5.1]; rfl
              | .same, h5 => rw [h5.1]; rfl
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
          cases (Addr.num k).starts L n last l B
          · exact ⟨hp, rfl, rfl, _, rfl, new _ _ stay (never _)⟩
          · refine ⟨hp, rfl, rfl, ?_⟩
            simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
            cases B.passed n
            · exact ⟨5, rfl, new _ _ goon (never _)⟩
            · exact ⟨9, rfl, new _ _ ⟨rfl, rfl⟩ (never _)⟩
        | .last, h2 =>
          have h2' : p' = 2 := h2
          obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h2']; decide)]
          simp only [Cmd.chosen, Addr.starts]
          rw [m3]
          rcases Bool.eq_false_or_eq_true ((Addr.last).means L n last l) with q1 | q1 <;> rcases Bool.eq_false_or_eq_true (B.passed n) with q2 | q2 <;> simp only [q1, q2, oneIf_iff, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_true, if_false]
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ goon (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
        | .fits P, h2 =>
          have h2' : p' = 3 := h2.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h2']; decide)]
          simp only [Cmd.chosen, Addr.starts]
          rw [m3]
          rcases Bool.eq_false_or_eq_true ((Addr.fits P).means L n last l) with q1 | q1 <;> rcases Bool.eq_false_or_eq_true (B.passed n) with q2 | q2 <;> simp only [q1, q2, oneIf_iff, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_true, if_false]
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ goon (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩

        | .same, h2 =>
          have h2' : p' = 3 := h2.1
          obtain ⟨m1, m2, m3⟩ := meant_eq last h2 hp h6 hs hL hh lp l hl
          rw [if_neg (by rw [h2']; decide)]
          simp only [Cmd.chosen, Addr.starts]
          rw [m3]
          rcases Bool.eq_false_or_eq_true ((Addr.same).means L n last l) with q1 | q1 <;> rcases Bool.eq_false_or_eq_true (B.passed n) with q2 | q2 <;> simp only [q1, q2, oneIf_iff, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_true, if_false]
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ goon (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩
          · exact ⟨m1, m2, rfl, _, rfl, new _ _ stay (never _)⟩

theorem chosen_look (c : Cmd) (r : Range) (O : Out) (w : List UInt8) (n : Nat) (last : Bool) : c.chosen w n last r (O.look (c.looked r)).lastRe = c.chosen w n last r O.lastRe := by
  obtain ⟨ca, cb, neg, act⟩ := c
  cases r <;> cases ca with
    | none => rfl
    | some A => cases cb with
      | none => first | rfl | (cases A <;> rfl)
      | some B => first | rfl | (cases A <;> rfl) | (cases B <;> rfl)
theorem chosen_noRe (c : Cmd) (r : Range) (w : List UInt8) (n : Nat) (last : Bool) (h : (c.looked r).any Addr.isSame = true) : (c.chosen w n last r none).2 = r := by
  obtain ⟨ca, cb, neg, act⟩ := c
  cases r <;> cases ca with
    | none => rfl
    | some A => cases cb with
      | none => rfl
      | some B => cases A <;> cases B <;> first | rfl | cases h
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
  | .noRe => 8
  | .next false _ => 4
  | .next true _ => 5
  | .again => 6
  | .jump _ => 7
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
/-- the buffer `lp` stands for the last expression -/
theorem look_fields (o : Out) (a : Option Addr) : (o.look a).o = o.o ∧ (o.look a).owed = o.owed ∧ (o.look a).subbed = o.subbed ∧ (o.look a).hold = o.hold ∧ (o.look a).waiting = o.waiting := by
  unfold Out.look; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem LastIs.more {ps lp l} (h : LastIs ps lp l) (qs) : LastIs (ps ++ qs) lp l := by
  cases l with
  | none => exact h
  | some P => exact List.mem_append_left _ h
/-- what the program keeps after an address has been looked at: 4611686018427387905 if it is the empty expression and there is no last one -/
def LastAfter (ps : List (UInt64 × Pat)) (lp : UInt64) (a : Option Addr) (O : Out) : Prop :=
  if (a.any Addr.isSame && O.lastRe.isNone) = true then lp = 4611686018427387905 else LastIs ps lp O.lastRe
/-- the state `y` of the program after the commands of a line, and what `runLine` gives; `t1` stands before these commands in the table -/
def LineIs (x : List UInt8) (ps : List (UInt64 × Pat)) (m : Nat) (cs1 : List (Cmd × Range)) (t1 t2 : List UInt64) (y : State) (a : List (Cmd × Range) × List UInt8 × Out × End) : Prop :=
  Dbl y.b ps ∧ y.b.length = m ∧ (∃ t', y.t = t1 ++ t' ∧ Rows x ps a.1 t' ∧ t'.length = t2.length) ∧ y.o = a.2.2.1.o ∧ (y.w, y.sf) = (oneIf a.2.2.1.owed, oneIf a.2.2.1.subbed) ∧ y.c = a.2.2.2.code ∧
    (y.c ≠ 3 → y.c ≠ 8 → Text y.s 0 y.e a.2.1 ∧ a.2.1.length < 2 ^ 38 ∧ Text y.r 0 0 [] ∧ Text y.k 0 y.he a.2.2.1.hold ∧ a.2.2.1.hold.length < 2 ^ 38 ∧
      Text y.aq 0 y.an a.2.2.1.waiting ∧ a.2.2.1.waiting.length < 2 ^ 38 ∧ LastIs ps y.lp a.2.2.1.lastRe) ∧
    (∀ more rest, a.2.2.2 = End.next more rest → y.jr.toNat + 12 * rest = t1.length + t2.length) ∧
    (∀ name, a.2.2.2 = End.jump name → y.jr.toNat = 12 * labelAt (cs1 ++ a.1) name)
/-- a name at i and one at k are the same -/
theorem sameText_eq {x e f} : ∀ (a b : List UInt8) (n : Nat) (i k : UInt64), NameIs x e i a → NameIs x f k b → a.length < n → sameText n x i e k f = oneIf (decide (a = b)) := by
  intro a; induction a with
  | nil =>
    intro b n i k ha hb hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have ha : i = e := ha
    have ni : ¬ i < e := by rw [ha, lt64]; omega
    rw [sameText, if_neg ni]
    cases b with
    | nil => have hb : k = f := hb; rw [if_neg (by rw [hb, lt64]; omega)]; rfl
    | cons b0 b => rw [if_pos hb.1]; rfl
  | cons a0 a ih =>
    intro b n i k ha hb hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3⟩ := ha
    rw [sameText, if_pos h1]
    cases b with
    | nil =>
      have hb : k = f := hb
      rw [if_neg (by rw [show decide (k < f) = false from decide_eq_false (by rw [hb, lt64]; omega)]; simp)]
      rfl
    | cons b0 b =>
      obtain ⟨k1, k2, k3⟩ := hb
      have same : (decide (k < f) && (rd x i == rd x k)) = decide (a0 = b0) := by
        rw [decide_eq_true k1, Bool.true_and, h2, k2, is8 b0.toUInt64 b0 rfl]
      rw [same]
      by_cases q : a0 = b0
      · rw [if_pos (by simpa using q), ih b n _ _ h3 k3 (by simpa using hn), q]
        congr 1; simp
      · rw [if_neg (by simpa using q)]
        have : ¬ a0 :: a = b0 :: b := fun h => q (List.cons.inj h).1
        rw [decide_eq_false this]; rfl
/-- what a row says about a label -/
theorem ActNum.colon {x ps a l} (h : ActNum x ps a l) : ∃ c f6 f7 rest, l = c :: f6 :: f7 :: rest ∧
    (c = 58 → ∃ m, a = .colon m ∧ NameIs x f7 f6 m ∧ m.length < x.length) ∧ (c ≠ 58 → ∀ m, a.labels m = false) := by
  have other : ∀ (c : UInt64) (a : Act), c ≠ 58 → (∀ m, a.labels m = false) → (c = 58 → ∃ m, a = .colon m ∧ False) ∧ (c ≠ 58 → ∀ m, a.labels m = false) :=
    fun c a h1 h2 => ⟨fun q => absurd q h1, fun _ => h2⟩
  have no : ∀ (c f6 f7 : UInt64) (a : Act), c ≠ 58 → (∀ m, a.labels m = false) →
      (c = 58 → ∃ m, a = .colon m ∧ NameIs x f7 f6 m ∧ m.length < x.length) ∧ (c ≠ 58 → ∀ m, a.labels m = false) :=
    fun c f6 f7 a h1 h2 => ⟨fun q => absurd q h1, fun _ => h2⟩
  cases a with
  | colon m => obtain ⟨s, e, rfl, n1, n2, _⟩ := h; exact ⟨_, _, _, _, rfl, fun _ => ⟨m, rfl, n1, n2⟩, fun q => absurd rfl q⟩
  | br test m => obtain ⟨s, e, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by cases test <;> decide) (fun _ => rfl)⟩
  | block n => obtain ⟨s, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | s s => obtain ⟨_, _, _, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | app t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | ins t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | chg t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | y m => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
  | _ => have h : l = _ := h; subst h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ => rfl)⟩
/-- the program finds the first row with the label -/
theorem findLabel_eq {x ps e i m} (hm : NameIs x e i m) (hx : x.length < 2 ^ 32) (hl : m.length < x.length) : ∀ (cs : List (Cmd × Range)) (n : Nat) (r : UInt64) (t0 t2 : List UInt64), Rows x ps cs t2 → r.toNat = t0.length → (t0 ++ t2).length < 2 ^ 59 → cs.length < n →
    (findLabel n x (t0 ++ t2) r i e).toNat = t0.length + 12 * cs.findIdx (fun c => c.1.act.labels m) := by
  have fl : m.length < len' x := by unfold len'; omega
  intro cs; induction cs with
  | nil =>
    intro n r t0 t2 h hr hlen hn
    have h : t2 = [] := h
    subst h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [findLabel, if_neg (by rw [lt64, size_at _ (by simp at hlen ⊢; omega), hr]; simp), size_at _ (by simp at hlen ⊢; omega)]
    simp
  | cons c cs ih =>
    intro n r t0 t2 h hr hlen hn
    obtain ⟨c, rg⟩ := c
    obtain ⟨l1, l2, h1, h2, h3, h4⟩ := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, p', a, q, d, m7, k1, _, _, _, _, _, k7⟩ := h3
    obtain ⟨l, f6, f7, rest, e1, yes, no⟩ := k7.colon
    subst h1
    have lt : r.toNat < (t0 ++ (l1 ++ l2)).length := by rw [hr]; simp [h2]; omega
    have at_ : ∀ (k : UInt64) (pre : List UInt64) (v : UInt64) (post : List UInt64), t0 ++ (l1 ++ l2) = pre ++ v :: post → pre.length = t0.length + k.toNat → k.toNat ≤ 11 → bget (t0 ++ (l1 ++ l2)) (r + k) = v := by
      intro k pre v post h hp hk
      exact bget_at pre v post h (by rw [add_nat _ _ (by simp at hlen; omega), hr, hp])
    have row_ : l1 = [p', a, q, d, oneIf c.neg, l] ++ (f6 :: f7 :: rest) := by rw [k1, e1]; rfl
    have g5 : bget (t0 ++ (l1 ++ l2)) (r + 5) = l :=
      at_ 5 (t0 ++ [p', a, q, d, oneIf c.neg]) l (f6 :: f7 :: rest ++ l2) (by rw [row_]; simp) (by simp) (by decide)
    have g6 : bget (t0 ++ (l1 ++ l2)) (r + 6) = f6 :=
      at_ 6 (t0 ++ [p', a, q, d, oneIf c.neg, l]) f6 (f7 :: rest ++ l2) (by rw [row_]; simp) (by simp) (by decide)
    have g7 : bget (t0 ++ (l1 ++ l2)) (r + 7) = f7 :=
      at_ 7 (t0 ++ [p', a, q, d, oneIf c.neg, l, f6]) f7 (rest ++ l2) (by rw [row_]; simp) (by simp) (by decide)
    have r12 : (r + 12).toNat = (t0 ++ l1).length := by rw [add_nat _ _ (by simp at hlen ⊢; omega), hr]; simp [h2]
    have go : c.act.labels m = false → (findLabel n x (t0 ++ (l1 ++ l2)) (r + 12) i e).toNat = t0.length + 12 * ((c, rg) :: cs).findIdx (fun c => c.1.act.labels m) := by
      intro nl
      have := ih n (r + 12) (t0 ++ l1) l2 h4 r12 (by simp at hlen ⊢; omega) (by simpa using hn)
      rw [List.append_assoc] at this
      rw [this, List.findIdx_cons]; simp [nl, h2]; omega
    rw [findLabel, if_pos (by rw [lt64, size_at _ (by simp at hlen ⊢; omega)]; exact lt), g5, g6, g7]
    by_cases q58 : l = 58
    · obtain ⟨m', a1, a2, a3⟩ := yes q58
      have st := sameText_eq m' m (len' x) f6 i a2 hm (by unfold len'; omega)
      have lb : c.act.labels m = decide (m' = m) := by
        rw [a1, Bool.eq_iff_iff]; simp [Act.labels]
      rw [q58, st, show ((58 : UInt64) == 58) = true from rfl, Bool.true_and, oneIf_iff]
      by_cases same : m' = m
      · rw [if_pos (decide_eq_true same), List.findIdx_cons]
        simp [lb, same, hr]
      · rw [if_neg (by simpa using same)]
        exact go (by rw [lb]; exact decide_eq_false same)
    · rw [beq_eq_false_iff_ne.2 q58, Bool.false_and, if_neg (by decide)]
      exact go (no q58 m)
theorem ActNum.jumps {x ps a l} (h : ActNum x ps a l) : ∃ c f6 f7 rest, l = c :: f6 :: f7 :: rest ∧
    (∀ test m, a = .br test m → (c = 98 ∨ c = 116) ∧ NameIs x f7 f6 m) ∧ (c = 98 ∨ c = 116 → ∃ test m, a = .br test m) := by
  have no : ∀ (c f6 f7 : UInt64) (a : Act), ¬ (c = 98 ∨ c = 116) → (∀ test m, a ≠ .br test m) →
      (∀ test m, a = .br test m → (c = 98 ∨ c = 116) ∧ NameIs x f7 f6 m) ∧ (c = 98 ∨ c = 116 → ∃ test m, a = .br test m) :=
    fun c f6 f7 a h1 h2 => ⟨fun t m q => absurd q (h2 t m), fun q => absurd q h1⟩
  cases a with
  | br test m =>
    obtain ⟨s, e, rfl, n1, _⟩ := h
    refine ⟨_, _, _, _, rfl, fun t m' q => ?_, fun _ => ⟨_, _, rfl⟩⟩
    cases q; exact ⟨by cases test; exact .inl rfl; exact .inr rfl, n1⟩
  | colon m => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | block n => obtain ⟨s, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | s s => obtain ⟨_, _, _, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | app t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | ins t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | chg t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | y m => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
  | _ => have h : l = _ := h; subst h; exact ⟨_, _, _, _, rfl, no _ _ _ _ (by decide) (fun _ _ q => by cases q)⟩
/-- the check of the labels, command by command: `pre` stands before `suf` -/
def okFrom (all : List Cmd) : List Cmd → List Cmd → Bool
  | _, [] => true
  | pre, c :: suf => (match c.act with
    | .colon m => !pre.any (fun d => d.act.labels m)
    | .br _ m => decide (m = []) || all.any (fun d => d.act.labels m)
    | _ => true) && okFrom all (pre ++ [c]) suf
def names (cs : List Cmd) : List (List UInt8) := cs.filterMap fun c => match c.act with | .colon n => some n | _ => none
theorem names_any (cs : List Cmd) (m : List UInt8) : cs.any (fun d => d.act.labels m) = decide (m ∈ names cs) := by
  induction cs with
  | nil => simp [names]
  | cons c cs ih =>
    rw [List.any_cons, ih]
    cases h : c.act with
    | colon n =>
      have : names (c :: cs) = n :: names cs := by simp [names, h]
      rw [this]
      simp only [Act.labels]
      by_cases q : n = m
      · simp [q]
      · have : ¬ m = n := fun e => q e.symm
        simp [q, this]
    | _ =>
      have : names (c :: cs) = names cs := by simp [names, h]
      rw [this]; simp [Act.labels]
theorem okFrom_eq (all : List Cmd) : ∀ (suf pre : List Cmd), (names pre).Nodup →
    okFrom all pre suf = (decide (names (pre ++ suf)).Nodup && suf.all fun c => match c.act with | .br _ m => decide (m = []) || all.any (fun d => d.act.labels m) | _ => true) := by
  intro suf; induction suf with
  | nil => intro pre h; simp [okFrom, h]
  | cons c suf ih =>
    intro pre h
    have split : pre ++ c :: suf = (pre ++ [c]) ++ suf := by simp
    cases hc : c.act with
    | colon n =>
      have n1 : names (pre ++ [c]) = names pre ++ [n] := by simp [names, List.filterMap_append, hc]
      rw [okFrom]; simp only [hc, names_any, List.all_cons, Bool.true_and]
      by_cases q : n ∈ names pre
      · have : ¬ (names (pre ++ c :: suf)).Nodup := by
          intro nd
          rw [split] at nd
          have : names (pre ++ [c] ++ suf) = names (pre ++ [c]) ++ names suf := by unfold names; exact List.filterMap_append
          rw [this, n1] at nd
          have nd := (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2
          exact nd n q n (by simp) rfl
        simp [q, this]
      · have nd : (names (pre ++ [c])).Nodup := by
          rw [n1]
          exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => by simp at hb; subst hb e; exact q ha⟩
        rw [ih _ nd, ← split]; simp [q, names_any]
    | br t m =>
      have n1 : names (pre ++ [c]) = names pre := by simp [names, List.filterMap_append, hc]
      rw [okFrom]; simp only [hc, List.all_cons]
      rw [ih _ (n1 ▸ h), ← split]
      cases (decide (m = []) || all.any fun d => d.act.labels m) <;> cases decide (names (pre ++ c :: suf)).Nodup <;> simp
    | _ =>
      have n1 : names (pre ++ [c]) = names pre := by simp [names, List.filterMap_append, hc]
      rw [okFrom]; simp only [hc, List.all_cons, Bool.true_and]
      rw [ih _ (n1 ▸ h), ← split]
theorem labelsOk_eq (cs : List Cmd) : labelsOk cs = okFrom cs [] cs := by
  rw [okFrom_eq cs cs [] List.nodup_nil, List.nil_append, labelsOk, Bool.decide_and, Bool.decide_eq_true]
  rfl
/-- the program checks the labels as `labelsOk` does -/
theorem labelsThere_eq {x ps} (hx : x.length < 2 ^ 32) (cs : List (Cmd × Range)) (t : List UInt64) (full : Rows x ps cs t) (tl : t.length < 2 ^ 59) :
    ∀ (suf pre : List (Cmd × Range)) (n : Nat) (r : UInt64) (t0 t2 : List UInt64), cs = pre ++ suf → t = t0 ++ t2 → Rows x ps suf t2 → r.toNat = t0.length → t0.length = 12 * pre.length → suf.length < n →
      labelsThere n x t r = oneIf (okFrom (cs.map (·.1)) (pre.map (·.1)) (suf.map (·.1))) := by
  have rl := Rows.length _ full
  have found : ∀ (i e : UInt64) (m : List UInt8), NameIs x e i m → m.length < x.length → (findLabel 1152921504606846976 x t 0 i e).toNat = 12 * cs.findIdx (fun c => c.1.act.labels m) := by
    intro i e m hm hl
    have := findLabel_eq (ps := ps) hm hx hl cs 1152921504606846976 0 [] t full rfl (by simpa using tl) (by omega)
    simpa using this
  have anyc : ∀ (l : List (Cmd × Range)) (m : List UInt8), (l.map (·.1)).any (fun d => d.act.labels m) = l.any (fun c => c.1.act.labels m) := by
    intro l m; rw [List.any_map]; rfl
  intro suf; induction suf with
  | nil =>
    intro pre n r t0 t2 _ ht h hr _ hn
    have h : t2 = [] := h
    subst h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t.length = t0.length := by rw [ht]; simp
    rw [labelsThere, if_neg (by rw [lt64, size_at _ (by omega), hr]; omega)]; rfl
  | cons cr suf ih =>
    intro pre n r t0 t2 hc ht h hr h0 hn
    obtain ⟨c, rg⟩ := cr
    obtain ⟨l1, l2, h1, h2, h3, h4⟩ := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, p', a, q, d, m7, k1, _, _, _, _, _, k7⟩ := h3
    obtain ⟨l, f6, f7, rest, e1, yes, no⟩ := k7.colon
    obtain ⟨l', f6', f7', rest', e1', br, isbr⟩ := k7.jumps
    rw [e1] at e1'
    simp only [List.cons.injEq] at e1'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e1'
    subst h1
    have lt : r.toNat < t.length := by rw [hr, ht]; simp [h2]; omega
    have at_ : ∀ (k : UInt64) (pr : List UInt64) (v : UInt64) (post : List UInt64), t = pr ++ v :: post → pr.length = t0.length + k.toNat → k.toNat ≤ 11 → bget t (r + k) = v := by
      intro k pr v post h hp hk
      exact bget_at pr v post h (by rw [add_nat _ _ (by omega), hr, hp])
    have row_ : l1 = [p', a, q, d, oneIf c.neg, l] ++ (f6 :: f7 :: rest) := by rw [k1, e1]; rfl
    have g5 : bget t (r + 5) = l := at_ 5 (t0 ++ [p', a, q, d, oneIf c.neg]) l (f6 :: f7 :: rest ++ l2) (by rw [ht, row_]; simp) (by simp) (by decide)
    have g6 : bget t (r + 6) = f6 := at_ 6 (t0 ++ [p', a, q, d, oneIf c.neg, l]) f6 (f7 :: rest ++ l2) (by rw [ht, row_]; simp) (by simp) (by decide)
    have g7 : bget t (r + 7) = f7 := at_ 7 (t0 ++ [p', a, q, d, oneIf c.neg, l, f6]) f7 (rest ++ l2) (by rw [ht, row_]; simp) (by simp) (by decide)
    have r12 : (r + 12).toNat = (t0 ++ l1).length := by rw [add_nat _ _ (by simp; omega), hr]; simp [h2]
    have next := ih (pre ++ [(c, rg)]) n (r + 12) (t0 ++ l1) l2 (by rw [hc]; simp) (by rw [ht]; simp) h4 r12 (by simp [h2, h0]; omega) (by simpa using hn)
    rw [labelsThere, if_pos (by rw [lt64, size_at _ (by omega)]; exact lt)]
    simp only [g5, g6, g7]
    rw [next, List.map_cons, okFrom]
    have ml : (pre ++ [(c, rg)]).map (·.1) = pre.map (·.1) ++ [c] := by simp
    rw [ml]
    generalize okFrom (cs.map (·.1)) (pre.map (·.1) ++ [c]) (suf.map (·.1)) = z
    have here : cs.length = pre.length + suf.length + 1 := by rw [hc]; simp; omega
    by_cases q58 : l = 58
    · obtain ⟨m, a1, a2, a3⟩ := yes q58
      have nb : ¬ (l = 98 ∨ l = 116) := by rw [q58]; decide
      have f := found f6 f7 m a2 a3
      have own : c.act.labels m = true := by rw [a1]; simp [Act.labels]
      have first : (findLabel 1152921504606846976 x t 0 f6 f7 != r) = pre.any (fun c => c.1.act.labels m) := by
        rw [bne, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, f, hr, h0, hc, List.findIdx_append]
        by_cases any : pre.any (fun c => c.1.act.labels m) = true
        · have : pre.findIdx (fun c => c.1.act.labels m) < pre.length := List.findIdx_lt_length.2 (List.any_eq_true.1 any)
          rw [if_pos this, any]; exact ⟨fun _ => rfl, fun _ => by omega⟩
        · have : pre.findIdx (fun c => c.1.act.labels m) = pre.length := List.findIdx_eq_length.2 (fun y hy => by
            cases h : y.1.act.labels m with
            | false => rfl
            | true => exact absurd (List.any_eq_true.2 ⟨y, hy, h⟩) any)
          rw [this, if_neg (Nat.lt_irrefl _), List.findIdx_cons, own, Bool.eq_false_iff.2 any]
          simp
      have no98 : (l == 98 || l == 116) = false := by rw [q58]; rfl
      rw [q58] at no98 ⊢
      rw [first, no98, show ((58 : UInt64) == 58) = true from rfl]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, a1, anyc]
      cases pre.any (fun c => c.1.act.labels m) <;> cases z <;> rfl
    · rw [beq_eq_false_iff_ne.2 q58, Bool.false_and, if_neg (by decide)]
      by_cases qb : l = 98 ∨ l = 116
      · obtain ⟨test, m, a1⟩ := isbr qb
        obtain ⟨_, a2⟩ := br test m a1
        have yb : (l == 98 || l == 116) = true := by rcases qb with rfl | rfl <;> rfl
        have ml2 : m.length < x.length := by
          have := k7; rw [a1] at this; obtain ⟨_, _, _, _, n2⟩ := this; exact n2
        have ne : decide (f6 < f7) = !decide (m = []) := by
          cases m with
          | nil => have a2 : f6 = f7 := a2; rw [a2]; simp [lt64]
          | cons u v => simp [a2.1]
        have f := found f6 f7 m a2 ml2
        have none_ : (findLabel 1152921504606846976 x t 0 f6 f7 == bsize t) = !cs.any (fun c => c.1.act.labels m) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, f, size_at _ (by omega), rl, Bool.not_eq_true']
          have key : cs.findIdx (fun c => c.1.act.labels m) = cs.length ↔ cs.any (fun c => c.1.act.labels m) = false := by
            rw [List.findIdx_eq_length, List.any_eq_false]
            exact forall_congr' fun y => forall_congr' fun _ => by simp
          rw [← key]; omega
        rw [yb, ne, none_]
        simp only [Bool.true_and, a1, anyc]
        cases decide (m = []) <;> cases cs.any (fun c => c.1.act.labels m) <;> cases z <;> rfl
      · have yb : (l == 98 || l == 116) = false := by
          rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          exact ⟨fun h => qb (.inl h), fun h => qb (.inr h)⟩
        rw [yb, Bool.false_and, Bool.false_and, if_neg (by decide)]
        cases ha : c.act with
        | colon m =>
          have := k7; rw [ha] at this; obtain ⟨_, _, q, _⟩ := this
          rw [e1] at q
          exact absurd (List.cons.inj q).1 q58
        | br test m => exact absurd (br test m ha).1 qb
        | _ => simp
/-- an address that is tried is the last expression from then on -/
theorem tried_lp {ps o t a h last e s b lp} {l : Option Pat} (ho : AddrNum ps (some o) t a) (hp : Dbl b ps) (h6 : b.length ≤ 131072) (hl : LastIs ps lp l) (O : Out) (hO : O.lastRe = l) : LastAfter ps (meant t a h last e s b lp).lp (some o) (O.look (some o)) := by
  subst hO
  match o, ho with
  | .num k, ho => obtain ⟨rfl, _⟩ := ho; rw [meant, if_pos (by decide)]; exact hl
  | .last, ho => have ho : t = 2 := ho; subst ho; exact hl
  | .fits P, ho =>
    obtain ⟨rfl, h1⟩ := ho
    rw [meant, if_neg (by decide), if_neg (by decide)]
    simp only [beq_eq_false_iff_ne.2 (notE hp h6 h1), Bool.false_eq_true, if_false]
    exact h1
  | .same, ho =>
    obtain ⟨rfl, rfl⟩ := ho
    rw [meant, if_neg (by decide), if_neg (by decide)]
    simp only [beq_self_eq_true, if_true]
    show LastAfter ps _ (some .same) O
    unfold LastAfter
    cases q : O.lastRe with
    | none =>
      rw [q] at hl
      have hl : lp = 4611686018427387904 := hl
      subst hl
      rfl
    | some P =>
      rw [q] at hl
      have hl : (lp, P) ∈ ps := hl
      simp only [beq_eq_false_iff_ne.2 (notE hp h6 hl), Bool.false_eq_true, if_false]
      exact hl
theorem chosen_lp {x ps c r p' m t1 t2 j h last e s b lp} (hr : Row x ps c r (p' :: m)) (hj : j.toNat = t1.length) (hlt : t1.length + 12 < 2 ^ 60) (hp : Dbl b ps) (hb6 : b.length ≤ 131072) (O : Out) (hl : LastIs ps lp O.lastRe) :
    LastAfter ps (chosen j h last e s b (t1 ++ (p' :: m ++ t2)) lp).lp (c.looked r) (O.look (c.looked r)) := by
  obtain ⟨p, p0', a, q, d, m', h1, h2, h3, h4, h5, h6, _⟩ := hr
  simp only [List.cons.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have j1 : ∀ k : UInt64, k.toNat ≤ 3 → (j + k).toNat = t1.length + k.toNat := fun k hk => by rw [add_nat _ _ (by omega), hj]
  have g0 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) j = p' := bget_at t1 _ (a :: q :: d :: oneIf c.neg :: m' ++ t2) (by simp) hj
  have g1 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 1) = a := bget_at (t1 ++ [p']) _ (q :: d :: oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 1 (by decide)]; simp)
  have g2 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 2) = q := bget_at (t1 ++ [p', a]) _ (d :: oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 2 (by decide)]; simp)
  have g3 : bget (t1 ++ (p' :: a :: q :: d :: oneIf c.neg :: m' ++ t2)) (j + 3) = d := bget_at (t1 ++ [p', a, q]) _ (oneIf c.neg :: m' ++ t2) (by simp) (by rw [j1 3 (by decide)]; simp)
  have keep : LastAfter ps lp none (O.look none) := hl
  obtain ⟨ca, cb, cn, cact⟩ := c
  simp only at h2 h3 h4 h5 h6 ⊢
  unfold chosen
  simp only [g0, g1, g2, g3]
  match ca, h2 with
  | none, h2 =>
    have h2 : p = 0 := h2
    have : cb = none := h6 rfl
    subst this
    have r0 : r = .before := h4 rfl
    subst r0
    have h3 : p' = p := h3
    rw [h3, h2]; exact keep
  | some A, h2 =>
    have p0 : p = 1 ∨ p = 2 ∨ p = 3 := by
      match A, h2 with
      | .num k, h2 => exact .inl h2.1
      | .last, h2 => exact .inr (.inl h2)
      | .fits _, h2 => exact .inr (.inr h2.1)
      | .same, h2 => exact .inr (.inr h2.1)
    have pz : p ≠ 0 := by rcases p0 with rfl | rfl | rfl <;> decide
    match cb, h5 with
    | none, h5 =>
      have h5 : q = 0 := h5
      have r0 : r = .before := h4 rfl
      subst r0
      have h3 : p' = p := h3
      rw [h3, h5]
      simp only [beq_eq_false_iff_ne.2 pz, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
      exact tried_lp h2 hp hb6 hl O rfl
    | some B, h5 =>
      have qz : q ≠ 0 := by
        match B, h5 with
        | .num k, h5 => rw [h5.1]; decide
        | .last, h5 => rw [show q = 2 from h5]; decide
        | .fits _, h5 => rw [h5.1]; decide
        | .same, h5 => rw [h5.1]; decide
      have numB : q = 1 → ∃ k, B = .num k := by
        intro e1
        match B, h5 with
        | .num k, _ => exact ⟨k, rfl⟩
        | .last, h5 => have : q = 2 := h5; rw [this] at e1; exact absurd e1 (by decide)
        | .fits _, h5 => rw [h5.1] at e1; exact absurd e1 (by decide)
        | .same, h5 => rw [h5.1] at e1; exact absurd e1 (by decide)
      match r, h3 with
      | .over, h3 =>
        have h3 : p' = 9 ∧ p = 1 := h3
        rw [h3.1]
        simp only [show ((9 : UInt64) == 0) = false from rfl, beq_eq_false_iff_ne.2 qz, Bool.false_eq_true, if_false, if_pos (show (7 : UInt64) < 9 by decide)]
        exact keep
      | .inside, h3 =>
        have h3 : p' = p + 4 ∧ p ≠ 0 := h3
        have b1 : (p' == 0) = false ∧ ¬ (7 < p') ∧ 3 < p' := by rw [h3.1]; rcases p0 with rfl | rfl | rfl <;> decide
        simp only [b1.1, beq_eq_false_iff_ne.2 qz, Bool.false_eq_true, if_false, if_neg b1.2.1, if_pos b1.2.2]
        by_cases one : q = 1
        · obtain ⟨k, rfl⟩ := numB one
          rw [if_pos (by simpa using one)]
          show LastAfter ps lp (some (.num k)) (O.look (some (.num k)))
          exact hl
        · rw [if_neg (by simpa using one)]
          exact tried_lp h5 hp hb6 hl O rfl
      | .before, h3 =>
        have h3 : p' = p := h3
        have b1 : (p' == 0) = false ∧ ¬ (7 < p') ∧ ¬ (3 < p') := by rw [h3]; rcases p0 with rfl | rfl | rfl <;> decide
        simp only [b1.1, beq_eq_false_iff_ne.2 qz, Bool.false_eq_true, if_false, if_neg b1.2.1, if_neg b1.2.2]
        by_cases one : p' = 1
        · rw [if_pos (by simpa using one)]
          have : ∃ k, A = .num k := by
            match A, h2 with
            | .num k, _ => exact ⟨k, rfl⟩
            | .last, h2 => have : p = 2 := h2; rw [h3, this] at one; exact absurd one (by decide)
            | .fits _, h2 => rw [h3, h2.1] at one; exact absurd one (by decide)
            | .same, h2 => rw [h3, h2.1] at one; exact absurd one (by decide)
          obtain ⟨k, rfl⟩ := this
          show LastAfter ps _ (some (.num k)) (O.look (some (.num k)))
          split <;> exact hl
        · rw [if_neg (by simpa using one), h3]
          exact tried_lp h2 hp hb6 hl O rfl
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
theorem commands_len {x ps N} {h : UInt64} (hh : h.toNat = N) (hx : x.length < 2 ^ 32) (last nl : Bool) (K : Nat) : ∀ (cs : List (Cmd × Range)), cs.length ≤ K → ∀ (n : Nat) (j e : UInt64) (cs1 : List (Cmd × Range)) (t1 t2 : List UInt64) (b s r : Buf) (L : List UInt8) (o : Out), Rows x ps cs1 t1 → Rows x ps cs t2 → j.toNat = t1.length → (t1 ++ t2).length < 2 ^ 59 → cs.length < n → Dbl b ps → b.length ≤ 131072 →
    Text s 0 e L → L.length < 2 ^ 38 → Text r 0 0 [] → ∀ (hb : Buf) (he : UInt64), Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → ∀ (aq : Buf) (an : UInt64), Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 → ∀ (lp : UInt64), LastIs ps lp o.lastRe →
    LineIs x ps b.length cs1 t1 t2 (commands n x j h (oneIf last) (oneIf nl) e he (oneIf o.owed) b (t1 ++ t2) s r hb o.o aq an (oneIf o.subbed) lp) (runLine N last nl 0 cs L o) := by
  induction K with
  | zero =>
    intro cs hK n j e cs1 t1 t2 b s r L o hr1 hr hj hl hn hp h6 hs hL ht hb he hh' hhl aq an ha hal lp hlp
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hr : t2 = [] := hr
    subst hr
    rw [commands, if_neg (by rw [lt64, size_at _ (by omega), hj]; simp)]
    exact ⟨hp, rfl, ⟨[], rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, hlp⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | succ K ih =>
    intro cs hK n j e cs1 t1 t2 b s r L o hr1 hr hj hl hn hp h6 hs hL ht hb he hh' hhl aq an ha hal lp hlp
    cases cs with
    | nil =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hr : t2 = [] := hr
      subst hr
      rw [commands, if_neg (by rw [lt64, size_at _ (by omega), hj]; simp)]
      exact ⟨hp, rfl, ⟨[], rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, hlp⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons cr cs =>
    obtain ⟨c, rg⟩ := cr
    have hK : cs.length ≤ K := by simpa using hK
    obtain ⟨l1, l2, h1, h2, h3, h4⟩ := hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    subst h1
    obtain ⟨p', m, rfl⟩ : ∃ p' m, l1 = p' :: m := by cases l1 with | nil => simp at h2 | cons a l => exact ⟨a, l, rfl⟩
    simp only [List.length_append, List.length_cons] at hl h2
    obtain ⟨c1, c2, c3, q', c4, c5⟩ := chosen_eq (t2 := l2) last h3 hj (by omega) hp h6 hs (by omega) hh lp o.lastRe hlp
    rw [← chosen_look] at c3 c5
    have cl := chosen_lp (h := h) (e := e) (s := s) (b := b) (last := oneIf last) (lp := lp) (t2 := l2) h3 hj (by omega) hp h6 o hlp
    rw [commands, if_pos (by rw [lt64, size_at _ (by simp; omega), hj]; simp)]
    simp only
    generalize chosen j h (oneIf last) e s b (t1 ++ (p' :: m ++ l2)) lp = y at c1 c2 c3 c4 cl ⊢
    obtain ⟨o1, ho1⟩ : ∃ o1 : Out, o1 = o.look (c.looked rg) := ⟨_, rfl⟩
    obtain ⟨r', hr'⟩ : ∃ r', r' = (c.chosen L N last rg (o.look (c.looked rg)).lastRe).2 := ⟨_, rfl⟩
    obtain ⟨yes, hy⟩ : ∃ yes, yes = (c.chosen L N last rg (o.look (c.looked rg)).lastRe).1 := ⟨_, rfl⟩
    rw [← hy] at c3
    rw [← hr'] at c5
    have rl : runLine N last nl 0 ((c, rg) :: cs) L o = if ((c.looked rg).any Addr.isSame && o1.lastRe.isNone) = true then ((c, rg) :: cs, L, o1, End.noRe) else (let go := fun w o => let e := runLine N last nl 0 cs w o; ((c, r') :: e.1, e.2)
        if yes = c.neg then (match c.act with
          | .block m => let e := runLine N last nl m cs L o1; ((c, r') :: e.1, e.2)
          | _ => go L o1) else match c.act with
        | .block _ => go L o1
        | .d => ((c, r') :: cs, L, o1, .d)
        | .q => ((c, r') :: cs, L, o1, .q)
        | .p => go L (o1.add L nl)
        | .eq => go L (o1.add (digits N) true)
        | .h => go L { o1 with hold := L }
        | .hMore => if tooLong ≤ (o1.hold ++ 10 :: L).length then ((c, r') :: cs, L, o1, .long) else go L { o1 with hold := o1.hold ++ 10 :: L }
        | .g => go o1.hold o1
        | .gMore => if tooLong ≤ (L ++ 10 :: o1.hold).length then ((c, r') :: cs, L, o1, .long) else go (L ++ 10 :: o1.hold) o1
        | .x => go o1.hold { o1 with hold := L }
        | .next => ((c, r') :: cs, L, o1, .next false cs.length)
        | .nextMore => ((c, r') :: cs, L, o1, .next true cs.length)
        | .y m => go (L.map (translate m)) o1
        | .firstDel => if 10 ∈ L then ((c, r') :: cs, (L.dropWhile (· ≠ 10)).drop 1, o1, .again) else ((c, r') :: cs, L, o1, .d)
        | .colon _ => go L o1
        | .br test nm => if test && !o1.subbed then go L o1 else ((c, r') :: cs, L, (if test then o1.fresh else o1), .jump nm)
        | .list => go L (o1.add (listing 0 L) true)
        | .first => go L (o1.add (L.takeWhile (· ≠ 10)) (decide (10 ∈ L) || nl))
        | .app tx => if tooLong ≤ (o1.waiting ++ tx ++ [10]).length then ((c, r') :: cs, L, o1, .long) else go L { o1 with waiting := o1.waiting ++ tx ++ [10] }
        | .ins tx => go L (o1.add tx true)
        | .chg tx => ((c, r') :: cs, L, if c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false then o1 else o1.add tx true, .d)
        | .s s => match (if s.same then o1.lastRe else some s.pat) with
          | none => ((c, r') :: cs, L, o1, .noRe)
          | some p =>
            if s.same && !s.new.all (New.known p) then ((c, r') :: cs, L, o1, .noRe) else
            let s := { s with pat := p }
            if tooLong ≤ (s.apply L).1.length then ((c, r') :: cs, L, o1, .long) else
            go (s.apply L).1 (let o := { o1 with subbed := o1.subbed || (s.apply L).2, lastRe := some s.pat }; if (s.apply L).2 && s.show' then o.add (s.apply L).1 nl else o)) := by subst hr'; subst hy; subst ho1; rfl
    rw [rl]
    rw [← ho1] at cl
    obtain ⟨e_o, e_w, e_s, e_h, e_a⟩ : o1.o = o.o ∧ o1.owed = o.owed ∧ o1.subbed = o.subbed ∧ o1.hold = o.hold ∧ o1.waiting = o.waiting := by rw [ho1]; exact look_fields o _
    rw [← e_o, ← e_w, ← e_s]
    rw [← e_h] at hh' hhl
    rw [← e_a] at ha hal
    have hr0 : r' = (c.chosen L N last rg o1.lastRe).2 := by rw [ho1]; exact hr'
    clear hr' hy
    clear e_o e_w e_s e_h e_a ho1 hlp rl
    clear o
    revert hal
    revert ha
    revert hhl
    revert hh'
    revert cl
    revert o1
    intro o hr0 cl hh' hhl ha hal
    -- the numbers of the row
    have c5' := c5
    obtain ⟨p, _, a, q, d, m', k1, _, _, _, _, _, k8⟩ := c5'
    cases k1
    have lm : m'.length = 7 := by simp at h2; omega
    have j1 : ∀ k : UInt64, k.toNat ≤ 12 → (j + k).toNat = t1.length + k.toNat := fun k hk => by rw [add_nat _ _ (by omega), hj]
    have g4 : bget y.t (j + 4) = oneIf c.neg := bget_at (t1 ++ [q', a, q, d]) _ (m' ++ l2) (by rw [c4]; simp) (by rw [j1 4 (by decide)]; simp)
    -- the next commands
    have row1 : Rows x ps [(c, r')] (q' :: a :: q :: d :: oneIf c.neg :: m') := ⟨_, [], (by simp), by simp [lm], c5, rfl⟩
    have next := fun (e : UInt64) (b s r : Buf) (L : List UInt8) (o : Out) (hd : Dbl b ps) (h6' : b.length = y.b.length) hs hL ht (hb : Buf) (he : UInt64) (hh' : Text hb 0 he o.hold) (hhl : o.hold.length < 2 ^ 38) (aq : Buf) (an : UInt64) (ha : Text aq 0 an o.waiting) (hal : o.waiting.length < 2 ^ 38) (lp : UInt64) (hlp : LastIs ps lp o.lastRe) => ih cs hK n (j + 12) e (cs1 ++ [(c, r')]) (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) l2 b s r L o (Rows.append _ _ hr1 row1) h4 (by rw [j1 12 (by decide)]; simp [lm]) (by simp [lm]; omega) (by simpa using hn) hd (by omega) hs hL ht hb he hh' hhl aq an ha hal lp hlp
    have tt : (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) ++ l2 = y.t := by rw [c4]; simp
    rw [tt] at next
    have wrap : ∀ {y' : State} {b' : Buf} {res}, b'.length = y.b.length → LineIs x ps b'.length (cs1 ++ [(c, r')]) (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) l2 y' res → LineIs x ps b.length cs1 t1 (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2) y' ((c, r') :: res.1, res.2) := by
      intro y' b' res e0 ⟨e1, e2, ⟨t', e3, e4, e5⟩, e6, e7, e8, e9, e10, e11⟩
      have e11' : ∀ name, res.2.2.2 = End.jump name → y'.jr.toNat = 12 * labelAt (cs1 ++ (c, r') :: res.1) name := fun nm h => by
        have := e11 nm h; simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using this
      have e10' : ∀ more rest, res.2.2.2 = End.next more rest → y'.jr.toNat + 12 * rest = t1.length + (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2).length := fun mo re h => by
        have := e10 mo re h; simp only [List.length_append, List.length_cons, lm] at this ⊢; omega
      exact ⟨e1, by omega, ⟨_ ++ t', by rw [e3, List.append_assoc], ⟨_, t', rfl, by simp [lm], c5, e4⟩, by simp [e5]⟩, e6, e7, e8, e9, e10', e11'⟩
    have k9 : (oneIf yes == oneIf c.neg) = decide (yes = c.neg) := by cases yes <;> cases c.neg <;> rfl
    simp only [c3, g4, k9, decide_eq_true_eq]
    have g5 : ∀ k rest, m' = k :: rest → bget y.t (j + 5) = k := fun k rest hk => bget_at (t1 ++ [q', a, q, d, oneIf c.neg]) _ (rest ++ l2) (by rw [c4, hk]; simp) (by rw [j1 5 (by decide)]; simp)
    obtain ⟨code, rest, m'e, rl6, rc⟩ := k8.letter
    have g55 := g5 _ _ m'e
    by_cases no : ((c.looked rg).any Addr.isSame && o.lastRe.isNone) = true
    · unfold LastAfter at cl
      rw [if_pos no] at cl
      rw [if_pos no]
      have rr : r' = rg := by
        have no' := no
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at no'
        rw [hr0, no'.2]; exact chosen_noRe c rg L N last no'.1
      rw [cl]
      simp only [beq_self_eq_true, if_true]
      rw [rr] at c5
      exact ⟨c1, c2, ⟨_, c4, ⟨_, l2, rfl, by simp [lm], c5, h4⟩, by simp [lm]⟩, rfl, rfl, rfl, fun _ h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    unfold LastAfter at cl
    rw [if_neg no] at cl
    rw [if_neg no]
    have nf : y.lp ≠ 4611686018427387905 := by
      cases q : o.lastRe with
      | none => rw [q] at cl; have cl : y.lp = 4611686018427387904 := cl; rw [cl]; decide
      | some P =>
        rw [q] at cl
        obtain ⟨H, _, _, hpp⟩ := c1
        have := (Pats.len hpp (List.mem_append_left _ cl)).2
        intro w; rw [w] at this; simp at this; omega
    rw [if_neg (show ¬ (y.lp == 4611686018427387905) = true by simpa using nf)]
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
          have IH := ih (cs.drop m) (by simp; omega) n (j + 12 + s0) e (cs1 ++ [(c, r')] ++ cs.take m) (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m') ++ l2.take (12 * m)) (l2.drop (12 * m)) y.b s r L o (Rows.append _ _ (Rows.append _ _ hr1 row1) s1) s2
            (by rw [jn, List.length_append, tl1, s3]) (by rw [List.append_assoc, List.take_append_drop, List.length_append]; simp [lm]; omega) (by simp at hn ⊢; omega) c1 (by omega) hs hL ht hb he hh' hhl aq an ha hal y.lp cl
          have back : t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m') ++ l2.take (12 * m) ++ l2.drop (12 * m) = y.t := by rw [← tt, List.append_assoc, List.take_append_drop]
          rw [back] at IH
          obtain ⟨e1, e2, ⟨t', e3, e4, e5⟩, e6, e7, e8, e9, e10, e11⟩ := IH
          refine ⟨e1, by omega, ⟨(q' :: a :: q :: d :: oneIf c.neg :: m') ++ (l2.take (12 * m) ++ t'), by rw [e3]; simp, ⟨_, _, rfl, by simp [lm], c5, Rows.append _ _ s1 e4⟩, by simp only [List.cons_append, List.length_cons, List.length_append]; omega⟩, e6, e7, e8, e9, fun mo re h => by
            have := e10 mo re h; simp only [List.length_append, List.length_cons, lm] at this ⊢; omega, fun nm h => by
            have := e11 nm h; simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using this⟩
        · have : cs.take m = cs := List.take_of_length_le (by omega)
          have d0 : cs.drop m = [] := List.drop_of_length_le (by omega)
          rw [this, d0]
          have l2l := Rows.length _ h4
          have big : ¬ j + 12 + s0 < bsize y.t := by
            rw [lt64, jn, size_at _ (by rw [← tt]; simp [lm]; omega), ← tt]; simp [lm, l2l]; omega
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp only [List.length_cons] at hn; omega)
          rw [commands, if_neg big]
          exact ⟨c1, c2, ⟨_, c4, ⟨_, l2, rfl, by simp [lm], c5, by simpa [runLine] using h4⟩, by simp⟩, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      | _ =>
        have ne : code ≠ 123 := fun q => by obtain ⟨_, w⟩ := rc.1 q; rw [hact] at w; cases w
        simp only [beq_eq_false_iff_ne.2 ne, Bool.false_eq_true, if_false, UInt64.add_zero]
        exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
    rw [if_neg skip, if_neg skip]
    have mine : ∃ t', y.t = t1 ++ t' ∧ Rows x ps ((c, r') :: cs) t' ∧ t'.length = (p' :: a :: q :: d :: oneIf c.neg :: m' ++ l2).length := ⟨_, c4, ⟨_, l2, rfl, by simp [lm], c5, h4⟩, by simp⟩
    generalize hact : c.act = act at k8 ⊢
    cases act with
    | block m =>
      obtain ⟨s0, z1, _⟩ := k8
      rw [g5 _ _ z1, if_pos (by decide)]
      exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
    | d => have k8 : m' = _ := k8; rw [g5 _ _ k8, if_neg (by decide), if_pos (by decide)]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | q => have k8 : m' = _ := k8; rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | p =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), line_eq x hs (by omega), owed_eq o L nl]
      exact wrap rfl (next e y.b s r L (o.add L nl) c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
    | eq =>
      have k8 : m' = _ := k8
      have : put (dec 20 x h (if oneIf o.owed == 1 then put o.o 10 else o.o)) 10 = (o.add (digits N) true).o := by
        rw [dec20, hh]; obtain ⟨o, w⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), this]
      exact wrap rfl (next e y.b s r L (o.add (digits N) true) c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
    | h =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : e.toNat = L.length := by have := hs.le; simpa using this.1.symm
      have cp := carry_eq hs L.length 1099511627776 0 e 0 hb [] (by simpa using el) (by omega) (by omega) hh'.none (by simp; omega) e (by simpa using el)
      simp only [List.nil_append, UInt64.toNat_zero, List.drop_zero, List.take_length] at cp
      exact wrap rfl (next e y.b s r L { o with hold := L } c1 rfl hs hL ht _ _ cp hL aq an ha hal _ cl)
    | g =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have el : he.toNat = o.hold.length := by have := hh'.le; simpa using this.1.symm
      have cp := carry_eq hh' o.hold.length 1099511627776 0 he 0 s [] (by simpa using el) (by omega) (by omega) hs.none (by simp; omega) he (by simpa using el)
      simp only [List.nil_append, UInt64.toNat_zero, List.drop_zero, List.take_length] at cp
      exact wrap rfl (next he y.b _ r o.hold o c1 rfl cp hhl ht hb he hh' hhl aq an ha hal _ cl)
    | x =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      exact wrap rfl (next he y.b hb r o.hold { o with hold := L } c1 rfl hh' hhl ht s e hs hL aq an ha hal _ cl)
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
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [if_neg (by rw [decide_eq_true (len.2 big)]; decide), if_neg big]
        have small : (o.hold ++ 10 :: L).length < 2 ^ 38 := Nat.lt_of_not_le big
        have wr := write_eq hh' 10 10 rfl (by omega) (he + 1) (by simpa using a1)
        have cp := carry_eq hs L.length 1099511627776 0 e (he + 1) _ (o.hold ++ [10]) (by simpa using el) (by omega) (by omega) wr (by simp; omega) (he + 1 + e) (by simpa using f1)
        simp only [UInt64.toNat_zero, List.drop_zero, List.take_length, List.append_assoc, List.singleton_append] at cp
        exact wrap rfl (next e y.b s r L { o with hold := o.hold ++ 10 :: L } c1 rfl hs hL ht _ _ cp small aq an ha hal _ cl)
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
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [if_neg (by rw [decide_eq_true (len.2 big)]; decide), if_neg big]
        have small : (L ++ 10 :: o.hold).length < 2 ^ 38 := Nat.lt_of_not_le big
        have wr := write_eq hs 10 10 rfl (by omega) (e + 1) (by simpa using a1)
        have cp := carry_eq hh' o.hold.length 1099511627776 0 he (e + 1) _ (L ++ [10]) (by simpa using eh) (by omega) (by omega) wr (by simp; omega) (e + 1 + he) (by simpa using f1)
        simp only [UInt64.toNat_zero, List.drop_zero, List.take_length, List.append_assoc, List.singleton_append] at cp
        exact wrap rfl (next (e + 1 + he) y.b _ r (L ++ 10 :: o.hold) o c1 rfl cp small ht hb he hh' hhl aq an ha hal _ cl)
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
      exact wrap rfl (next e y.b s r L (o.add (L.takeWhile (· ≠ 10)) (decide (10 ∈ L) || nl)) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal _ cl)
    | next =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      refine ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun mo re h => ?_, fun _ h => (by cases h)⟩
      cases h
      have := Rows.length _ h4
      show (j + 12).toNat + 12 * cs.length = _
      rw [j1 12 (by decide)]; simp only [List.length_append, List.length_cons, lm, this, show (12 : UInt64).toNat = 12 from rfl]; omega
    | nextMore =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      refine ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun mo re h => ?_, fun _ h => (by cases h)⟩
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
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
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
      exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨cp, by simp only [rest, List.length_drop]; omega, hs.none, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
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
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · have small : (o.waiting ++ tx ++ [10]).length < 2 ^ 38 := Nat.lt_of_not_le big
        rw [if_neg (by rw [decide_eq_true (len.1 (Nat.lt_of_not_le big))]; decide), if_neg big]
        have wr := write_eq ti 10 10 rfl (by simp at small ⊢; omega) (w.w + 1) w1
        exact wrap rfl (next e y.b s r L { o with waiting := o.waiting ++ tx ++ [10] } c1 rfl hs hL ht hb he (by exact hh') hhl _ _ wr small _ cl)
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
      exact wrap rfl (next e y.b s r L (o.add tx true) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal _ cl)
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
              | same => exact .inr (.inr w2.1)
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
          | same => obtain ⟨w5, _⟩ := w5; subst w5; rfl
      have cnd2 : (q != 0 && oneIf c.neg == 0 && decide (3 < q') && decide (q' < 8) && !(q == 2 && oneIf last == 1)) = decide (c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false) := by
        rw [cnd, two, oneIf_iff, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
      dsimp only
      rw [g6.1, g6.2.1, g6.2.2.1, g6.2.2.2, cnd2]
      by_cases quiet_ : c.b.isSome ∧ c.neg = false ∧ r' = .inside ∧ (c.b.any Addr.isLast && last) = false
      · rw [if_pos (decide_eq_true quiet_), if_pos quiet_]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [if_neg (by simpa only [decide_eq_true_eq] using quiet_), if_neg quiet_]
        have : put (textOut (len' x) x ts te (if oneIf o.owed == 1 then put o.o 10 else o.o)) 10 = (o.add tx true).o := by
          rw [textOut_eq x te tx (len' x) ts _ t1x (by unfold len'; exact t2x)]
          obtain ⟨o, w, hd⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
        rw [this]; exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ _ => ⟨hs, hL, ht, hh', hhl, ha, hal, cl⟩, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | list =>
      have k8 : m' = _ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have : listed 1099511627776 x s 0 e 0 (if (oneIf o.owed == 1) = true then put o.o 10 else o.o) = (o.add (listing 0 L) true).o := by
        obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
        rw [← hN, listed_eq x hs L N 0 0 _ (by simp) (by simp) (by omega) (by decide)]
        obtain ⟨o, w, hd⟩ := o; cases w <;> simp [oneIf, Out.add, Out.close, put]
      rw [this]
      exact wrap rfl (next e y.b s r L (o.add (listing 0 L) true) c1 rfl hs hL ht hb he (by exact hh') hhl aq an ha hal _ cl)
    | colon nm =>
      obtain ⟨ls, le, k8, _⟩ := k8
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
    | br test nm =>
      obtain ⟨ls, le, k8, n1, n2⟩ := k8
      have g : bget y.t (j + 6) = ls ∧ bget y.t (j + 7) = le := by
        rw [c4, k8]
        exact ⟨bget_at (t1 ++ [q', a, q, d, oneIf c.neg, if test then 116 else 98]) _ ([le, 0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 6 (by decide)]; simp),
          bget_at (t1 ++ [q', a, q, d, oneIf c.neg, if test then 116 else 98, ls]) _ ([0, 0, 0, 0] ++ l2) (by simp) (by rw [j1 7 (by decide)]; simp)⟩
      have full : Rows x ps (cs1 ++ (c, r') :: cs) y.t := by
        have := Rows.append _ _ (Rows.append _ _ hr1 row1) h4
        rw [tt, List.append_assoc, List.singleton_append] at this
        exact this
      have tlen : y.t.length < 2 ^ 59 := by rw [← tt]; simp [lm] at hl ⊢; omega
      have found : (bget y.t (j + 6) < bget y.t (j + 7)) = (nm ≠ []) := by
        rw [g.1, g.2]
        cases nm with
        | nil => have n1 : ls = le := n1; rw [n1]; simp [lt64]
        | cons u v => exact propext ⟨fun _ h => (by cases h), fun _ => n1.1⟩
      have to : ((if bget y.t (j + 6) < bget y.t (j + 7) then findLabel 1152921504606846976 x y.t 0 (bget y.t (j + 6)) (bget y.t (j + 7)) else bsize y.t).toNat) = 12 * labelAt (cs1 ++ (c, r') :: cs) nm := by
        have fl : 0 + (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m') ++ l2).length < 2 ^ 59 := by rw [tt]; omega
        have rl := Rows.length _ full
        by_cases z : nm = []
        · rw [if_neg (by rw [found]; exact fun h => h z), size_at _ (show y.t.length < 2 ^ 60 by omega), labelAt, if_pos z, rl]
        · rw [if_pos (by rw [found]; exact z), g.1, g.2, labelAt, if_neg z]
          have cl : (cs1 ++ (c, r') :: cs).length < 1152921504606846976 := by omega
          have := findLabel_eq (ps := ps) n1 hx n2 (cs1 ++ (c, r') :: cs) 1152921504606846976 0 [] y.t full rfl (by simpa using tlen) cl
          simpa using this
      have jumped : ∀ (sf2 : UInt64), sf2 = oneIf (if test then o.fresh else o).subbed →
          LineIs x ps y.b.length (cs1 ++ [(c, r')]) (t1 ++ (q' :: a :: q :: d :: oneIf c.neg :: m')) l2
            { b := y.b, t := y.t, s := s, r := r, k := hb, e := e, he := he, w := oneIf o.owed, c := 7, o := o.o, aq := aq, an := an,
              jr := if bget y.t (j + 6) < bget y.t (j + 7) then findLabel 1152921504606846976 x y.t 0 (bget y.t (j + 6)) (bget y.t (j + 7)) else bsize y.t, sf := sf2, lp := y.lp }
            (cs, L, (if test then o.fresh else o), .jump nm) := by
        intro sf2 hsf
        have same : (if test then o.fresh else o).o = o.o ∧ (if test then o.fresh else o).owed = o.owed ∧ (if test then o.fresh else o).hold = o.hold ∧ (if test then o.fresh else o).waiting = o.waiting := by
          cases test <;> exact ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨c1, rfl, ⟨l2, tt.symm, h4, rfl⟩, same.1.symm, ?_, rfl, fun _ _ => ⟨hs, hL, ht, by rw [same.2.2.1]; exact hh', by rw [same.2.2.1]; exact hhl, by rw [same.2.2.2]; exact ha, by rw [same.2.2.2]; exact hal, by rw [show (if test then o.fresh else o).lastRe = o.lastRe by cases test <;> rfl]; exact cl⟩, fun _ _ h => (by cases h), fun name h => ?_⟩
        · show (_, _) = (_, _)
          rw [same.2.1, hsf]
        · cases h
          simpa only [List.append_assoc, List.singleton_append] using to
      have sub : (oneIf o.subbed == 1) = o.subbed := oneIf_iff _
      rw [g5 _ _ k8]
      cases test with
      | false =>
        simp only [Bool.false_eq_true, if_false, Bool.false_and] at jumped ⊢
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by rfl)]
        exact wrap rfl (jumped (oneIf o.subbed) rfl)
      | true =>
        simp only [if_true, Bool.true_and] at jumped ⊢
        cases q : o.subbed with
        | true =>
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by simp [q, oneIf])]
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          exact wrap rfl (jumped 0 rfl)
        | false =>
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by simp [q, oneIf]), if_pos (by decide)]
          simp only [Bool.not_false, if_true]
          rw [← q]
          exact wrap rfl (next e y.b s r L o c1 rfl hs hL ht hb he hh' hhl aq an ha hal _ cl)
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
      exact wrap rfl (next e y.b _ r (L.map (translate m)) o c1 rfl ts (by simpa using hL) ht hb he (by exact hh') hhl aq an ha hal _ cl)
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
      rw [g5 _ _ k8, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by rw [show ((115 : UInt64) == 98) = false from rfl, show ((115 : UInt64) == 116) = false from rfl]; simp), if_neg (by decide), n1, n2, n3, n4, n5, n6]
      dsimp only
      cases hm : (if S.same then o.lastRe else some S.pat) with
      | none =>
        have sm : S.same = true := by cases q : S.same <;> simp [q] at hm ⊢
        have on : o.lastRe = none := by simpa [sm] using hm
        have ze : z = 4611686018427387904 := by rw [if_pos sm] at z1; exact z1
        have le : y.lp = 4611686018427387904 := by rw [on] at cl; exact cl
        rw [ze, le]
        simp only [beq_self_eq_true, if_true]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      | some p =>
      obtain ⟨zz, ez, zm⟩ : ∃ zz, (if (z == 4611686018427387904) = true then y.lp else z) = zz ∧ (zz, p) ∈ ps := by
        cases q : S.same
        · rw [q] at z1 hm
          have z1 : (z, S.pat) ∈ ps := z1
          have hm : S.pat = p := by simpa using hm
          exact ⟨z, by rw [if_neg (by simpa using notE c1 (by omega) z1)], hm ▸ z1⟩
        · rw [q] at z1 hm
          have z1 : z = 4611686018427387904 := z1
          have hm : o.lastRe = some p := hm
          rw [hm] at cl
          exact ⟨y.lp, by rw [z1]; rfl, cl⟩
      have ne := notE c1 (by omega) zm
      rw [ez, if_neg (show ¬ (zz == 4611686018427387904) = true by simpa using ne)]
      have gr : groupsThere (len' x) x zz i e2 y.b = oneIf (S.new.all (New.known p)) := by
        obtain ⟨G, hG, _, st, _⟩ := Dbl.stands c1 zm
        exact there_eq (P := p) hG st S.new (len' x) i z2 (by omega) (by unfold len'; omega)
      have zs : (z == 4611686018427387904) = S.same := by
        cases q : S.same
        · rw [q] at z1
          have z1 : (z, S.pat) ∈ ps := z1
          exact beq_eq_false_iff_ne.2 (notE c1 (by omega) z1)
        · rw [q] at z1
          have z1 : z = 4611686018427387904 := z1
          rw [z1]; rfl
      rw [zs, gr]
      have gc : (S.same && oneIf (S.new.all (New.known p)) == 0) = (S.same && !S.new.all (New.known p)) := by
        cases S.new.all (New.known p) <;> rfl
      rw [gc]
      by_cases g : (S.same && !S.new.all (New.known p)) = true
      · simp only [if_pos g]
        exact ⟨c1, c2, mine, rfl, rfl, rfl, fun _ h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      simp only [if_neg g]
      obtain ⟨S', hS⟩ : ∃ S' : Subst, S' = { S with pat := p } := ⟨_, rfl⟩
      rw [← hS, show S.all = S'.all by rw [hS], show S.show' = S'.show' by rw [hS]]
      replace z5 : k.toNat = S'.nth := by rw [hS]; exact z5
      replace z2 : NewIs x e2 i S'.new := by rw [hS]; exact z2
      have zzm : (zz, S'.pat) ∈ ps := by rw [hS]; exact zm
      obtain ⟨d1, d2, d3, d4⟩ := apply_eq (r := r) S' k z5 zzm hs hL z3 z4 z2 c1 (by omega) ht
      generalize change 1099511627776 x zz i e2 (oneIf S'.all) e 0 0 k 0 0 y.b s r = D at d1 d2 d3 d4 ⊢
      rw [List.nil_append] at d3
      simp only [Bool.false_or] at d4
      have len : D.e < 274877906944 ↔ ¬ tooLong ≤ (S'.apply L).1.length := by
        rw [lt64, show (274877906944 : UInt64).toNat = 2 ^ 38 from rfl, show tooLong = 2 ^ 38 from rfl]
        rcases d3 with d3 | d3
        · have := d3.le; simp only [UInt64.toNat_zero, Nat.zero_add] at this; omega
        · omega
      by_cases big : tooLong ≤ (S'.apply L).1.length
      · have : (!decide (D.e < 274877906944)) = true := by rw [decide_eq_false (fun h => len.1 h big)]; rfl
        simp only [this, if_true, if_pos big]
        exact ⟨d1, by show D.b.length = _; omega, mine, rfl, rfl, rfl, fun h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · have : (!decide (D.e < 274877906944)) = false := by rw [decide_eq_true (len.2 big)]; rfl
        simp only [this, Bool.false_eq_true, if_false, if_neg big, d4, oneIf_iff]
        have small : (S'.apply L).1.length < 2 ^ 38 := Nat.lt_of_not_le big
        have d3 := d3.resolve_right (by omega)
        have mk : (if (S'.apply L).2 = true then (1 : UInt64) else oneIf o.subbed) = oneIf (o.subbed || (S'.apply L).2) := by
          cases (S'.apply L).2 <;> cases o.subbed <;> rfl
        simp only [mk]
        obtain ⟨o2, ho2⟩ : ∃ o2 : Out, o2 = { o with subbed := o.subbed || (S'.apply L).2, lastRe := some p } := ⟨_, rfl⟩
        have zl : LastIs ps zz o2.lastRe := by rw [ho2]; exact zm
        have e1 : oneIf o.owed = oneIf o2.owed := by rw [ho2]
        have e2 : o.o = o2.o := by rw [ho2]
        have e3 : oneIf (o.subbed || (S'.apply L).2) = oneIf o2.subbed := by rw [ho2]
        have h1' : Text hb 0 he o2.hold := by rw [ho2]; exact hh'
        have h2' : o2.hold.length < 2 ^ 38 := by rw [ho2]; exact hhl
        have h3' : Text aq 0 an o2.waiting := by rw [ho2]; exact ha
        have h4' : o2.waiting.length < 2 ^ 38 := by rw [ho2]; exact hal
        rw [← ho2, e1, e2, e3]
        cases both : (S'.apply L).2 && S'.show'
        · simp only [Bool.false_eq_true, if_false]; exact wrap d2 (next D.e D.b D.r s _ o2 d1 d2 d3 small hs.none hb he h1' h2' aq an h3' h4' _ zl)
        · simp only [if_true]; rw [line_eq x d3 (by omega), owed_eq o2 _ nl]; exact wrap d2 (next D.e D.b D.r s (S'.apply L).1 (o2.add (S'.apply L).1 nl) d1 d2 d3 small hs.none hb he h1' h2' aq an h3' h4' _ zl)
theorem commands_eq {x ps N} {h : UInt64} (hh : h.toNat = N) (hx : x.length < 2 ^ 32) (last nl : Bool) (cs : List (Cmd × Range)) : ∀ (n : Nat) (j e : UInt64) (cs1 : List (Cmd × Range)) (t1 t2 : List UInt64) (b s r : Buf) (L : List UInt8) (o : Out), Rows x ps cs1 t1 → Rows x ps cs t2 → j.toNat = t1.length → (t1 ++ t2).length < 2 ^ 59 → cs.length < n → Dbl b ps → b.length ≤ 131072 →
    Text s 0 e L → L.length < 2 ^ 38 → Text r 0 0 [] → ∀ (hb : Buf) (he : UInt64), Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → ∀ (aq : Buf) (an : UInt64), Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 → ∀ (lp : UInt64), LastIs ps lp o.lastRe →
    LineIs x ps b.length cs1 t1 t2 (commands n x j h (oneIf last) (oneIf nl) e he (oneIf o.owed) b (t1 ++ t2) s r hb o.o aq an (oneIf o.subbed) lp) (runLine N last nl 0 cs L o) :=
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
theorem go_eq {x ps} (hx' : x.length < 2 ^ 32) (quiet ended' : Bool) (n : Nat) : ∀ (l : List UInt8) (fs : List (List UInt8)) (i e f h : UInt64) (N : Nat) (cs : List (Cmd × Range)) (b t s r : Buf) (o : Out) (hb : Buf) (he : UInt64) (aq : Buf) (an rj md sp lt lf dc : UInt64) (w0 : List UInt8) (skip : Nat) (lp : UInt64), LastIs ps lp o.lastRe →
    Seg x i e l → Seg x f (len x) (enc fs) → (∀ g gs, fs = g :: gs → g ≠ []) → l.length + (enc fs).length + 2 * dc.toNat + (if md = 2 then 1 else 0) < n →
    (∀ w ∈ lines l ++ fs.flatMap lines, w.length < 2 ^ 38) →
    (l ++ fs.flatten ≠ [] → ended' = decide ((l ++ fs.flatten).getLast? = some 10)) → h.toNat = N → N + l.length + (enc fs).length + dc.toNat + (if md = 2 then 1 else 0) < 2 ^ 40 → Rows x ps cs t → t.length < 2 ^ 50 → Dbl b ps → b.length ≤ 131072 →
    Text r 0 0 [] → Text hb 0 he o.hold → o.hold.length < 2 ^ 38 → Text aq 0 an o.waiting → o.waiting.length < 2 ^ 38 →
    rj.toNat = 12 * skip → skip ≤ cs.length → (md = 0 → Text s 0 0 []) → (md ≠ 0 → Text s 0 sp w0 ∧ w0.length < 2 ^ 38) →
    (md = 0 → lines l ++ fs.flatMap lines = [] → go n x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp = o.o ++ [0]) ∧
    ∀ pw ws, Starts md w0 (lines l ++ fs.flatMap lines) pw ws → (md = 2 → lt = oneIf ws.isEmpty ∧ lf = oneIf (!ws.isEmpty || ended')) →
      go n x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp = Answer quiet ended' dc.toNat skip cs N pw ws o := by
  induction n with
  | zero => intro l fs i e f h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip _ _ _ h; omega
  | succ n ih =>
    intro l fs i e f h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip lp hlp hl hf hne hn hsmall hend hh hN hr ht hp h6 hrr hbh hhl haq hal hrj hsk hm0 hm1
    by_cases q : l = [] ∧ md ≠ 2
    · -- the next file
      obtain ⟨q, q2⟩ := q
      subst q
      have c2 : ¬ (md == 2 || decide (i < e)) = true := by simp [q2, hl.nil]
      cases fs with
      | nil =>
        have g : go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp = o.o ++ [0] := by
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
        have step : go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp = go n x (oneIf quiet) (f + 4) (f + 4 + size x f) (nextFile (len' x) x (f + 4 + size x f)) h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp := by
          rw [go, if_neg c2, if_pos h3]
        have := ih g (filled gs) (f + 4) _ _ h N cs b t s r o hb he aq an rj md sp lt lf dc w0 skip lp hlp h1 (nextFile_eq gs _ _ h2 cnt) r4 (by simp at hn ⊢; omega) (by rw [r1]; simpa [lines_nil] using hsmall) (by rw [r2]; simpa using hend) hh (by simp at hN ⊢; omega) hr ht hp h6 hrr hbh hhl haq hal hrj hsk hm0 hm1
        rw [r1, ← step] at this
        simpa [lines_nil] using this
    -- a cycle
    have line : ∀ pw ws, Starts md w0 (lines l ++ fs.flatMap lines) pw ws → (md = 2 → lt = oneIf ws.isEmpty ∧ lf = oneIf (!ws.isEmpty || ended')) →
        go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp = Answer quiet ended' dc.toNat skip cs N pw ws o := by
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
          go (n + 1) x (oneIf quiet) i e f h he (oneIf o.owed) b t s r hb o.o aq an rj md sp lt lf dc (oneIf o.subbed) lp =
            (if (!decide (le < 274877906944)) = true then put o.o 4 else
              let y := commands 1125899906842624 x rj h (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) le he (oneIf o.owed) b t s2 r hb o.o aq an (oneIf o.subbed) lp
              let c := y.c
              let w1 := y.w
              let e1 := y.e
              let s1 := y.s
              let he1 := y.he
              if c == 3 then put y.o 4 else
              if c == 8 then put y.o 1 else
              let more : UInt64 := if (c == 4 || c == 5) && oneIf ws.isEmpty == 0 then 1 else 0
              let p : UInt64 := if oneIf quiet == 0 && (c == 0 || c == 2 || c == 4) then 1 else 0
              let o := if p == 1 then line x s1 e1 (oneIf (!ws.isEmpty || ended')) w1 y.o else y.o
              let w := if p == 1 then 1 - oneIf (!ws.isEmpty || ended') else w1
              let an1 : UInt64 := y.an
              let aq1 := y.aq
              let fl : UInt64 := if an1 != 0 && c != 6 && c != 7 then 1 else 0
              let o := if fl == 1 then shown 1099511627776 x aq1 0 an1 (if w == 1 then put o 10 else o) else o
              let w := if fl == 1 then 0 else w
              if c == 2 then put (if w == 1 then put o 10 else o) 0 else
              if (c == 4 || c == 5) && more == 0 then put o 0 else
              if c == 6 || c == 7 then
                if dc == 0 then put o 4 else go n x (oneIf quiet) i1 e f h he1 w y.b y.t s1 y.r y.k o aq1 an1 (if c == 7 then y.jr else 0) 2 e1 (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) (dc - 1) y.sf y.lp
              else
              let md1 : UInt64 := if c == 5 then 1 else 0
              let rj1 : UInt64 := if more == 1 then y.jr else 0
              go n x (oneIf quiet) i1 e f (h + 1) he1 w y.b y.t s1 y.r y.k o aq1 0 rj1 md1 e1 0 0 dc 0 y.lp) ∧
          (pw.length < 2 ^ 38 → Text s2 0 le pw) := by
        by_cases m2 : md = 2
        · obtain ⟨l1, l2⟩ := h2 m2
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
      have cm := commands_eq (x := x) hh hx' (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') (cs.drop skip) NN rj le (cs.take skip) (t.take (12 * skip)) (t.drop (12 * skip)) b s2 r pw o s1' s2'
        (by rw [s3', hrj]) (by rw [List.take_append_drop]; omega) (by simp; omega) hp h6 ld small hrr hb he hbh hhl aq an haq hal lp hlp
      rw [List.take_append_drop] at cm
      have rr : runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') skip cs pw o =
          (cs.take skip ++ (runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o).1,
           (runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o).2) := runLine_skip _ _ _ _ _ _ _
      rw [run]
      simp only []
      rw [rr]
      generalize commands NN x rj h (oneIf (lines l' ++ fs.flatMap lines).isEmpty) (oneIf (!(lines l' ++ fs.flatMap lines).isEmpty || ended')) le he (oneIf o.owed) b t s2 r hb o.o aq an (oneIf o.subbed) lp = y at cm ⊢
      generalize runLine N (lines l' ++ fs.flatMap lines).isEmpty (!(lines l' ++ fs.flatMap lines).isEmpty || ended') 0 (cs.drop skip) pw o = R at cm ⊢
      obtain ⟨cs', w, o', E⟩ := R
      obtain ⟨c1, c2, ⟨t', c3, c4, c5⟩, c6, c7', c8, c9, c10, c11⟩ := cm
      obtain ⟨c7, c7s⟩ := Prod.mk.inj c7'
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
      by_cases nr : E = .noRe
      · subst nr; simp [put, End.code]
      obtain ⟨T, hw38, R1, H1, H2, Q1, Q2, LP⟩ := c9 (by rw [c8]; cases E with
        | long => exact absurd rfl lg
        | next m _ => cases m <;> simp [End.code]
        | jump _ => simp [End.code]
        | noRe => exact absurd rfl nr
        | _ => simp [End.code]) (by rw [c8]; cases E with
        | noRe => exact absurd rfl nr
        | next m _ => cases m <;> simp [End.code]
        | jump _ => simp [End.code]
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
      have LPf : LastIs ps y.lp O.flush.fresh.lastRe := by
        have : O.flush.fresh.lastRe = o'.lastRe := by
          show O.flush.lastRe = o'.lastRe
          rw [show O.flush.lastRe = O.lastRe by unfold Out.flush; split <;> rfl, hO]; cases quiet <;> rfl
        rw [this]; exact LP
      have LPg : LastIs ps y.lp o'.flush.fresh.lastRe := by
        rw [show o'.flush.fresh.lastRe = o'.lastRe by show o'.flush.lastRe = _; unfold Out.flush; split <;> rfl]; exact LP
      -- the next cycle, when a line is read for it
      have next : ∀ (O' : Out) (an' md' sp' rj' : UInt64) (w1 : List UInt8) (sk : Nat), Text y.aq 0 an' O'.waiting → O'.waiting.length < 2 ^ 38 → O'.hold = o'.hold → O'.subbed = false → LastIs ps y.lp O'.lastRe →
          rj'.toNat = 12 * sk → sk ≤ cs.length → md' ≠ 2 → (md' = 0 → Text y.s 0 0 []) → (md' ≠ 0 → Text y.s 0 sp' w1 ∧ w1.length < 2 ^ 38) →
          (md' = 0 → ws = [] → go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq an' rj' md' sp' 0 0 dc 0 y.lp = O'.o ++ [0]) ∧
          ∀ pw2 ws2, Starts md' w1 ws pw2 ws2 → go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq an' rj' md' sp' 0 0 dc 0 y.lp = Answer quiet ended' dc.toNat sk (cs.take skip ++ cs') (N + 1) pw2 ws2 O' := by
        intro O' an' md' sp' rj' w1 sk ha hal' hh' hs' hlp' hr' hsk' md2 m0 m1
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
        have := ih l' fs i1 e f (h + 1) (N + 1) (cs.take skip ++ cs') y.b y.t y.s y.r O' y.k y.he y.aq an' rj' md' sp' 0 0 dc w1 sk y.lp hlp' sg hf hne fuel (hw ▸ wsmall) endd hz room rows tn c1 (by omega) R1 (by rw [hh']; exact H1) (by rw [hh']; exact H2) ha hal' hr' (by omega) m0 m1
        rw [hw, hs', show oneIf false = 0 from rfl] at this
        exact ⟨this.1, fun pw2 ws2 st => this.2 pw2 ws2 st (fun h => absurd h md2)⟩
      -- nothing is left over: the next line is read
      have onward : ∀ (O' : Out), Text y.aq 0 0 O'.waiting → O'.waiting = [] → O'.hold = o'.hold → O'.subbed = false → LastIs ps y.lp O'.lastRe →
          go n x (oneIf quiet) i1 e f (h + 1) y.he (oneIf O'.owed) y.b y.t y.s y.r y.k O'.o y.aq 0 0 0 y.e 0 0 dc 0 y.lp =
          (match ws with
            | [] => (0, O'.o)
            | a :: r => run quiet ended' dc.toNat 0 (cs.take skip ++ cs') (N + 1) a r O').2 ++ [(match ws with
            | [] => ((0 : UInt8), O'.o)
            | a :: r => run quiet ended' dc.toNat 0 (cs.take skip ++ cs') (N + 1) a r O').1] := by
        intro O' ha hw' hh' hs' hlp'
        have := next O' 0 0 y.e 0 [] 0 ha (by rw [hw']; simp) hh' hs' hlp' rfl (Nat.zero_le _) (by decide) (fun _ => T.none) (fun h => absurd rfl h)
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
      | noRe => exact absurd rfl nr
      | on =>
        simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        rw [p1, p2, f1, f2, show O.flush.owed = O.flush.fresh.owed from rfl, show O.flush.o = O.flush.fresh.o from rfl, onward O.flush.fresh (show Text y.aq 0 0 O.flush.waiting by rw [f3]; exact Q1.none) f3 (f4.trans kh) rfl LPf, ← hO]
        cases ws <;> rfl
      | d =>
        simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
        rw [g1, g2, show o'.flush.owed = o'.flush.fresh.owed from rfl, show o'.flush.o = o'.flush.fresh.o from rfl, onward o'.flush.fresh (show Text y.aq 0 0 o'.flush.waiting by rw [g3]; exact Q1.none) g3 g4 rfl LPg]
      | q =>
        simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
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
          · simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_nil, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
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
            simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_cons, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
            rw [p1, p2, f1, f2, ← hO]
            rw [show O.flush.owed = O.flush.fresh.owed from rfl, show O.flush.o = O.flush.fresh.o from rfl]
            have := next O.flush.fresh 0 0 y.e y.jr [] (cs.length - rest) (show Text y.aq 0 0 O.flush.waiting by rw [f3]; exact Q1.none) (show O.flush.waiting.length < 2 ^ 38 by rw [f3]; simp) (f4.trans kh) rfl LPf jr' (by omega) (by decide) (fun _ => T.none) (fun h => absurd rfl h)
            rw [this.2 a r (.inl ⟨rfl, rfl⟩), Answer, if_neg (short a r hws), sk']
          | true =>
            simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, List.isEmpty_cons, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
            rw [g1, g2]
            rw [show o'.flush.owed = o'.flush.fresh.owed from rfl, show o'.flush.o = o'.flush.fresh.o from rfl]
            have := next o'.flush.fresh 0 1 y.e y.jr w (cs.length - rest) (show Text y.aq 0 0 o'.flush.waiting by rw [g3]; exact Q1.none) (show o'.flush.waiting.length < 2 ^ 38 by rw [g3]; simp) g4 rfl LPg jr' (by omega) (by decide) (fun h => absurd h (by decide)) (fun _ => ⟨T, hw38⟩)
            rw [this.2 (w ++ 10 :: a) r (.inr (.inl ⟨rfl, a, rfl, rfl⟩)), Answer, sk']
            split <;> rfl
      | jump nm =>
        have jr := c11 nm rfl
        simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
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
          have room : N + l'.length + (enc fs).length + (dc - 1).toNat + (if (2 : UInt64) = 2 then 1 else 0) < 2 ^ 40 := by
            rw [if_pos rfl, d1]
            have : (0 : Nat) ≤ if md = 2 then 1 else 0 := Nat.zero_le _
            omega
          have lb : labelAt (cs.take skip ++ cs') nm ≤ (cs.take skip ++ cs').length := by
            unfold labelAt; split
            · exact Nat.le_refl _
            · exact List.findIdx_le_length
          have := ih l' fs i1 e f h N (cs.take skip ++ cs') y.b y.t y.s y.r o' y.k y.he y.aq y.an y.jr 2 y.e (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) (dc - 1) w (labelAt (cs.take skip ++ cs') nm) y.lp LP sg hf hne fuel (hw ▸ wsmall) endd hh room rows tn c1 (by omega) R1 H1 H2 Q1 Q2 jr lb (fun h => absurd h (by decide)) (fun _ => ⟨T, hw38⟩)
          rw [hw, ← c7s] at this
          rw [this.2 w ws (.inr (.inr ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨rfl, rfl⟩), Answer, if_neg (show ¬ tooLong ≤ w.length by show ¬ 2 ^ 38 ≤ w.length; omega), d1]
      | again =>
        simp only [show ((0 : UInt64) == 8) = false from rfl, show ((1 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((3 : UInt64) == 8) = false from rfl, show ((4 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((7 : UInt64) == 8) = false from rfl, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 0) = true from rfl, show ((0 : UInt64) == 2) = false from rfl, show ((0 : UInt64) == 3) = false from rfl, show ((0 : UInt64) == 4) = false from rfl, show ((0 : UInt64) == 5) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, show ((1 : UInt64) == 5) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, show ((3 : UInt64) == 4) = false from rfl, show ((3 : UInt64) == 5) = false from rfl, show ((3 : UInt64) == 6) = false from rfl, show ((4 : UInt64) == 0) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, show ((4 : UInt64) == 5) = false from rfl, show ((4 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((5 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 2) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 4) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((0 : UInt64) == 7) = false from rfl, show ((1 : UInt64) == 7) = false from rfl, show ((2 : UInt64) == 7) = false from rfl, show ((3 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((7 : UInt64) == 7) = true from rfl, show ((7 : UInt64) == 0) = false from rfl, show ((7 : UInt64) == 1) = false from rfl, show ((7 : UInt64) == 2) = false from rfl, show ((7 : UInt64) == 3) = false from rfl, show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl, show ((7 : UInt64) == 6) = false from rfl, show ((0 : UInt64) != 7) = true from rfl, show ((1 : UInt64) != 7) = true from rfl, show ((2 : UInt64) != 7) = true from rfl, show ((3 : UInt64) != 7) = true from rfl, show ((4 : UInt64) != 7) = true from rfl, show ((5 : UInt64) != 7) = true from rfl, show ((6 : UInt64) != 7) = true from rfl, show ((7 : UInt64) != 7) = false from rfl, show ((7 : UInt64) != 6) = true from rfl, show ((0 : UInt64) != 6) = true from rfl, show ((1 : UInt64) != 6) = true from rfl, show ((2 : UInt64) != 6) = true from rfl, show ((3 : UInt64) != 6) = true from rfl, show ((4 : UInt64) != 6) = true from rfl, show ((5 : UInt64) != 6) = true from rfl, show ((6 : UInt64) != 6) = false from rfl, End.code, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, ifb, Bool.false_eq_true, ↓reduceIte]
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
          have := ih l' fs i1 e f h N (cs.take skip ++ cs') y.b y.t y.s y.r o' y.k y.he y.aq y.an 0 2 y.e (oneIf ws.isEmpty) (oneIf (!ws.isEmpty || ended')) (dc - 1) w 0 y.lp LP sg hf hne fuel (hw ▸ wsmall) endd hh (by
            rw [if_pos rfl, d1]
            have : (0 : Nat) ≤ if md = 2 then 1 else 0 := Nat.zero_le _
            omega) rows tn c1 (by omega) R1 H1 H2 Q1 Q2 rfl (Nat.zero_le _) (fun h => absurd h (by decide)) (fun _ => ⟨T, hw38⟩)
          rw [hw, ← c7s] at this
          rw [this.2 w ws (.inr (.inr ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨rfl, rfl⟩), Answer, if_neg (show ¬ tooLong ≤ w.length by show ¬ 2 ^ 38 ≤ w.length; omega), d1]
    refine ⟨fun z hR => ?_, line⟩
    have : lines l ≠ [] := lines_ne (fun h => q ⟨h, by rw [z]; decide⟩)
    exact absurd (List.append_eq_nil_iff.1 hR).1 this
