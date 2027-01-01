-- uses: Reading Pat Sets Copies Brackets
/-! `sign` and `atom` in lib/Read.lean are `sign'` of the spec. -/
theorem digit_iff (c : UInt8) : (decide (48 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = digitC c := by revert c; exact allBytes (by decide)
theorem number_eq {x e r} (l : List UInt8) : ∀ (n : Nat) (i a : UInt64), Within x i e l r → l.length ≤ n → a.toNat ≤ 2 ^ 40 →
    (digits1 n x i e a).c.toNat = (leading a.toNat l).1 ∧ (leading a.toNat l).1 ≤ 2 ^ 40 ∧ Within x (digits1 n x i e a).to e (leading a.toNat l).2 r ∧ (leading a.toNat l).2.length ≤ l.length := by
  induction l with
  | nil =>
    intro n i a h _ ha
    have : digits1 n x i e a = { c := a, to := i } := by cases n <;> simp [digits1, h.seg.nil]
    rw [this]; exact ⟨rfl, ha, h, Nat.le_refl _⟩
  | cons c l ih =>
    intro n i a h hn ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨g1, g2, g3, g4⟩ := h.seg.cons
    rw [digits1, g2, decide_eq_true g1, Bool.true_and, digit_iff, leading]
    by_cases q : digitC c = true
    · rw [if_pos q, if_pos q]
      have hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [digitC, UInt8.le_iff_toNat_le] using q
      have e0 : (c.toUInt64 - 48).toNat = c.toNat - 48 := by rw [sub_nat _ _ (by simp; omega)]; simp
      have e1 : (a * 10).toNat = a.toNat * 10 := by rw [UInt64.toNat_mul]; simp; omega
      have e2 : (a * 10 + (c.toUInt64 - 48)).toNat = a.toNat * 10 + (c.toNat - 48) := by rw [add_nat _ _ (by omega), e1, e0]
      have e3 : (if a * 10 + (c.toUInt64 - 48) < 1099511627776 then a * 10 + (c.toUInt64 - 48) else 1099511627776 : UInt64).toNat = min (a.toNat * 10 + (c.toNat - 48)) (2 ^ 40) := by
        by_cases r1 : a * 10 + (c.toUInt64 - 48) < 1099511627776
        · rw [if_pos r1, e2]; rw [lt64, e2] at r1; simp at r1; omega
        · rw [if_neg r1]; rw [lt64, e2] at r1; simp at r1 ⊢; omega
      have := ih n (i + 1) _ h.next (by simpa using hn) (by rw [e3]; omega)
      rw [e3] at this; exact ⟨this.1, this.2.1, this.2.2.1, Nat.le_succ_of_le this.2.2.2⟩
    · rw [if_neg q, if_neg q]; exact ⟨rfl, ha, h, Nat.le_refl _⟩
theorem Within.same {x i i' e l l' r} (h : Within x i e l r) (h' : Within x i' e l' r) : i = i' ↔ l.length = l'.length := by
  have h1 := h.seg.le; have h2 := h'.seg.le; rw [← UInt64.toNat_inj]; omega
/-- the kind as nano's number -/
def Kind.code : Kind → UInt64
  | .basic => 0
  | .extended => 1
  | .plain => 2
/-- nano's answer `g` at the text `l` (behind it `r`), for each of the signs; a pattern is only appended by `atom` -/
def Fine1 (x : List UInt8) (ec f : Bool) (e : UInt64) (r : List UInt8) (n : Nat) (g : Sign) : Option (Sign' × List UInt8) → Prop
  | none => g.t = 0 ∨ g.t = 8 ∧ ∀ b : Buf, b.length < 2 ^ 59 → (atom x (oneIf ec) (oneIf f) g.t g.a g.c g.to e b).i = 0
  | some (q, l') => Within x g.to e l' r ∧ match q with
    | .stop => g.t = 1 ∧ g.to ≠ 0 ∧ l'.length ≤ n
    | .closes => g.t = 3 ∧ g.to ≠ 0 ∧ l'.length < n
    | .bar => g.t = 4 ∧ l'.length < n
    | .opens => g.t = 2 ∧ l'.length < n
    | .times lo hi => (g.t = 5 ∧ lo = 0 ∧ hi = none ∨ g.t = 6 ∧ Bounds g.a g.c lo hi) ∧ l'.length < n
    | .hat => g.t = 10 ∧ g.a = 1 ∧ g.to ≠ 0 ∧ l'.length < n
    | .one _ => False
/-- the same for a character, a set or a place -/
def Atom1 (x : List UInt8) (ec f : Bool) (e : UInt64) (r : List UInt8) (n : Nat) (g : Sign) (p : Pat) (l' : List UInt8) : Prop :=
  6 < g.t.toNat ∧ ¬ (g.t = 10 ∧ g.a = 1) ∧ l'.length < n ∧ room p = 9 ∧ ∀ b : Buf, b.length < 2 ^ 59 → ∃ c i lp, atom x (oneIf ec) (oneIf f) g.t g.a g.c g.to e b = { b := c, i := i } ∧ i ≠ 0 ∧ Within x i e l' r ∧ Code p.build lp ∧ lp.length + 4 = room p ∧ c = b ++ lp
def SignIs (x : List UInt8) (ec f : Bool) (e : UInt64) (r : List UInt8) (n : Nat) (g : Sign) : Option (Sign' × List UInt8) → Prop
  | some (.one p, l') => Atom1 x ec f e r n g p l'
  | o => Fine1 x ec f e r n g o
theorem oneIf_eq (f : Bool) : oneIf f = if f then 1 else 0 := rfl
theorem cased_plain (f : Bool) (c : UInt8) (h : otherC c = c ∨ f = false) : cased f (· == c) = (· == c) := by
  funext d; rcases h with h | h
  · simp only [cased, otherC_iff, h]; cases f <;> cases (d == c) <;> rfl
  · subst h; simp [cased]
/-- a plain character -/
theorem char_is {x e l r n} (ec f : Bool) (c : UInt8) (j c' : UInt64) (hj : j ≠ 0) (h : Within x j e l r) (hn : l.length < n) : Atom1 x ec f e r n { t := 7, a := c.toUInt64, c := c', to := j } (.set (cased f (· == c))) l := by
  refine ⟨by simp, by simp, hn, rfl, fun b hb => ?_⟩
  simp only [atom]; rw [if_pos (by decide), oneIf_eq, flag1, otherCase_eq, bne, show ((otherC c).toUInt64 == c.toUInt64) = (otherC c == c) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, u8c]]
  by_cases q : (f && !(otherC c == c)) = true
  · rw [if_pos q]
    have hf : f = true := by simp at q; exact q.1
    subst hf
    obtain ⟨lp, h1, h2, h3⟩ := ((Open.new hb).one true c).done false
    simp only [if_true] at h1
    exact ⟨_, j, lp, rfl, hj, h, (show IsSet _ _ from by have : (fun d => (false || cased true (· == c) d) != false) = cased true (· == c) := by funext d; simp
                                                         rw [← this]; exact h3), by rw [h2]; rfl, h1⟩
  · rw [if_neg q]
    refine ⟨_, j, [0, 0, 0, c.toUInt64, 0], rfl, hj, h, ?_, rfl, by simp [small, bpush]⟩
    have : cased f (· == c) = (· == c) := cased_plain f c (by cases f <;> simp at q ⊢ <;> exact q)
    rw [this]; exact .inl ⟨c, rfl, rfl⟩
/-- a finished set -/
theorem set_is {b c : Buf} {s s' : Bytewise} (neg : Bool) (h : Open s' b c) (e : ∀ d, s' d = s d) : ∃ lp, Code (Pat.set fun d => s d != neg).build lp ∧ lp.length + 4 = room (.set fun d => s d != neg) ∧ endSet (oneIf neg) c = b ++ lp := by
  obtain ⟨lp, h1, h2, h3⟩ := (h.congr e).done neg
  exact ⟨lp, h3, by rw [h2]; rfl, h1⟩
theorem word_set : ∀ d : UInt8, (cased f (fun c => decide (0 ≤ c.toNat) && (upperC c || lowerC c || digitC c)) d || d == 95) = wordC d := by
  have : ∀ d : UInt8, (upperC (otherC d) || lowerC (otherC d) || digitC (otherC d)) = (upperC d || lowerC d || digitC d) := allBytes (by decide)
  intro d; simp only [cased, wordC, Nat.zero_le, decide_true, Bool.true_and, this]; cases f <;> cases (upperC d || lowerC d || digitC d) <;> simp
theorem space_set : ∀ d : UInt8, cased f (fun c => decide (0 ≤ c.toNat) && spaceC c) d = spaceC d := by
  have : ∀ d : UInt8, spaceC (otherC d) = spaceC d := allBytes (by decide)
  intro d; simp only [cased, Nat.zero_le, decide_true, Bool.true_and, this]; cases f <;> cases spaceC d <;> rfl
theorem class_is {x e l r n} (ec f neg : Bool) (j : UInt64) (hj : j ≠ 0) (h : Within x j e l r) (hn : l.length < n) :
    Atom1 x ec f e r n { t := 11, a := 13, c := oneIf neg, to := j } (.set fun d => wordC d != neg) l ∧ Atom1 x ec f e r n { t := 11, a := 6, c := oneIf neg, to := j } (.set fun d => spaceC d != neg) l := by
  constructor
  · refine ⟨by simp, by simp, hn, rfl, fun b hb => ?_⟩
    have o := (Open.cls f 3 _ (fun c => (class_eq c).2.2.1) 256 0 0 _ _ (Open.new hb) rfl rfl).byte 95
    obtain ⟨lp, h1, h2, h3⟩ := set_is (s := wordC) neg o fun d => by simpa using word_set d
    exact ⟨_, j, lp, rfl, hj, h, h1, h2, h3⟩
  · refine ⟨by simp, by simp, hn, rfl, fun b hb => ?_⟩
    have o := Open.cls f 6 _ (fun c => (class_eq c).2.2.2.2.2.1) 256 0 0 _ _ (Open.new hb) rfl rfl
    obtain ⟨lp, h1, h2, h3⟩ := set_is (s := spaceC) neg o fun d => by simpa using space_set d
    exact ⟨_, j, lp, rfl, hj, h, h1, h2, h3⟩
theorem any_is {x e l r n} (ec f : Bool) (j : UInt64) (hj : j ≠ 0) (h : Within x j e l r) (hn : l.length < n) : Atom1 x ec f e r n { t := 9, a := 0, c := 0, to := j } (.set fun _ => true) l := by
  refine ⟨by simp, by simp, hn, rfl, fun b hb => ?_⟩
  obtain ⟨lp, h1, h2, h3⟩ := set_is (s := fun _ => false) true (Open.new hb) fun _ => rfl
  exact ⟨_, j, lp, rfl, hj, h, h1, h2, h3⟩
theorem wordy_eq (c : Option UInt8) : wordy c = inWord c := by
  have : ∀ c : UInt8, (wordByte c.toUInt64 == 1) = wordC c := allBytes (by decide)
  cases c with | none => rfl | some c => exact this c
/-- the bits of a place depend only on four answers -/
theorem place_is (k : UInt64) (H : Bool → Bool → Bool → Bool → Bool) (hk : k < 256)
    (h : ∀ a b p q : Bool, ((if a then 1 else 0) + (if b then 2 else 0) + (if p == q then 32 else if !p then 20 else 24) + (if !p then 64 else 0) + (if !q then 128 else 0) &&& k == (0 : UInt64)) = !H a b p q) :
    IsPlace (fun a b => H a.isNone b.isNone (inWord a) (inWord b)) [0, 0, 0, k, 5] := ⟨k, rfl, hk, fun a b => by show _ = !H a.isNone b.isNone (inWord a) (inWord b); rw [← wordy_eq a, ← wordy_eq b]; exact h _ _ _ _⟩
theorem at_is {x e l r n} (ec f : Bool) (k j : UInt64) (hk : k ≠ 1) (hj : j ≠ 0) (h : Within x j e l r) (hn : l.length < n) (H) (hp : IsPlace H [0, 0, 0, k, 5]) : Atom1 x ec f e r n { t := 10, a := k, c := 0, to := j } (.place H) l :=
  ⟨by simp, fun q => hk q.2, hn, rfl, fun b _ => ⟨_, j, _, rfl, hj, h, hp, rfl, by simp [small, bpush]⟩⟩
theorem bracket_is {x e l r n} (ec f neg : Bool) (j : UInt64) (h : Within x j e l r) (hn : l.length < n) :
    match inBrackets ec f (l.length + 1) true l with
    | none => ∀ b : Buf, b.length < 2 ^ 59 → (atom x (oneIf ec) (oneIf f) 8 (oneIf neg) 0 j e b).i = 0
    | some (s, l') => Atom1 x ec f e r n { t := 8, a := oneIf neg, c := 0, to := j } (.set fun d => s d != neg) l' := by
  have key := fun (b : Buf) (hb : b.length < 2 ^ 59) => items_eq (pre := b) ec f j (len' x) (l.length + 1) j l _ _ true h (Open.new hb) (by
    have h3 := h.seg.le; have := h.pos
    unfold len'; omega) (by omega) (by simp) (Nat.le_refl _)
  cases q : inBrackets ec f (l.length + 1) true l with
  | none => intro b hb; have := key b hb; rw [q] at this; exact this
  | some p =>
    obtain ⟨s, l'⟩ := p
    refine ⟨by simp, by simp, ?_, rfl, fun b hb => ?_⟩
    · have := key [] (by decide); rw [q] at this; have := this.2.2.1; omega
    · have := key b hb; rw [q] at this; obtain ⟨h1, h2, h3, h4⟩ := this
      obtain ⟨lp, g1, g2, g3⟩ := set_is (s := s) neg h4 fun d => by simp
      exact ⟨_, _, lp, rfl, h1, h2, g1, g2, g3⟩
/-- a byte that is compared with a number -/
theorem is8 {c : UInt8} (k : UInt64) (d : UInt8) (h : d.toUInt64 = k) : (c.toUInt64 == k) = decide (c = d) := by rw [← h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u8c]
theorem code2 (k : Kind) : (k.code == 2) = decide (k = .plain) := by cases k <;> decide
theorem code1 (k : Kind) : (k.code == 1) = decide (k = .extended) := by cases k <;> decide
theorem code0 (k : Kind) : (k.code == 0) = decide (k = .basic) := by cases k <;> decide
theorem ordered_eq {a c : UInt64} {lo : Nat} {hi : Option Nat} (h1 : a.toNat = lo) (h2 : lo ≤ 2 ^ 40) (h3 : match hi with | none => c = 2199023255552 | some h => c.toNat = h ∧ h ≤ 2 ^ 40) :
    (decide (c < a) = !ordered lo hi) ∧ (decide (a ≤ c) = ordered lo hi) ∧ (ordered lo hi = true → Bounds a c lo hi) := by
  have key : a ≤ c ↔ ordered lo hi = true := by
    rw [UInt64.le_iff_toNat_le, h1]
    cases hi with
    | none => simp only at h3; subst h3; simp [ordered]; omega
    | some h => rw [h3.1]; simp [ordered]
  have k1 : decide (a ≤ c) = ordered lo hi := by rw [Bool.eq_iff_iff, decide_eq_true_eq, key]
  refine ⟨?_, k1, fun q => ⟨h1, h2, ?_⟩⟩
  · rw [← k1, Bool.eq_iff_iff, decide_eq_true_eq]; simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  · cases hi with
    | none => exact h3
    | some h => exact ⟨h3.1, h3.2, by simpa [ordered] using q⟩
theorem timesEnd_eq {x i e r l l' n} (ec f : Bool) (k : Kind) (hk : k ≠ .plain) (hi0 : i ≠ 0) (a c h z : UInt64) (lo : Nat) (hi : Option Nat) (nothing : Bool) (w : Within x i e l r) (hn : l.length < n) (h1 : a.toNat = lo) (h2 : lo ≤ 2 ^ 40)
    (h3 : match hi with | none => c = 2199023255552 | some h => c.toNat = h ∧ h ≤ 2 ^ 40) (h4 : Within x h e l' r) (h5 : l'.length ≤ l.length) (h6 : z = oneIf nothing) :
    SignIs x ec f e r n (timesEnd x k.code i e a c h z) (match behindBrace k l' with
      | some r => if nothing || !ordered lo hi then none else some (.times lo hi, r)
      | none => if k = .extended then one' f 123 l else none) := by
  obtain ⟨o1, o2, o3⟩ := ordered_eq h1 h2 h3
  have z1 : (z == 1) = nothing := by rw [h6, oneIf_eq, flag1]
  have z0 : (z == 0) = !nothing := by rw [h6]; cases nothing <;> rfl
  cases k with
  | plain => exact absurd rfl hk
  | extended =>
    simp only [timesEnd, Kind.code, beq_self_eq_true, if_true, z1, o1]
    by_cases q : ∃ r, l' = 125 :: r
    · obtain ⟨l2, rfl⟩ := q
      obtain ⟨g1, g2, g3, g4⟩ := h4.seg.cons
      rw [if_pos (by simp [g1, g2]), show behindBrace .extended (125 :: l2) = some l2 from rfl]; simp only
      cases q : (nothing || !ordered lo hi)
      · exact ⟨h4.next, .inr ⟨rfl, o3 (by simp at q; exact q.2)⟩, by simp at h5; omega⟩
      · exact .inl rfl
    · have hb : behindBrace .extended l' = none := by unfold behindBrace; split <;> simp_all
      have c0 : (decide (h < e) && rd x h == 125) = false := by
        cases l' with
        | nil => simp [h4.seg.nil]
        | cons d l' => rw [h4.seg.cons.2.1, is8 125 125 rfl]; have : d ≠ 125 := fun s => q ⟨l', by rw [s]⟩; simp [this]
      rw [c0, hb]; simp only [Bool.false_eq_true, if_false, if_true]; exact char_is ec f 123 i 0 hi0 w hn
  | basic =>
    simp only [timesEnd, Kind.code, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, z0, o2]
    have t1 := h4.lt 1 (by decide)
    by_cases q : ∃ r, l' = 92 :: 125 :: r
    · obtain ⟨l2, rfl⟩ := q
      obtain ⟨g1, g2, g3, g4⟩ := h4.seg.cons
      have e2 : h + 1 + 1 = h + 2 := step2 h
      have c0 : (decide (h + 1 < e) && rd x h == 92 && rd x (h + 1) == 125) = true := by rw [g2, g3.cons.2.1, decide_eq_true (t1.2 (by simp))]; decide
      rw [c0, Bool.true_and, show behindBrace .basic (92 :: 125 :: l2) = some l2 from rfl]; simp only
      cases q : (nothing || !ordered lo hi)
      · have : (!nothing && ordered lo hi) = true := by cases nothing <;> simp_all
        rw [if_pos this]; exact ⟨e2 ▸ h4.next.next, .inr ⟨rfl, o3 (by simp at q; exact q.2)⟩, by simp at h5; omega⟩
      · have : ¬ (!nothing && ordered lo hi) = true := by cases nothing <;> simp_all
        rw [if_neg this]; exact .inl rfl
    · have c0 : (decide (h + 1 < e) && rd x h == 92 && rd x (h + 1) == 125) = false := by
        match l' with
        | [] => rw [decide_eq_false (by rw [t1]; simp)]; rfl
        | [_] => rw [decide_eq_false (by rw [t1]; simp)]; rfl
        | d :: d' :: l2 =>
          obtain ⟨g1, g2, g3, g4⟩ := h4.seg.cons
          rw [g2, g3.cons.2.1, is8 92 92 rfl, is8 125 125 rfl, Bool.eq_false_iff]; intro s; simp at s
          exact q ⟨l2, by rw [s.1.2, s.2]⟩
      have hb : behindBrace .basic l' = none := by unfold behindBrace; split <;> simp_all
      rw [c0, hb]; simp only [Bool.false_and, Bool.false_eq_true, if_false, reduceCtorEq]; exact .inl rfl
theorem times_eq {x i e r l n} (ec f : Bool) (k : Kind) (hk : k ≠ .plain) (hi0 : i ≠ 0) (w : Within x i e l r) (hn : l.length < n) : SignIs x ec f e r n (times x k.code i e) (times' k f l) := by
  obtain ⟨p1, p2, p3, p4⟩ := number_eq l (len' x) i 0 w w.seg.fuel (by decide)
  simp only [UInt64.toNat_zero] at p1 p2 p3 p4
  simp only [times]
  by_cases q : ∃ l', (leading 0 l).2 = 44 :: l'
  · obtain ⟨l1, hl⟩ := q
    rw [hl] at p3 p4
    obtain ⟨g1, g2, g3, g4⟩ := p3.seg.cons
    obtain ⟨q1, q2, q3, q4⟩ := number_eq l1 (len' x) ((digits1 (len' x) x i e 0).to + 1) 0 p3.next g3.fuel (by decide)
    simp only [UInt64.toNat_zero] at q1 q2 q3 q4
    rw [if_pos (by simp [g1, g2])]
    have hb : bounds l = ((leading 0 l).1, if (leading 0 l1).2.length = l1.length then none else some (leading 0 l1).1, (leading 0 l1).2, false) := by simp only [bounds, hl]
    have hs := q3.same p3.next
    refine (?_ : SignIs _ _ _ _ _ _ _ _)
    rw [times', hb]
    refine timesEnd_eq ec f k hk hi0 _ _ _ _ _ _ false w hn p1 p2 ?_ q3 (by simp at p4; omega) rfl
    by_cases h : (leading 0 l1).2.length = l1.length
    · rw [if_pos h, if_pos (by rw [beq_iff_eq]; exact hs.2 h)]
    · rw [if_neg h, if_neg (by rw [beq_iff_eq]; exact fun r => h (hs.1 r))]; exact ⟨q1, q2⟩
  · have c0 : (decide ((digits1 (len' x) x i e 0).to < e) && rd x (digits1 (len' x) x i e 0).to == 44) = false := by
      cases h : (leading 0 l).2 with
      | nil => rw [h] at p3; simp [p3.seg.nil]
      | cons d l1 =>
        rw [h] at p3; rw [p3.seg.cons.2.1, is8 44 44 rfl]
        have : d ≠ 44 := fun s => q ⟨l1, by rw [h, s]⟩
        simp [this]
    rw [c0]; simp only [Bool.false_eq_true, if_false]
    have hb : bounds l = ((leading 0 l).1, some (leading 0 l).1, (leading 0 l).2, decide ((leading 0 l).2.length = l.length)) := by
      simp only [bounds]; split
      · next h => exact absurd ⟨_, h⟩ q
      · rfl
    rw [times', hb]
    refine timesEnd_eq ec f k hk hi0 _ _ _ _ _ _ _ w hn p1 p2 ⟨p1, p2⟩ p3 p4 ?_
    have := p3.same w
    by_cases h : (leading 0 l).2.length = l.length
    · rw [if_pos (by rw [beq_iff_eq]; exact this.2 h), decide_eq_true h]; rfl
    · rw [if_neg (by rw [beq_iff_eq]; exact fun r => h (this.1 r)), decide_eq_false h]; rfl
theorem set_none (s : Bytewise) (l : List UInt8) : set' false s l = some (.one (.set fun c => s c != false), l) := rfl
theorem fine_place : IsPlace (fun a b => !inWord a && inWord b) [0, 0, 0, 4, 5] ∧ IsPlace (fun a b => inWord a && !inWord b) [0, 0, 0, 8, 5] ∧ IsPlace (fun a b => inWord a != inWord b) [0, 0, 0, 16, 5] ∧
    IsPlace (fun a b => inWord a == inWord b) [0, 0, 0, 32, 5] ∧ IsPlace (fun a _ => a.isNone) [0, 0, 0, 1, 5] ∧ IsPlace (fun _ b => b.isNone) [0, 0, 0, 2, 5] ∧
    IsPlace (fun a _ => !inWord a) [0, 0, 0, 64, 5] ∧ IsPlace (fun _ b => !inWord b) [0, 0, 0, 128, 5] :=
  ⟨place_is 4 (fun _ _ p q => !p && q) (by decide) (by decide), place_is 8 (fun _ _ p q => p && !q) (by decide) (by decide), place_is 16 (fun _ _ p q => p != q) (by decide) (by decide), place_is 32 (fun _ _ p q => p == q) (by decide) (by decide),
   place_is 1 (fun a _ _ _ => a) (by decide) (by decide), place_is 2 (fun _ b _ _ => b) (by decide) (by decide), place_is 64 (fun _ _ p _ => !p) (by decide) (by decide), place_is 128 (fun _ _ _ q => !q) (by decide) (by decide)⟩
/-- behind the backslash at i; the text `c :: l` starts at i + 1 -/
theorem escape_eq {x i e r n l} (ec f : Bool) (k : Kind) (hk : k ≠ .plain) (d s : UInt64) (D : Nat) (hD : d = 0 ↔ D = 0) (w : Within x i e (92 :: l) r) (hn : (92 :: l).length ≤ n) :
    SignIs x ec f e r n (oneSign x k.code (oneIf ec) d s i e) (escape k ec f D s.toNat l) := by
  obtain ⟨g1, g2, g3, g4⟩ := w.seg.cons
  have hp := w.pos
  have e2 : i + 1 + 1 = i + 2 := step2 i
  simp only [oneSign, g1, g2, code2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, hk, decide_false]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  cases l with
  | nil => rw [if_pos (by simp [g3.nil])]; exact .inl rfl
  | cons c l =>
    obtain ⟨k1, k2, k3, k4⟩ := g3.cons
    have w2 := w.next.next
    have hj : i + 1 + 1 ≠ 0 := fun q => by rw [q] at k4; simp at k4
    have hl : l.length < n := by simp at hn; omega
    simp only [k1, k2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, escape, code1, is8 10 10 rfl, is8 119 119 rfl, is8 87 87 rfl, is8 115 115 rfl, is8 83 83 rfl, is8 60 60 rfl, is8 62 62 rfl, is8 98 98 rfl, is8 66 66 rfl,
      is8 40 40 rfl, is8 41 41 rfl, is8 124 124 rfl, is8 123 123 rfl, is8 43 43 rfl, is8 63 63 rfl, decide_eq_true_eq]
    have hd : (decide (c = 10) || decide (49 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = decide (c = 10 ∨ 49 ≤ c ∧ c ≤ 57) := by exact allBytes (P := fun c => (decide (c = 10) || decide (49 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = decide (c = 10 ∨ 49 ≤ c ∧ c ≤ 57)) (by decide) c
    have ho : (oneIf ec == 1 && (letter c.toUInt64 != 0 || c.toUInt64 == 99 || c.toUInt64 == 100 || c.toUInt64 == 111 || c.toUInt64 == 120 || c.toUInt64 == 39 || c.toUInt64 == 96)) = (ec && ((letterC c).isSome || [99, 100, 111, 120, 39, 96].contains c)) := by
      rw [oneIf1]; congr 1; exact allBytes (P := fun c => (letter c.toUInt64 != 0 || c.toUInt64 == 99 || c.toUInt64 == 100 || c.toUInt64 == 111 || c.toUInt64 == 120 || c.toUInt64 == 39 || c.toUInt64 == 96) = ((letterC c).isSome || [99, 100, 111, 120, 39, 96].contains c)) (by decide) c
    rw [hd]; simp only [decide_eq_true_eq]
    by_cases q : c = 10 ∨ 49 ≤ c ∧ c ≤ 57
    · rw [if_pos q, if_pos q]; exact .inl rfl
    rw [if_neg q, if_neg q]; clear q hd
    by_cases q : (ec && ((letterC c).isSome || [99, 100, 111, 120, 39, 96].contains c)) = true
    · rw [if_pos (by rw [ho]; exact q)]
      obtain ⟨rfl, q⟩ := Bool.and_eq_true_iff.1 q
      by_cases z : (letterC c).isSome = true
      · rw [if_pos (by rw [letter_none]; exact z), if_pos (show true = true ∧ (letterC c).isSome = true from ⟨rfl, z⟩), letter_eq]; exact char_is true f _ _ 0 hj w2 hl
      · rw [if_neg (by rw [letter_none]; exact z), if_neg (show ¬ (true = true ∧ (letterC c).isSome = true) from fun h => z h.2), if_pos (show true = true ∧ c ∈ [99, 100, 111, 120, 39, 96] from ⟨rfl, by simpa [z] using q⟩)]; exact .inl rfl
    rw [if_neg (by rw [ho]; exact q), if_neg (show ¬ (ec = true ∧ (letterC c).isSome = true) from fun h => q (by rw [h.1, h.2]; rfl)), if_neg (show ¬ (ec = true ∧ c ∈ [99, 100, 111, 120, 39, 96]) from fun h => q (by rw [h.1, List.contains_iff_mem.2 h.2]; simp))]; clear q ho
    by_cases q : c = 119
    · subst q; simp only [decide_true, Bool.true_or, if_true, show ¬ (119 : UInt8) = 87 by decide, decide_false, if_false]; exact (class_is ec f false _ hj w2 hl).1
    by_cases q' : c = 87
    · subst q'; simp only [q, decide_true, Bool.or_true, if_true, if_false]; exact (class_is ec f true _ hj w2 hl).1
    simp only [q, q', decide_false, Bool.or_false, Bool.false_eq_true, if_false]; clear q q'
    by_cases q : c = 115
    · subst q; simp only [decide_true, Bool.true_or, if_true, show ¬ (115 : UInt8) = 83 by decide, decide_false, if_false]; exact (class_is ec f false _ hj w2 hl).2
    by_cases q' : c = 83
    · subst q'; simp only [q, decide_true, Bool.or_true, if_true, if_false]; exact (class_is ec f true _ hj w2 hl).2
    simp only [q, q', decide_false, Bool.or_false, Bool.false_eq_true, if_false]; clear q q'
    obtain ⟨p1, p2, p3, p4, _⟩ := fine_place
    by_cases q : c = 60
    · rw [if_pos q, if_pos q]; exact at_is ec f 4 _ (by decide) hj w2 hl _ p1
    rw [if_neg q, if_neg q]; clear q
    by_cases q : c = 62
    · rw [if_pos q, if_pos q]; exact at_is ec f 8 _ (by decide) hj w2 hl _ p2
    rw [if_neg q, if_neg q]; clear q
    by_cases q : c = 98
    · rw [if_pos q, if_pos q]; exact at_is ec f 16 _ (by decide) hj w2 hl _ p3
    rw [if_neg q, if_neg q]; clear q
    by_cases q : c = 66
    · rw [if_pos q, if_pos q]; exact at_is ec f 32 _ (by decide) hj w2 hl _ p4
    rw [if_neg q, if_neg q]; clear q
    by_cases q : k = .extended
    · rw [if_pos q, if_pos q]; exact char_is ec f c _ 0 hj w2 hl
    rw [if_neg q, if_neg q]
    by_cases q : c = 40
    · rw [if_pos q, if_pos q]; exact ⟨w2, rfl, hl⟩
    rw [if_neg q, if_neg q]; clear q
    by_cases q : c = 41
    · rw [if_pos q, if_pos q]
      by_cases z : D = 0
      · rw [if_pos z, if_pos (by simpa using hD.2 z)]; exact .inl rfl
      · rw [if_neg z, if_neg (by simpa using fun h => z (hD.1 h))]; exact ⟨w2, rfl, hj, hl⟩
    rw [if_neg q, if_neg q]; clear q
    by_cases q : c = 124
    · rw [if_pos q, if_pos q]; exact ⟨w2, rfl, hl⟩
    rw [if_neg q, if_neg q]; clear q
    have hs : (s == 0) = decide (s.toNat = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq]
    by_cases q : s.toNat = 0 ∧ c = 123
    · rw [if_pos q, if_pos q]; exact times_eq ec f k hk hj w2 hl
    rw [if_neg q, if_neg q]; clear q
    by_cases q : s.toNat = 0 ∧ c = 43
    · rw [if_pos q, if_pos q]; exact ⟨w2, .inr ⟨rfl, rfl, by decide, rfl⟩, hl⟩
    rw [if_neg q, if_neg q]; clear q
    by_cases q : s.toNat = 0 ∧ c = 63
    · rw [if_pos q, if_pos q]; exact ⟨w2, .inr ⟨rfl, rfl, by decide, rfl, by decide, by decide⟩, hl⟩
    rw [if_neg q, if_neg q]; exact char_is ec f c _ 0 hj w2 hl
theorem lastSign_eq {x j e l r} (w : Within x j e l r) : (!decide (j < e) || rd x j == 10 || rd x j == 92 && decide (j + 1 < e) && (rd x (j + 1) == 41 || rd x (j + 1) == 124)) = lastSign l := by
  match l with
  | [] => simp [w.seg.nil, lastSign]
  | [c] =>
    obtain ⟨g1, g2, g3, _⟩ := w.seg.cons
    rw [g2, is8 10 10 rfl, decide_eq_true g1, decide_eq_false g3.nil]
    by_cases q : c = 10
    · subst q; rfl
    · rw [show lastSign [c] = false by unfold lastSign; split <;> simp_all]; simp [q]
  | c :: c' :: l =>
    obtain ⟨g1, g2, g3, _⟩ := w.seg.cons
    obtain ⟨k1, k2, _⟩ := g3.cons
    rw [g2, k2, is8 10 10 rfl, is8 92 92 rfl, is8 41 41 rfl, is8 124 124 rfl, decide_eq_true g1, decide_eq_true k1]
    by_cases q : c = 10
    · subst q; simp [lastSign]
    · by_cases q1 : c = 92 ∧ (c' = 41 ∨ c' = 124)
      · obtain ⟨rfl, rfl | rfl⟩ := q1 <;> simp [lastSign]
      · rw [show lastSign (c :: c' :: l) = false by unfold lastSign; split <;> simp_all]
        rw [Bool.eq_false_iff]; intro h; simp [q] at h; exact q1 h
theorem not_turned (ec f : Bool) (l : List UInt8) (z : ¬ ∃ l', l = 94 :: l') : behindOpen ec f l = bracket ec f false l := by
  unfold behindOpen; split
  · next l' => exact absurd ⟨_, rfl⟩ z
  · rfl
/-- **the next sign** -/
theorem oneSign_eq {x i e l r n} (ec f : Bool) (k : Kind) (d s : UInt64) (D : Nat) (hD : d = 0 ↔ D = 0) (w : Within x i e l r) (hn : l.length ≤ n) : SignIs x ec f e r n (oneSign x k.code (oneIf ec) d s i e) (oneSign' k ec f D s.toNat l) := by
  have hi : i ≠ 0 := fun q => by have := w.pos; rw [q] at this; simp at this
  have d0 : (d == 0) = decide (D = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact hD
  cases l with
  | nil =>
    simp only [oneSign, w.seg.nil, decide_false, Bool.not_false, if_true, d0, decide_eq_true_eq, oneSign']
    by_cases z : D = 0
    · rw [if_pos z, if_pos z]; exact ⟨w, rfl, hi, Nat.zero_le _⟩
    · rw [if_neg z, if_neg z]; exact .inl rfl
  | cons c l =>
    by_cases h92 : c = 92 ∧ k ≠ .plain
    · obtain ⟨rfl, hk⟩ := h92
      have : oneSign' k ec f D s.toNat (92 :: l) = escape k ec f D s.toNat l := by
        simp only [oneSign']; rw [if_neg (by decide), if_neg hk, if_neg (by decide), if_neg (by decide), if_pos trivial]
      rw [this]; exact escape_eq ec f k hk d s D hD w hn
    · obtain ⟨g1, g2, g3, g4⟩ := w.seg.cons
      have w1 := w.next
      have hj : i + 1 ≠ 0 := fun q => by rw [q] at g4; simp at g4
      have hl : l.length < n := by simp at hn; omega
      have hs : (s == 0) = decide (s.toNat = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
      have hs2 : (s == 2) = decide (s.toNat = 2) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
      simp only [oneSign, g1, g2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, code2, code0, d0, lastSign_eq w1, bne, hs, hs2,
        is8 10 10 rfl, is8 46 46 rfl, is8 91 91 rfl, is8 92 92 rfl, is8 42 42 rfl, is8 94 94 rfl, is8 36 36 rfl, is8 40 40 rfl, is8 41 41 rfl, is8 124 124 rfl, is8 123 123 rfl, is8 43 43 rfl, is8 63 63 rfl,
        decide_eq_true_eq, Bool.and_eq_true, oneSign']
      by_cases q : c = 10
      · rw [if_pos q, if_pos q]
        by_cases z : D = 0
        · rw [if_pos z, if_pos z]; exact ⟨w1, rfl, hl⟩
        · rw [if_neg z, if_neg z]; exact .inl rfl
      rw [if_neg q, if_neg q]; clear q
      by_cases hk : k = .plain
      · rw [if_pos hk, if_pos hk]; exact char_is ec f c _ 0 hj w1 hl
      rw [if_neg hk, if_neg hk]
      by_cases q : c = 46
      · rw [if_pos q, if_pos q]; exact any_is ec f _ hj w1 hl
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 91
      · rw [if_pos q, if_pos q]
        by_cases z : ∃ l', l = 94 :: l'
        · obtain ⟨l', rfl⟩ := z
          obtain ⟨k1, k2, k3, k4⟩ := g3.cons
          simp only [k1, k2, decide_true]
          rw [if_pos (by decide)]
          show SignIs x ec f e r n _ (bracket ec f true l')
          rw [bracket]
          have := bracket_is (n := n) ec f true _ w1.next (by simp at hl; omega)
          cases y : inBrackets ec f (l'.length + 1) true l' with
          | none => rw [y] at this; exact .inr ⟨rfl, this⟩
          | some p => rw [y] at this; exact this
        · have c0 : ¬ (i + 1 < e ∧ (rd x (i + 1) == 94) = true) := by
            cases l with
            | nil => exact fun h => g3.nil h.1
            | cons a l => rw [g3.cons.2.1, is8 94 94 rfl]; exact fun h => z ⟨l, by rw [of_decide_eq_true h.2]⟩
          rw [if_neg c0]
          have := bracket_is (n := n) ec f false _ w1 hl
          rw [not_turned ec f l z, bracket]
          cases y : inBrackets ec f (l.length + 1) true l with
          | none => rw [y] at this; exact .inr ⟨rfl, this⟩
          | some p => rw [y] at this; exact this
      rw [if_neg q, if_neg q]; clear q
      have q : ¬ c = 92 := fun q => h92 ⟨q, hk⟩
      rw [if_neg q, if_neg q]; clear q
      obtain ⟨_, _, _, _, p5, p6, _⟩ := fine_place
      by_cases hb : k = .basic
      · rw [if_pos hb, if_pos hb]
        by_cases q : c = 42 ∧ s.toNat = 0
        · rw [if_pos q, if_pos q]; exact ⟨w1, .inl ⟨rfl, rfl, rfl⟩, hl⟩
        rw [if_neg q, if_neg q]; clear q
        by_cases q : c = 94 ∧ s.toNat = 2
        · rw [if_pos q, if_pos q]; exact ⟨w1, rfl, rfl, hj, hl⟩
        rw [if_neg q, if_neg q]; clear q
        by_cases q : c = 36 ∧ lastSign l = true
        · rw [if_pos q, if_pos q]; exact at_is ec f 2 _ (by decide) hj w1 hl _ p6
        rw [if_neg q, if_neg q]; exact char_is ec f c _ 0 hj w1 hl
      rw [if_neg hb, if_neg hb]
      by_cases q : c = 42
      · rw [if_pos q, if_pos q]; exact ⟨w1, .inl ⟨rfl, rfl, rfl⟩, hl⟩
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 94
      · rw [if_pos q, if_pos q]; exact ⟨w1, rfl, rfl, hj, hl⟩
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 36
      · rw [if_pos q, if_pos q]; exact at_is ec f 2 _ (by decide) hj w1 hl _ p6
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 40
      · rw [if_pos q, if_pos q]; exact ⟨w1, rfl, hl⟩
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 41 ∧ D ≠ 0
      · rw [if_pos (by simpa using q), if_pos q]; exact ⟨w1, rfl, hj, hl⟩
      rw [if_neg (by simpa using q), if_neg q]; clear q
      by_cases q : c = 124
      · rw [if_pos q, if_pos q]; exact ⟨w1, rfl, hl⟩
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 123
      · rw [if_pos q, if_pos q]; exact times_eq ec f k hk hj w1 hl
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 43
      · rw [if_pos q, if_pos q]; exact ⟨w1, .inr ⟨rfl, rfl, by decide, rfl⟩, hl⟩
      rw [if_neg q, if_neg q]; clear q
      by_cases q : c = 63
      · rw [if_pos q, if_pos q]; exact ⟨w1, .inr ⟨rfl, rfl, by decide, rfl, by decide, by decide⟩, hl⟩
      rw [if_neg q, if_neg q]; exact char_is ec f c _ 0 hj w1 hl
/-- **the next sign**, with the shortest-match signs refused -/
theorem sign_eq {x i e l r n} (ec f : Bool) (k : Kind) (d s : UInt64) (D : Nat) (hD : d = 0 ↔ D = 0) (w : Within x i e l r) (hn : l.length ≤ n) : SignIs x ec f e r n (sign x k.code (oneIf ec) d s i e) (sign' k ec f D s.toNat l) := by
  have h := oneSign_eq ec f k d s D hD w hn
  have kc : (k.code == 1) = decide (k = .extended) := by cases k <;> rfl
  unfold sign sign'
  dsimp only
  generalize oneSign x k.code (oneIf ec) d s i e = g at h ⊢
  generalize oneSign' k ec f D s.toNat l = o at h ⊢
  have keep : ∀ g : Sign, ¬ (g.t = 5 ∨ g.t = 6) → (if (k.code == 1 && (g.t == 5 || g.t == 6) && decide (g.to < e) && rd x g.to == 63) = true then ({ t := 0, a := 0, c := 0, to := 0 } : Sign) else g) = g := by
    intro g q
    rw [if_neg]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact fun z => q z.1.1.2
  cases o with
  | none =>
    refine show Fine1 x ec f e r n _ none from ?_
    split
    · exact .inl rfl
    · exact h
  | some o =>
    obtain ⟨q, l'⟩ := o
    have big : ∀ t : UInt64, 6 < t.toNat → ¬ (t = 5 ∨ t = 6) := fun t ht z => by rcases z with rfl | rfl <;> exact absurd ht (by decide)
    have small : ∀ t : UInt64, t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 2 ∨ t = 10 → ¬ (t = 5 ∨ t = 6) := fun t ht => by
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    cases q with
    | one p =>
      rw [keep g (big _ h.1)]; exact h
    | times lo hi =>
      obtain ⟨w1, h1, h2⟩ := h
      have t56 : g.t = 5 ∨ g.t = 6 := h1.imp (·.1) (·.1)
      have t56' : (g.t == 5 || g.t == 6) = true := by rcases t56 with r | r <;> simp [r]
      have next : (decide (g.to < e) && rd x g.to == 63) = decide (l'.head? = some 63) := by
        cases l' with
        | nil => simp [w1.seg.nil]
        | cons c l' =>
          obtain ⟨g1, g2, _, _⟩ := w1.seg.cons
          simp only [g1, decide_true, Bool.true_and, g2, is8 63 63 rfl, List.head?_cons, Option.some.injEq]
      have cond : (k.code == 1 && (g.t == 5 || g.t == 6) && decide (g.to < e) && rd x g.to == 63) = shortest k (.times lo hi, l') := by
        rw [kc, t56', Bool.and_true, Bool.and_assoc, next]; simp [shortest, Bool.decide_and]
      rw [cond]
      cases c : shortest k (.times lo hi, l')
      · simp only [Bool.false_eq_true, if_false, Option.filter, c, Bool.not_false, if_true]; exact ⟨w1, h1, h2⟩
      · simp only [if_true, Option.filter, c, Bool.not_true, Bool.false_eq_true, if_false]; exact .inl rfl
    | stop => rw [keep g (small _ (.inl h.2.1))]; exact h
    | closes => rw [keep g (small _ (.inr (.inl h.2.1)))]; exact h
    | bar => rw [keep g (small _ (.inr (.inr (.inl h.2.1))))]; exact h
    | opens => rw [keep g (small _ (.inr (.inr (.inr (.inl h.2.1)))))]; exact h
    | hat => rw [keep g (small _ (.inr (.inr (.inr (.inr h.2.1)))))]; exact h
