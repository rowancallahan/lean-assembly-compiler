-- uses: Fits
/-! ## The first match, and the longest of those that begin there -/
theorem Is.le {k l S T} (h : Is k S) (h' : Is l T) (e : ∀ t, S t → T t) : k.toNat ≤ l.toNat := by
  refine Nat.le_of_not_lt fun q => ?_
  have := (h' l).2 (e l ((h l).1 (UInt64.lt_iff_toNat_lt.2 q))); simp [UInt64.lt_iff_toNat_lt] at this
/-- a mark that is inside before the byte at place i, and gets out later, is at most `live` -/
theorem pass_live (w : List UInt8) (c : UInt8) (i : Nat) (hc : w[i]? = some c) (a b : Option UInt8) (t : St) : ∀ (E : In) (k : UInt64), Good w t E i → Is k (E i) → ∀ l j u, l ≤ i → i < j → E l u → t.on w l j → u < (t.pass (some c) a b k).live := by
  have lar : ∀ {u p q : UInt64}, u < larger p q ↔ (u < p ∨ u < q) := by intro u p q; unfold larger; simp only [UInt64.lt_iff_toNat_lt]; split <;> omega
  induction t with
  | nothing => intro E k _ _ l j u _ _ _ h; exact h.elim
  | empty => intro E k _ _ l j u h1 h2 _ h; have h : l = j := h; omega
  | mark n => intro E k _ _ l j u h1 h2 _ h; have h : l = j := h; omega
  | place h => intro E k _ _ l j u h1 h2 _ h; have := h.1; omega
  | set s =>
    intro E k _ hk l j u h1 h2 h3 h
    obtain ⟨h4, d, h5, h6⟩ := h
    obtain rfl : l = i := by omega
    rw [hc] at h5; cases h5
    simp only [St.pass, Option.any_some, h6, if_true]; exact (hk u).2 h3
  | seq u0 f p q hp hq =>
    rintro E k ⟨g1, g2, g3, g4⟩ hk l j u h1 h2 h3 ⟨m, h4, h5⟩
    have hg : Is (larger f (if u0 then k else 0)) (Thru (p.on w) E i) := (g4.or (hk.when u0)).congr fun t => by rw [thru_late, g3]
    simp only [St.pass]; rw [lar]
    by_cases h : i < m
    · exact .inl (hp E k g1 hk l m u h1 h h3 h4)
    · exact .inr (hq _ _ g2 hg m j u (by omega) h2 ⟨l, St.upto w p _ _ h4, h3, h4⟩ h5)
  | alt p q hp hq =>
    rintro E k ⟨g1, g2⟩ hk l j u h1 h2 h3 (h | h) <;> simp only [St.pass] <;> rw [lar]
    · exact .inl (hp E k g1 hk l j u h1 h2 h3 h)
    · exact .inr (hq E k g2 hk l j u h1 h2 h3 h)
  | star f p hp =>
    rintro E k ⟨g1, g2⟩ hk l j u h1 h2 h3 h
    have hg : Is (larger f k) (Thru (Star (p.on w)) E i) := (g2.or hk).congr fun t => by
      rw [thru_late, late_star (St.upto w p)]; exact or_congr_right ⟨fun h => ⟨.refl _, h⟩, fun h => h.2⟩
    -- the round that reads the byte at i
    have cross : ∀ l j, Star (p.on w) l j → l ≤ i → i < j → ∃ m m', m ≤ i ∧ i < m' ∧ Star (p.on w) l m ∧ p.on w m m' := by
      intro l j h; induction h with
      | refl => intro h h'; omega
      | step q1 q2 ih =>
        rename_i t j; intro hl hj
        by_cases q : i < t
        · exact ih hl q
        · exact ⟨t, j, by omega, hj, q1, q2⟩
    obtain ⟨m, m', q1, q2, q3, q4⟩ := cross l j h h1 h2
    exact hp _ _ g1 hg m m' u q1 q2 ⟨l, Star.upto (St.upto w p) _ _ q3, h3, q3⟩ q4
/-- `s` to `t` is the first match from place `a` on, and the longest one that begins there -/
def Best (R : Rel) (n a s t : Nat) : Prop := a ≤ s ∧ t ≤ n ∧ R s t ∧ ∀ s' t', a ≤ s' → t' ≤ n → R s' t' → s ≤ s' ∧ (s' = s → t' ≤ t)
theorem Best.unique {R n a s t s' t'} (h : Best R n a s t) (h' : Best R n a s' t') : s = s' ∧ t = t' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨k1, k2, k3, k4⟩ := h'
  have a1 := h4 _ _ k1 k2 k3; have a2 := k4 _ _ h1 h2 h3
  have e : s = s' := by omega
  exact ⟨e, by have := a1.2 e.symm; have := a2.2 e; omega⟩
/-- the mark of a match that begins at place l of a text of n bytes -/
def mark (n l : Nat) : UInt64 := UInt64.ofNat (n + 1 - l)
/-- `l` is still to be read; `j` is the place, `k` and `t` belong to the best match so far (k = 0: none) -/
def St.far (n : Nat) : List UInt8 → Nat → Res → UInt64 → Nat → St × UInt64 × Nat
  | l, j, r, k, t =>
    let g := larger r.f (if r.u then _root_.mark n j else 0)
    let better := g != 0 && decide (k ≤ g)
    let t := if better then j else t
    let k := if better then g else k
    match l with
    | [] => (r.t, k, t)
    | c :: l => if r.live < k ∧ _root_.mark n j < k then (r.t, k, t) else St.far n l (j + 1) (r.t.pass (some c) (some c) l.head? (_root_.mark n j)) k t
/-- from place a of the text w on -/
def St.first (t : St) (w : List UInt8) (a : Nat) : St × UInt64 × Nat := let r := t.pass none (before w a) w[a]? 0; St.far w.length (w.drop a) a ⟨r.t, r.u, 0, 0⟩ 0 0
/-- what is known before place i is looked at -/
structure Known (R : Rel) (n a i : Nat) (k : UInt64) (t : Nat) : Prop where
  none : k = 0 → ∀ s' t', a ≤ s' → t' < i → ¬ R s' t'
  some : k ≠ 0 → ∃ s, a ≤ s ∧ k.toNat = n + 1 - s ∧ s ≤ t ∧ t < i ∧ R s t ∧ ∀ s' t', a ≤ s' → t' < i → R s' t' → s ≤ s' ∧ (s' = s → t' ≤ t)
theorem far_on (w : List UInt8) (n : Nat) (l : List UInt8) : ∀ j r k t, (St.far n l j r k t).1.on w = r.t.on w := by
  induction l with
  | nil => intro j r k t; rfl
  | cons c l ih =>
    intro j r k t
    have : ∀ k' t', (if r.live < k' ∧ mark n j < k' then (r.t, k', t') else St.far n l (j + 1) (r.t.pass (some c) (some c) l.head? (mark n j)) k' t').1.on w = r.t.on w := by
      intro k' t'; split; rfl; rw [ih, pass_on]
    rw [St.far]; exact this _ _
theorem mark_nat {n l : Nat} (hn : n < 2 ^ 60) : (mark n l).toNat = n + 1 - l := by unfold mark; rw [UInt64.toNat_ofNat']; omega
theorem far_right (w : List UInt8) (T : St) (a : Nat) (hn : w.length < 2 ^ 60) (l : List UInt8) : ∀ (i : Nat) (r : Res) (k : UInt64) (t : Nat), w.drop i = l → i ≤ w.length → a ≤ i → r.t.on w = T.on w →
    Good w r.t (fun l u => a ≤ l ∧ u.toNat < w.length + 1 - l) i → (r.u = true ↔ T.on w i i) → Is r.f (Late (T.on w) (fun l u => a ≤ l ∧ u.toNat < w.length + 1 - l) i) →
    (∀ s t', a ≤ s → s < i → i ≤ t' → T.on w s t' → w.length + 1 - s ≤ r.live.toNat) → Known (T.on w) w.length a i k t →
    let q := St.far w.length l i r k t
    (q.2.1 = 0 → ∀ s' t', a ≤ s' → t' ≤ w.length → ¬ T.on w s' t') ∧ (q.2.1 ≠ 0 → ∃ s, q.2.1.toNat = w.length + 1 - s ∧ s ≤ q.2.2 ∧ Best (T.on w) w.length a s q.2.2) := by
  have up := St.upto w T
  -- the place i is looked at
  have look : ∀ (i : Nat) (r : Res) (k : UInt64) (t : Nat), i ≤ w.length → a ≤ i → (r.u = true ↔ T.on w i i) → Is r.f (Late (T.on w) (fun l u => a ≤ l ∧ u.toNat < w.length + 1 - l) i) → Known (T.on w) w.length a i k t →
      Known (T.on w) w.length a (i + 1) (if larger r.f (if r.u then mark w.length i else 0) != 0 && decide (k ≤ larger r.f (if r.u then mark w.length i else 0)) then larger r.f (if r.u then mark w.length i else 0) else k)
        (if larger r.f (if r.u then mark w.length i else 0) != 0 && decide (k ≤ larger r.f (if r.u then mark w.length i else 0)) then i else t) := by
    intro i r k t hi ha h1 h2 hk
    have hm := mark_nat (l := i) hn
    -- the mark that comes out here belongs to the first match that ends here
    have out : Is (larger r.f (if r.u then mark w.length i else 0)) (fun u => ∃ s, a ≤ s ∧ s ≤ i ∧ T.on w s i ∧ u.toNat < w.length + 1 - s) := by
      refine (h2.or (Is.when r.u (k := mark w.length i) (S := fun u => u.toNat < w.length + 1 - i) fun u => by rw [UInt64.lt_iff_toNat_lt, hm])).congr fun u => ?_
      constructor
      · rintro (⟨s, g1, ⟨g2, g3⟩, g4⟩ | ⟨g1, g2⟩)
        · exact ⟨s, g2, by omega, g4, g3⟩
        · exact ⟨i, ha, Nat.le_refl _, h1.1 g1, g2⟩
      · rintro ⟨s, g1, g2, g3, g4⟩
        rcases Nat.lt_or_eq_of_le g2 with q | q
        · exact .inl ⟨s, q, ⟨g1, g4⟩, g3⟩
        · subst q; exact .inr ⟨h1.2 g3, g4⟩
    generalize larger r.f (if r.u then mark w.length i else 0) = g at out
    have all : ∀ s, a ≤ s → T.on w s i → w.length + 1 - s ≤ g.toNat := by
      intro s g1 g2; refine Nat.le_of_not_lt fun q => ?_
      have := (out g).2 ⟨s, g1, up _ _ g2, g2, q⟩; simp [UInt64.lt_iff_toNat_lt] at this
    have one : g ≠ 0 → ∃ s, a ≤ s ∧ s ≤ i ∧ T.on w s i ∧ g.toNat = w.length + 1 - s := by
      intro q
      have q0 : 0 < g.toNat := Nat.pos_of_ne_zero fun r => q (UInt64.toNat_inj.1 r)
      have e : (g - 1).toNat = g.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 q0)
      obtain ⟨s, g1, g2, g3, g4⟩ := (out (g - 1)).1 (UInt64.lt_iff_toNat_lt.2 (by omega))
      have := all s g1 g3; exact ⟨s, g1, g2, g3, by omega⟩
    by_cases q : (g != 0 && decide (k ≤ g)) = true
    · simp only [q, if_true]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at q
      refine ⟨fun h => absurd h q.1, fun _ => ?_⟩
      obtain ⟨s, g1, g2, g3, g4⟩ := one q.1
      refine ⟨s, g1, g4, g2, by omega, g3, fun s' t' e1 e2 e3 => ?_⟩
      by_cases e4 : t' = i
      · subst e4; have := all s' e1 e3; have := up _ _ e3; exact ⟨by omega, fun _ => Nat.le_refl _⟩
      · by_cases k0 : k = 0
        · exact absurd e3 (hk.none k0 s' t' e1 (by omega))
        · obtain ⟨s2, _, f2, f3, f4, _, f5⟩ := hk.some k0
          have := (f5 s' t' e1 (by omega) e3).1; have := up _ _ e3; exact ⟨by omega, fun _ => by omega⟩
    · simp only [q, Bool.false_eq_true, if_false]
      have q : g = 0 ∨ g.toNat < k.toNat := by
        by_cases r : g = 0
        · exact .inl r
        · right; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, r, not_false_eq_true, true_and] at q; omega
      constructor
      · intro k0 s' t' e1 e2 e3
        by_cases e4 : t' = i
        · subst e4; have big := all s' e1 e3; have := up _ _ e3
          rcases q with q | q
          · rw [q, UInt64.toNat_zero] at big; omega
          · rw [k0] at q; simp at q
        · exact hk.none k0 s' t' e1 (by omega) e3
      · intro k0
        obtain ⟨s, f1, f2, f3, f4, f5, f6⟩ := hk.some k0
        refine ⟨s, f1, f2, f3, by omega, f5, fun s' t' e1 e2 e3 => ?_⟩
        by_cases e4 : t' = i
        · subst e4; have big := all s' e1 e3; have := up _ _ e3
          rcases q with q | q
          · rw [q, UInt64.toNat_zero] at big; omega
          · exact ⟨by omega, fun _ => by omega⟩
        · exact f6 s' t' e1 (by omega) e3
  induction l with
  | nil =>
    intro i r k t hd hi ha _ _ h1 h2 _ hk
    have : i = w.length := by have := congrArg List.length hd; simp at this; omega
    have hk := look i r k t hi ha h1 h2 hk
    simp only [St.far]
    refine ⟨fun h s' t' e1 e2 => hk.none h s' t' e1 (by omega), fun h => ?_⟩
    obtain ⟨s, f1, f2, f3, f4, f5, f6⟩ := hk.some h
    exact ⟨s, f2, f3, f1, by omega, f5, fun s' t' e1 e2 e3 => f6 s' t' e1 (by omega) e3⟩
  | cons c l ih =>
    intro i r k t hd hi ha hr hg h1 h2 h3 hk
    have hlt : i < w.length := by have := congrArg List.length hd; simp at this; omega
    have hc : w[i]? = some c := by have := congrArg List.head? hd; rwa [List.head?_drop] at this
    have hd' : w.drop (i + 1) = l := by rw [← List.drop_drop, hd]; rfl
    have hb : before w (i + 1) = some c := by rw [before, List.take_add_one, hc]; simp
    have hnx : w[i + 1]? = l.head? := by rw [← hd', List.head?_drop]
    have hk := look i r k t hi ha h1 h2 hk
    have hm := mark_nat (l := i) hn
    rw [St.far]; simp only
    generalize (if larger r.f (if r.u then mark w.length i else 0) != 0 && decide (k ≤ larger r.f (if r.u then mark w.length i else 0)) then larger r.f (if r.u then mark w.length i else 0) else k) = k' at hk ⊢
    generalize (if larger r.f (if r.u then mark w.length i else 0) != 0 && decide (k ≤ larger r.f (if r.u then mark w.length i else 0)) then i else t) = t1 at hk ⊢
    by_cases q : r.live < k' ∧ mark w.length i < k'
    · rw [if_pos q]; obtain ⟨q1, q2⟩ := q
      rw [UInt64.lt_iff_toNat_lt] at q1 q2
      refine ⟨fun h => by have h : k' = 0 := h; rw [h] at q1; simp at q1, fun h => ?_⟩
      obtain ⟨s, f1, f2, f3, f4, f5, f6⟩ := hk.some h
      have f4 : t1 ≤ w.length := by omega
      refine ⟨s, f2, f3, f1, f4, f5, fun s' t' e1 e2 e3 => ?_⟩
      show s ≤ s' ∧ (s' = s → t' ≤ t1)
      by_cases e4 : t' < i + 1
      · exact f6 s' t' e1 e4 e3
      · have : k'.toNat > w.length + 1 - s' := by
          by_cases e5 : s' < i
          · have := h3 s' t' e1 e5 (by omega) e3; omega
          · omega
        exact ⟨by omega, fun _ => by omega⟩
    · rw [if_neg q]
      have hE : Is (mark w.length i) (fun u => a ≤ i ∧ u.toNat < w.length + 1 - i) := fun u => by rw [UInt64.lt_iff_toNat_lt, hm]; exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
      obtain ⟨a1, a2, a3⟩ := pass_right w c i hc r.t _ _ hg hE
      have a4 := pass_live w c i hc (some c) l.head? r.t _ _ hg hE
      rw [hb, hnx] at a1 a2 a3; rw [hr] at a2 a3 a4
      refine ih (i + 1) _ k' t1 hd' hlt (by omega) (by rw [pass_on, hr]) a1 a2 a3 (fun s t' e1 e2 e3 e4 => ?_) hk
      have e5 : (UInt64.ofNat (w.length - s)).toNat = w.length - s := by rw [UInt64.toNat_ofNat']; omega
      have := a4 s t' (UInt64.ofNat (w.length - s)) (by omega) (by omega) ⟨e1, by rw [e5]; omega⟩ e4
      rw [UInt64.lt_iff_toNat_lt, e5] at this; omega
/-- **`St.first` finds the first match from place a on, the longest one there, or says that there is none** -/
theorem first_right (w : List UInt8) (T : St) (a : Nat) (hn : w.length < 2 ^ 60) (ha : a ≤ w.length) :
    ((T.first w a).2.1 = 0 → ∀ s t, a ≤ s → t ≤ w.length → ¬ T.on w s t) ∧ ((T.first w a).2.1 ≠ 0 → ∃ s, (T.first w a).2.1.toNat = w.length + 1 - s ∧ s ≤ (T.first w a).2.2 ∧ Best (T.on w) w.length a s (T.first w a).2.2) := by
  obtain ⟨a1, a2, a3⟩ := start_right w a T (fun l u => a ≤ l ∧ u.toNat < w.length + 1 - l) 0 (fun l u h1 h2 => by have := h2.1; omega)
  have up := St.upto w T
  exact far_right w T a hn (w.drop a) a _ 0 0 rfl ha (Nat.le_refl _) (pass_on _ _ _ _ _ _) a1 a2 (Is.zero.congr fun u => ⟨False.elim, fun ⟨l, h1, h2, _⟩ => by have := h2.1; omega⟩)
    (fun s t' h1 h2 => by omega) ⟨fun _ s' t' h1 h2 h3 => by have := up _ _ h3; omega, fun h => absurd rfl h⟩
/-- the pattern without the marks of a run -/
def St.clean : St → St
  | .seq _ _ p q => .seq false 0 p.clean q.clean
  | .alt p q => .alt p.clean q.clean
  | .star _ p => .star 0 p.clean
  | t => t
theorem clean_on (w : List UInt8) (t : St) : t.clean.on w = t.on w := by
  induction t with
  | seq u f p q hp hq => simp only [St.clean, St.on, hp, hq]
  | alt p q hp hq => simp only [St.clean, St.on, hp, hq]
  | star f p hp => simp only [St.clean, St.on, hp]
  | _ => rfl
theorem clean_pass (c a b : Option UInt8) (t : St) : ∀ k, (t.pass c a b k).t.clean = t.clean := by
  induction t with
  | seq u f p q hp hq => intro k; simp only [St.pass, St.clean, hp, hq]
  | alt p q hp hq => intro k; simp only [St.pass, St.clean, hp, hq]
  | star f p hp => intro k; simp only [St.pass, St.clean, hp]
  | _ => intro k; rfl
theorem clean_far (n : Nat) (l : List UInt8) : ∀ j r k t, (St.far n l j r k t).1.clean = r.t.clean := by
  induction l with
  | nil => intro j r k t; rfl
  | cons c l ih =>
    intro j r k t
    have : ∀ k' t', (if r.live < k' ∧ _root_.mark n j < k' then (r.t, k', t') else St.far n l (j + 1) (r.t.pass (some c) (some c) l.head? (_root_.mark n j)) k' t').1.clean = r.t.clean := by
      intro k' t'; split; rfl; rw [ih, clean_pass]
    rw [St.far]; exact this _ _
theorem first_clean (w : List UInt8) (T : St) (a : Nat) : (T.first w a).1.clean = T.clean := by rw [St.first]; exact (clean_far _ _ _ _ _ _).trans (clean_pass _ _ _ _ _)
theorem first_on (w v : List UInt8) (T : St) (a : Nat) : (T.first v a).1.on w = T.on w := by rw [St.first, far_on, pass_on]
/-- The first match of `p` in `w` from place a on, and the longest one that begins there: from which place to which. `firstMatch_some` and `firstMatch_none` say that it is that -/
def firstMatch (p : Pat) (w : List UInt8) (a : Nat) : Option (Nat × Nat) :=
  let q := (p.build.first w a).2
  if q.1 = 0 then none else some (w.length + 1 - q.1.toNat, q.2)
theorem best_build (p : Pat) (w : List UInt8) (n a s t : Nat) (hn : n = w.length) : Best (p.build.on w) n a s t ↔ Best (On w (Fits p)) n a s t := by
  subst hn; simp only [Best, build_on]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨h2, h3⟩, fun s' t' e1 e2 e3 => h4 s' t' e1 e2 e3.2⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.2, fun s' t' e1 e2 e3 => h4 s' t' e1 e2 ⟨e2, e3⟩⟩⟩
theorem firstMatch_some (p : Pat) (w : List UInt8) (a s t : Nat) (hn : w.length < 2 ^ 60) (ha : a ≤ w.length) : firstMatch p w a = some (s, t) ↔ Best (On w (Fits p)) w.length a s t := by
  obtain ⟨h1, h2⟩ := first_right w p.build a hn ha
  rw [← best_build p w _ a s t rfl, firstMatch]
  by_cases q : (p.build.first w a).2.1 = 0
  · simp only [if_pos q, reduceCtorEq, false_iff]; exact fun h => h1 q s t h.1 h.2.1 h.2.2.1
  · obtain ⟨s', e1, e2, e3⟩ := h2 q
    have : w.length + 1 - (p.build.first w a).2.1.toNat = s' := by have := e3.2.1; omega
    simp only [if_neg q, this, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h, h'⟩ => by rw [← h, ← h']; exact e3, fun h => e3.unique h⟩
theorem firstMatch_none (p : Pat) (w : List UInt8) (a : Nat) (hn : w.length < 2 ^ 60) (ha : a ≤ w.length) : firstMatch p w a = none ↔ ∀ s t, a ≤ s → ¬ On w (Fits p) s t := by
  obtain ⟨h1, h2⟩ := first_right w p.build a hn ha
  rw [firstMatch]
  by_cases q : (p.build.first w a).2.1 = 0
  · simp only [if_pos q, true_iff]; exact fun s t h h' => h1 q s t h h'.2.1 ((build_on w p s t).1 h').2
  · obtain ⟨s', e1, e2, e3⟩ := h2 q
    simp only [if_neg q, reduceCtorEq, false_iff]; exact fun h => h s' _ e3.1 ((build_on w p _ _).2 ⟨e3.2.1, e3.2.2.1⟩)
