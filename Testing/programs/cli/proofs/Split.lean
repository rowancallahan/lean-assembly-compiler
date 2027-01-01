-- uses: Longest
/-! ## Where a part of a match ends: one pass over the text
A part `a` begins at place i, a rest `r` comes behind it, and both together match up to place j. The part runs from i on; whenever it can end at a place l, the mark l + 1 goes into the rest. What comes out of the rest at j is the largest such mark. -/
/-- the last `m` parts of a row ((a b) c), as a relation -/
def St.tailOn (w : List UInt8) : Nat → St → Rel
  | m + 1, .seq _ _ p q => Then (p.tailOn w m) (q.on w)
  | _, _ => fun i j => i = j
/-- the last `m` parts read a byte; `y`: the mark that comes out of the part before them -/
def St.feed (c a b : Option UInt8) (y : UInt64) : Nat → St → St × UInt64
  | m + 1, .seq u f p q =>
    let r := p.feed c a b y m
    let s := q.pass c a b f
    (.seq u r.2 r.1 s.t, larger s.f (if s.u then r.2 else 0))
  | _, t => (t, y)
theorem tailOn_upto (w : List UInt8) (m : Nat) : ∀ t : St, Upto (t.tailOn w m) := by
  induction m with
  | zero => intro t i j h; cases t <;> exact Nat.le_of_eq h
  | succ m ih => intro t; cases t with
    | seq u f p q => rintro i j ⟨k, h1, h2⟩; exact Nat.le_trans (ih p _ _ h1) (St.upto w q _ _ h2)
    | _ => intro i j h; exact Nat.le_of_eq h
/-- the marks of the last `m` parts are right at place i, if `E` came out of the part before them -/
def Fed (w : List UInt8) : Nat → St → In → Nat → Prop
  | m + 1, .seq _ f p q, E, i => Fed w m p E i ∧ Good w q (Thru (p.tailOn w m) E) i ∧ Is f (Thru (p.tailOn w m) E i)
  | _, _, _, _ => True
theorem thru_then (R S : Rel) (hR : Upto R) (hS : Upto S) (E : In) (i t) : Thru (Then R S) E i t ↔ Thru S (Thru R E) i t := by
  constructor
  · rintro ⟨l, h1, h2, m, h3, h4⟩; exact ⟨m, hS _ _ h4, ⟨l, hR _ _ h3, h2, h3⟩, h4⟩
  · rintro ⟨m, h1, ⟨l, h2, h3, h4⟩, h5⟩; exact ⟨l, by omega, h3, m, h4, h5⟩
theorem thru_eq (E : In) (i t) : Thru (fun i j => i = j) E i t ↔ E i t :=
  ⟨fun ⟨l, _, h, e⟩ => by cases e; exact h, fun h => ⟨i, Nat.le_refl _, h, rfl⟩⟩
theorem feed_on (w : List UInt8) (c a b : Option UInt8) (y : UInt64) (m : Nat) : ∀ t : St, (t.feed c a b y m).1.on w = t.on w ∧ ∀ n, (t.feed c a b y m).1.tailOn w n = t.tailOn w n := by
  induction m with
  | zero => intro t; cases t <;> exact ⟨rfl, fun _ => rfl⟩
  | succ m ih => intro t; cases t with
    | seq u f p q => exact ⟨by simp only [St.feed, St.on, (ih p).1, pass_on], fun n => by cases n with | zero => rfl | succ n => simp only [St.feed, St.tailOn, (ih p).2, pass_on]⟩
    | _ => exact ⟨rfl, fun _ => rfl⟩
/-- what comes out of a step, from what is known of `pass` for the last part -/
theorem out_step {w : List UInt8} {R S : Rel} (hR : Upto R) (hS : Upto S) {E : In} {i : Nat} {f y : UInt64} {u : Bool} (hf : Is f (Late S (Thru R E) i)) (hu : u = true ↔ S i i) (hy : Is y (Thru R E i)) : Is (larger f (if u then y else 0)) (Thru (Then R S) E i) :=
  (hf.or (hy.when u)).congr fun t => by rw [thru_then R S hR hS, thru_late S (Thru R E), hu]
theorem feed_right (w : List UInt8) (c : UInt8) (i : Nat) (hc : w[i]? = some c) (y : UInt64) (E : In) (hy : Is y (E (i + 1))) (m : Nat) : ∀ t : St, Fed w m t E i →
    Fed w m (t.feed (some c) (before w (i + 1)) w[i + 1]? y m).1 E (i + 1) ∧ Is (t.feed (some c) (before w (i + 1)) w[i + 1]? y m).2 (Thru (t.tailOn w m) E (i + 1)) := by
  induction m with
  | zero => intro t _; cases t <;> exact ⟨trivial, hy.congr fun u => (thru_eq E _ u).symm⟩
  | succ m ih => intro t h; cases t with
    | seq u f p q =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨a1, a2⟩ := ih p h1
      obtain ⟨b1, b2, b3⟩ := pass_right w c i hc q _ f h2 h3
      refine ⟨⟨a1, ?_, ?_⟩, out_step (w := w) (tailOn_upto w m p) (St.upto w q) b3 b2 a2⟩
      · rw [(feed_on w _ _ _ _ m p).2]; exact b1
      · rw [(feed_on w _ _ _ _ m p).2]; exact a2
    | _ => exact ⟨trivial, hy.congr fun u => (thru_eq E _ u).symm⟩
theorem feed_start (w : List UInt8) (i : Nat) (y : UInt64) (E : In) (h0 : ∀ l u, l < i → ¬ E l u) (hy : Is y (E i)) (m : Nat) : ∀ t : St,
    Fed w m (t.feed none (before w i) w[i]? y m).1 E i ∧ Is (t.feed none (before w i) w[i]? y m).2 (Thru (t.tailOn w m) E i) := by
  induction m with
  | zero => intro t; cases t <;> exact ⟨trivial, hy.congr fun u => (thru_eq E _ u).symm⟩
  | succ m ih => intro t; cases t with
    | seq u f p q =>
      obtain ⟨a1, a2⟩ := ih p
      have h0' : ∀ l u, l < i → ¬ Thru (p.tailOn w m) E l u := fun l u hl ⟨k, h1, h2, _⟩ => h0 k u (by omega) h2
      obtain ⟨b1, b2, b3⟩ := start_right w i q (Thru (p.tailOn w m) E) f h0'
      have b4 : Is (q.pass none (before w i) w[i]? f).f (Late (q.on w) (Thru (p.tailOn w m) E) i) := by rw [b3]; exact Is.zero.congr fun t => ⟨False.elim, fun ⟨l, h1, h2, _⟩ => h0' l t h1 h2⟩
      refine ⟨⟨a1, ?_, ?_⟩, out_step (w := w) (tailOn_upto w m p) (St.upto w q) b4 b2 a2⟩
      · rw [(feed_on w _ _ _ _ m p).2]; exact b1
      · rw [(feed_on w _ _ _ _ m p).2]; exact a2
    | _ => exact ⟨trivial, hy.congr fun u => (thru_eq E _ u).symm⟩
/-! ### The pass -/
/-- `n` bytes from place `l` on; `f`: the mark that goes into the part, `g`: what came out of the rest at `l` -/
def St.cutGo (w : List UInt8) (m : Nat) : Nat → Nat → UInt64 → St → St → UInt64 → St × St × UInt64
  | 0, _, _, a, r, g => (a, r, g)
  | n + 1, l, f, a, r, _ =>
    let u := a.pass w[l]? (before w (l + 1)) w[l + 1]? f
    let y : UInt64 := if u.f == 0 then 0 else UInt64.ofNat (l + 2)
    let v := r.feed w[l]? (before w (l + 1)) w[l + 1]? y m
    St.cutGo w m n (l + 1) 0 u.t v.1 v.2
/-- `ne`: the part must not be empty -/
def St.cut (w : List UInt8) (ne : Bool) (m i j : Nat) (a r : St) : St × St × UInt64 :=
  let u := a.pass none (before w i) w[i]? 0
  let y : UInt64 := if u.u && !ne then UInt64.ofNat (i + 1) else 0
  let v := r.feed none (before w i) w[i]? y m
  St.cutGo w m (j - i) i 1 u.t v.1 v.2
/-- the marks that go into the rest -/
def Ends (A : Rel) (ne : Bool) (i : Nat) : In := fun l u => i ≤ l ∧ A i l ∧ (ne = true → i < l) ∧ u.toNat ≤ l
def atStart (i : Nat) : In := fun l u => l = i ∧ u = 0
theorem cutGo_right (w : List UInt8) (hw : w.length < 2 ^ 59) (A : Rel) (R : Rel) (m i : Nat) (ne : Bool) (n : Nat) : ∀ (l : Nat) (f : UInt64) (a r : St) (g : UInt64), i ≤ l → l + n ≤ w.length → f = (if l = i then 1 else 0) → a.on w = A → r.tailOn w m = R →
    Good w a (atStart i) l → Fed w m r (Ends A ne i) l → Is g (Thru R (Ends A ne i) l) → Is (St.cutGo w m n l f a r g).2.2 (Thru R (Ends A ne i) (l + n)) := by
  induction n with
  | zero => intro l f a r g _ _ _ _ _ _ _ h; exact h
  | succ n ih =>
    intro l f a r g h1 h2 hf ha hr h3 h4 _
    have hc : w[l]? = some w[l] := List.getElem?_eq_getElem (by omega)
    have hF : Is f (atStart i l) := by
      rw [hf]; intro t; show _ ↔ (l = i ∧ t = 0)
      rw [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
      by_cases q : l = i
      · rw [if_pos q]; show _ < 1 ↔ _ ∧ _ = 0; omega
      · rw [if_neg q]; show _ < 0 ↔ _; omega
    obtain ⟨a1, _, a3⟩ := pass_right w w[l] l hc a (atStart i) f h3 hF
    have uon := (pass_on w (some w[l]) (before w (l + 1)) w[l + 1]? a f).trans ha
    rw [St.cutGo, hc]
    generalize a.pass (some w[l]) (before w (l + 1)) w[l + 1]? f = u at *
    have hy : Is (if u.f == 0 then 0 else UInt64.ofNat (l + 2)) (Ends A ne i (l + 1)) := by
      have e : u.f ≠ 0 ↔ A i (l + 1) := by
        have := a3 0
        rw [ha] at this
        have z : (0 : UInt64) < u.f ↔ u.f ≠ 0 := by rw [UInt64.lt_iff_toNat_lt, ne_eq, ← UInt64.toNat_inj]; simp; omega
        rw [← z, this]
        exact ⟨fun ⟨k, _, ⟨e1, _⟩, e2⟩ => by rw [← e1]; exact e2, fun h => ⟨i, by omega, ⟨rfl, rfl⟩, h⟩⟩
      intro t
      by_cases q : u.f = 0
      · rw [if_pos (by simpa using q)]
        refine ⟨fun h => by simp [UInt64.lt_iff_toNat_lt] at h, fun ⟨_, h, _⟩ => absurd (e.2 h) (by simpa using q)⟩
      · rw [if_neg (by simpa using q), UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact ⟨fun h => ⟨by omega, e.1 q, fun _ => by omega, by omega⟩, fun ⟨_, _, _, h⟩ => by omega⟩
    obtain ⟨b1, b2⟩ := feed_right w w[l] l hc _ _ hy m r h4
    have ron := (feed_on w (some w[l]) (before w (l + 1)) w[l + 1]? (if u.f == 0 then 0 else UInt64.ofNat (l + 2)) m r).2 m
    rw [show l + (n + 1) = l + 1 + n by omega]
    exact ih (l + 1) 0 _ _ _ (by omega) (by omega) (by rw [if_neg (by omega)]) uon (by rw [ron, hr]) a1 b1 (by rw [← hr]; exact b2)
/-- **what the pass finds**: 0, and there is no place; or the largest one, plus 1 -/
theorem cut_right (w : List UInt8) (hw : w.length < 2 ^ 59) (ne : Bool) (m i j : Nat) (hij : i ≤ j) (hj : j ≤ w.length) (a r : St) :
    let g := (St.cut w ne m i j a r).2.2
    let P := fun k => i ≤ k ∧ k ≤ j ∧ (ne = true → i < k) ∧ a.on w i k ∧ r.tailOn w m k j
    (g = 0 ∧ ∀ k, ¬ P k) ∨ ∃ k, g.toNat = k + 1 ∧ P k ∧ ∀ l, P l → l ≤ k := by
  intro g P
  have E0 : ∀ l u, l < i → ¬ Ends (a.on w) ne i l u := fun l u h h' => by have := h'.1; omega
  obtain ⟨a1, a2, _⟩ := start_right w i a (atStart i) 0 (fun l u h h' => by have := h'.1; omega)
  have hy : Is (if (a.pass none (before w i) w[i]? 0).u && !ne then UInt64.ofNat (i + 1) else 0) (Ends (a.on w) ne i i) := by
    intro t
    by_cases q : ((a.pass none (before w i) w[i]? 0).u && !ne) = true
    · rw [if_pos q, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
      exact ⟨fun h => ⟨Nat.le_refl _, a2.1 q.1, fun h => (by rw [q.2] at h; exact absurd h (by decide)), by omega⟩, fun ⟨_, _, _, h⟩ => by omega⟩
    · rw [if_neg q]
      refine ⟨fun h => by simp [UInt64.lt_iff_toNat_lt] at h, fun ⟨_, h1, h2, _⟩ => absurd ?_ q⟩
      cases ne
      · simp [a2.2 h1]
      · have := h2 rfl; omega
  obtain ⟨b1, b2⟩ := feed_start w i _ _ E0 hy m r
  have on := (feed_on w none (before w i) w[i]? (if (a.pass none (before w i) w[i]? 0).u && !ne then UInt64.ofNat (i + 1) else 0) m r).2 m
  have G : Is g (Thru (r.tailOn w m) (Ends (a.on w) ne i) j) := by
    have := cutGo_right w hw (a.on w) (r.tailOn w m) m i ne (j - i) i 1 _ _ _ (Nat.le_refl _) (by omega) (by simp) (pass_on w _ _ _ a 0) on a1 b1 b2
    rwa [show i + (j - i) = j by omega] at this
  have R : ∀ u : UInt64, u < g ↔ ∃ k, P k ∧ u.toNat ≤ k := fun u => (G u).trans
    ⟨fun ⟨k, h1, ⟨h2, h3, h4, h5⟩, h6⟩ => ⟨k, ⟨h2, h1, h4, h3, h6⟩, h5⟩, fun ⟨k, ⟨h2, h1, h4, h3, h6⟩, h5⟩ => ⟨k, h1, ⟨h2, h3, h4, h5⟩, h6⟩⟩
  by_cases q : g = 0
  · refine .inl ⟨q, fun k hk => ?_⟩
    have := (R 0).2 ⟨k, hk, by simp⟩; rw [q] at this; simp [UInt64.lt_iff_toNat_lt] at this
  · have g0 : g.toNat ≠ 0 := fun h => q (UInt64.toNat_inj.1 h)
    have e : (g - 1).toNat = g.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
    obtain ⟨k, hk, h1⟩ := (R (g - 1)).1 (by rw [UInt64.lt_iff_toNat_lt, e]; omega)
    have up : ∀ l, P l → l + 1 ≤ g.toNat := fun l hl => by
      have hb := hl.2.1
      have := (R (UInt64.ofNat l)).2 ⟨l, hl, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _⟩
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this
    have := up k hk
    exact .inr ⟨k, by omega, hk, fun l hl => by have := up l hl; omega⟩
