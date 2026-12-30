-- uses: Seg
/-! ## What a pattern is, and what it fits -/
/-- A pattern. `set`: one byte. `place`: no byte; `h` looks at the byte before and the byte behind it, if there are any. `rep p lo hi`: lo to hi times, `none` is no upper end. `mark`: the empty text; it only says that a group follows. -/
inductive Pat where
  | nothing
  | empty
  | set (s : UInt8 → Bool)
  | place (h : Option UInt8 → Option UInt8 → Bool)
  | mark (n : Nat)
  | seq (p q : Pat)
  | alt (p q : Pat)
  | rep (p : Pat) (lo : Nat) (hi : Option Nat)
/-- `F` n times, one behind the other -/
def Times (F : List UInt8 → List UInt8 → List UInt8 → Prop) : Nat → List UInt8 → List UInt8 → List UInt8 → Prop
  | 0, _, m, _ => m = []
  | n + 1, a, m, b => ∃ k l, m = k ++ l ∧ F a k (l ++ b) ∧ Times F n (a ++ k) l b
/-- the pattern fits the piece `m` of the text `a ++ m ++ b` -/
def Fits : Pat → List UInt8 → List UInt8 → List UInt8 → Prop
  | .nothing, _, _, _ => False
  | .empty, _, m, _ => m = []
  | .set s, _, m, _ => ∃ c, m = [c] ∧ s c = true
  | .place h, a, m, b => m = [] ∧ h a.getLast? b.head? = true
  | .mark _, _, m, _ => m = []
  | .seq p q, a, m, b => ∃ k l, m = k ++ l ∧ Fits p a k (l ++ b) ∧ Fits q (a ++ k) l b
  | .alt p q, a, m, b => Fits p a m b ∨ Fits q a m b
  | .rep p lo hi, a, m, b => ∃ n, lo ≤ n ∧ (∀ h, hi = some h → n ≤ h) ∧ Times (Fits p) n a m b
/-- some piece of the text `l` fits -/
def Contains (p : Pat) (l : List UInt8) : Prop := ∃ a m b, l = a ++ m ++ b ∧ Fits p a m b

/-! ## The same with places in a text `w`
`On w F i j`: `F` holds for the piece from place i to place j. -/
abbrev Rel := Nat → Nat → Prop
def On (w : List UInt8) (F : List UInt8 → List UInt8 → List UInt8 → Prop) : Rel := fun i j => i ≤ j ∧ j ≤ w.length ∧ F (w.take i) ((w.drop i).take (j - i)) (w.drop j)
theorem on_split (w : List UInt8) (F G : List UInt8 → List UInt8 → List UInt8 → Prop) (i j : Nat) :
    On w (fun a m b => ∃ k l, m = k ++ l ∧ F a k (l ++ b) ∧ G (a ++ k) l b) i j ↔ ∃ t, On w F i t ∧ On w G t j := by
  have cut : ∀ t, i ≤ t → t ≤ j → j ≤ w.length → (w.drop i).take (j - i) = (w.drop i).take (t - i) ++ (w.drop t).take (j - t) ∧ (w.drop t).take (j - t) ++ w.drop j = w.drop t ∧ w.take i ++ (w.drop i).take (t - i) = w.take t := by
    intro t h1 h2 h3
    have a1 : j - i = (t - i) + (j - t) := by omega
    have a2 : t = i + (t - i) := by omega
    have a3 : j = t + (j - t) := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, List.take_add, List.drop_drop, ← a2]
    · conv => lhs; rhs; rw [a3, ← List.drop_drop]
      exact List.take_append_drop _ _
    · conv => rhs; rw [a2, List.take_add]
  constructor
  · rintro ⟨h1, h2, k, l, h3, h4, h5⟩
    have hl := congrArg List.length h3; simp at hl
    obtain ⟨c1, c2, c3⟩ := cut (i + k.length) (by omega) (by omega) h2
    have e1 : i + k.length - i = k.length := by omega
    rw [e1] at c1 c3
    have hk : (w.drop i).take k.length = k := by
      have := congrArg (List.take k.length) h3
      rwa [List.take_take, List.take_append_of_le_length (Nat.le_refl _), List.take_length, Nat.min_eq_left (by omega)] at this
    have hr : (w.drop (i + k.length)).take (j - (i + k.length)) = l := by rw [hk, h3] at c1; exact (List.append_cancel_left c1).symm
    refine ⟨i + k.length, ⟨by omega, by omega, ?_⟩, by omega, h2, ?_⟩
    · rw [e1, hk, ← c2, hr]; exact h4
    · rw [hr, ← c3, hk]; exact h5
  · rintro ⟨t, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    obtain ⟨c1, c2, c3⟩ := cut t h1 h4 h5
    exact ⟨by omega, h5, _, _, c1, by rw [c2]; exact h3, by rw [c3]; exact h6⟩
/-- one after the other, and any number of times -/
def Then (R S : Rel) : Rel := fun i j => ∃ t, R i t ∧ S t j
inductive Star (R : Rel) : Rel
  | refl (i) : Star R i i
  | step {i t j} : Star R i t → R t j → Star R i j
def Upto (R : Rel) : Prop := ∀ i j, R i j → i ≤ j
theorem Star.upto {R : Rel} (h : Upto R) : Upto (Star R) := fun i j q => by induction q with
  | refl => exact Nat.le_refl _
  | step _ h2 ih => exact Nat.le_trans ih (h _ _ h2)
/-- if the piece is not empty, there is a last round that is not empty -/
theorem Star.last {R : Rel} (h : Upto R) {i j} (q : Star R i j) : i = j ∨ ∃ t, t < j ∧ Star R i t ∧ R t j := by
  induction q with
  | refl => exact .inl rfl
  | step h1 h2 ih =>
    rename_i t j
    by_cases e : t = j
    · subst e; exact ih
    · exact .inr ⟨t, by have := h _ _ h2; omega, h1, h2⟩

/-! ## A pattern with the marks of a line that is being read
`seq u f p q`: `u` is true if `p` fits the empty text at this place, `f` is the mark that comes out of `p`; `star f p`: the mark that comes out of `p`. -/
inductive St where
  | nothing
  | empty
  | set (s : UInt8 → Bool)
  | place (h : Option UInt8 → Option UInt8 → Bool)
  | mark (n : Nat)
  | seq (u : Bool) (f : UInt64) (p q : St)
  | alt (p q : St)
  | star (f : UInt64) (p : St)
def before (w : List UInt8) (i : Nat) : Option UInt8 := (w.take i).getLast?
/-- what it fits, whatever the marks are -/
def St.on (w : List UInt8) : St → Rel
  | .nothing => fun _ _ => False
  | .empty => fun i j => i = j
  | .set s => fun i j => j = i + 1 ∧ ∃ c, w[i]? = some c ∧ s c = true
  | .place h => fun i j => i = j ∧ h (before w i) w[i]? = true
  | .mark _ => fun i j => i = j
  | .seq _ _ p q => Then (p.on w) (q.on w)
  | .alt p q => fun i j => p.on w i j ∨ q.on w i j
  | .star _ p => Star (p.on w)
theorem St.upto (w : List UInt8) (t : St) : Upto (t.on w) := by
  induction t with
  | nothing => intro i j h; exact h.elim
  | empty => intro i j h; exact Nat.le_of_eq h
  | set s => intro i j h; have := h.1; omega
  | place h => intro i j q; exact Nat.le_of_eq q.1
  | mark n => intro i j h; exact Nat.le_of_eq h
  | seq u f p q hp hq => rintro i j ⟨t, h1, h2⟩; exact Nat.le_trans (hp _ _ h1) (hq _ _ h2)
  | alt p q hp hq => rintro i j (h | h); exact hp _ _ h; exact hq _ _ h
  | star f p hp => exact Star.upto hp
structure Res where
  t : St
  u : Bool
  f : UInt64
  live : UInt64
/-- reads the byte `c` (`none`: starts a new line); the mark `k` comes in before it; after it `a` and `b` are the bytes around the new place; `live` is the largest mark that is still inside or has just come out -/
def St.pass (c a b : Option UInt8) : UInt64 → St → Res
  | _, .nothing => ⟨.nothing, false, 0, 0⟩
  | _, .empty => ⟨.empty, true, 0, 0⟩
  | k, .set s => ⟨.set s, false, if c.any s then k else 0, if c.any s then k else 0⟩
  | _, .place h => ⟨.place h, h a b, 0, 0⟩
  | _, .mark n => ⟨.mark n, true, 0, 0⟩
  | k, .seq u f p q =>
    let r := p.pass c a b k
    let s := q.pass c a b (larger f (if u then k else 0))
    ⟨.seq r.u r.f r.t s.t, r.u && s.u, larger s.f (if s.u then r.f else 0), larger r.live s.live⟩
  | k, .alt p q =>
    let r := p.pass c a b k
    let s := q.pass c a b k
    ⟨.alt r.t s.t, r.u || s.u, larger r.f s.f, larger r.live s.live⟩
  | k, .star f p =>
    let r := p.pass c a b (larger f k)
    ⟨.star r.f r.t, true, r.f, r.live⟩

/-! ### Marks
A mark `k` says: this many starts, all numbers below `k`. `Is k S`: `S` are the numbers below `k`; the larger mark is "or". -/
def Is (k : UInt64) (S : UInt64 → Prop) : Prop := ∀ t, t < k ↔ S t
theorem Is.or {k l S T} (h : Is k S) (h' : Is l T) : Is (larger k l) (fun t => S t ∨ T t) := by
  intro t; show _ ↔ S t ∨ T t; rw [← h t, ← h' t, larger]; simp only [UInt64.lt_iff_toNat_lt]; split <;> omega
theorem Is.zero : Is 0 (fun _ => False) := fun t => by simp [UInt64.lt_iff_toNat_lt]
theorem Is.when {k S} (u : Bool) (h : Is k S) : Is (if u then k else 0) (fun t => u = true ∧ S t) := by
  cases u <;> intro t
  · simp [UInt64.lt_iff_toNat_lt]
  · simpa using h t
theorem Is.congr {k S T} (h : Is k S) (e : ∀ t, S t ↔ T t) : Is k T := fun t => (h t).trans (e t)
/-- `E i`: the mark that comes in at place i. Out of `R` at place i comes what came in before and got through: `Late` without the pieces that are empty at i -/
abbrev In := Nat → UInt64 → Prop
def Late (R : Rel) (E : In) : In := fun i t => ∃ l, l < i ∧ E l t ∧ R l i
def Thru (R : Rel) (E : In) : In := fun i t => ∃ l, l ≤ i ∧ E l t ∧ R l i
theorem thru_late (R : Rel) (E : In) (i t) : Thru R E i t ↔ Late R E i t ∨ (R i i ∧ E i t) := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact .inl ⟨l, h, h2, h3⟩
    · subst h; exact .inr ⟨h3, h2⟩
  · rintro (⟨l, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨l, Nat.le_of_lt h1, h2, h3⟩
    · exact ⟨i, Nat.le_refl _, h2, h1⟩
theorem late_then {R S : Rel} (hR : Upto R) (hS : Upto S) (E : In) (i t) : Late (Then R S) E i t ↔ Late S (Thru R E) i t ∨ (S i i ∧ Late R E i t) := by
  constructor
  · rintro ⟨l, h1, h2, m, h3, h4⟩
    have a1 := hR _ _ h3; have a2 := hS _ _ h4
    by_cases e : m = i
    · subst e; exact .inr ⟨h4, l, h1, h2, h3⟩
    · exact .inl ⟨m, by omega, ⟨l, a1, h2, h3⟩, h4⟩
  · rintro (⟨m, h1, ⟨l, h2, h3, h4⟩, h5⟩ | ⟨h1, l, h2, h3, h4⟩)
    · exact ⟨l, by omega, h3, m, h4, h5⟩
    · exact ⟨l, h2, h3, i, h4, h1⟩
theorem late_star {R : Rel} (hR : Upto R) (E : In) (i t) : Late (Star R) E i t ↔ Late R (Thru (Star R) E) i t := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    rcases h3.last hR with h | ⟨m, h4, h5, h6⟩
    · omega
    · exact ⟨m, h4, ⟨l, Star.upto hR _ _ h5, h2, h5⟩, h6⟩
  · rintro ⟨m, h1, ⟨l, h2, h3, h4⟩, h5⟩
    exact ⟨l, by omega, h3, h4.step h5⟩
/-- the marks are right at place i, if `E` came in before it -/
def Good (w : List UInt8) : St → In → Nat → Prop
  | .seq u f p q, E, i => Good w p E i ∧ Good w q (Thru (p.on w) E) i ∧ (u = true ↔ p.on w i i) ∧ Is f (Late (p.on w) E i)
  | .alt p q, E, i => Good w p E i ∧ Good w q E i
  | .star f p, E, i => Good w p (Thru (Star (p.on w)) E) i ∧ Is f (Late (p.on w) (Thru (Star (p.on w)) E) i)
  | _, _, _ => True
theorem pass_on (w : List UInt8) (c a b : Option UInt8) (t : St) : ∀ k, (t.pass c a b k).t.on w = t.on w := by
  induction t with
  | seq u f p q hp hq => intro k; simp [St.pass, St.on, hp, hq]
  | alt p q hp hq => intro k; simp [St.pass, St.on, hp, hq]
  | star f p hp => intro k; simp [St.pass, St.on, hp]
  | _ => intro k; simp [St.pass, St.on]
/-- reading the byte at place i -/
theorem pass_right (w : List UInt8) (c : UInt8) (i : Nat) (hc : w[i]? = some c) (t : St) : ∀ (E : In) (k : UInt64), Good w t E i → Is k (E i) →
    Good w (t.pass (some c) (before w (i + 1)) w[i + 1]? k).t E (i + 1) ∧ ((t.pass (some c) (before w (i + 1)) w[i + 1]? k).u = true ↔ t.on w (i + 1) (i + 1)) ∧
      Is (t.pass (some c) (before w (i + 1)) w[i + 1]? k).f (Late (t.on w) E (i + 1)) := by
  have none : ∀ R : Rel, (∀ l, l < i + 1 → ¬ R l (i + 1)) → ∀ E : In, Is 0 (Late R E (i + 1)) := fun R h E => Is.zero.congr fun t => ⟨False.elim, fun ⟨l, h1, _, h2⟩ => h l h1 h2⟩
  induction t with
  | nothing => intro E k _ _; exact ⟨trivial, by simp [St.pass, St.on], none _ (fun _ _ h => h) E⟩
  | empty => intro E k _ _; exact ⟨trivial, by simp [St.pass, St.on], none _ (fun l h1 h2 => by simp only [St.on] at h2; omega) E⟩
  | mark n => intro E k _ _; exact ⟨trivial, by simp [St.pass, St.on], none _ (fun l h1 h2 => by simp only [St.on] at h2; omega) E⟩
  | place h => intro E k _ _; exact ⟨trivial, by simp [St.pass, St.on], none _ (fun l h1 h2 => by have := h2.1; omega) E⟩
  | set s =>
    intro E k _ hk; refine ⟨trivial, by simp [St.pass, St.on], ?_⟩
    simp only [St.pass, Option.any_some]
    refine (hk.when (s c)).congr fun t => ⟨fun ⟨h1, h2⟩ => ⟨i, by omega, h2, rfl, c, hc, h1⟩, fun ⟨l, h1, h2, h3, d, h4, h5⟩ => ?_⟩
    obtain rfl : l = i := by omega
    rw [hc] at h4; cases h4; exact ⟨h5, h2⟩
  | seq u f p q hp hq =>
    rintro E k ⟨g1, g2, g3, g4⟩ hk
    have hg : Is (larger f (if u then k else 0)) (Thru (p.on w) E i) := (g4.or (hk.when u)).congr fun t => by rw [thru_late, g3]
    obtain ⟨a1, a2, a3⟩ := hp E k g1 hk
    obtain ⟨b1, b2, b3⟩ := hq _ _ g2 hg
    refine ⟨⟨a1, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [pass_on]; exact b1
    · rw [pass_on]; exact a2
    · rw [pass_on]; exact a3
    · simp only [St.pass, Bool.and_eq_true, a2, b2, St.on]
      exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨m, h1, h2⟩ => by
        have := St.upto w p _ _ h1; have := St.upto w q _ _ h2
        obtain rfl : m = i + 1 := by omega
        exact ⟨h1, h2⟩⟩
    · exact (b3.or (a3.when _)).congr fun t => by rw [b2]; exact (late_then (St.upto w p) (St.upto w q) E _ t).symm
  | alt p q hp hq =>
    rintro E k ⟨g1, g2⟩ hk
    obtain ⟨a1, a2, a3⟩ := hp E k g1 hk
    obtain ⟨b1, b2, b3⟩ := hq E k g2 hk
    refine ⟨⟨a1, b1⟩, by simp only [St.pass, Bool.or_eq_true, a2, b2, St.on], (a3.or b3).congr fun t => ⟨?_, ?_⟩⟩
    · rintro (⟨l, h1, h2, h3⟩ | ⟨l, h1, h2, h3⟩); exact ⟨l, h1, h2, .inl h3⟩; exact ⟨l, h1, h2, .inr h3⟩
    · rintro ⟨l, h1, h2, h3 | h3⟩; exact .inl ⟨l, h1, h2, h3⟩; exact .inr ⟨l, h1, h2, h3⟩
  | star f p hp =>
    rintro E k ⟨g1, g2⟩ hk
    have hg : Is (larger f k) (Thru (Star (p.on w)) E i) := (g2.or hk).congr fun t => by
      rw [thru_late, late_star (St.upto w p)]; exact or_congr_right ⟨fun h => ⟨.refl _, h⟩, fun h => h.2⟩
    obtain ⟨a1, a2, a3⟩ := hp _ _ g1 hg
    refine ⟨⟨?_, ?_⟩, by simp only [St.pass, St.on, true_iff]; exact .refl _, ?_⟩
    · rw [pass_on]; exact a1
    · rw [pass_on]; exact a3
    · exact a3.congr fun t => (late_star (St.upto w p) E _ t).symm
/-- starting at place i, whatever the marks were -/
theorem start_right (w : List UInt8) (i : Nat) (t : St) : ∀ (E : In) (k : UInt64), (∀ l u, l < i → ¬ E l u) →
    Good w (t.pass none (before w i) w[i]? k).t E i ∧ ((t.pass none (before w i) w[i]? k).u = true ↔ t.on w i i) ∧ (t.pass none (before w i) w[i]? k).f = 0 := by
  have z : ∀ (R : Rel) (E : In), (∀ l u, l < i → ¬ E l u) → Is 0 (Late R E i) := fun R E h => Is.zero.congr fun t => ⟨False.elim, fun ⟨l, h1, h2, _⟩ => h l t h1 h2⟩
  have y : ∀ (R : Rel) (E : In), (∀ l u, l < i → ¬ E l u) → ∀ l u, l < i → ¬ Thru R E l u := fun R E h l u h1 ⟨m, h2, h3, _⟩ => h m u (Nat.lt_of_le_of_lt h2 h1) h3
  induction t with
  | seq u f p q hp hq =>
    intro E k hE
    obtain ⟨a1, a2, a3⟩ := hp E k hE
    obtain ⟨b1, b2, b3⟩ := hq (Thru (p.on w) E) (larger f (if u then k else 0)) (y _ _ hE)
    refine ⟨⟨a1, by rw [pass_on]; exact b1, by rw [pass_on]; exact a2, by rw [a3]; exact z _ _ hE⟩, ?_, ?_⟩
    · simp only [St.pass, Bool.and_eq_true, a2, b2, St.on]
      exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨m, h1, h2⟩ => by
        have := St.upto w q _ _ h2; have := St.upto w p _ _ h1
        obtain rfl : m = i := by omega
        exact ⟨h1, h2⟩⟩
    · simp only [St.pass, a3, b3, ite_self]; rfl
  | alt p q hp hq =>
    intro E k hE
    obtain ⟨a1, a2, a3⟩ := hp E k hE
    obtain ⟨b1, b2, b3⟩ := hq E k hE
    exact ⟨⟨a1, b1⟩, by simp only [St.pass, Bool.or_eq_true, a2, b2, St.on], by simp only [St.pass, a3, b3]; rfl⟩
  | star f p hp =>
    intro E k hE
    obtain ⟨a1, a2, a3⟩ := hp (Thru (Star (p.on w)) E) (larger f k) (y _ _ hE)
    exact ⟨⟨by rw [pass_on]; exact a1, by rw [a3]; exact z _ _ (y _ _ hE)⟩, by simp only [St.pass, St.on, true_iff]; exact .refl _, a3⟩
  | _ => intro E k _; refine ⟨trivial, ?_, ?_⟩ <;> simp [St.pass, St.on]

/-! ## From a pattern to its form with marks -/
/-- `t`, and n times `u` behind it -/
def chain (t u : St) : Nat → St
  | 0 => t
  | n + 1 => .seq false 0 (chain t u n) u
def St.rounds (t : St) : Nat → Option Nat → St
  | 0, none => .star 0 t
  | lo + 1, none => .seq false 0 (chain t t lo) (.star 0 t)
  | lo, some hi => if hi < lo then .nothing else match lo, hi with
    | _, 0 => .alt (.seq false 0 t .nothing) .empty
    | 0, hi + 1 => chain (.alt t .empty) (.alt t .empty) hi
    | lo + 1, hi + 1 => chain (chain t t lo) (.alt t .empty) (hi - lo)
def Pat.build : Pat → St
  | .nothing => .nothing
  | .empty => .empty
  | .set s => .set s
  | .place h => .place h
  | .mark n => .mark n
  | .seq p q => .seq false 0 p.build q.build
  | .alt p q => .alt p.build q.build
  | .rep p lo hi => p.build.rounds lo hi
def Turns (R : Rel) : Nat → Rel
  | 0 => fun i j => i = j
  | n + 1 => Then R (Turns R n)
theorem Then.assoc (R S T : Rel) (i j) : Then (Then R S) T i j ↔ Then R (Then S T) i j :=
  ⟨fun ⟨a, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, a, h2, h3⟩, fun ⟨b, h1, a, h2, h3⟩ => ⟨a, ⟨b, h1, h2⟩, h3⟩⟩
theorem Turns.add (R : Rel) (m n : Nat) : ∀ i j, Turns R (m + n) i j ↔ Then (Turns R m) (Turns R n) i j := by
  induction m with
  | zero => intro i j; rw [Nat.zero_add]; exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨a, h1, h2⟩ => by cases h1; exact h2⟩
  | succ m ih =>
    intro i j; rw [Nat.succ_add]
    exact ⟨fun ⟨a, h1, h2⟩ => (Then.assoc _ _ _ _ _).2 ⟨a, h1, (ih _ _).1 h2⟩, fun h => let ⟨a, h1, h2⟩ := (Then.assoc _ _ _ _ _).1 h; ⟨a, h1, (ih _ _).2 h2⟩⟩
theorem Turns.one (R : Rel) (i j) : Turns R 1 i j ↔ R i j := ⟨fun ⟨a, h1, h2⟩ => by cases h2; exact h1, fun h => ⟨j, h, rfl⟩⟩
theorem star_pow (R : Rel) (i j) : Star R i j ↔ ∃ n, Turns R n i j := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ h2 ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, (Turns.add _ _ _ _ _).2 ⟨_, hn, (Turns.one _ _ _).2 h2⟩⟩
  · rintro ⟨n, h⟩; induction n generalizing j with
    | zero => cases h; exact .refl _
    | succ n ih => obtain ⟨a, h1, h2⟩ := (Turns.add R n 1 i j).1 h; exact (ih _ h1).step ((Turns.one _ _ _).1 h2)
theorem chain_on (w t u) (n : Nat) : ∀ i j, (chain t u n).on w i j ↔ Then (t.on w) (Turns (u.on w) n) i j := by
  induction n with
  | zero => intro i j; exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨a, h1, h2⟩ => by cases h2; exact h1⟩
  | succ n ih =>
    intro i j; constructor
    · rintro ⟨a, h1, h2⟩; obtain ⟨b, h3, h4⟩ := (ih _ _).1 h1
      exact ⟨b, h3, (Turns.add _ n 1 _ _).2 ⟨a, h4, (Turns.one _ _ _).2 h2⟩⟩
    · rintro ⟨b, h3, h4⟩; obtain ⟨a, h5, h6⟩ := (Turns.add _ n 1 _ _).1 h4
      exact ⟨a, (ih _ _).2 ⟨b, h3, h5⟩, (Turns.one _ _ _).1 h6⟩
theorem opt_pow (R : Rel) (n : Nat) : ∀ i j, Turns (fun i j => R i j ∨ i = j) n i j ↔ ∃ k, k ≤ n ∧ Turns R k i j := by
  induction n with
  | zero => intro i j; exact ⟨fun h => ⟨0, Nat.le_refl _, h⟩, fun ⟨k, h1, h2⟩ => by cases Nat.le_zero.1 h1; exact h2⟩
  | succ n ih =>
    intro i j; constructor
    · rintro ⟨a, h1 | h1, h2⟩ <;> obtain ⟨k, h3, h4⟩ := (ih _ _).1 h2
      · exact ⟨k + 1, by omega, a, h1, h4⟩
      · cases h1; exact ⟨k, by omega, h4⟩
    · rintro ⟨k, h1, h2⟩
      match k, h2 with
      | 0, h2 => exact ⟨i, .inr rfl, (ih _ _).2 ⟨0, Nat.zero_le _, h2⟩⟩
      | k + 1, ⟨a, h3, h4⟩ => exact ⟨a, .inl h3, (ih _ _).2 ⟨k, by omega, h4⟩⟩
theorem rounds_on (w t) (lo : Nat) (hi : Option Nat) (i j) : (St.rounds t lo hi).on w i j ↔ ∃ n, lo ≤ n ∧ (∀ h, hi = some h → n ≤ h) ∧ Turns (t.on w) n i j := by
  have pre : ∀ lo i j, (chain t t lo).on w i j ↔ Turns (t.on w) (lo + 1) i j := fun lo i j => chain_on w t t lo i j
  have eo : (St.alt t .empty).on w = fun i j => t.on w i j ∨ i = j := rfl
  match lo, hi with
  | 0, none => rw [St.rounds, show (St.star 0 t).on w i j ↔ _ from star_pow _ i j]; simp
  | lo + 1, none =>
    rw [St.rounds, show (St.seq false 0 (chain t t lo) (.star 0 t)).on w i j ↔ Then _ (Star _) i j from Iff.rfl]
    constructor
    · rintro ⟨a, h1, h2⟩; obtain ⟨n, h2⟩ := (star_pow _ _ _).1 h2
      exact ⟨lo + 1 + n, by omega, by simp, (Turns.add _ _ _ _ _).2 ⟨a, (pre _ _ _).1 h1, h2⟩⟩
    · rintro ⟨n, h1, _, h2⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨a, h3, h4⟩ := (Turns.add _ _ _ _ _).1 h2; exact ⟨a, (pre _ _ _).2 h3, (star_pow _ _ _).2 ⟨k, h4⟩⟩
  | lo, some hi =>
    have e : St.rounds t lo (some hi) = if hi < lo then .nothing else match lo, hi with
      | _, 0 => .alt (.seq false 0 t .nothing) .empty
      | 0, hi + 1 => chain (.alt t .empty) (.alt t .empty) hi
      | lo + 1, hi + 1 => chain (chain t t lo) (.alt t .empty) (hi - lo) := by cases lo <;> rfl
    rw [e]; clear e
    by_cases hl : hi < lo
    · rw [if_pos hl]; exact ⟨False.elim, fun ⟨n, h1, h2, _⟩ => by have := h2 _ rfl; omega⟩
    · rw [if_neg hl]
      match lo, hi with
      | lo, 0 =>
        obtain rfl : lo = 0 := by omega
        exact ⟨fun h => ⟨0, by omega, by simp, h.elim (fun ⟨_, _, h⟩ => h.elim) id⟩, fun ⟨n, _, h2, h3⟩ => by cases Nat.le_zero.1 (h2 _ rfl); exact .inr h3⟩
      | 0, hi + 1 =>
        refine (chain_on w _ _ hi i j).trans ?_
        rw [eo]; exact (opt_pow (t.on w) (hi + 1) i j).trans (by simp)
      | lo + 1, hi + 1 =>
        refine (chain_on w _ _ (hi - lo) i j).trans ?_
        rw [eo]; constructor
        · rintro ⟨a, h1, h2⟩; obtain ⟨k, h3, h4⟩ := (opt_pow _ _ _ _).1 h2
          exact ⟨lo + 1 + k, by omega, by intro h q; cases q; omega, (Turns.add _ _ _ _ _).2 ⟨a, (pre _ _ _).1 h1, h4⟩⟩
        · rintro ⟨n, h1, h2, h3⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1; have := h2 _ rfl
          obtain ⟨a, h4, h5⟩ := (Turns.add _ _ _ _ _).1 h3; exact ⟨a, (pre _ _ _).2 h4, (opt_pow _ _ _ _).2 ⟨k, by omega, h5⟩⟩
theorem on_empty (w : List UInt8) (i j) : On w (fun _ m _ => m = []) i j ↔ j ≤ w.length ∧ i = j := by
  constructor
  · rintro ⟨h1, h2, h3⟩; have := congrArg List.length h3; simp at this; omega
  · rintro ⟨h1, rfl⟩; exact ⟨Nat.le_refl _, h1, by simp⟩
/-- the marked form fits the same pieces -/
theorem build_on (w : List UInt8) (p : Pat) : ∀ i j, On w (Fits p) i j ↔ j ≤ w.length ∧ p.build.on w i j := by
  induction p with
  | nothing => exact fun i j => ⟨fun h => h.2.2.elim, fun h => h.2.elim⟩
  | empty => exact on_empty w
  | mark n => exact on_empty w
  | set s =>
    intro i j; constructor
    · rintro ⟨h1, h2, c, h3, h4⟩
      have hl := congrArg List.length h3; simp at hl
      refine ⟨h2, by omega, c, ?_, h4⟩
      have := congrArg (·[0]?) h3; simpa [List.getElem?_take, show 0 < j - i by omega] using this
    · rintro ⟨h1, rfl, c, h3, h4⟩
      refine ⟨by omega, h1, c, ?_, h4⟩
      have hi : i < w.length := by omega
      rw [List.getElem?_eq_getElem hi] at h3; cases h3
      rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hi]; rfl
  | place h =>
    intro i j; constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨_, rfl⟩ := (on_empty w i j).1 ⟨h1, h2, h3⟩
      exact ⟨h2, rfl, by rwa [List.head?_drop] at h4⟩
    · rintro ⟨h1, rfl, h4⟩; exact ⟨Nat.le_refl _, h1, by simp, by rw [List.head?_drop]; exact h4⟩
  | seq p q hp hq =>
    intro i j; refine (on_split w (Fits p) (Fits q) i j).trans ⟨?_, ?_⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨((hq _ _).1 h2).1, t, ((hp _ _).1 h1).2, ((hq _ _).1 h2).2⟩
    · rintro ⟨h0, t, h1, h2⟩; have := St.upto w _ _ _ h2; exact ⟨t, (hp _ _).2 ⟨by omega, h1⟩, (hq _ _).2 ⟨h0, h2⟩⟩
  | alt p q hp hq =>
    intro i j; constructor
    · rintro ⟨h1, h2, h3 | h3⟩; exact ⟨h2, .inl ((hp _ _).1 ⟨h1, h2, h3⟩).2⟩; exact ⟨h2, .inr ((hq _ _).1 ⟨h1, h2, h3⟩).2⟩
    · rintro ⟨h1, h2 | h2⟩
      · have := (hp _ _).2 ⟨h1, h2⟩; exact ⟨this.1, h1, .inl this.2.2⟩
      · have := (hq _ _).2 ⟨h1, h2⟩; exact ⟨this.1, h1, .inr this.2.2⟩
  | rep p lo hi hp =>
    have times : ∀ n i j, On w (Times (Fits p) n) i j ↔ j ≤ w.length ∧ Turns (p.build.on w) n i j := by
      intro n; induction n with
      | zero => exact on_empty w
      | succ n ih =>
        intro i j; refine (on_split w (Fits p) (Times (Fits p) n) i j).trans ⟨?_, ?_⟩
        · rintro ⟨t, h1, h2⟩; exact ⟨((ih _ _).1 h2).1, t, ((hp _ _).1 h1).2, ((ih _ _).1 h2).2⟩
        · rintro ⟨h0, t, h1, h2⟩
          have : t ≤ j := by obtain h := (star_pow (p.build.on w) t j).2 ⟨n, h2⟩; exact Star.upto (St.upto w _) _ _ h
          exact ⟨t, (hp _ _).2 ⟨by omega, h1⟩, (ih _ _).2 ⟨h0, h2⟩⟩
    intro i j; rw [Pat.build, rounds_on]; constructor
    · rintro ⟨h1, h2, n, h3, h4, h5⟩; exact ⟨h2, n, h3, h4, ((times _ _ _).1 ⟨h1, h2, h5⟩).2⟩
    · rintro ⟨h2, n, h3, h4, h5⟩; have := (times _ _ _).2 ⟨h2, h5⟩; exact ⟨this.1, h2, n, h3, h4, this.2.2⟩

/-! ## Reading a whole line, a match may begin everywhere -/
/-- `l` is still to be read, `a` is the byte before it -/
def St.scan : List UInt8 → Res → St × Bool
  | [], r => (r.t, r.u || r.f != 0)
  | c :: l, r => if r.u || r.f != 0 then (r.t, true) else St.scan l (r.t.pass (some c) (some c) l.head? 1)
def St.search (t : St) (l : List UInt8) : St × Bool := St.scan l (t.pass none none l.head? 0)
theorem scan_on (w : List UInt8) (l : List UInt8) : ∀ r : Res, (St.scan l r).1.on w = r.t.on w := by
  induction l with
  | nil => intro r; rfl
  | cons c l ih => intro r; rw [St.scan]; split; rfl; rw [ih, pass_on]
theorem search_on (w l : List UInt8) (t : St) : (t.search l).1.on w = t.on w := by rw [St.search, scan_on, pass_on]
theorem scan_right (w : List UInt8) (t : St) (l : List UInt8) : ∀ (i : Nat) (r : Res), w.drop i = l → i ≤ w.length → r.t.on w = t.on w → Good w r.t (fun _ k => k < 1) i → (r.u = true ↔ t.on w i i) →
    Is r.f (Late (t.on w) (fun _ k => k < 1) i) → ((St.scan l r).2 = true ↔ ∃ s j, i ≤ j ∧ j ≤ w.length ∧ t.on w s j) := by
  have hit : ∀ i (r : Res), (r.u = true ↔ t.on w i i) → Is r.f (Late (t.on w) (fun _ k => k < 1) i) → ((r.u || r.f != 0) = true ↔ ∃ s, t.on w s i) := by
    intro i r h1 h2
    have h0 : (r.f != 0) = true ↔ Late (t.on w) (fun _ k => k < 1) i 0 := by
      rw [← h2 0]; simp only [bne_iff_ne, ne_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
    rw [Bool.or_eq_true, h1, h0]; constructor
    · rintro (h | ⟨s, _, _, h⟩); exact ⟨_, h⟩; exact ⟨_, h⟩
    · rintro ⟨s, h⟩; have := St.upto w t _ _ h
      rcases Nat.lt_or_eq_of_le this with q | q
      · exact .inr ⟨s, q, (by decide : (0 : UInt64) < 1), h⟩
      · subst q; exact .inl h
  induction l with
  | nil =>
    intro i r hd hi hr _ h1 h2
    have : i = w.length := by have := congrArg List.length hd; simp at this; omega
    rw [St.scan, hit i r h1 h2]; subst this
    exact ⟨fun ⟨s, h⟩ => ⟨s, _, Nat.le_refl _, Nat.le_refl _, h⟩, fun ⟨s, j, h3, h4, h⟩ => by cases Nat.le_antisymm h3 h4; exact ⟨s, h⟩⟩
  | cons c l ih =>
    intro i r hd hi hr hg h1 h2
    have hlt : i < w.length := by have := congrArg List.length hd; simp at this; omega
    have hc : w[i]? = some c := by have := congrArg List.head? hd; rwa [List.head?_drop] at this
    have hd' : w.drop (i + 1) = l := by rw [← List.drop_drop, hd]; rfl
    have hb : before w (i + 1) = some c := by rw [before, List.take_add_one, hc]; simp
    have hn : w[i + 1]? = l.head? := by rw [← hd', List.head?_drop]
    rw [St.scan]
    by_cases q : (r.u || r.f != 0) = true
    · rw [if_pos q]; obtain ⟨s, h⟩ := (hit i r h1 h2).1 q
      simp only [true_iff]; exact ⟨s, i, Nat.le_refl _, hi, h⟩
    · rw [if_neg q]
      obtain ⟨a1, a2, a3⟩ := pass_right w c i hc r.t (fun _ k => k < 1) 1 hg (fun _ => Iff.rfl)
      rw [hb, hn] at a1 a2 a3; rw [hr] at a2 a3
      rw [ih (i + 1) _ hd' hlt (by rw [pass_on, hr]) a1 a2 a3]
      constructor
      · rintro ⟨s, j, h3, h4, h⟩; exact ⟨s, j, by omega, h4, h⟩
      · rintro ⟨s, j, h3, h4, h⟩
        by_cases e : j = i
        · subst e; exact absurd ((hit _ r h1 h2).2 ⟨s, h⟩) q
        · exact ⟨s, j, by omega, h4, h⟩
theorem search_right (w : List UInt8) (t : St) : (t.search w).2 = true ↔ ∃ s j, j ≤ w.length ∧ t.on w s j := by
  obtain ⟨a1, a2, a3⟩ := start_right w 0 t (fun _ k => k < 1) 0 (fun l _ h => absurd h (Nat.not_lt_zero l))
  have hn : w[0]? = w.head? := by cases w <;> rfl
  rw [show before w 0 = none from rfl, hn] at a1 a2 a3
  rw [St.search, scan_right w t w 0 _ rfl (Nat.zero_le _) (pass_on _ _ _ _ _ _) a1 a2 (by rw [a3]; exact Is.zero.congr fun t => ⟨False.elim, fun ⟨l, h, _⟩ => by omega⟩)]
  simp
theorem contains_on (p : Pat) (w : List UInt8) : Contains p w ↔ ∃ s j, On w (Fits p) s j := by
  constructor
  · rintro ⟨a, m, b, rfl, h⟩
    have e1 : (a ++ m ++ b).take a.length = a := by rw [List.append_assoc, List.take_left]
    have e2 : ((a ++ m ++ b).drop a.length).take m.length = m := by rw [List.append_assoc, List.drop_left, List.take_left]
    have e3 : (a ++ m ++ b).drop (a.length + m.length) = b := by rw [← List.length_append, List.drop_left]
    exact ⟨a.length, a.length + m.length, by omega, by simp, by rw [Nat.add_sub_cancel_left, e1, e2, e3]; exact h⟩
  · rintro ⟨i, j, h1, h2, h3⟩
    refine ⟨_, _, _, ?_, h3⟩
    have : j = i + (j - i) := by omega
    conv => rhs; rhs; rw [this, ← List.drop_drop]
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
/-- **The scan finds a match exactly if there is one**, for every `t` that has the form of `p` and any marks -/
theorem search_contains (p : Pat) (t : St) (w : List UInt8) (h : t.on w = p.build.on w) : (t.search w).2 = true ↔ Contains p w := by
  rw [search_right, contains_on, h]; simp only [build_on]
instance (p : Pat) (l : List UInt8) : Decidable (Contains p l) := decidable_of_iff _ (search_contains p p.build l rfl)
