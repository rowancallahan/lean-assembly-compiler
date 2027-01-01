-- uses: Longest Split
/-! ## Where the groups of a pattern matched
The rule of POSIX: a pattern is a row of parts, one after the other. Of all ways to match the text i .. j - 1, take the one where the first part is as long as possible; then, of these, the one where the second part is, and so on. Of `p|q`, `p` counts if it can match. A repetition is a row of rounds; a round that is not needed is not empty (XBD 9.3.6: `x{1,2}` is `x` and then "`x` or the empty text", and of the empty text the second side counts, so `x`'s groups keep what the round before gave). A group in a repetition: the last round counts; each round forgets the groups inside it. -/
/-- where a group matched -/
abbrev Where := Nat × Nat
/-- the largest k so that `a` fits from i to k and `b` from k to j; `ne`: `a` must not be empty there. `longest_right` says that it is that -/
def longest (w : List UInt8) (ne : Bool) (a b : St) (i j : Nat) : Nat := (St.cut w ne 1 i j a (.seq false 0 .empty b)).2.2.toNat - 1
def fits (w : List UInt8) (p : St) (i j : Nat) : Bool := (St.cut w false 0 i j p .empty).2.2 != 0
/-- one after the other -/
def rowOf : List St → St
  | [] => .empty
  | a :: L => .seq false 0 a (rowOf L)
/-- the parts of a row, each with what it finds between two places; `s`: the place that is known so far -/
def inRow (w : List UInt8) : List (St × (Nat → Nat → Where → Where)) → Nat → Nat → Where → Where
  | [], _, _, s => s
  | [(_, f)], i, j, s => f i j s
  | (a, f) :: L, i, j, s => let k := longest w false a (rowOf (L.map (·.1))) i j; inRow w L k j (f i k s)
/-- the rounds of a repetition of `p`, at most `n` -/
def roundsIn (w : List UInt8) (p t : St) (f : Nat → Nat → Where → Where) : Nat → Nat → Nat → Where → Where
  | 0, _, _, s => s
  | n + 1, i, j, s => if i < j then let k := longest w true p t i j; roundsIn w p t f n k j (f i k s) else s
/-- is the group with the mark `v` in here? -/
def St.has (v : Nat) : St → Bool
  | .mark n => n == v
  | .seq _ _ p q => p.has v || q.has v
  | .alt p q => p.has v || q.has v
  | .star _ p => p.has v
  | _ => false
/-- is it the empty text? -/
def St.isEmpty : St → Bool
  | .empty => true
  | _ => false
/-- the parts of a pattern, and what each of them finds of the group with the mark `v`; a group that is entered forgets where the groups inside it were before -/
def St.parts (w : List UInt8) (v : Nat) : St → List (St × (Nat → Nat → Where → Where))
  | .seq u f (.mark n) g => [(.seq u f (.mark n) g, fun i j s => inRow w (g.parts w v) i j (if n = v then (i, j) else if g.has v then (0, 0) else s))]
  | .seq _ _ p q => p.parts w v ++ [(q, inRow w (q.parts w v))]
  | .alt p q => [(.alt p q, fun i j s => if i = j ∧ q.isEmpty then s else if fits w p i j then inRow w (p.parts w v) i j s else inRow w (q.parts w v) i j s)]
  | .star f p => [(.star f p, fun i j s => roundsIn w p (.star f p) (inRow w (p.parts w v)) (j - i) i j s)]
  | t => [(t, fun _ _ s => s)]
/-- the largest mark below v, 0 if there is none -/
def St.under (v : Nat) : St → Nat
  | .mark n => if n < v then n else 0
  | .seq _ _ p q => max (p.under v) (q.under v)
  | .alt p q => max (p.under v) (q.under v)
  | .star _ p => p.under v
  | _ => 0
/-- the mark of group number k: the first `(` has the most text behind it, so the largest mark; 0 if there is no such group -/
def St.nth (t : St) : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => t.nth k (t.under v)
def Pat.markOf (p : Pat) (k : Nat) : Nat := p.build.nth k (2 ^ 40)
/-- where group number k matched, if the pattern matched the text i .. j - 1 of the line w; (0, 0) if it had no part in the match -/
def Pat.group (p : Pat) (w : List UInt8) (k i j : Nat) : Where := if p.markOf k = 0 then (0, 0) else inRow w (p.build.parts w (p.markOf k)) i j (0, 0)

/-! ### The largest place -/
def Largest (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ l, P l → l ≤ k
theorem Largest.unique {P k l} (h : Largest P k) (h' : Largest P l) : k = l := Nat.le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
/-- where `a` can end -/
def Split (w : List UInt8) (ne : Bool) (A B : Rel) (i j k : Nat) : Prop := i ≤ k ∧ k ≤ j ∧ (ne = true → i < k) ∧ A i k ∧ B k j
theorem tail_one (w : List UInt8) (b : St) (i j : Nat) : (St.seq false 0 .empty b).tailOn w 1 i j ↔ b.on w i j :=
  ⟨fun ⟨_, h, h'⟩ => by have h : i = _ := h; rw [h]; exact h', fun h => ⟨i, rfl, h⟩⟩
theorem longest_right (w : List UInt8) (hw : w.length < 2 ^ 59) (ne : Bool) (a b : St) (i j : Nat) (hij : i ≤ j) (hj : j ≤ w.length) (h : ∃ k, Split w ne (a.on w) (b.on w) i j k) :
    Largest (Split w ne (a.on w) (b.on w) i j) (longest w ne a b i j) := by
  have := cut_right w hw ne 1 i j hij hj a (.seq false 0 .empty b)
  simp only [tail_one] at this
  rcases this with ⟨_, h1⟩ | ⟨k, h1, h2, h3⟩
  · obtain ⟨k, hk⟩ := h; exact absurd hk (h1 k)
  · rw [longest, h1]; exact ⟨h2, h3⟩
theorem fits_right (w : List UInt8) (hw : w.length < 2 ^ 59) (p : St) (i j : Nat) (hij : i ≤ j) (hj : j ≤ w.length) : fits w p i j = true ↔ p.on w i j := by
  have := cut_right w hw false 0 i j hij hj p .empty
  rw [fits, bne_iff_ne]
  rcases this with ⟨h0, h1⟩ | ⟨k, h1, h2, h3⟩
  · exact ⟨fun h => absurd h0 h, fun h => absurd ⟨hij, Nat.le_refl _, (fun h => by cases h), h, rfl⟩ (h1 j)⟩
  · refine ⟨fun _ => ?_, fun _ h => by rw [h] at h1; simp at h1⟩
    have e : k = j := h2.2.2.2.2
    rw [← e]; exact h2.2.2.2.1
/-! ### The same parts, seen from the end of the row -/
/-- a row of two parts or more -/
def St.linked : St → Bool
  | .seq _ _ (.mark _) _ => false
  | .seq _ _ _ _ => true
  | _ => false
/-- without the last m parts -/
def St.lefts : Nat → St → St
  | m + 1, .seq _ _ p _ => p.lefts m
  | _, t => t
def St.second : St → St
  | .seq _ _ _ q => q
  | t => t
/-- the last part -/
def St.lastPart (t : St) : St := if t.linked then t.second else t
theorem lastPart_one (t : St) (h : t.linked = false) : t.lastPart = t := by unfold St.lastPart; rw [h]; rfl
theorem lastPart_row (u f) (p q : St) (h : (St.seq u f p q).linked = true) : (St.seq u f p q).lastPart = q := by unfold St.lastPart; rw [h]; rfl
/-- how many parts -/
def St.count : St → Nat
  | .seq _ _ (.mark _) _ => 1
  | .seq _ _ p _ => p.count + 1
  | _ => 1
def St.into (w : List UInt8) (v : Nat) (t : St) : Nat → Nat → Where → Where := inRow w (t.parts w v)
theorem parts_linked (w v u f) (p q : St) (h : (St.seq u f p q).linked = true) : (St.seq u f p q).parts w v = p.parts w v ++ [(q, q.into w v)] ∧ (St.seq u f p q).count = p.count + 1 := by
  cases p <;> first | exact ⟨rfl, rfl⟩ | cases h
theorem parts_single (w v) (t : St) (h : t.linked = false) : t.parts w v = [(t, t.into w v)] ∧ t.count = 1 := by
  cases t with
  | seq u f p q => cases p <;> first | exact ⟨rfl, rfl⟩ | cases h
  | _ => exact ⟨rfl, rfl⟩
theorem linked_seq (t : St) (h : t.linked = true) : ∃ u f p q, t = .seq u f p q := by cases t with | seq u f p q => exact ⟨u, f, p, q, rfl⟩ | _ => cases h
theorem count_eq (w v) (t : St) : (t.parts w v).length = t.count := by
  induction t with
  | seq u f p q hp hq =>
    cases h : (St.seq u f p q).linked
    · rw [(parts_single w v _ h).1, (parts_single w v _ h).2]; rfl
    · rw [(parts_linked w v u f p q h).1, (parts_linked w v u f p q h).2, List.length_append, hp]; rfl
  | _ => rfl
theorem count_pos (t : St) : 0 < t.count := by
  cases h : t.linked
  · rw [(parts_single [] 0 t h).2]; decide
  · obtain ⟨u, f, p, q, rfl⟩ := linked_seq t h; rw [(parts_linked [] 0 u f p q h).2]; omega
/-- the last m of the list -/
def lastOf (m : Nat) (L : List α) : List α := L.drop (L.length - m)
theorem lastOf_all (L : List α) : lastOf L.length L = L := by simp [lastOf]
/-- **the last m + 1 parts are: a part, and the last m parts** -/
theorem lastOf_parts (w v) (m : Nat) : ∀ t : St, m < t.count →
    lastOf (m + 1) (t.parts w v) = ((t.lefts m).lastPart, (t.lefts m).lastPart.into w v) :: lastOf m (t.parts w v) := by
  induction m with
  | zero =>
    intro t _
    rw [show t.lefts 0 = t by cases t <;> rfl]
    cases h : t.linked
    · simp [lastPart_one t h, (parts_single w v t h).1, lastOf]
    · obtain ⟨u, f, p, q, rfl⟩ := linked_seq t h
      simp [lastPart_row u f p q h, (parts_linked w v u f p q h).1, lastOf]
  | succ m ih =>
    intro t ht
    have h : t.linked = true := by
      cases h : t.linked
      · rw [(parts_single w v t h).2] at ht; omega
      · rfl
    obtain ⟨u, f, p, q, rfl⟩ := linked_seq t h
    rw [(parts_linked w v u f p q h).2] at ht
    have hp := ih p (by omega)
    have c := count_eq w v p
    rw [(parts_linked w v u f p q h).1]
    have g : ∀ k, k ≤ p.count → lastOf (k + 1) (p.parts w v ++ [(q, q.into w v)]) = lastOf k (p.parts w v) ++ [(q, q.into w v)] := by
      intro k hk; simp only [lastOf, List.length_append, List.length_cons, List.length_nil]
      rw [List.drop_append_of_le_length (by omega)]; congr 2; omega
    rw [g _ (by omega), g _ (by omega), hp]; rfl
theorem row_snoc (w : List UInt8) (b : St) (L : List St) : ∀ i j, (rowOf (L ++ [b])).on w i j ↔ Then ((rowOf L).on w) (b.on w) i j := by
  induction L with
  | nil => intro i j; exact ⟨fun ⟨k, h, h'⟩ => ⟨i, rfl, by have h' : k = j := h'; rw [← h']; exact h⟩, fun ⟨k, h, h'⟩ => ⟨j, by have h : i = k := h; rw [h]; exact h', rfl⟩⟩
  | cons a L ih =>
    intro i j
    constructor
    · rintro ⟨k, h, h'⟩; obtain ⟨l, h1, h2⟩ := (ih _ _).1 h'; exact ⟨l, ⟨k, h, h1⟩, h2⟩
    · rintro ⟨l, ⟨k, h, h1⟩, h2⟩; exact ⟨k, h, (ih _ _).2 ⟨l, h1, h2⟩⟩
/-- the last m parts as a row fit what `tailOn` says -/
theorem row_tail (w : List UInt8) (v : Nat) (m : Nat) : ∀ t : St, m < t.count → ∀ i j, (rowOf ((lastOf m (t.parts w v)).map (·.1))).on w i j ↔ t.tailOn w m i j := by
  induction m with
  | zero => intro t _ i j; simp only [lastOf, Nat.sub_zero, List.drop_length, List.map_nil]; cases t <;> exact Iff.rfl
  | succ m ih =>
    intro t ht i j
    have h : t.linked = true := by
      cases h : t.linked
      · rw [(parts_single w v t h).2] at ht; omega
      · rfl
    obtain ⟨u, f, p, q, rfl⟩ := linked_seq t h
    rw [(parts_linked w v u f p q h).2] at ht
    have c := count_eq w v p
    have g : lastOf (m + 1) (p.parts w v ++ [(q, q.into w v)]) = lastOf m (p.parts w v) ++ [(q, q.into w v)] := by
      simp only [lastOf, List.length_append, List.length_cons, List.length_nil]
      rw [List.drop_append_of_le_length (by omega)]; congr 2; omega
    rw [(parts_linked w v u f p q h).1, g, List.map_append]
    refine (row_snoc w q _ i j).trans ?_
    show Then _ _ i j ↔ Then _ _ i j
    exact ⟨fun ⟨k, h, h'⟩ => ⟨k, (ih p (by omega) _ _).1 h, h'⟩, fun ⟨k, h, h'⟩ => ⟨k, (ih p (by omega) _ _).2 h, h'⟩⟩
/-- the last m + 1 parts: one part, then the last m -/
theorem tail_step (w : List UInt8) (m : Nat) : ∀ t : St, m + 1 < t.count → ∀ i j, t.tailOn w (m + 1) i j ↔ Then ((t.lefts m).lastPart.on w) (t.tailOn w m) i j := by
  intro t ht i j
  rw [← row_tail w 0 (m + 1) t ht, lastOf_parts w 0 m t (by omega)]
  show Then _ _ i j ↔ _
  exact ⟨fun ⟨k, h, h'⟩ => ⟨k, h, (row_tail w 0 m t (by omega) _ _).1 h'⟩, fun ⟨k, h, h'⟩ => ⟨k, h, (row_tail w 0 m t (by omega) _ _).2 h'⟩⟩
/-- a pattern of `count` parts is its first part and the others -/
theorem tail_all (w : List UInt8) (t : St) : ∀ i j, t.on w i j ↔ Then ((t.lefts (t.count - 1)).lastPart.on w) (t.tailOn w (t.count - 1)) i j := by
  induction t with
  | seq u f p q hp hq =>
    cases h : (St.seq u f p q).linked
    · intro i j; rw [(parts_single w 0 _ h).2]
      show _ ↔ Then ((St.lastPart (.seq u f p q)).on w) _ i j
      rw [lastPart_one _ h]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, h, h'⟩ => by have h' : k = j := h'; rw [← h']; exact h⟩
    · intro i j
      have := count_pos p
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (show p.count ≠ 0 by omega)
      rw [(parts_linked w 0 u f p q h).2, hc]
      show Then _ _ i j ↔ Then ((p.lefts c).lastPart.on w) (Then (p.tailOn w c) (q.on w)) i j
      rw [hc] at hp
      constructor
      · rintro ⟨k, h1, h2⟩; obtain ⟨l, h3, h4⟩ := (hp _ _).1 h1; exact ⟨l, h3, k, h4, h2⟩
      · rintro ⟨l, h3, k, h4, h2⟩; exact ⟨k, (hp _ _).2 ⟨l, h3, h4⟩, h2⟩
  | _ => intro i j; exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, h, h'⟩ => by have h' : k = j := h'; rw [← h']; exact h⟩
/-! ### The marks of a run do not matter -/
theorem clean_feed (c a b : Option UInt8) (y : UInt64) (m : Nat) : ∀ t : St, (t.feed c a b y m).1.clean = t.clean := by
  induction m with
  | zero => intro t; cases t <;> rfl
  | succ m ih => intro t; cases t with
    | seq u f p q => simp only [St.feed, St.clean, ih, clean_pass]
    | _ => rfl
theorem clean_cutGo (w : List UInt8) (m n : Nat) : ∀ l f a r g, (St.cutGo w m n l f a r g).1.clean = a.clean ∧ (St.cutGo w m n l f a r g).2.1.clean = r.clean := by
  induction n with
  | zero => intro l f a r g; exact ⟨rfl, rfl⟩
  | succ n ih => intro l f a r g; rw [St.cutGo]; exact ⟨(ih _ _ _ _ _).1.trans (clean_pass _ _ _ _ _), (ih _ _ _ _ _).2.trans (clean_feed _ _ _ _ _ _)⟩
theorem clean_cut (w ne m i j a r) : (St.cut w ne m i j a r).1.clean = a.clean ∧ (St.cut w ne m i j a r).2.1.clean = r.clean := by
  rw [St.cut]; exact ⟨(clean_cutGo _ _ _ _ _ _ _ _).1.trans (clean_pass _ _ _ _ _), (clean_cutGo _ _ _ _ _ _ _ _).2.trans (clean_feed _ _ _ _ _ _)⟩
