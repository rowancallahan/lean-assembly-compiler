-- uses: SedSpec GroupsWalk Matched
/-! The proof that tools/sed.lean reads a script as SedSpec says -/
theorem oneIf_iff (b : Bool) : (oneIf b == 1) = b := oneIf1 b
/-! ## Reading the script: nano's functions give what the functions of the spec say. `At x j i l`: the text `l` stands at i and goes up to j, where a 0 byte is -/
def At (x : List UInt8) (j i : UInt64) (l : List UInt8) : Prop := Within x i j l []
theorem At.end' {x j i l} (h : At x j i l) : rd x j = 0 := by
  obtain ⟨k, h1, h2⟩ := h.rest; rw [Seg.nil_eq h1]; exact h2
theorem At.nil {x j i} (h : At x j i []) : rd x i = 0 := by rw [h.seg.nil_eq]; exact h.end'
theorem At.cons {x j i c l} (h : At x j i (c :: l)) : rd x i = c.toUInt64 ∧ At x j (i + 1) l ∧ c ≠ 0 ∧ (i + 1).toNat = i.toNat + 1 :=
  ⟨h.seg.cons.2.1, h.next, fun q => h.zero (by simp [q]), h.seg.cons.2.2.2⟩
theorem At.fuel {x j i l} (h : At x j i l) : l.length < len' x := by have := h.seg.le; have := h.pos; unfold len'; omega
theorem At.ne {x j i l} (h : At x j i l) : i ≠ 0 := fun q => by have := h.pos; rw [q] at this; simp at this
theorem At.argEnd {x j i l} (h : At x j i l) : argEnd (len' x) x i = j := argEnd_eq l (fun q => h.zero (by simp [q])) (len' x) x i j h.seg h.end' h.seg.fuel
theorem ne0 {c : UInt8} (h : c ≠ 0) : (c.toUInt64 == 0) = false := by rw [is8 0 0 rfl]; simpa using h
theorem blanks_eq {x j} (l : List UInt8) : ∀ (n : Nat) (i : UInt64), At x j i l → l.length < n → At x j (blanks n x i) (skipBlank l) := by
  induction l with
  | nil => intro n i h hn; cases n with | zero => exact h | succ n => rw [blanks, h.nil, if_neg (by decide)]; exact h
  | cons c l ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    rw [blanks, h1, is8 32 32 rfl, is8 9 9 rfl, skipBlank]
    by_cases q : c = 32 ∨ c = 9
    · rw [if_pos q, if_pos (by simpa using q)]; exact ih n _ h2 (by simpa using hn)
    · rw [if_neg q, if_neg (by simpa using q)]; exact h
theorem skipBlank_le (l : List UInt8) : (skipBlank l).length ≤ l.length := by
  induction l with | nil => exact Nat.le_refl _ | cons c l ih => rw [skipBlank]; split; simp; omega; exact Nat.le_refl _
theorem blanks_at {x j i l} (h : At x j i l) : At x j (blanks (len' x) x i) (skipBlank l) := blanks_eq l _ i h h.fuel
theorem fence_eq (c : UInt8) : (fence c.toUInt64 == 0) = !fenceC c := by revert c; exact allBytes (by decide)
theorem magic_eq (c : UInt8) : (magic c.toUInt64 == 1) = magicC c := by revert c; exact allBytes (by decide)
/-! ### Up to the next `z` -/
theorem wordByte1_eq (c : UInt8) : (wordByte c.toUInt64 == 1) = wordC c := by revert c; exact allBytes (by decide)
def Spot.code : Spot → UInt64
  | .out => 0
  | .start => 1
  | .set => 2
  | .name d => d.toUInt64
def Spot.ok : Spot → Prop
  | .name d => d = 46 ∨ d = 58 ∨ d = 61
  | _ => True
/-- the answer `e` of `patEnd` for the text `l` at i -/
def EndIs (z : UInt8) (i : UInt64) (l : List UInt8) (e : UInt64) : Option (List UInt8 × List UInt8) → Prop
  | none => e = 0
  | some (t, r) => l = t ++ z :: r ∧ e.toNat = i.toNat + t.length
theorem EndIs.keep {z i k p l e o} (h : EndIs z k l e o) (hk : k.toNat = i.toNat + p.length) : EndIs z i (p ++ l) e (keep p o) := by
  rcases o with _ | ⟨t, r⟩
  · exact h
  · obtain ⟨h1, h2⟩ := h; exact ⟨by rw [h1, List.append_assoc], by rw [h2, hk]; simp; omega⟩
theorem patEnd_nil {x i} (z s : UInt64) (n : Nat) (h : rd x i = 0) : patEnd n x z s i = 0 := by cases n with | zero => rfl | succ n => rw [patEnd, h]; rfl
theorem patEnd_eq {x j} (z : UInt8) (hz : fenceC z = true) (n : Nat) : ∀ (s : Spot) (i : UInt64) (l : List UInt8), At x j i l → l.length < n → s.ok → EndIs z i l (patEnd n x z.toUInt64 s.code i) (upTo z s l) := by
  have z1 : z ≠ 0 ∧ z ≠ 10 ∧ z ≠ 92 := by refine ⟨?_, ?_, ?_⟩ <;> (intro q; subst q; revert hz; decide)
  induction n with
  | zero => intro s i l _ h; omega
  | succ n ih =>
    intro s i l h hn hs
    match l with
    | [] => rw [patEnd_nil _ _ _ h.nil]; cases s <;> exact rfl
    | [c] =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      have hd := h2.nil
      have stop := fun s => patEnd_nil (x := x) z.toUInt64 s n hd
      have hc0 : (c.toUInt64 == 0) = false := ne0 h3
      simp only [patEnd, h1, hd, hc0, Bool.false_or, is8 10 10 rfl, stop, ite_self]
      cases s with
      | out =>
        by_cases q : c = z
        · subst q; rw [if_neg (by simpa using z1.2.1)]; simp [Spot.code, upTo, EndIs]
        · by_cases q2 : c = 10
          · rw [if_pos (by simpa using q2)]; simp [upTo, q, EndIs]
          · rw [if_neg (by simpa using q2)]; simp [Spot.code, upTo, EndIs, q, UInt8.toUInt64_inj]
      | name e => simp [upTo, EndIs]; intro _ h; rcases hs with rfl | rfl | rfl <;> exact absurd h (by decide)
      | start => simp [upTo, EndIs]; intro _ h; exact absurd h (by decide)
      | set => simp [upTo, EndIs]; intro _ h; exact absurd h (by decide)
    | c :: d :: l =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      obtain ⟨k1, k2, k3, k4⟩ := h2.cons
      have e2 : i + 1 + 1 = i + 2 := step2 i
      rw [e2] at k2 k4
      have k5 : (i + 2).toNat = i.toNat + 2 := by omega
      have one := fun s hs => (ih s (i + 1) (d :: l) h2 (by simp at hn ⊢; omega) hs).keep (i := i) (p := [c]) h4
      have two := fun s hs => (ih s (i + 2) l k2 (by simp at hn; omega) hs).keep (i := i) (p := [c, d]) k5
      have hc0 : (c.toUInt64 == 0) = false := ne0 h3
      have hd0 : (d.toUInt64 == 0) = false := ne0 k3
      simp only [patEnd, h1, k1, hc0, hd0, Bool.false_or, magic_eq, wordByte1_eq, is8 10 10 rfl, is8 92 92 rfl, is8 91 91 rfl, is8 94 94 rfl, is8 93 93 rfl, is8 47 47 rfl, is8 46 46 rfl, is8 58 58 rfl, is8 61 61 rfl, is8 z.toUInt64 z rfl, bne]
      by_cases q : c = 10
      · subst q; rw [if_pos (by decide)]; cases s <;> exact rfl
      · rw [if_neg (by simpa using q)]
        cases s with
        | out =>
          simp only [Spot.code, beq_self_eq_true, if_true, upTo, if_neg q]
          by_cases q1 : c = z
          · subst q1; rw [if_pos (by simp), if_pos rfl]; exact ⟨rfl, by simp⟩
          · rw [if_neg (by simpa using q1), if_neg q1]
            by_cases q2 : c = 92
            · rw [if_pos (by simpa using q2), if_pos q2]
              by_cases q3 : d = z ∧ (magicC z = true ∨ wordC z = true)
              · rw [if_pos (by simpa using q3), if_pos q3]; exact rfl
              · rw [if_neg (by simpa using q3), if_neg q3]; exact two .out trivial
            · rw [if_neg (by simpa using q2), if_neg q2]
              by_cases q3 : c = 91
              · rw [if_pos (by simpa using q3), if_pos q3]
                by_cases q4 : d = 94
                · rw [if_pos (by simpa using q4), if_pos q4]; exact two .start trivial
                · rw [if_neg (by simpa using q4), if_neg q4]; exact one .start trivial
              · rw [if_neg (by simpa using q3), if_neg q3]; exact one .out trivial
        | name e =>
          have a1 : (Spot.code (.name e) == 0) = false ∧ (2 < Spot.code (.name e)) := by rcases hs with rfl | rfl | rfl <;> decide
          simp only [a1.1, Bool.false_eq_true, if_false, if_pos a1.2, upTo, if_neg q]
          have a2 : (c.toUInt64 == Spot.code (.name e)) = decide (c = e) := is8 _ e rfl
          rw [a2]
          by_cases q1 : c = e ∧ d = 93
          · rw [if_pos (by simpa using q1), if_pos q1]; exact two .set trivial
          · rw [if_neg (by simpa using q1), if_neg q1]; exact one (.name e) hs
        | start =>
          have a1 : (Spot.code .start == 0) = false ∧ ¬ (2 < Spot.code .start) ∧ (Spot.code .start == 2) = false := by decide
          simp only [a1.1, a1.2.2, Bool.false_eq_true, if_false, if_neg a1.2.1, Bool.and_false, upTo, if_neg q, and_false]
          · by_cases q2 : c = 91 ∧ (d = 46 ∨ d = 58 ∨ d = 61)
            · rw [if_pos (by simpa [or_assoc] using q2), if_pos q2]; exact two (.name d) q2.2
            · rw [if_neg (by simpa [or_assoc] using q2), if_neg q2]; exact one .set trivial
        | set =>
          have a1 : (Spot.code .set == 0) = false ∧ ¬ (2 < Spot.code .set) ∧ (Spot.code .set == 2) = true := by decide
          simp only [a1.1, a1.2.2, Bool.false_eq_true, if_false, if_neg a1.2.1, Bool.and_true, upTo, if_neg q, and_true]
          by_cases q0 : c = 93
          · rw [if_pos (by simpa using q0), if_pos q0]; exact one .out trivial
          rw [if_neg (by simpa using q0), if_neg q0]
          · by_cases q2 : c = 91 ∧ (d = 46 ∨ d = 58 ∨ d = 61)
            · rw [if_pos (by simpa [or_assoc] using q2), if_pos q2]; exact two (.name d) q2.2
            · rw [if_neg (by simpa [or_assoc] using q2), if_neg q2]; exact one .set trivial
/-! ### The patterns in the buffer, one behind the other; `ps`: where each ends -/
/-- an address as two numbers of the table -/
def AddrNum (ps : List (UInt64 × Pat)) : Option Addr → UInt64 → UInt64 → Prop
  | none, t, _ => t = 0
  | some (.num k), t, a => t = 1 ∧ a.toNat = k
  | some .last, t, _ => t = 2
  | some (.fits p), t, a => t = 3 ∧ (a, p) ∈ ps
  | some .same, t, a => t = 3 ∧ a = 4611686018427387904
theorem AddrNum.more {ps o t a} (h : AddrNum ps o t a) (qs) : AddrNum (ps ++ qs) o t a := by
  match o, h with
  | none, h => exact h
  | some (.num k), h => exact h
  | some .last, h => exact h
  | some (.fits p), h => exact ⟨h.1, List.mem_append_left _ h.2⟩
  | some .same, h => exact h
def roomO (o : Option Addr) : Nat := (o.map Addr.room).getD 0
/-- What a reading function has done, when the spec has read something that needs the room `need`, and `r` is the text behind it: nothing, because the patterns take too much room; or it has appended the patterns to `b`, and `G` holds for all patterns so far, `ps` before -/
def Step (x : List UInt8) (j : UInt64) (M : Nat) (b : Buf) (ps : List (UInt64 × Pat)) (need : Nat) (r : List UInt8) (i' : UInt64) (b' : Buf) (G : List (UInt64 × Pat) → Prop) : Prop :=
  i' = 0 ∧ 65536 < b.length + need + 4 ∨
  i' ≠ 0 ∧ At x j i' r ∧ b'.length = b.length + need ∧ b'.length + 48 * r.length ≤ M ∧ ∃ qs, Pats 0 b' (ps ++ qs) ∧ G (ps ++ qs)
theorem Step.refl {x j M b l i ps G} (h : At x j i l) (hM : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) (hG : G ps) : Step x j M b ps 0 l i b G := .inr ⟨h.ne, h, rfl, hM, [], by simpa using hp, by simpa using hG⟩
theorem pattern_eq {x j i l b ps} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (z : UInt8) (hz : fenceC z = true) (h : At x j i l) (hb : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) (fold : Bool) :
    match patAt k z l fold with
    | none => (pattern x k.code z.toUInt64 i b (oneIf fold)).i = 0
    | some (p, r) => r.length < l.length ∧ Step x j M b ps (_root_.room p - 4) r (pattern x k.code z.toUInt64 i b (oneIf fold)).i (pattern x k.code z.toUInt64 i b (oneIf fold)).b fun ps => (bsize (pattern x k.code z.toUInt64 i b (oneIf fold)).b, p) ∈ ps := by
  have key := patEnd_eq z hz (len' x) .out i l h h.fuel trivial
  have hle := h.seg.le
  simp only [patAt, pattern]
  rw [show Spot.code .out = 0 from rfl] at key
  generalize patEnd (len' x) x z.toUInt64 0 i = e at key ⊢
  cases q : upTo z .out l with
  | none => rw [q] at key; have key : e = 0 := key; subst key; rfl
  | some tr =>
    obtain ⟨t, r⟩ := tr
    rw [q] at key
    obtain ⟨rfl, h2⟩ := key
    simp only
    have hi := h.pos
    have e0 : (e == 0) = false := by rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; simp; omega
    rw [e0, Bool.false_or]
    by_cases q1 : t = []
    · subst q1; rw [if_pos rfl, if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj]; simpa using h2)]
    · have ht0 := List.length_pos_iff.2 q1
      rw [if_neg q1, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj]; omega)]
      obtain ⟨e', s1, s2⟩ := Seg.append h.seg
      have : e' = e := UInt64.toNat_inj.1 (by have := s1.le; omega)
      subst this
      have w : Within x i e' t (z :: r) := ⟨s1, ⟨j, s2, h.end'⟩, fun q => h.zero (by simpa using q), hi⟩
      have wz : At x j e' (z :: r) := ⟨s2, h.rest, fun q => h.zero (by simp at q ⊢; exact .inr q), by omega⟩
      have hlen : (t ++ z :: r).length = t.length + 1 + r.length := by simp; omega
      rw [hlen] at hle hb
      have hs : (bsize b).toNat = b.length := size_at b (by omega)
      have rd := reads_eq (M := M - 48 * r.length - 8) (z := 65536) (by show 65536 + _ ≤ _ ∧ _; omega) true fold k (len' x) (t.length + 1) 0 2 i (bsize b + 1) (bsize b + 2) 0 _ _ _ t b [7] [6] [6] (bpush (bpush (bpush b 7) 6) 6) w (by unfold len'; omega) (by omega) rfl (by omega)
        num_nothing num_empty num_empty (by simp [bpush]) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by simp [bpush]; omega) (by show 65536 ≤ _; omega)
      rw [show (2 : UInt64).toNat = 2 from rfl, show (65536 : UInt64).toNat = 65536 from rfl, show oneIf true = 1 from rfl, ] at rd
      generalize reads (len' x) x k.code 1 (oneIf fold) 65536 0 2 (bsize b + 1) (bsize b + 2) i e' (bpush (bpush (bpush b 7) 6) 6) = g at rd ⊢
      simp only [patternOf]
      cases q2 : readPat k true fold (t.length + 1) 0 2 .nothing .empty .empty t with
      | none => rw [q2] at rd; have rd : g.i = 0 := rd; simp [rd]
      | some a =>
        obtain ⟨p, l'⟩ := a
        rw [q2] at rd
        simp only [Option.map_some]
        refine ⟨by rw [hlen]; omega, ?_⟩
        rcases rd with ⟨k1, k2⟩ | ⟨k1, _, _, k2, lg, k3, k4⟩
        · exact .inl ⟨by simp [k1], by omega⟩
        · have k5 := k3.2; have k6 := congrArg List.length k4; simp only [List.length_append] at k6
          simp only [beq_eq_false_iff_ne.2 k1, Bool.false_eq_true, if_false]
          have hx2 : (e' + 1).toNat = e'.toNat + 1 := wz.cons.2.2.2
          · refine .inr ⟨wz.cons.2.1.ne, wz.cons.2.1, by omega, by omega, [(bsize g.b, p)], ?_, by simp⟩
            rw [k4]; exact Pats.snoc _ k3 ps 0 b hp (by rw [size_at _ (by simp; omega)]; simp)
/-! ### Addresses -/
theorem leading_le (l : List UInt8) : ∀ a, (leading a l).2.length ≤ l.length := by
  induction l with
  | nil => intro a; exact Nat.le_refl _
  | cons c l ih => intro a; rw [leading]; split; exact Nat.le_succ_of_le (ih _); exact Nat.le_refl _
theorem leading_lt (a : Nat) (c : UInt8) (l : List UInt8) (h : digitC c = true) : (leading a (c :: l)).2.length ≤ l.length := by rw [leading, if_pos h]; exact leading_le l _
/-- what `place` has found -/
def PlaceIs (x : List UInt8) (j : UInt64) (M : Nat) (b : Buf) (ps : List (UInt64 × Pat)) (l : List UInt8) (g : Place) : Option (Option Addr × List UInt8) → Prop
  | none => g.i = 0
  | some (o, r) => r.length ≤ l.length ∧ (o.isSome → r.length < l.length) ∧ Step x j M b ps (roomO o) r g.i g.b fun ps => AddrNum ps o g.t g.a
theorem place_eq {x j i l b ps} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (h : At x j i l) (hb : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) : PlaceIs x j M b ps l (place x k.code i b) (addrAt k l) := by
  cases l with
  | nil => rw [place, h.nil]; exact ⟨Nat.le_refl _, by simp, Step.refl h hb hp rfl⟩
  | cons c l =>
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    have hb1 : b.length + 48 * l.length ≤ M := by simp at hb; omega
    -- a pattern between two z, the first one at the place before i'
    have pats : ∀ (z : UInt8) (i' : UInt64) (l' : List UInt8), fenceC z = true → At x j i' l' → l'.length ≤ l.length →
        PlaceIs x j M b ps (c :: l) (if (rd x i' == z.toUInt64) = true then { b := b, t := 3, a := 4611686018427387904, i := i' + 1 } else { b := (pattern x k.code z.toUInt64 i' b 0).b, t := 3, a := bsize (pattern x k.code z.toUInt64 i' b 0).b, i := (pattern x k.code z.toUInt64 i' b 0).i }) (if l'.head? = some z then some (some .same, l'.tail) else (patAt k z l').map fun r => (some (.fits r.1), r.2)) := by
      intro z i' l' hz ha hl
      have z0 : z ≠ 0 := by intro q; subst q; simp [fenceC] at hz
      have head : (rd x i' == z.toUInt64) = decide (l'.head? = some z) := by
        cases l' with
        | nil =>
          rw [ha.nil, show decide (([] : List UInt8).head? = some z) = false from rfl, beq_eq_false_iff_ne]
          intro q; exact z0 (UInt8.toUInt64_inj.1 q.symm)
        | cons d t => rw [ha.cons.1, is8 z.toUInt64 z rfl]; simp
      rw [head]
      by_cases em : l'.head? = some z
      · rw [if_pos (decide_eq_true em), if_pos em]
        cases l' with
        | nil => cases em
        | cons d t =>
          obtain ⟨_, k2, _, _⟩ := ha.cons
          simp at hl
          exact ⟨by simp; omega, fun _ => by simp; omega, .inr ⟨k2.ne, k2, by simp [roomO]; rfl, by simp; omega, [], by simpa using hp, ⟨rfl, rfl⟩⟩⟩
      rw [if_neg (by simpa using em), if_neg em]
      have := pattern_eq hM (b := b) k z hz ha (by omega) hp false
      rw [show oneIf false = 0 from rfl] at this
      cases q : patAt k z l' with
      | none => rw [q] at this; exact this
      | some a =>
        obtain ⟨p, r⟩ := a
        rw [q] at this
        obtain ⟨t1, t2⟩ := this
        refine ⟨by simp; omega, fun _ => by simp; omega, ?_⟩
        rcases t2 with t2 | ⟨t2, t3, t4, t5, qs, q1, q2⟩
        · exact .inl t2
        · exact .inr ⟨t2, t3, t4, t5, qs, q1, rfl, q2⟩
    simp only [place, h1, addrAt, is8 36 36 rfl, is8 92 92 rfl, is8 47 47 rfl, digit_iff]
    by_cases q : c = 36
    · rw [if_pos (by simpa using q), if_pos q]
      exact ⟨by simp, fun _ => by simp, Step.refl h2 hb1 hp rfl⟩
    rw [if_neg (by simpa using q), if_neg q]
    by_cases q : digitC c = true
    · rw [if_pos q, if_pos q, h.argEnd]
      obtain ⟨n1, n2, n3, n4⟩ := number_eq (c :: l) (len' x) i 0 h h.seg.fuel (by decide)
      rw [UInt64.toNat_zero] at n1 n2 n3 n4
      have n5 := leading_lt 0 c l q
      by_cases z : (leading 0 (c :: l)).1 = 0
      · rw [if_pos z]; show _ = _; simp only []; rw [if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, n1, z]; rfl)]
      · rw [if_neg z]
        have : (digits1 (len' x) x i j 0).c ≠ 0 := fun r => z (by rw [← n1, r]; rfl)
        rw [if_neg (by simpa using this)]
        exact ⟨n4, fun _ => by simp; omega, Step.refl n3 (by omega) hp ⟨rfl, n1⟩⟩
    rw [if_neg q, if_neg q]
    by_cases q : c = 47
    · subst q; rw [if_pos rfl]
      have := pats 47 (i + 1) l (by decide) h2 (Nat.le_refl _)
      simpa [show (47 : UInt8).toUInt64 = 47 from rfl, show (fence 47 == 0) = false from by decide] using this
    rw [if_neg q]
    by_cases q2 : c = 92
    · subst q2; rw [if_pos (by simp), if_pos rfl]
      simp only [decide_true, if_true]
      cases l with
      | nil => rw [h2.nil, if_pos (by decide)]; exact rfl
      | cons z l =>
        obtain ⟨k1, k2, k3, k4⟩ := h2.cons
        rw [step2 i] at k2
        rw [k1, fence_eq]; simp only
        cases f : fenceC z
        · rw [if_pos (by simp), if_neg (by simp)]; exact rfl
        · rw [if_neg (by simp), if_pos rfl]; exact pats z (i + 2) l f k2 (by simp)
    · rw [if_neg (by simp [q, q2]), if_neg q2]; exact ⟨Nat.le_refl _, by simp, Step.refl h hb hp rfl⟩
theorem AddrNum.none_iff {ps o t a} (h : AddrNum ps o t a) : (t == 0) = o.isNone := by
  match o, h with
  | none, h => have h : t = 0 := h; rw [h]; rfl
  | some (.num k), h => rw [h.1]; rfl
  | some .last, h => have h : t = 2 := h; rw [h]; rfl
  | some (.fits p), h => rw [h.1]; rfl
  | some .same, h => rw [h.1]; rfl
theorem second_eq {x j i l b ps} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (first : Bool) (t : UInt64) (ht : (t == 0) = !first) (h : At x j i l) (hb : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) :
    match secondAt k first l with
    | none => (second x k.code t i b).i = 0
    | some (o, r) => r.length ≤ l.length ∧ Step x j M b ps (roomO o) r (second x k.code t i b).i (second x k.code t i b).b fun ps => AddrNum ps o (second x k.code t i b).t (second x k.code t i b).a := by
  have other : second x k.code t i b = { b := b, t := 0, a := 0, i := i } → secondAt k first l = some (none, l) → match secondAt k first l with
    | none => (second x k.code t i b).i = 0
    | some (o, r) => r.length ≤ l.length ∧ Step x j M b ps (roomO o) r (second x k.code t i b).i (second x k.code t i b).b fun ps => AddrNum ps o (second x k.code t i b).t (second x k.code t i b).a := by
    intro e1 e2; rw [e1, e2]; exact ⟨Nat.le_refl _, Step.refl h hb hp rfl⟩
  cases l with
  | nil => exact other (by rw [second, h.nil, if_pos (by simp)]) rfl
  | cons c l =>
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    by_cases q : first = true ∧ c = 44
    · clear other
      obtain ⟨rfl, rfl⟩ := q
      have hs := skipBlank_le l
      have key := place_eq hM k (blanks_at h2) (by simp at hb; omega) hp
      simp only [second, h1, ht, secondAt]
      rw [if_pos (by simp)]
      simp only [show (!true || (44 : UInt8).toUInt64 != 44) = false from rfl, Bool.false_eq_true, if_false]
      generalize place x k.code (blanks (len' x) x (i + 1)) b = g at key ⊢
      cases q : addrAt k (skipBlank l) with
      | none => rw [q] at key; have key : g.i = 0 := key; simp [key]
      | some a =>
        obtain ⟨o, r⟩ := a
        rw [q] at key
        obtain ⟨p1, p2, p3⟩ := key
        cases o with
        | none =>
          rcases p3 with p3 | ⟨_, _, _, _, qs, _, p3⟩
          · simp [p3.1]
          · simp [show g.t = 0 from p3]
        | some o =>
          refine ⟨by simp; omega, ?_⟩
          rcases p3 with p3 | ⟨a1, a2, a3, a4, qs, a5, a6⟩
          · exact .inl ⟨by simp [p3.1], p3.2⟩
          · have := a6.none_iff
            simp only [this, Option.isNone_some, Bool.false_eq_true, if_false]; exact .inr ⟨a1, a2, a3, a4, qs, a5, a6⟩
    · refine other ?_ (by rw [secondAt, if_neg q])
      rw [second, h1, ht, if_pos]
      rw [bne, is8 44 44 rfl]; cases first <;> simp_all
/-! ### The new text and the flags of `s` -/
theorem group_sign (c : UInt8) : groupSign c.toUInt64 = oneIf (groupC c) ∧ (groupC c = true → (c.toUInt64 - 48).toNat = c.toNat - 48 ∧ 0 < c.toNat - 48 ∧ c.toNat - 48 ≤ 9) := by revert c; exact allBytes (by decide)
theorem plain_eq (c : UInt8) : (plainOf c.toUInt64 == 256) = (plainC c).isNone ∧ plainOf c.toUInt64 = ((plainC c).map UInt8.toUInt64).getD 256 := by revert c; exact allBytes (by decide)
/-- the text i .. e - 1 of the script is the new text `ns` -/
def NewIs (x : List UInt8) (e : UInt64) : UInt64 → List New → Prop
  | i, [] => i = e
  | i, .byte c :: ns => i < e ∧ (rd x i ≠ 38 ∧ rd x i ≠ 92 ∧ rd x i = c.toUInt64 ∧ NewIs x e (i + 1) ns ∨ rd x i = 92 ∧ groupSign (rd x (i + 1)) = 0 ∧ plainOf (rd x (i + 1)) = c.toUInt64 ∧ NewIs x e (i + 2) ns)
  | i, .whole :: ns => i < e ∧ rd x i = 38 ∧ NewIs x e (i + 1) ns
  | i, .group k :: ns => i < e ∧ rd x i = 92 ∧ groupSign (rd x (i + 1)) = 1 ∧ (rd x (i + 1) - 48).toNat = k ∧ k ≤ 9 ∧ NewIs x e (i + 2) ns
theorem newEnd_eq {x j} (z : UInt8) (hz : fenceC z = true) (n : Nat) : ∀ (i : UInt64) (l : List UInt8), At x j i l → l.length < n →
    match newAt z l with
    | none => newEnd n x z.toUInt64 i = 0
    | some (ns, r) => i ≤ newEnd n x z.toUInt64 i ∧ newEnd n x z.toUInt64 i ≠ 0 ∧ NewIs x (newEnd n x z.toUInt64 i) i ns ∧ At x j (newEnd n x z.toUInt64 i + 1) r ∧ r.length < l.length := by
  have z1 : z ≠ 0 ∧ z ≠ 10 ∧ z ≠ 92 := by refine ⟨?_, ?_, ?_⟩ <;> (intro q; subst q; revert hz; decide)
  induction n with
  | zero => intro i l _ h; omega
  | succ n ih =>
    intro i l h hn
    cases l with
    | nil => rw [newEnd, h.nil]; exact rfl
    | cons c l =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      rw [newAt.eq_def]
      simp only [newEnd, h1, ne0 h3, Bool.false_or, is8 10 10 rfl, is8 z.toUInt64 z rfl, is8 92 92 rfl, decide_eq_true_eq]
      by_cases q : c = 10
      · simp only [if_pos q]
      simp only [if_neg q]
      by_cases q0 : c = z
      · simp only [if_pos q0]; exact ⟨UInt64.le_refl _, h.ne, rfl, h2, by simp⟩
      simp only [if_neg q0]
      by_cases q1 : c = 92
      · simp only [if_pos q1]
        cases l with
        | nil => simp only [h2.nil]; exact rfl
        | cons d l =>
          obtain ⟨k1, k2, k3, k4⟩ := h2.cons
          rw [step2 i] at k2 k4
          obtain ⟨p1, p2⟩ := plain_eq d
          obtain ⟨u1, u2⟩ := group_sign d
          have := ih (i + 2) l k2 (by simp at hn; omega)
          have esc : (d.toUInt64 == z.toUInt64 && wordByte z.toUInt64 == 1) = decide (d = z ∧ wordC z = true) := by
            rw [is8 z.toUInt64 z rfl, wordByte1_eq, Bool.decide_and, Bool.decide_eq_true]
          simp only [k1, p1, u1, esc]
          by_cases qz : d = z ∧ wordC z = true
          · simp only [if_pos qz, decide_eq_true qz, Bool.or_true, if_true]
          simp only [if_neg qz, decide_eq_false qz, Bool.or_false]
          cases gd : groupC d with
          | true =>
            simp only [if_true, show (oneIf true == 0) = false from rfl, Bool.false_and, Bool.false_eq_true, if_false]
            obtain ⟨u3, _, u5⟩ := u2 gd
            cases f2 : newAt z l with
            | none => rw [f2] at this; exact this
            | some a =>
              obtain ⟨ns, r⟩ := a
              rw [f2] at this; simp only at this
              obtain ⟨a1, a2, a3, a4, a5⟩ := this
              rw [UInt64.le_iff_toNat_le] at a1
              refine ⟨by rw [UInt64.le_iff_toNat_le]; omega, a2, ⟨by rw [lt64]; omega, by rw [h1, q1]; rfl, by rw [k1, u1, gd]; rfl, by rw [k1]; exact u3, u5, a3⟩, a4, by simp; omega⟩
          | false =>
          simp only [show (oneIf false == 0) = true from rfl, Bool.true_and, Bool.false_eq_true, if_false]
          cases f : plainC d with
          | none => simp
          | some b =>
            simp only [Option.isNone_some, Bool.false_eq_true, if_false]
            cases f2 : newAt z l with
            | none => rw [f2] at this; exact this
            | some a =>
              obtain ⟨ns, r⟩ := a
              rw [f2] at this; simp only at this
              obtain ⟨a1, a2, a3, a4, a5⟩ := this
              rw [UInt64.le_iff_toNat_le] at a1
              refine ⟨by rw [UInt64.le_iff_toNat_le]; omega, a2, ⟨by rw [lt64]; omega, .inr ⟨by rw [h1, q1]; rfl, by rw [k1, u1, gd]; rfl, by rw [k1, p2, f]; rfl, a3⟩⟩, a4, by simp; omega⟩
      · simp only [if_neg q1]
        have := ih (i + 1) l h2 (by simpa using hn)
        cases f2 : newAt z l with
        | none => rw [f2] at this; exact this
        | some a =>
          obtain ⟨ns, r⟩ := a
          rw [f2] at this; simp only at this
          obtain ⟨a1, a2, a3, a4, a5⟩ := this
          rw [UInt64.le_iff_toNat_le] at a1
          have lt : i < newEnd n x z.toUInt64 (i + 1) := by rw [lt64]; omega
          refine ⟨by rw [UInt64.le_iff_toNat_le]; omega, a2, ?_, a4, by simp; omega⟩
          by_cases q2 : c = 38
          · simp only [if_pos q2]; exact ⟨lt, by rw [h1, q2]; rfl, a3⟩
          · simp only [if_neg q2]
            exact ⟨lt, .inl ⟨by rw [h1, ne_eq, eqn _ _ (by decide)]; exact q2, by rw [h1, ne_eq, eqn _ _ (by decide)]; exact q1, h1, a3⟩⟩
/-- does the pattern have these groups? -/
theorem there_eq {G b x e} {P : Pat} {z : UInt64} (hb : G b) (hz : Stands G P.build z.toNat) (ns : List New) : ∀ (n : Nat) (i : UInt64), NewIs x e i ns → e.toNat < 2 ^ 33 → e.toNat - i.toNat < n → groupsThere n x z i e b = oneIf (ns.all (New.known P)) := by
  induction ns with
  | nil =>
    intro n i h _ hn
    have h : i = e := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [groupsThere, if_neg (by rw [lt64, h]; omega)]; rfl
  | cons c ns ih =>
    intro n i h he hn
    have lt : i < e := by cases c <;> exact h.1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [groupsThere, if_pos lt]
    rw [lt64] at lt
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have i2 : (i + 2).toNat = i.toNat + 2 := by rw [add_nat _ _ (by simp; omega)]; rfl
    cases c with
    | byte c =>
      rcases h.2 with ⟨_, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩
      · rw [if_neg (by simpa using h2)]; exact ih n _ h4 he (by omega)
      · rw [h1, if_pos (by decide), h2]; exact ih n _ h4 he (by omega)
    | whole => rw [h.2.1, if_neg (by decide)]; exact ih n _ h.2.2 he (by omega)
    | group k =>
      obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
      have mk := markOf_eq hb P.build z hz 10 (rd x (i + 1) - 48) 1099511627776 (by omega)
      rw [h3] at mk
      have mk : (markOf 10 b z (rd x (i + 1) - 48) 1099511627776).toNat = P.markOf k := mk
      have e0 : (markOf 10 b z (rd x (i + 1) - 48) 1099511627776 == 0) = !New.known P (.group k) := by
        rw [New.known, Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, mk]; simp
      rw [h1, if_pos (by decide), h2, e0, List.all_cons, ih n _ h5 he (by omega)]
      cases New.known P (.group k) <;> rfl
theorem flags_eq {x j} (n : Nat) : ∀ (m : Nat) (i k : UInt64) (g p u : Bool) (l : List UInt8), At x j i l → l.length < n → l.length < m →
    match flagsAt m k.toNat g p u l with
    | none => (flags n x k (oneIf g) (oneIf p) (oneIf u) i).i = 0
    | some ((k', g', p', u'), r) => At x j (flags n x k (oneIf g) (oneIf p) (oneIf u) i).i r ∧ r.length ≤ l.length ∧ (flags n x k (oneIf g) (oneIf p) (oneIf u) i).k.toNat = k' ∧ (flags n x k (oneIf g) (oneIf p) (oneIf u) i).g = oneIf g' ∧ (flags n x k (oneIf g) (oneIf p) (oneIf u) i).p = oneIf p' ∧ (flags n x k (oneIf g) (oneIf p) (oneIf u) i).u = oneIf u' := by
  induction n with
  | zero => intro m i k g p u l _ h; omega
  | succ n ih =>
    intro m i k g p u l h hn hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    cases l with
    | nil => simp only [flags, h.nil]; exact ⟨h, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
    | cons c l =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      simp only [flags, h1, flagsAt, is8 103 103 rfl, is8 112 112 rfl, is8 105 105 rfl, digit_iff, oneIf_iff, decide_eq_true_eq]
      by_cases q : c = 103
      · simp only [if_pos q]
        cases g with
        | true => rfl
        | false =>
          have := ih m (i + 1) k true p u l h2 (by simpa using hn) (by simpa using hm)
          simp only [Bool.false_eq_true, if_false]
          revert this; cases flagsAt m k.toNat true p u l with
          | none => exact id
          | some a => exact fun ⟨a1, a2, a3⟩ => ⟨a1, Nat.le_succ_of_le a2, a3⟩
      simp only [if_neg q]
      by_cases q : c = 112
      · simp only [if_pos q]
        cases p with
        | true => rfl
        | false =>
          have := ih m (i + 1) k g true u l h2 (by simpa using hn) (by simpa using hm)
          simp only [Bool.false_eq_true, if_false]
          revert this; cases flagsAt m k.toNat g true u l with
          | none => exact id
          | some a => exact fun ⟨a1, a2, a3⟩ => ⟨a1, Nat.le_succ_of_le a2, a3⟩
      simp only [if_neg q]
      by_cases q : c = 105
      · simp only [if_pos q]
        cases u with
        | true => rfl
        | false =>
          have := ih m (i + 1) k g p true l h2 (by simpa using hn) (by simpa using hm)
          simp only [Bool.false_eq_true, if_false]
          revert this; cases flagsAt m k.toNat g p true l with
          | none => exact id
          | some a => exact fun ⟨a1, a2, a3⟩ => ⟨a1, Nat.le_succ_of_le a2, a3⟩
      simp only [if_neg q]
      by_cases q : digitC c = true
      · simp only [if_pos q, h.argEnd]
        obtain ⟨n1, n2, n3, n4⟩ := number_eq (c :: l) (len' x) i 0 h h.seg.fuel (by decide)
        rw [UInt64.toNat_zero] at n1 n2 n3 n4
        have n5 := leading_lt 0 c l q
        by_cases z : k.toNat ≠ 0 ∨ (leading 0 (c :: l)).1 = 0
        · rw [if_pos z, if_pos]
          simp only [bne, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq, ← UInt64.toNat_inj, n1]; exact z
        · rw [if_neg z, if_neg (by simp only [bne, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq, ← UInt64.toNat_inj, n1]; exact z)]
          have := ih m (digits1 (len' x) x i j 0).to (digits1 (len' x) x i j 0).c g p u _ n3 (by simp at hn; omega) (by simp at hm; omega)
          rw [n1] at this
          revert this; cases flagsAt m (leading 0 (c :: l)).1 g p u (leading 0 (c :: l)).2 with
          | none => exact id
          | some a => exact fun ⟨a1, a2, a3⟩ => ⟨a1, by simp; omega, a3⟩
      simp only [if_neg q]; exact ⟨h, Nat.le_refl _, trivial, trivial, trivial, trivial⟩
/-! ### Commands. A command is 12 numbers of the table -/
/-- how a range stands, together with the kind `p` of its first address -/
def RangeNum : Range → UInt64 → UInt64 → Prop
  | .before, p, p' => p' = p
  | .inside, p, p' => p' = p + 4 ∧ p ≠ 0
  | .over, p, p' => p' = 9 ∧ p = 1
/-- the text i .. e - 1 of the script is `t` with its backslashes -/
def TextIs (x : List UInt8) (e : UInt64) : UInt64 → List UInt8 → Prop
  | i, [] => i = e
  | i, c :: t => i < e ∧ (rd x i ≠ 92 ∧ rd x i = c.toUInt64 ∧ TextIs x e (i + 1) t ∨ rd x i = 92 ∧ rd x (i + 1) = c.toUInt64 ∧ TextIs x e (i + 2) t)
/-- a string of `y`, at i up to e -/
def YIs (x : List UInt8) (z e : UInt64) : UInt64 → List UInt8 → Prop
  | i, [] => i = e
  | i, c :: t => i < e ∧ yChar x z i = c.toUInt64 ∧ YIs x z e (yNext x i) t
/-- a name, at i up to e -/
def NameIs (x : List UInt8) (e : UInt64) : UInt64 → List UInt8 → Prop
  | i, [] => i = e
  | i, c :: t => i < e ∧ rd x i = c.toUInt64 ∧ NameIs x e (i + 1) t
/-- the 6th number and the last six -/
def ActNum (x : List UInt8) (ps : List (UInt64 × Pat)) : Act → List UInt64 → Prop
  | .d, l => l = [100, 0, 0, 0, 0, 0, 0]
  | .p, l => l = [112, 0, 0, 0, 0, 0, 0]
  | .q, l => l = [113, 0, 0, 0, 0, 0, 0]
  | .eq, l => l = [61, 0, 0, 0, 0, 0, 0]
  | .h, l => l = [104, 0, 0, 0, 0, 0, 0]
  | .hMore, l => l = [72, 0, 0, 0, 0, 0, 0]
  | .g, l => l = [103, 0, 0, 0, 0, 0, 0]
  | .gMore, l => l = [71, 0, 0, 0, 0, 0, 0]
  | .x, l => l = [120, 0, 0, 0, 0, 0, 0]
  | .first, l => l = [80, 0, 0, 0, 0, 0, 0]
  | .list, l => l = [108, 0, 0, 0, 0, 0, 0]
  | .next, l => l = [110, 0, 0, 0, 0, 0, 0]
  | .nextMore, l => l = [78, 0, 0, 0, 0, 0, 0]
  | .firstDel, l => l = [68, 0, 0, 0, 0, 0, 0]
  | .colon m, l => ∃ s e, l = [58, s, e, 0, 0, 0, 0] ∧ NameIs x e s m ∧ m.length < x.length ∧ m ≠ []
  | .br test m, l => ∃ s e, l = [if test then 116 else 98, s, e, 0, 0, 0, 0] ∧ NameIs x e s m ∧ m.length < x.length
  | .y m, l => ∃ s e z e2 a b, l = [121, s, e, z, 0, 0, 0] ∧ m = a.zip b ∧ a.length = b.length ∧ YIs x z e s a ∧ YIs x z e2 (e + 1) b ∧ a.length < x.length
  | .app t, l => ∃ s e, l = [97, s, e, 0, 0, 0, 0] ∧ TextIs x e s t ∧ t.length < x.length
  | .ins t, l => ∃ s e, l = [105, s, e, 0, 0, 0, 0] ∧ TextIs x e s t ∧ t.length < x.length
  | .chg t, l => ∃ s e, l = [99, s, e, 0, 0, 0, 0] ∧ TextIs x e s t ∧ t.length < x.length
  | .block n, l => ∃ s, l = [123, s, 0, 0, 0, 0, 0] ∧ s.toNat = 12 * n ∧ n < 2 ^ 56
  | .s s, l => ∃ z i e k, l = [115, z, i, e, k, oneIf s.all, oneIf s.show'] ∧ (if s.same then z = 4611686018427387904 else (z, s.pat) ∈ ps) ∧ NewIs x e i s.new ∧ e.toNat < 2 ^ 32 ∧ e.toNat - i.toNat < x.length ∧ k.toNat = s.nth
def Row (x : List UInt8) (ps : List (UInt64 × Pat)) (c : Cmd) (r : Range) (l : List UInt64) : Prop :=
  ∃ p p' a q d m, l = p' :: a :: q :: d :: oneIf c.neg :: m ∧ AddrNum ps c.a p a ∧ RangeNum r p p' ∧ (c.b = none → r = .before) ∧ AddrNum ps c.b q d ∧ (c.a = none → c.b = none) ∧ ActNum x ps c.act m
def Rows (x : List UInt8) (ps : List (UInt64 × Pat)) : List (Cmd × Range) → List UInt64 → Prop
  | [], l => l = []
  | (c, r) :: cs, l => ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = 12 ∧ Row x ps c r l1 ∧ Rows x ps cs l2
theorem ActNum.more {x ps a l} (h : ActNum x ps a l) (qs) : ActNum x (ps ++ qs) a l := by
  cases a with
  | s s =>
    obtain ⟨z, i, e, k, h1, h2, h3⟩ := h
    refine ⟨z, i, e, k, h1, ?_, h3⟩
    split at h2
    · next q => rw [if_pos q]; exact h2
    · next q => rw [if_neg q]; exact List.mem_append_left _ h2
  | _ => exact h
theorem Row.more {x ps c r l} (h : Row x ps c r l) (qs) : Row x (ps ++ qs) c r l := by
  obtain ⟨p, p', a, q, d, m, h1, h2, h3, h4, h5, h6, h7⟩ := h; exact ⟨p, p', a, q, d, m, h1, h2.more qs, h3, h4, h5.more qs, h6, h7.more qs⟩
theorem Rows.more {x ps} (cs) : ∀ {l}, Rows x ps cs l → ∀ qs, Rows x (ps ++ qs) cs l := by
  induction cs with
  | nil => intro l h qs; exact h
  | cons c cs ih => intro l ⟨l1, l2, h1, h2, h3, h4⟩ qs; exact ⟨l1, l2, h1, h2, h3.more qs, ih h4 qs⟩
theorem Rows.append {x ps} (cs ds) : ∀ {l l'}, Rows x ps cs l → Rows x ps ds l' → Rows x ps (cs ++ ds) (l ++ l') := by
  induction cs with
  | nil => intro l l' h h'; have h : l = [] := h; subst h; exact h'
  | cons c cs ih => intro l l' ⟨l1, l2, h1, h2, h3, h4⟩ h'; exact ⟨l1, l2 ++ l', by rw [h1, List.append_assoc], h2, h3, ih h4 h'⟩
/-- two stages, one after the other -/
theorem Step.big {x j M b ps n m r i' b' G G'} (h : Step x j M b ps n r i' b' G) (hi : i' = 0) : Step x j M b ps (n + m) r 0 b' G' := by
  rcases h with h | h
  · exact .inl ⟨rfl, by omega⟩
  · exact absurd hi h.1
theorem ended_eq {x j i l} (h : At x j i l) : match endAt l with
    | none => ended x i = 0
    | some r => ended x i ≠ 0 ∧ At x j (ended x i) r ∧ r.length ≤ l.length := by
  have hb := blanks_at h
  have hl := skipBlank_le l
  have hi : (i == 0) = false := beq_eq_false_iff_ne.2 h.ne
  simp only [ended, hi, Bool.false_eq_true, if_false, endAt]
  cases q : skipBlank l with
  | nil => rw [q] at hb; simp only [hb.nil]; exact ⟨hb.ne, hb, Nat.zero_le _⟩
  | cons c r =>
    rw [q] at hb hl
    obtain ⟨h1, h2, h3, h4⟩ := hb.cons
    simp only [h1, ne0 h3, Bool.false_or, is8 10 10 rfl, is8 59 59 rfl, is8 35 35 rfl, is8 125 125 rfl]
    by_cases q1 : c = 10 ∨ c = 59 ∨ c = 35 ∨ c = 125
    · rw [if_pos q1, if_pos (by simpa [or_assoc] using q1)]; exact ⟨hb.ne, hb, hl⟩
    · rw [if_neg q1, if_neg (by simpa [or_assoc] using q1)]
theorem ended0 (x : List UInt8) : ended x 0 = 0 := rfl
theorem row_eq (t : Buf) (p a q c g l : UInt64) : row t p a q c g l = t ++ [p, a, q, c, g, l] := by simp [row, bpush]
/-- the place behind a pattern -/
theorem pattern_behind (x : List UInt8) (k z i f : UInt64) (b : Buf) : (pattern x k z i b f).i ≠ 0 → (pattern x k z i b f).i = patEnd (len' x) x z 0 i + 1 := by
  unfold pattern
  dsimp only
  split
  · intro h; exact absurd rfl h
  · dsimp only
    split
    · intro h; exact absurd rfl h
    · intro _; rfl
/-- where a pattern of `s` ends -/
theorem patEnd_at {x j i l} (z : UInt8) (hz : fenceC z = true) (h : At x j i l) :
    match upTo z .out l with
    | none => patEnd (len' x) x z.toUInt64 0 i = 0
    | some (_, r) => patEnd (len' x) x z.toUInt64 0 i ≠ 0 ∧ At x j (patEnd (len' x) x z.toUInt64 0 i) (z :: r) ∧ At x j (patEnd (len' x) x z.toUInt64 0 i + 1) r := by
  have key := patEnd_eq z hz (len' x) .out i l h h.fuel trivial
  rw [show Spot.code .out = 0 from rfl] at key
  generalize patEnd (len' x) x z.toUInt64 0 i = e at key ⊢
  cases q : upTo z .out l with
  | none => rw [q] at key; exact key
  | some tr =>
    obtain ⟨t, r⟩ := tr
    rw [q] at key
    obtain ⟨rfl, h2⟩ := key
    have hi := h.pos
    obtain ⟨e', s1, s2⟩ := Seg.append h.seg
    have : e' = e := UInt64.toNat_inj.1 (by have := s1.le; omega)
    subst this
    have wz : At x j e' (z :: r) := ⟨s2, h.rest, fun q => h.zero (by simp at q ⊢; exact .inr q), by omega⟩
    exact ⟨wz.ne, wz, wz.cons.2.1⟩
theorem subst_eq {x j i l b ps} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (t : Buf) (p a q c g : UInt64) (h : At x j i l) (hb : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) :
    match substAt k l with
    | none => (subst x k.code i p a q c g b t).i = 0
    | some (s, r) => (subst x k.code i p a q c g b t).i = 0 ∧ 65536 < b.length + Act.room (.s s) + 4 ∨ r.length < l.length ∧ ∃ m, (subst x k.code i p a q c g b t).t = t ++ p :: a :: q :: c :: g :: m ∧ m.length = 7 ∧
        Step x j M b ps (Act.room (.s s)) r (subst x k.code i p a q c g b t).i (subst x k.code i p a q c g b t).b fun ps => ActNum x ps (.s s) m := by
  cases l with
  | nil => simp only [subst, h.nil]; exact rfl
  | cons z l =>
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    simp only [subst, h1, substAt, fence_eq]
    cases f : fenceC z
    · simp
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have z0 : z ≠ 0 := by intro q; subst q; simp [fenceC] at f
    have z10 : z ≠ 10 := by intro q; subst q; simp [fenceC] at f
    by_cases em : l.head? = some z
    case pos =>
      cases l with
      | nil => cases em
      | cons d l =>
        have dz : d = z := by simpa using em
        subst dz
        obtain ⟨k1, k2, k3, k4⟩ := h2.cons
        rw [if_pos em]
        have m1 : patEnd (len' x) x d.toUInt64 0 (i + 1) = i + 1 := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show len' x ≠ 0 by have := h2.fuel; omega)
          rw [hn, patEnd]
          have a0 : (d.toUInt64 == 0) = false := ne0 z0
          have a10 : (d.toUInt64 == 10) = false := by rw [is8 10 10 rfl]; exact decide_eq_false z10
          simp only [k1, a0, a10, Bool.false_or, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
        have n1 := newEnd_eq d f (len' x) (i + 1 + 1) l k2 k2.fuel
        have mz : (i + 1 == 0) = false := beq_eq_false_iff_ne.2 h2.ne
        simp only [m1, mz, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, List.tail_cons]
        generalize newEnd (len' x) x d.toUInt64 (i + 1 + 1) = e at n1 ⊢
        cases q2 : newAt d l with
        | none => rw [q2] at n1; have n1 : e = 0 := n1; subst n1; simp
        | some a2 =>
          obtain ⟨ns, r2⟩ := a2
          rw [q2] at n1; simp only at n1
          obtain ⟨n1, n2, n3, n4, n5⟩ := n1
          simp only [beq_eq_false_iff_ne.2 n2, Bool.false_eq_true, if_false]
          have f1 := flags_eq (len' x) (r2.length + 1) (e + 1) 0 false false false r2 n4 n4.fuel (by omega)
          rw [show (0 : UInt64).toNat = 0 from rfl, show oneIf false = 0 from rfl] at f1
          generalize flags (len' x) x 0 0 0 0 (e + 1) = w at f1 ⊢
          cases q3 : flagsAt (r2.length + 1) 0 false false false r2 with
          | none =>
            rw [q3] at f1; have f1 : w.i = 0 := f1
            simp only
            split
            · rfl
            · exact f1
          | some a3 =>
            obtain ⟨⟨k', g', p', u'⟩, r3⟩ := a3
            rw [q3] at f1; simp only at f1
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f1
            have u1 : (w.u == 1) = u' := by rw [f6]; exact oneIf_iff u'
            simp only [u1]
            cases u'
            case true => simp
            simp only [Bool.false_eq_true, if_false]
            have ez : e.toNat < 2 ^ 32 ∧ e.toNat - (i + 1 + 1).toNat < x.length := by
              have a1 := n4.seg.le; have a2 := n4.pos; have a4 := k2.pos; have a5 := UInt64.le_iff_toNat_le.1 n1; have a6 := k2.seg.1
              by_cases big : e.toNat + 1 < 2 ^ 64
              · rw [add_nat _ _ (by simpa using big)] at a1; simp at a1; omega
              · have a3 := UInt64.toNat_lt e; rw [UInt64.toNat_add] at a2; simp at a2; omega
            refine .inr ⟨by simp at n5 ⊢; omega, [115, 4611686018427387904, i + 1 + 1, e, w.k, w.g, w.p], by simp [row_eq], rfl, .inr ⟨f1.ne, f1, by simp [Act.room], by simp at hb ⊢; omega, [], by simpa using hp, ?_⟩⟩
            exact ⟨_, _, _, _, by rw [f4, f5], rfl, n3, ez.1, ez.2, f3⟩
    rw [if_neg em]
    have pe := patEnd_at z f h2
    cases q0 : upTo z .out l with
    | none => rw [q0] at pe; have pe : patEnd (len' x) x z.toUInt64 0 (i + 1) = 0 := pe; simp [pe]
    | some a0 =>
      obtain ⟨tx, r⟩ := a0
      rw [q0] at pe; simp only at pe
      obtain ⟨pe1, pe3, pe2⟩ := pe
      generalize hm : patEnd (len' x) x z.toUInt64 0 (i + 1) = m at pe1 pe2 pe3 ⊢
      have ns1 : (m == i + 1) = false := by
        rw [beq_eq_false_iff_ne]
        intro q
        apply em
        have := pe3.cons.1
        rw [q] at this
        cases l with
        | nil => rw [h2.nil] at this; exact absurd (UInt8.toUInt64_inj.1 this.symm) z0
        | cons d l => rw [h2.cons.1] at this; rw [UInt8.toUInt64_inj.1 this]; rfl
      have n1 := newEnd_eq z f (len' x) (m + 1) r pe2 pe2.fuel
      simp only [beq_eq_false_iff_ne.2 pe1, Bool.false_eq_true, if_false]
      generalize newEnd (len' x) x z.toUInt64 (m + 1) = e at n1 ⊢
      cases q2 : newAt z r with
      | none => rw [q2] at n1; have n1 : e = 0 := n1; subst n1; simp
      | some a2 =>
        obtain ⟨ns, r2⟩ := a2
        rw [q2] at n1; simp only at n1
        obtain ⟨n1, n2, n3, n4, n5⟩ := n1
        simp only [beq_eq_false_iff_ne.2 n2, Bool.false_eq_true, if_false]
        have f1 := flags_eq (len' x) (r2.length + 1) (e + 1) 0 false false false r2 n4 n4.fuel (by omega)
        rw [show (0 : UInt64).toNat = 0 from rfl, show oneIf false = 0 from rfl] at f1
        generalize flags (len' x) x 0 0 0 0 (e + 1) = w at f1 ⊢
        cases q3 : flagsAt (r2.length + 1) 0 false false false r2 with
        | none =>
          rw [q3] at f1; have f1 : w.i = 0 := f1
          simp only [ns1, Bool.false_eq_true, if_false]
          repeat' split
          all_goals first | rfl | exact f1
        | some a3 =>
          obtain ⟨⟨k', g', p', u'⟩, r3⟩ := a3
          rw [q3] at f1; simp only at f1
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f1
          have key := pattern_eq hM k z f h2 (by simp at hb; omega) hp u'
          rw [← f6] at key
          simp only [ns1, Bool.false_eq_true, if_false]
          have pi := pattern_behind x k.code z.toUInt64 (i + 1) w.u b
          generalize pattern x k.code z.toUInt64 (i + 1) b w.u = y at key pi ⊢
          cases q1 : patAt k z l u' with
          | none => rw [q1] at key; have key : y.i = 0 := key; simp [key]
          | some a1 =>
            obtain ⟨P, r'⟩ := a1
            rw [q1] at key
            obtain ⟨k1, k2⟩ := key
            have same : r' = r := by
              revert q1; rw [patAt, q0]; dsimp only
              split
              · intro h; cases h
              · intro h; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h; rfl
            subst same
            simp only
            rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3, k4, k5, qs, k6, k7⟩
            · -- too much room
              simp only [k2, beq_self_eq_true, if_true]
              cases ns.all (New.known P)
              · simp
              simp only [Bool.not_true, Bool.false_eq_true, if_false]
              exact .inl ⟨trivial, k3⟩
            · simp only [beq_eq_false_iff_ne.2 k2, Bool.false_eq_true, if_false]
              have yi : y.i = m + 1 := by rw [pi k2, hm]
              have yb : (bsize y.b).toNat = y.b.length := size_at _ (by omega)
              have ez : e.toNat < 2 ^ 32 ∧ e.toNat - y.i.toNat < x.length := by
                rw [yi]
                have a1 := n4.seg.le; have a2 := n4.pos; have a4 := pe2.pos; have a5 := UInt64.le_iff_toNat_le.1 n1; have a6 := pe2.seg.1
                by_cases big : e.toNat + 1 < 2 ^ 64
                · rw [add_nat _ _ (by simpa using big)] at a1; simp at a1; omega
                · have a3 := UInt64.toNat_lt e; rw [UInt64.toNat_add] at a2; simp at a2; omega
              rw [← yi] at n3
              by_cases big : 65536 < bsize y.b
              · -- too much room
                simp only [big, decide_true, Bool.true_or, if_true]
                rw [lt64, yb] at big
                have big : 65536 < y.b.length := big
                cases ns.all (New.known P)
                · simp
                simp only [Bool.not_true, Bool.false_eq_true, if_false]
                exact .inl ⟨trivial, by simp only [Act.room, Bool.false_eq_true, if_false]; omega⟩
              simp only [big, decide_false, Bool.false_or]
              rw [lt64, yb] at big
              have big : ¬ 65536 < y.b.length := big
              rw [there_eq (P := P) (G := fun b => b.length = y.b.length ∧ Pats 0 b (ps ++ qs)) ⟨rfl, k6⟩ (Pats.stands (by omega) k7 (by have := k6.len k7; omega)) ns (len' x) y.i n3 (by omega) (by unfold len'; omega)]
              cases ns.all (New.known P)
              · simp [oneIf]
              simp only [Bool.not_true, show (oneIf true == 0) = false from rfl, Bool.false_eq_true, if_false]
              refine .inr ⟨by simp; omega, [115, bsize y.b, y.i, e, w.k, w.g, w.p], by simp [row_eq], rfl, .inr ⟨f1.ne, f1, k4, by simp at hb ⊢; omega, qs, k6, ?_⟩⟩
              exact ⟨_, _, _, _, by rw [f4, f5], k7, n3, ez.1, ez.2, f3⟩
theorem neg_eq {x j i l} (h : At x j i l) : let i2 := blanks (len' x) x i; let g : UInt64 := if rd x i2 == 33 then 1 else 0; let i3 := if g == 1 then blanks (len' x) x (i2 + 1) else i2
    g = oneIf (negAt l).1 ∧ At x j i3 (negAt l).2 ∧ (negAt l).2.length ≤ l.length := by
  have b := blanks_at h
  have b2 := skipBlank_le l
  simp only [negAt]
  cases q : skipBlank l with
  | nil => rw [q] at b; simp only [b.nil]; exact ⟨rfl, b, Nat.zero_le _⟩
  | cons c r =>
    rw [q] at b b2
    obtain ⟨h1, h2, h3, h4⟩ := b.cons
    simp only [h1, is8 33 33 rfl]
    by_cases q1 : c = 33
    · simp only [q1, decide_true, if_true, beq_self_eq_true]
      exact ⟨rfl, blanks_at h2, by have := skipBlank_le r; simp at b2; omega⟩
    · simp only [q1, decide_false, Bool.false_eq_true, if_false]; exact ⟨rfl, b, b2⟩
theorem act_eq (c : UInt8) (range : Bool) (z : UInt64) (hz : (z == 0) = !range) : (bare c.toUInt64 z == 1) = (actOf c range).isSome := by
  have e : ∀ l : UInt64, bare l z = bare l (if range then 1 else 0) := fun l => by
    have : (z == 0) = ((if range then 1 else 0 : UInt64) == 0) := by rw [hz]; cases range <;> rfl
    simp only [bare, this]
  rw [e]; revert c; cases range <;> exact allBytes (by decide)
theorem act_row {x ps c act range} (h : actOf c range = some act) : ActNum x ps act [c.toUInt64, 0, 0, 0, 0, 0, 0] := by
  simp only [actOf] at h
  have pick : ∀ {p : Prop} [Decidable p] {a b : Option Act}, (if p then a else b) = some act → p ∧ a = some act ∨ b = some act := by
    intro p _ a b h; by_cases q : p
    · rw [if_pos q] at h; exact .inl ⟨q, h⟩
    · rw [if_neg q] at h; exact .inr h
  iterate 13 (rcases pick h with ⟨q, h⟩ | h; (subst q; cases h; rfl))
  split at h
  next g => simp only [Option.some.injEq] at h; subst h; rw [g.1]; rfl
  cases h

theorem textEnd_eq {x j} : ∀ (N n : Nat) (i : UInt64) (l : List UInt8), l.length ≤ N → At x j i l → l.length < n →
    match textAt l with
    | none => textEnd n x i = 0
    | some (t, r) => textEnd n x i ≠ 0 ∧ At x j (textEnd n x i) r ∧ TextIs x (textEnd n x i) i t ∧ r.length ≤ l.length ∧ t.length ≤ l.length := by
  intro N; induction N with
  | zero =>
    intro n i l hN h hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have e : textEnd (n + 1) x i = i := by simp [textEnd, h.nil]
    simp only [textAt, e]; exact ⟨h.ne, h, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | succ N ih =>
    intro n i l hN h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have pos : ∀ {p q} {u : List UInt8}, At x j p u → At x j q l → u.length < l.length → q < p := fun a b c => by
      rw [lt64]; have := a.seg.2.2.1; have := b.seg.2.2.1; omega
    have stop : ∀ c u, l = c :: u → c = 10 → textEnd (n + 1) x i = i := fun c u e q => by
      subst e; obtain ⟨h1, _⟩ := h.cons; simp [textEnd, h1, q]
    have step : ∀ c u, l = c :: u → c ≠ 10 → textEnd (n + 1) x i = if c = 92 then (if rd x (i + 1) == 0 then 0 else textEnd n x (i + 2)) else textEnd n x (i + 1) := fun c u e q => by
      subst e; obtain ⟨h1, _, h3, _⟩ := h.cons
      simp only [textEnd, h1, ne0 h3, Bool.false_or, is8 10 10 rfl, is8 92 92 rfl, q, decide_false, Bool.false_eq_true, if_false, decide_eq_true_eq]
    rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
    · have e : textEnd (n + 1) x i = i := by simp [textEnd, h.nil]
      simp only [textAt, e]; exact ⟨h.ne, h, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h.cons
      simp only [textAt]
      by_cases q : c = 10
      · rw [if_pos q, stop c [] rfl q]; exact ⟨h.ne, h, rfl, Nat.le_refl _, by simp⟩
      rw [if_neg q]
      by_cases b : c = 92
      · rw [if_pos b, step c [] rfl q, if_pos b, h2.nil]; rfl
      rw [if_neg b]
      have e : textEnd (n + 1) x i = i + 1 := by
        rw [step c [] rfl q, if_neg b]
        cases n with
        | zero => simp at hn
        | succ n => simp [textEnd, h2.nil]
      simp only [e]
      refine ⟨h2.ne, h2, ⟨pos h2 h (by simp), .inl ⟨?_, h1, rfl⟩⟩, by simp, by simp⟩
      rw [h1]; exact fun w => b (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
    · obtain ⟨h1, h2, h3, h4⟩ := h.cons
      obtain ⟨d1, d2, d3, d4⟩ := h2.cons
      have i2 : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
      simp only [textAt]
      by_cases q : c = 10
      · rw [if_pos q, stop c _ rfl q]; exact ⟨h.ne, h, rfl, Nat.le_refl _, by simp⟩
      rw [if_neg q]
      by_cases b : c = 92
      · have e : textEnd (n + 1) x i = textEnd n x (i + 2) := by rw [step c _ rfl q, if_pos b, d1, ne0 d3]; rfl
        rw [if_pos b, e, i2]
        have := ih n (i + 1 + 1) l (by simp at hN; omega) d2 (by simp at hn; omega)
        cases t : textAt l with
        | none => rw [t] at this; exact this
        | some a =>
          obtain ⟨t', r⟩ := a
          rw [t] at this
          obtain ⟨a1, a2, a3, a4, a5⟩ := this
          simp only [Option.map_some]
          refine ⟨a1, a2, ⟨pos a2 h (by simp; omega), .inr ⟨?_, by rw [d1], i2 ▸ a3⟩⟩, by simp; omega, by simp; omega⟩
          rw [h1, b]; rfl
      · have e : textEnd (n + 1) x i = textEnd n x (i + 1) := by rw [step c _ rfl q, if_neg b]
        rw [if_neg b, e]
        have := ih n (i + 1) (d :: l) (by simp at hN ⊢; omega) h2 (by simp at hn ⊢; omega)
        cases t : textAt (d :: l) with
        | none => rw [t] at this; exact this
        | some a =>
          obtain ⟨t', r⟩ := a
          rw [t] at this
          obtain ⟨a1, a2, a3, a4, a5⟩ := this
          simp only [Option.map_some]
          refine ⟨a1, a2, ⟨pos a2 h (by simp at a4 ⊢; omega), .inl ⟨?_, h1, a3⟩⟩, by simp at a4 ⊢; omega, by simp at a5 ⊢; omega⟩
          rw [h1]; exact fun w => b (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
theorem close_fields {a b neg act r c r'} (h : closeAt a b neg act r = some (c, r')) : c.a = a ∧ c.b = b := by
  unfold closeAt at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨rfl, rfl⟩
    · cases h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨rfl, rfl⟩
/-- one command -/
theorem yEnd_eq {x j} (z : UInt8) (hz : fenceC z = true) : ∀ (N n : Nat) (i : UInt64) (l : List UInt8), l.length ≤ N → At x j i l → l.length + 1 < n →
    match ystr z l with
    | none => yEnd n x z.toUInt64 i = 0
    | some (a, r) => ∃ e : UInt64, yEnd n x z.toUInt64 i = e ∧ e ≠ 0 ∧ i.toNat ≤ e.toNat ∧ At x j (e + 1) r ∧ YIs x z.toUInt64 e i a ∧ a.length + r.length < l.length := by
  have z0 : z ≠ 0 := by intro q; subst q; simp [fenceC] at hz
  have bz : ∀ c : UInt8, (c.toUInt64 == z.toUInt64) = decide (c = z) := fun c => is8 _ z rfl
  have zz : ((0 : UInt64) == z.toUInt64) = false := by
    have := bz 0; rw [show (0 : UInt8).toUInt64 = 0 from rfl] at this; rw [this]; exact decide_eq_false (fun q => z0 q.symm)
  have endz : ∀ (n : Nat) (i : UInt64), rd x i = 0 → yEnd n x z.toUInt64 i = 0 := by
    intro n i h; cases n with
    | zero => rfl
    | succ n => rw [yEnd]; simp only [h, zz, Bool.false_eq_true, if_false]; rfl
  intro N; induction N with
  | zero =>
    intro n i l hN h _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact endz n i h.nil
  | succ N ih =>
    intro n i l hN h hn
    rcases l with _ | ⟨c, l⟩
    · exact endz n i h.nil
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    have c0 : (c.toUInt64 == 0) = false := ne0 h3
    have n92 : (z = 92) = False := by
      apply eq_false; intro q; subst q; simp [fenceC] at hz
    have step : yEnd (n + 1) x z.toUInt64 i = if c = z then i else if c = 10 then 0 else
        if c = 92 then (if yEsc (rd x (i + 1)) z.toUInt64 == 256 then 0 else yEnd n x z.toUInt64 (i + 2)) else yEnd n x z.toUInt64 (i + 1) := by
      rw [yEnd]
      simp only [h1, bz, c0, Bool.false_or, is8 10 10 rfl, is8 92 92 rfl, decide_eq_true_eq]
    have here : c = z → ∃ e : UInt64, yEnd (n + 1) x z.toUInt64 i = e ∧ e ≠ 0 ∧ i.toNat ≤ e.toNat ∧ At x j (e + 1) l ∧ YIs x z.toUInt64 e i [] ∧ 0 + l.length < (c :: l).length := by
      intro q
      exact ⟨i, by rw [step, if_pos q], h.ne, Nat.le_refl _, h2, rfl, by simp⟩
    rcases l with _ | ⟨d, l⟩
    · simp only [ystr]
      by_cases q : c = z
      · rw [if_pos q]; exact here q
      · rw [if_neg q]
        show yEnd (n + 1) x z.toUInt64 i = 0
        rw [step, if_neg q]
        split
        · rfl
        split
        · have : yEsc (rd x (i + 1)) z.toUInt64 = 256 := by
            rw [h2.nil, yEsc, zz]; rfl
          rw [this]; rfl
        · exact endz _ _ h2.nil
    simp only [ystr]
    obtain ⟨d1, d2, d3, d4⟩ := h2.cons
    by_cases q : c = z
    · rw [if_pos q]; exact here q
    rw [if_neg q]
    by_cases q10 : c = 10
    · rw [if_pos q10]; show yEnd (n + 1) x z.toUInt64 i = 0
      rw [step, if_neg q, if_pos q10]
    rw [if_neg q10]
    by_cases q92 : c = 92
    · rw [if_pos q92]
      have esc : yEsc d.toUInt64 z.toUInt64 = if d = z ∨ d = 110 ∨ d = 92 then (if d = z then z else if d = 110 then 10 else 92).toUInt64 else 256 := by
        unfold yEsc
        simp only [bz, is8 110 110 rfl, is8 92 92 rfl, decide_eq_true_eq]
        by_cases a : d = z
        · simp [a]
        by_cases b : d = 110
        · subst b; simp [a]
        by_cases c : d = 92
        · subst c; simp [a]
        · simp [a, b, c]
      have i2 : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
      by_cases ok : d = z ∨ d = 110 ∨ d = 92
      case neg =>
        rw [if_neg ok]; show yEnd (n + 1) x z.toUInt64 i = 0
        rw [step, if_neg q, if_neg q10, if_pos q92, d1, esc, if_neg ok]; rfl
      rw [if_pos ok]
      obtain ⟨dd, hd⟩ : ∃ dd : UInt8, dd = (if d = z then z else if d = 110 then 10 else 92) := ⟨_, rfl⟩
      rw [← hd]
      rw [← hd, if_pos ok] at esc
      have no : (yEsc (rd x (i + 1)) z.toUInt64 == 256) = false := by
        rw [d1, esc, beq_eq_false_iff_ne]
        intro w
        have := dd.toNat_lt
        have : dd.toUInt64.toNat = 256 := by rw [w]; rfl
        simp at this; omega
      have st : yEnd (n + 1) x z.toUInt64 i = yEnd n x z.toUInt64 (i + 1 + 1) := by
        rw [step, if_neg q, if_neg q10, if_pos q92, no, i2]; rfl
      have r := ih n (i + 1 + 1) l (by simp at hN; omega) d2 (by simp at hn; omega)
      rw [st]
      cases hs : ystr z l with
      | none => rw [hs] at r; exact r
      | some a =>
        obtain ⟨a, r'⟩ := a
        rw [hs] at r
        obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := r
        have le : i.toNat + 2 = (i + 1 + 1).toNat := by omega
        refine ⟨e, e1, e2, by omega, e4, ⟨by rw [lt64]; omega, ?_, ?_⟩, by simp; omega⟩
        · rw [yChar, h1, q92, if_pos (by rfl), d1]; exact esc
        · rw [yNext, h1, q92, if_pos (by rfl), i2]; exact e5
    · rw [if_neg q92]
      have st : yEnd (n + 1) x z.toUInt64 i = yEnd n x z.toUInt64 (i + 1) := by
        rw [step, if_neg q, if_neg q10, if_neg q92]
      have r := ih n (i + 1) (d :: l) (by simp at hN ⊢; omega) h2 (by simp at hn ⊢; omega)
      rw [st]
      cases hs : ystr z (d :: l) with
      | none => rw [hs] at r; exact r
      | some a =>
        obtain ⟨a, r'⟩ := a
        rw [hs] at r
        obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := r
        have n9 : (c.toUInt64 == 92) = false := by rw [is8 92 92 rfl]; exact decide_eq_false q92
        refine ⟨e, e1, e2, by omega, e4, ⟨by rw [lt64]; omega, ?_, ?_⟩, by simp at e6 ⊢; omega⟩
        · rw [yChar, h1, n9]; rfl
        · rw [yNext, h1, n9]; exact e5
theorem yCount_eq {x z e} (t : List UInt8) : ∀ (n : Nat) (i k : UInt64), YIs x z e i t → t.length < n → k.toNat + t.length < 2 ^ 64 → (yCount n x i e k).toNat = k.toNat + t.length := by
  induction t with
  | nil =>
    intro n i k h _ _
    have h : i = e := h
    have : ¬ i < e := by rw [h, lt64]; omega
    cases n <;> simp [yCount, this]
  | cons c t ih =>
    intro n i k h hn hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, _, h3⟩ := h
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [add_nat _ _ (by simp at hk ⊢; omega)]; rfl
    rw [yCount, if_pos h1, ih n _ _ h3 (by simp at hn; omega) (by simp at hk; omega), k1]; simp; omega
theorem labelByte_eq (c : UInt8) : (labelByte c.toUInt64 == 1) = labelC c := by revert c; exact allBytes (by decide)
theorem labelEnd_eq {x j} (l : List UInt8) : ∀ (n : Nat) (i : UInt64), At x j i l → l.length < n →
    At x j (labelEnd n x i) (l.dropWhile labelC) ∧ NameIs x (labelEnd n x i) i (l.takeWhile labelC) ∧ i.toNat ≤ (labelEnd n x i).toNat := by
  induction l with
  | nil =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : labelEnd (n + 1) x i = i := by rw [labelEnd, h.nil]; rfl
    rw [this]; exact ⟨h, rfl, Nat.le_refl _⟩
  | cons c l ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, _, h4⟩ := h.cons
    rw [labelEnd, h1, labelByte_eq]
    cases q : labelC c
    · simp only [Bool.false_eq_true, if_false, List.dropWhile_cons, List.takeWhile_cons, q]; exact ⟨h, rfl, Nat.le_refl _⟩
    · simp only [if_true, List.dropWhile_cons, List.takeWhile_cons, q]
      obtain ⟨a1, a2, a3⟩ := ih n (i + 1) h2 (by simpa using hn)
      exact ⟨a1, ⟨by rw [lt64]; omega, h1, a2⟩, by omega⟩
theorem command_eq {x j i l b ps} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (t : Buf) (h : At x j i l) (hb : b.length + 48 * l.length ≤ M) (hp : Pats 0 b ps) :
    match cmdAt k l with
    | none => (command x k.code i b t).i = 0
    | some (c, r) => (command x k.code i b t).i = 0 ∧ 65536 < b.length + c.room + 4 ∨ r.length < l.length ∧ ∃ m, (command x k.code i b t).t = t ++ m ∧ m.length = 12 ∧
        Step x j M b ps c.room r (command x k.code i b t).i (command x k.code i b t).b fun ps => Row x ps c .before m := by
  have p1 := place_eq hM k h hb hp
  simp only [command, cmdAt]
  generalize place x k.code i b = y at p1 ⊢
  cases q1 : addrAt k l with
  | none => rw [q1] at p1; have p1 : y.i = 0 := p1; simp [p1]
  | some a1 =>
    obtain ⟨a, r1⟩ := a1
    rw [q1] at p1
    obtain ⟨p1, _, p2⟩ := p1
    simp only
    rcases p2 with ⟨p2, p3⟩ | ⟨p2, p3, p4, p5, qs, p6, p7⟩
    · simp only [p2, beq_self_eq_true, if_true]
      split
      · trivial
      · next c r hc =>
        refine .inl ⟨trivial, ?_⟩
        have : c.a = a := by
          revert hc; cases secondAt k a.isSome (skipBlank r1) with
          | none => simp
          | some a2 => simp only; cases actAt k a2.1.isSome (negAt a2.2).2 with
            | none => simp
            | some a3 =>
              exact fun h => (close_fields h).1
        simp only [roomO] at p3; simp only [Cmd.room, this]; omega
    simp only [beq_eq_false_iff_ne.2 p2, Bool.false_eq_true, if_false]
    have b1 := blanks_at p3
    have b2 := skipBlank_le r1
    have s1 := second_eq hM k a.isSome y.t (by rw [p7.none_iff]; cases a <;> rfl) b1 (by omega) p6
    generalize second x k.code y.t (blanks (len' x) x y.i) y.b = w at s1 ⊢
    cases q2 : secondAt k a.isSome (skipBlank r1) with
    | none => rw [q2] at s1; have s1 : w.i = 0 := s1; simp [s1]
    | some a2 =>
      obtain ⟨b', r2⟩ := a2
      rw [q2] at s1
      obtain ⟨s1, s2⟩ := s1
      simp only
      rcases s2 with ⟨s2, s3⟩ | ⟨s2, s3, s4, s5, qs2, s6, s7⟩
      · simp only [s2, beq_self_eq_true, if_true]
        split
        · trivial
        · next c r hc =>
          refine .inl ⟨trivial, ?_⟩
          have : c.a = a ∧ c.b = b' := by
            revert hc; cases actAt k b'.isSome (negAt r2).2 with
              | none => simp
              | some a3 =>
                exact fun h => close_fields h
          simp only [roomO] at s3 p4; simp only [Cmd.room, this.1, this.2]; omega
      simp only [beq_eq_false_iff_ne.2 s2, Bool.false_eq_true, if_false]
      obtain ⟨g1, g2, g3⟩ := neg_eq s3
      generalize (if (if rd x (blanks (len' x) x w.i) == 33 then (1 : UInt64) else 0) == 1 then blanks (len' x) x (blanks (len' x) x w.i + 1) else blanks (len' x) x w.i) = i3 at g2 ⊢
      rw [g1]
      generalize negAt r2 = nr at g2 g3 ⊢
      obtain ⟨neg, r3⟩ := nr
      have sum : ∀ act, (⟨a, b', neg, act⟩ : Cmd).room = roomO a + roomO b' + act.room := fun act => rfl
      have hnb : a = none → b' = none := by
        rintro rfl
        revert q2; cases skipBlank r1 with
        | nil => intro h; cases h; rfl
        | cons c l => rw [secondAt, if_neg (by simp)]; intro h; cases h; rfl
      cases r3 with
      | nil => simp only [g2.nil, actAt]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by rw [show bare 0 w.t = 0 by simp [bare]]; decide), if_neg (by decide)]
      | cons c r3 =>
        obtain ⟨h1, h2, h3, h4⟩ := g2.cons
        have p8 := p7.more qs2
        simp only [h1, actAt, is8 115 115 rfl]
        have q36 : ∀ z : UInt64, (c = 105 ∨ c = 99 ∨ c = 97) → bare c.toUInt64 z = 0 := fun z q => by rcases q with rfl | rfl | rfl <;> simp [bare]
        by_cases q3 : c = 115
        · rw [if_pos q3, if_pos (by simpa using q3)]
          have u1 := subst_eq hM k t y.t y.a w.t w.a (oneIf neg) h2 (by simp at g3; omega) s6
          generalize subst x k.code (i3 + 1) y.t y.a w.t w.a (oneIf neg) w.b t = u at u1 ⊢
          cases q4 : substAt k r3 with
          | none => rw [q4] at u1; have u1 : u.i = 0 := u1; simp [u1, ended0]
          | some a4 =>
            obtain ⟨s, r4⟩ := a4
            rw [q4] at u1
            simp only [Option.map_some, closeAt]
            rcases u1 with ⟨u1, u2⟩ | ⟨u1, m, u2, u3, u4⟩
            · rw [u1, ended0]
              cases endAt r4 with
              | none => rfl
              | some r5 => exact .inl ⟨rfl, by simp only [Option.map_some, sum]; omega⟩
            rcases u4 with ⟨u4, u5⟩ | ⟨u4, u5, u6, u7, qs3, u8, u9⟩
            · rw [u4, ended0]
              cases endAt r4 with
              | none => rfl
              | some r5 => exact .inl ⟨rfl, by simp only [Option.map_some, sum]; omega⟩
            have e1 := ended_eq u5
            cases q5 : endAt r4 with
            | none => rw [q5] at e1; exact e1
            | some r5 =>
              rw [q5] at e1
              obtain ⟨e1, e2, e3⟩ := e1
              refine .inr ⟨by simp at g3 ⊢; omega, _, u2, by simp [u3], .inr ⟨e1, e2, by simp only [sum]; omega, by omega, qs ++ (qs2 ++ qs3), by simpa using u8, ?_⟩⟩
              have := p8.more qs3; have := s7.more qs3
              exact ⟨_, _, _, _, _, m, rfl, by simpa using p8.more qs3, rfl, fun _ => rfl, by simpa using s7.more qs3, hnb, by simpa using u9⟩
        · by_cases qj : c = 58 ∨ c = 98 ∨ c = 116
          case pos =>
            have isJ : (c.toUInt64 == 58 || c.toUInt64 == 98 || c.toUInt64 == 116) = true := by rcases qj with rfl | rfl | rfl <;> rfl
            have qy : ¬ c = 121 := by rcases qj with rfl | rfl | rfl <;> decide
            have nb : ¬ c = 123 := by rcases qj with rfl | rfl | rfl <;> decide
            rw [if_neg q3, if_neg qy, if_neg (show ¬ decide (c = 115) = true by simpa using q3), if_pos isJ]
            have b1 := blanks_at h2
            have b2 := skipBlank_le r3
            have le := labelEnd_eq (skipBlank r3) (len' x) _ b1 b1.fuel
            have sl : (skipBlank r3).length < x.length := by have := b1.fuel; unfold len' at this; omega
            have nl : ((skipBlank r3).takeWhile labelC).length < x.length := Nat.lt_of_le_of_lt (List.takeWhile_sublist _).length_le sl
            have dl : ((skipBlank r3).dropWhile labelC).length ≤ (skipBlank r3).length := (List.dropWhile_sublist _).length_le
            generalize hs : blanks (len' x) x (i3 + 1) = s1 at b1 le ⊢
            obtain ⟨l1, l2, l3⟩ := le
            generalize labelEnd (len' x) x s1 = e at l1 l2 l3 ⊢
            have e0 : (e == s1) = decide ((skipBlank r3).takeWhile labelC = []) := by
              rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
              cases hn : (skipBlank r3).takeWhile labelC with
              | nil => rw [hn] at l2; have l2 : s1 = e := l2; exact ⟨fun _ => rfl, fun _ => l2.symm⟩
              | cons a t =>
                rw [hn] at l2
                obtain ⟨m1, _, _⟩ := l2
                rw [lt64] at m1
                exact ⟨fun q => by rw [q] at m1; omega, fun q => by cases q⟩
            have e1 := ended_eq l1
            have done : ∀ (act : Act) (m7 : List UInt64), m7.length = 7 → act.room = 0 → ActNum x (ps ++ (qs ++ qs2)) act m7 →
                match (endAt ((skipBlank r3).dropWhile labelC)).map (fun r => ((⟨a, b', neg, act⟩ : Cmd), r)) with
                | none => ended x e = 0
                | some (c', r) => ended x e = 0 ∧ 65536 < b.length + c'.room + 4 ∨ r.length < l.length ∧ ∃ m, t ++ y.t :: y.a :: w.t :: w.a :: oneIf neg :: m7 = t ++ m ∧ m.length = 12 ∧
                    Step x j M b ps c'.room r (ended x e) w.b fun ps => Row x ps c' .before m := by
              intro act m7 h7 a0 an
              cases q5 : endAt ((skipBlank r3).dropWhile labelC) with
              | none => rw [q5] at e1; exact e1
              | some r5 =>
                rw [q5] at e1
                obtain ⟨e1, e2, e3⟩ := e1
                refine .inr ⟨by simp at g3 ⊢; omega, _, rfl, by simp [h7], .inr ⟨e1, e2, by simp only [sum, a0]; omega, by simp at g3 ⊢; omega, qs ++ qs2, by simpa using s6, ?_⟩⟩
                exact ⟨_, _, _, _, _, _, rfl, by simpa using p8, rfl, fun _ => rfl, by simpa using s7, hnb, an⟩
            have rows : ∀ (u v : UInt64), row (row t y.t y.a w.t w.a (oneIf neg) c.toUInt64) u v 0 0 0 0 = t ++ y.t :: y.a :: w.t :: w.a :: oneIf neg :: [c.toUInt64, u, v, 0, 0, 0, 0] := by
              intro u v; simp [row_eq]
            have z0 : (y.t != 0) = !a.isNone := by rw [bne, p7.none_iff]
            have g0 : (oneIf neg != 0) = neg := by cases neg <;> rfl
            by_cases q58 : c = 58
            · subst q58
              simp only [show ((58 : UInt8).toUInt64 == 58) = true from rfl, Bool.true_and, z0, g0, e0, if_true]
              by_cases bad : (!a.isNone || neg) = true
              · rw [if_pos bad]
                have nz : ¬ (a.isNone && !neg) = true := by revert bad; cases a.isNone <;> cases neg <;> decide
                by_cases qe : (skipBlank r3).takeWhile labelC = []
                · simp only [qe, if_true]
                · simp only [qe, if_false, closeAt, if_neg nz]
              rw [if_neg bad]
              have ok : (a.isNone && !neg) = true := by revert bad; cases a.isNone <;> cases neg <;> decide
              by_cases qe : (skipBlank r3).takeWhile labelC = []
              · simp only [qe, decide_true, if_true]
              simp only [qe, decide_false, Bool.false_eq_true, if_false, Option.map_some, closeAt, if_pos ok, rows]
              exact done (.colon _) [58, s1, e, 0, 0, 0, 0] rfl rfl ⟨_, _, rfl, l2, nl, qe⟩
            have n58 : (c.toUInt64 == 58) = false := by rw [is8 58 58 rfl]; exact decide_eq_false q58
            have q9 : c = 98 ∨ c = 116 := qj.resolve_left q58
            simp only [n58, Bool.false_and, Bool.false_eq_true, if_false, if_neg q58, if_pos q9, closeAt, rows]
            refine done (.br (c == 116) _) [c.toUInt64, s1, e, 0, 0, 0, 0] rfl rfl ⟨_, _, ?_, l2, nl⟩
            rcases q9 with rfl | rfl <;> rfl
          have nj : ¬ (c.toUInt64 == 58 || c.toUInt64 == 98 || c.toUInt64 == 116) = true := by
            rw [is8 58 58 rfl, is8 98 98 rfl, is8 116 116 rfl]; simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using qj
          have q58 : ¬ c = 58 := fun q => qj (.inl q)
          have q9 : ¬ (c = 98 ∨ c = 116) := fun q => qj (.inr q)
          by_cases qy : c = 121
          case pos =>
            have isY : (c.toUInt64 == 121) = true := by rw [qy]; rfl
            rw [if_neg q3, if_pos qy, if_neg (show ¬ decide (c = 115) = true by simpa using q3), if_neg nj, if_pos isY]
            rcases r3 with _ | ⟨z, r5⟩
            · simp only [yAt, Option.map_none]
              rw [show rd x (i3 + 1) = 0 from h2.nil, if_pos (by decide)]
            obtain ⟨w1, w2, _, w4⟩ := h2.cons
            simp only [yAt, w1, fence_eq]
            by_cases fz : fenceC z = true
            case neg => simp only [fz, Bool.not_false, if_true, Option.map_none]
            simp only [fz, Bool.not_true, Bool.false_eq_true, if_false]
            have i2 : i3 + 2 = i3 + 1 + 1 := by rw [UInt64.add_assoc]; rfl
            have y1 := yEnd_eq z fz r5.length (len' x) (i3 + 1 + 1) r5 (Nat.le_refl _) w2 (by have := h2.fuel; simpa using this)
            rw [i2]
            cases s1 : ystr z r5 with
            | none => rw [s1] at y1; have y1 : yEnd (len' x) x z.toUInt64 (i3 + 1 + 1) = 0 := y1; simp [y1]
            | some a =>
              obtain ⟨sa, r6⟩ := a
              rw [s1] at y1
              obtain ⟨e1, y11, y12, _, y14, y15, y16⟩ := y1
              simp only [y11, beq_eq_false_iff_ne.2 y12, Bool.false_eq_true, if_false]
              have y2 := yEnd_eq z fz r6.length (len' x) (e1 + 1) r6 (Nat.le_refl _) y14 (by have := h2.fuel; simp at this; omega)
              cases s2 : ystr z r6 with
              | none => rw [s2] at y2; have y2 : yEnd (len' x) x z.toUInt64 (e1 + 1) = 0 := y2; simp [y2]
              | some a' =>
                obtain ⟨sb, r7⟩ := a'
                rw [s2] at y2
                obtain ⟨e2, y21, y22, _, y24, y25, y26⟩ := y2
                simp only [y21, beq_eq_false_iff_ne.2 y22, Bool.false_eq_true, if_false]
                have lx : r5.length < x.length := by have := h2.fuel; unfold len' at this; simp at this; omega
                have c1 := yCount_eq sa (len' x) (i3 + 1 + 1) 0 y15 (by have := h2.fuel; simp at this; omega) (by have := j.toNat_lt; have := h2.seg.le; simp at this ⊢; omega)
                have c2 := yCount_eq sb (len' x) (e1 + 1) 0 y25 (by have := h2.fuel; simp at this; omega) (by have := j.toNat_lt; have := h2.seg.le; simp at this ⊢; omega)
                have same : (yCount (len' x) x (i3 + 1 + 1) e1 0 != yCount (len' x) x (e1 + 1) e2 0) = decide (sa.length ≠ sb.length) := by
                  rw [bne, decide_not, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, c1, c2]; simp
                rw [same]
                by_cases len : sa.length = sb.length
                case neg => rw [if_neg len]; simp [len]
                rw [if_pos len, if_neg (by simp [len])]
                simp only [Option.map_some, closeAt]
                have a0 : (Act.y (sa.zip sb)).room = 0 := rfl
                have e1' := ended_eq y24
                cases q5 : endAt r7 with
                | none => rw [q5] at e1'; simpa using e1'
                | some r8 =>
                  rw [q5] at e1'
                  obtain ⟨f1, f2, f3⟩ := e1'
                  refine .inr ⟨by simp at g3 ⊢; omega, [y.t, y.a, w.t, w.a, oneIf neg, c.toUInt64, i3 + 1 + 1, e1, z.toUInt64, 0, 0, 0], by simp [row_eq], rfl, .inr ⟨f1, f2, by simp only [sum, a0]; omega, by simp at g3 ⊢; omega, qs ++ qs2, by simpa using s6, ?_⟩⟩
                  refine ⟨_, _, _, _, _, _, rfl, by simpa using p8, rfl, fun _ => rfl, by simpa using s7, hnb, ?_⟩
                  rw [qy]
                  exact ⟨_, _, _, _, sa, sb, rfl, rfl, len, y15, y25, by omega⟩
          have ny : ¬ (c.toUInt64 == 121) = true := by rw [is8 121 121 rfl]; simpa using qy
          by_cases qb : c = 123
          case pos =>
            have isB : (c.toUInt64 == 123) = true := by rw [qb]; rfl
            rw [if_neg q3, if_neg qy, if_neg q58, if_neg q9, if_pos qb, if_neg (show ¬ decide (c = 115) = true by simpa using q3), if_neg nj, if_neg ny, if_pos isB]
            have a0 : (Act.block 0).room = 0 := rfl
            refine .inr ⟨by simp at g3 ⊢; omega, [y.t, y.a, w.t, w.a, oneIf neg, c.toUInt64, 0, 0, 0, 0, 0, 0], by simp [row_eq], rfl, .inr ⟨h2.ne, h2, by simp only [sum, a0]; omega, by show List.length w.b + 48 * r3.length ≤ M; simp at g3; omega, qs ++ qs2, by simpa using s6, ?_⟩⟩
            exact ⟨_, _, _, _, _, _, rfl, by simpa using p8, rfl, fun _ => rfl, by simpa using s7, hnb, ⟨0, by rw [qb]; rfl, rfl, by decide⟩⟩
          have nb : ¬ (c.toUInt64 == 123) = true := by rw [is8 123 123 rfl]; simpa using qb
          by_cases q6 : c = 105 ∨ c = 99 ∨ c = 97
          case pos =>
            have isT : (c.toUInt64 == 105 || c.toUInt64 == 99 || c.toUInt64 == 97) = true := by rcases q6 with rfl | rfl | rfl <;> rfl
            rw [if_neg q3, if_neg qy, if_neg q58, if_neg q9, if_neg qb, if_pos q6, if_neg (show ¬ decide (c = 115) = true by simpa using q3), if_neg nj, if_neg ny, if_neg nb, if_neg (by rw [q36 w.t q6]; decide), if_pos isT]
            have i2 : i3 + 2 = i3 + 1 + 1 := by rw [UInt64.add_assoc]; rfl
            have i3' : i3 + 3 = i3 + 1 + 1 + 1 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
            have bne8 : ∀ (u : UInt8) (k : UInt64) (d : UInt8), d.toUInt64 = k → (u.toUInt64 != k) = decide (u ≠ d) := fun u k d e => by
              rw [bne, is8 k d e, ← decide_not]
            rcases r3 with _ | ⟨a1, _ | ⟨a2, r5⟩⟩
            · rw [if_pos (by rw [h2.nil]; rfl)]
            · obtain ⟨w1, w2, _⟩ := h2.cons
              rw [if_pos (by rw [i2, w2.nil, Bool.or_eq_true]; exact .inr rfl)]
            obtain ⟨w1, w2, _⟩ := h2.cons
            obtain ⟨v1, v2, _⟩ := w2.cons
            simp only [w1, i2, v1, bne8 _ 92 92 rfl, bne8 _ 10 10 rfl]
            by_cases ok : a1 = 92 ∧ a2 = 10
            case neg =>
              have n : (decide (a1 ≠ 92) || decide (a2 ≠ 10)) = true := by
                by_cases x1 : a1 = 92
                · by_cases x2 : a2 = 10
                  · exact absurd ⟨x1, x2⟩ ok
                  · simp [x2]
                · simp [x1]
              simp only [if_pos n, if_neg ok]
            have n : ¬ (decide (a1 ≠ 92) || decide (a2 ≠ 10)) = true := by simp [ok.1, ok.2]
            simp only [if_neg n, if_pos ok]
            have te := textEnd_eq r5.length (len' x) (i3 + 1 + 1 + 1) r5 (Nat.le_refl _) v2 v2.fuel
            rw [i3']
            cases ta : textAt r5 with
            | none => rw [ta] at te; exact te
            | some a =>
              obtain ⟨tx, r6⟩ := a
              rw [ta] at te
              obtain ⟨u1, u2, u3, u4, u5⟩ := te
              generalize textEnd (len' x) x (i3 + 1 + 1 + 1) = e at u1 u2 u3 ⊢
              simp only [Option.map_some]
              have e1 := ended_eq u2
              have tl : tx.length < x.length := by
                have := v2.fuel; unfold len' at this; omega
              have a0 : (if c = 105 then Act.ins tx else if c = 99 then Act.chg tx else Act.app tx).room = 0 := by split; rfl; split <;> rfl
              have : ∀ (N : Nat) (l t r : List UInt8), l.length ≤ N → textAt l = some (t, r) → endAt r = some r := by
                intro N; induction N with
                | zero =>
                  intro l t r h q
                  have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst this; cases q; simp [endAt, skipBlank]
                | succ N ih =>
                  intro l t r h q
                  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
                  · cases q; simp [endAt, skipBlank]
                  · simp only [textAt] at q
                    split at q
                    · next z => cases q; subst z; simp [endAt, skipBlank]
                    · split at q
                      · cases q
                      · cases q; simp [endAt, skipBlank]
                  · simp only [textAt] at q
                    split at q
                    · next z => cases q; subst z; simp [endAt, skipBlank]
                    · split at q
                      · obtain ⟨⟨t', r'⟩, m1, m2⟩ := Option.map_eq_some_iff.1 q
                        cases m2; exact ih l t' r' (by simp at h; omega) m1
                      · obtain ⟨⟨t', r'⟩, m1, m2⟩ := Option.map_eq_some_iff.1 q
                        cases m2; exact ih (b :: l) t' r' (by simp at h ⊢; omega) m1
              have pick : closeAt a b' neg (if c = 105 then Act.ins tx else if c = 99 then Act.chg tx else Act.app tx) r6 = (endAt r6).map (⟨a, b', neg, if c = 105 then .ins tx else if c = 99 then .chg tx else .app tx⟩, ·) := by
                rcases q6 with rfl | rfl | rfl <;> simp [closeAt]
              rw [pick, this r5.length r5 tx r6 (Nat.le_refl _) ta]
              simp only [Option.map_some]
              refine .inr ⟨by simp at g3 u4 ⊢; omega, [y.t, y.a, w.t, w.a, oneIf neg, c.toUInt64, i3 + 1 + 1 + 1, e, 0, 0, 0, 0], by simp [row_eq], rfl, .inr ⟨u1, u2, by simp only [sum, a0]; omega, by simp at g3 u4; omega, qs ++ qs2, by simpa using s6, ?_⟩⟩
              refine ⟨_, _, _, _, _, _, rfl, by simpa using p8, rfl, fun _ => rfl, by simpa using s7, hnb, ?_⟩
              rcases q6 with rfl | rfl | rfl
              · exact ⟨_, _, rfl, u3, tl⟩
              · exact ⟨_, _, rfl, u3, tl⟩
              · exact ⟨_, _, rfl, u3, tl⟩
          rw [if_neg q3, if_neg qy, if_neg q58, if_neg q9, if_neg qb, if_neg q6, if_neg (show ¬ decide (c = 115) = true by simpa using q3), if_neg nj, if_neg ny, if_neg nb, act_eq c b'.isSome w.t (by rw [s7.none_iff]; cases b' <;> rfl)]
          cases q4 : actOf c b'.isSome with
          | none =>
            have n105 : ¬ (c.toUInt64 == 105 || c.toUInt64 == 99 || c.toUInt64 == 97) = true := by
              rw [is8 105 105 rfl, is8 99 99 rfl, is8 97 97 rfl]; simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using q6
            simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.map_none, if_neg n105]
          | some act =>
            have e1 := ended_eq h2
            have a0 : act.room = 0 := by
              have := act_row (x := x) (ps := []) q4
              cases act with
              | s s =>
                obtain ⟨_, _, _, _, _, h, _⟩ := this
                show (if s.same = true then 0 else _root_.room s.pat - 4) = 0
                split
                · rfl
                · next q => rw [if_neg q] at h; cases h
              | _ => rfl
            simp only [Option.isSome_some, if_true, Option.map_some]
            have pick : closeAt a b' neg act r3 = (endAt r3).map (⟨a, b', neg, act⟩, ·) := by
              cases act with
              | block m => obtain ⟨_, h, _⟩ := act_row (x := x) (ps := []) q4; exact absurd (List.cons.inj h).1 (fun e => nb (by rw [e]; rfl))
              | colon m =>
                obtain ⟨s0, e0, h, n1, _, n2⟩ := act_row (x := x) (ps := []) q4
                simp only [List.cons.injEq] at h
                obtain ⟨_, rfl, rfl, _⟩ := h
                cases m with
                | nil => exact absurd rfl n2
                | cons a m => exact absurd n1.1 (by rw [lt64]; omega)
              | _ => rfl
            rw [pick]
            cases q5 : endAt r3 with
            | none => rw [q5] at e1; exact e1
            | some r5 =>
              rw [q5] at e1
              obtain ⟨e1, e2, e3⟩ := e1
              refine .inr ⟨by simp at g3 ⊢; omega, [y.t, y.a, w.t, w.a, oneIf neg, c.toUInt64, 0, 0, 0, 0, 0, 0], by simp [row_eq], rfl, .inr ⟨e1, e2, by simp only [sum]; omega, by simp at g3; omega, qs ++ qs2, by simpa using s6, ?_⟩⟩
              exact ⟨_, _, _, _, _, _, rfl, by simpa using p8, rfl, fun _ => rfl, by simpa using s7, hnb, act_row q4⟩
/-- a comment goes to the end of the line -/
theorem toEnd_eq {x j} (l : List UInt8) : ∀ (n : Nat) (i : UInt64), At x j i l → l.length < n → At x j (toEnd n x i) (l.dropWhile (· ≠ 10)) := by
  induction l with
  | nil => intro n i h hn; cases n <;> simpa [toEnd, h.nil] using h
  | cons c l ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [toEnd, h1, ne0 h3, Bool.false_or, is8 10 10 rfl, decide_eq_true_eq]
    by_cases q : c = 10
    · rw [if_pos q]; simpa [q] using h
    · rw [if_neg q, List.dropWhile_cons_of_pos (by simpa using q)]; exact ih n (i + 1) h2 (by simpa using hn)
theorem Rows.length {x ps} (cs) : ∀ {l}, Rows x ps cs l → l.length = 12 * cs.length := by
  induction cs with
  | nil => intro l h; have h : l = [] := h; subst h; rfl
  | cons c cs ih => intro l ⟨l1, l2, h1, h2, _, h4⟩; rw [h1, List.length_append, h2, ih h4, List.length_cons]; omega
/-- the letter of a command is `{` if and only if it opens a block -/
theorem ActNum.letter {x ps a l} (h : ActNum x ps a l) : ∃ c rest, l = c :: rest ∧ rest.length = 6 ∧ (c = 123 ↔ ∃ n, a = .block n) := by
  have no : ∀ (c : UInt64) (a : Act), c ≠ 123 → (∀ n, a ≠ .block n) → (c = 123 ↔ ∃ n, a = .block n) := fun c a h1 h2 => ⟨fun h => absurd h h1, fun ⟨n, h⟩ => absurd h (h2 n)⟩
  cases a with
  | block n => obtain ⟨s, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, fun _ => ⟨n, rfl⟩, fun _ => rfl⟩
  | s s => obtain ⟨_, _, _, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | app t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | ins t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | chg t => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | colon m => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | br test m => obtain ⟨_, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by cases test <;> decide) (fun _ q => by cases q)⟩
  | y m => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
  | _ => have h : l = _ := h; subst h; exact ⟨_, _, rfl, rfl, no _ _ (by decide) (fun _ q => by cases q)⟩
/-- all commands of one script, or of one block -/
theorem script_eq {x j} {M : Nat} (hM : 2 ^ 40 ≤ M ∧ M ≤ 2 ^ 57) (k : Kind) (n : Nat) : ∀ (m d : Nat) (D i : UInt64) (l : List UInt8) (b t : Buf) (ps), D.toNat = d → d + l.length < 2 ^ 56 → t.length + 12 * l.length < 2 ^ 60 → At x j i l → l.length < n → l.length < m → b.length + 48 * l.length ≤ M → Pats 0 b ps →
    match scriptAt k m d l with
    | none => (script n x k.code D i b t).i = 0
    | some (ds, r) => (script n x k.code D i b t).i = 0 ∧ 65536 < b.length + (ds.map Cmd.room).sum + 4 ∨ (script n x k.code D i b t).i ≠ 0 ∧ At x j (script n x k.code D i b t).i r ∧ ds.length + r.length ≤ l.length ∧
        (script n x k.code D i b t).b.length = b.length + (ds.map Cmd.room).sum ∧ (script n x k.code D i b t).b.length + 48 * r.length ≤ M ∧ ∃ qs u, (script n x k.code D i b t).t = t ++ u ∧ Pats 0 (script n x k.code D i b t).b (ps ++ qs) ∧ Rows x (ps ++ qs) (ds.map (·, .before)) u := by
  induction n with
  | zero => intro m d D i l b t ps _ _ _ _ h; omega
  | succ n ih =>
    intro m d D i l b t ps hD hd ht h hn hm hb hp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have D0 : (D == 0) = decide (d = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hD]; rfl
    cases l with
    | nil =>
      simp only [script, h.nil, scriptAt, beq_self_eq_true, if_true, D0, decide_eq_true_eq]
      by_cases z : d = 0
      · simp only [if_pos z]; exact .inr ⟨h.ne, h, by simp, by simp, by simpa using hb, [], [], by simp, by simpa using hp, rfl⟩
      · simp only [if_neg z]
    | cons c l =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      simp only [List.length_cons] at hd ht hn hm hb
      simp only [script, h1, ne0 h3, scriptAt, is8 32 32 rfl, is8 9 9 rfl, is8 10 10 rfl, is8 59 59 rfl, is8 35 35 rfl, is8 125 125 rfl, Bool.false_eq_true, if_false]
      by_cases q : c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 59
      · rw [if_pos q, if_pos (by simpa [or_assoc] using q)]
        have := ih m d D (i + 1) l b t ps hD (by omega) (by omega) h2 (by omega) (by omega) (by omega) hp
        revert this; cases scriptAt k m d l with
        | none => exact id
        | some ds => exact fun q => q.imp id fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, by simp; omega, a4⟩
      have qb : ¬ (decide (c = 32) || decide (c = 9) || decide (c = 10) || decide (c = 59)) = true := by simpa [or_assoc] using q
      rw [if_neg q]
      simp only [if_neg qb, decide_eq_true_eq]
      by_cases cm : c = 35
      · simp only [if_pos cm]
        have q10 : c ≠ 10 := by rw [cm]; decide
        have e := toEnd_eq (c :: l) (len' x) i h h.fuel
        rw [List.dropWhile_cons_of_pos (by simpa using q10)] at e
        have le : (l.dropWhile (· ≠ 10)).length ≤ l.length := (List.dropWhile_sublist _).length_le
        have := ih m d D (toEnd (len' x) x i) _ b t ps hD (by omega) (by omega) e (by omega) (by omega) (by omega) hp
        revert this; cases scriptAt k m d (l.dropWhile (· ≠ 10)) with
        | none => exact id
        | some ds => exact fun q => q.imp id fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, by simp; omega, a4⟩
      simp only [if_neg cm]
      by_cases cb : c = 125
      · simp only [if_pos cb, D0, decide_eq_true_eq]
        by_cases z : d = 0
        · simp only [if_pos z]
        simp only [if_neg z]
        have e1 := ended_eq h2
        cases q5 : endAt l with
        | none => rw [q5] at e1; exact e1
        | some r5 =>
          rw [q5] at e1
          obtain ⟨e1, e2, e3⟩ := e1
          exact .inr ⟨e1, e2, by simp; omega, by simp, by omega, [], [], by simp, by simpa using hp, rfl⟩
      simp only [if_neg cb]
      have c1 := command_eq hM k t h (by simpa using hb) hp
      have tl : t.length < 2 ^ 60 := by omega
      have h5 : (bsize t + 5).toNat = t.length + 5 := by rw [add_nat _ _ (by rw [size_at _ tl]; simp; omega), size_at _ tl]; rfl
      have h6 : (bsize t + 6).toNat = t.length + 6 := by rw [add_nat _ _ (by rw [size_at _ tl]; simp; omega), size_at _ tl]; rfl
      generalize command x k.code i b t = y at c1 ⊢
      cases q1 : cmdAt k (c :: l) with
      | none => rw [q1] at c1; have c1 : y.i = 0 := c1; simp [c1]
      | some a =>
        obtain ⟨c0, r⟩ := a
        rw [q1] at c1
        simp only
        have early : y.i = 0 → 65536 < b.length + c0.room + 4 → match (match c0.act with
              | .block _ => match scriptAt k m (d + 1) r with
                | none => none
                | some (inner, l) => (scriptAt k m d l).map fun (o : List Cmd × List UInt8) => ((⟨c0.a, c0.b, c0.neg, .block inner.length⟩ : Cmd) :: inner ++ o.1, o.2)
              | _ => (scriptAt k m d r).map fun (o : List Cmd × List UInt8) => (c0 :: o.1, o.2)) with
            | none => True
            | some (ds, _) => True ∧ 65536 < b.length + (ds.map Cmd.room).sum + 4 := by
          intro e1 e2
          obtain ⟨ca, cb', neg, act⟩ := c0
          have more : ∀ (X : List (List Cmd × List UInt8)) (o : Option (List Cmd × List UInt8)) (h : Cmd) (inner : List Cmd), (⟨ca, cb', neg, act⟩ : Cmd).room ≤ h.room →
              match o.map fun r => (h :: inner ++ r.1, r.2) with
              | none => True
              | some (ds, _) => True ∧ 65536 < b.length + (ds.map Cmd.room).sum + 4 := by
            intro _ o h inner le
            cases o with
            | none => trivial
            | some a => exact ⟨trivial, by simp only [List.map_cons, List.cons_append, List.sum_cons]; omega⟩
          cases act with
          | block m0 =>
            simp only
            cases scriptAt k m (d + 1) r with
            | none => trivial
            | some a1 => exact more [] (scriptAt k m d a1.2) ⟨ca, cb', neg, .block a1.1.length⟩ a1.1 (Nat.le_refl _)
          | _ => exact more [] _ _ [] (Nat.le_refl _)
        rcases c1 with ⟨e1, e2⟩ | ⟨c1, m1, c2, c3, ⟨e1, e2⟩ | ⟨c4, c5, c6, c7, qs, c8, c9⟩⟩
        case inl =>
          simp only [e1, beq_self_eq_true, if_true]
          have := early e1 e2
          revert this
          generalize (match c0.act with
              | .block _ => match scriptAt k m (d + 1) r with
                | none => none
                | some (inner, l) => (scriptAt k m d l).map fun (o : List Cmd × List UInt8) => ((⟨c0.a, c0.b, c0.neg, .block inner.length⟩ : Cmd) :: inner ++ o.1, o.2)
              | _ => (scriptAt k m d r).map fun (o : List Cmd × List UInt8) => (c0 :: o.1, o.2)) = o
          cases o with
          | none => intro _; trivial
          | some a => intro h; exact .inl h
        case inr.inl =>
          simp only [e1, beq_self_eq_true, if_true]
          have := early e1 e2
          revert this
          generalize (match c0.act with
              | .block _ => match scriptAt k m (d + 1) r with
                | none => none
                | some (inner, l) => (scriptAt k m d l).map fun (o : List Cmd × List UInt8) => ((⟨c0.a, c0.b, c0.neg, .block inner.length⟩ : Cmd) :: inner ++ o.1, o.2)
              | _ => (scriptAt k m d r).map fun (o : List Cmd × List UInt8) => (c0 :: o.1, o.2)) = o
          cases o with
          | none => intro _; trivial
          | some a => intro h; exact .inl h
        clear early
        simp only [beq_eq_false_iff_ne.2 c4, Bool.false_eq_true, if_false]
        have c9' := c9
        obtain ⟨p, p', a, q, dd, tail, rfl, n1, n2, n3, n4, n5, n6⟩ := c9'
        obtain ⟨code, rest, rfl, rl, rc⟩ := n6.letter
        have g5 : bget y.t (bsize t + 5) = code := bget_at (t ++ [p', a, q, dd, oneIf c0.neg]) _ rest (by rw [c2]; simp) (by rw [h5]; simp)
        simp only [List.length_cons] at c1
        have yt : y.t.length = t.length + 12 := by rw [c2, List.length_append, c3]
        rw [g5]
        have plain : (∀ m0, c0.act ≠ .block m0) → code ≠ 123 → match (scriptAt k m d r).map fun (o : List Cmd × List UInt8) => (c0 :: o.1, o.2) with
            | none => (script n x k.code D y.i y.b y.t).i = 0
            | some (ds, r') => (script n x k.code D y.i y.b y.t).i = 0 ∧ 65536 < b.length + (ds.map Cmd.room).sum + 4 ∨ (script n x k.code D y.i y.b y.t).i ≠ 0 ∧ At x j (script n x k.code D y.i y.b y.t).i r' ∧ ds.length + r'.length ≤ (c :: l).length ∧
                (script n x k.code D y.i y.b y.t).b.length = b.length + (ds.map Cmd.room).sum ∧ (script n x k.code D y.i y.b y.t).b.length + 48 * r'.length ≤ M ∧ ∃ qs u, (script n x k.code D y.i y.b y.t).t = t ++ u ∧ Pats 0 (script n x k.code D y.i y.b y.t).b (ps ++ qs) ∧ Rows x (ps ++ qs) (ds.map (·, .before)) u := by
          intro _ _
          have next := ih m d D y.i r y.b y.t (ps ++ qs) hD (by omega) (by omega) c5 (by omega) (by omega) (by omega) c8
          cases q2 : scriptAt k m d r with
          | none => rw [q2] at next; exact next
          | some ds =>
            obtain ⟨ds, r'⟩ := ds
            rw [q2] at next
            simp only [Option.map_some, List.map_cons, List.sum_cons]
            rcases next with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, qs2, u, a6, a7, a8⟩
            · exact .inl ⟨a1, by omega⟩
            refine .inr ⟨a1, a2, by simp; omega, by omega, a5, qs ++ qs2, _ ++ u, by rw [a6, c2, List.append_assoc], by simpa using a7, ⟨_, u, rfl, c3, ?_, by simpa using a8⟩⟩
            simpa using c9.more qs2
        cases hact : c0.act with
        | block m0 =>
          rw [hact] at n6
          obtain rfl : code = 123 := rc.2 ⟨m0, hact⟩
          simp only
          simp only [show ((123 : UInt64) == 123) = true from rfl, if_true]
          obtain ⟨s0, z1, _⟩ := n6
          simp only [List.cons.injEq, true_and] at z1
          have D1 : (D + 1).toNat = d + 1 := by rw [add_nat _ _ (by simp; omega), hD]; rfl
          have inner := ih m (d + 1) (D + 1) y.i r y.b y.t (ps ++ qs) D1 (by omega) (by omega) c5 (by omega) (by omega) (by omega) c8
          generalize script n x k.code (D + 1) y.i y.b y.t = z at inner ⊢
          cases q2 : scriptAt k m (d + 1) r with
          | none => rw [q2] at inner; have inner : z.i = 0 := inner; simp [inner]
          | some a1 =>
            obtain ⟨ins, r1⟩ := a1
            rw [q2] at inner
            simp only
            have room0 : ∀ nn, (⟨c0.a, c0.b, c0.neg, .block nn⟩ : Cmd).room = c0.room := fun nn => by simp only [Cmd.room, hact, Act.room]
            rcases inner with ⟨i1, i2⟩ | ⟨i1, i2, i3, i4, i5, qs2, u1, i6, i7, i8⟩
            · simp only [i1, beq_self_eq_true, if_true]
              cases scriptAt k m d r1 with
              | none => trivial
              | some a2 => exact .inl ⟨trivial, by simp only [List.map_cons, List.cons_append, List.sum_cons, List.map_append, List.sum_append, room0]; omega⟩
            simp only [beq_eq_false_iff_ne.2 i1, Bool.false_eq_true, if_false]
            have ul : u1.length = 12 * ins.length := by rw [Rows.length _ i8, List.length_map]
            have zl : z.t.length = t.length + 12 + u1.length := by rw [i6, List.length_append, yt]
            have ub : z.t.length < 2 ^ 60 := by omega
            have f1 : (bsize z.t - bsize t - 12).toNat = 12 * ins.length := by
              have e1 : (bsize z.t - bsize t).toNat = 12 + u1.length := by rw [sub_nat _ _ (by rw [size_at _ ub, size_at _ tl]; omega), size_at _ ub, size_at _ tl]; omega
              rw [sub_nat _ _ (by rw [e1]; simp), e1, show (12 : UInt64).toNat = 12 from rfl]; omega
            generalize bsize z.t - bsize t - 12 = f at f1 ⊢
            obtain ⟨m1', hm⟩ : ∃ m1', m1' = p' :: a :: q :: dd :: oneIf c0.neg :: 123 :: f :: rest.drop 1 := ⟨_, rfl⟩
            have lm : m1'.length = 12 := by rw [hm]; simp [rl]
            have set : bset z.t (bsize t + 6) f = t ++ m1' ++ u1 := by
              have rr : rest = s0 :: rest.drop 1 := by rw [z1]; rfl
              have e : z.t = (t ++ [p', a, q, dd, oneIf c0.neg, 123]) ++ (s0 :: (rest.drop 1 ++ u1)) := by
                rw [i6, c2]; conv => lhs; rw [rr]
                simp
              rw [e, bset_at _ _ _ f rfl (by rw [h6]; simp), hm]; simp
            rw [set]
            have rn : ActNum x (ps ++ qs ++ qs2) (.block ins.length) (123 :: f :: rest.drop 1) := ⟨f, by rw [z1]; rfl, f1, by omega⟩
            have row : Row x (ps ++ qs ++ qs2) ⟨c0.a, c0.b, c0.neg, .block ins.length⟩ .before m1' :=
              ⟨p, p', a, q, dd, _, hm, n1.more qs2, n2, n3, n4.more qs2, n5, rn⟩
            have tl2 : (t ++ m1' ++ u1).length = t.length + 12 + 12 * ins.length := by rw [List.length_append, List.length_append, lm, ul]
            have next := ih m d D z.i r1 z.b (t ++ m1' ++ u1) (ps ++ qs ++ qs2) hD (by omega) (by omega) i2 (by omega) (by omega) (by omega) i7
            cases q3 : scriptAt k m d r1 with
            | none => rw [q3] at next; exact next
            | some a2 =>
              obtain ⟨ds, r'⟩ := a2
              rw [q3] at next
              simp only [Option.map_some, List.map_cons, List.cons_append, List.sum_cons, List.map_append, List.sum_append, room0]
              rcases next with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, qs3, u2, a6, a7, a8⟩
              · exact .inl ⟨a1, by omega⟩
              refine .inr ⟨a1, a2, by simp; omega, by omega, a5, qs ++ qs2 ++ qs3, m1' ++ (u1 ++ u2), by rw [a6]; simp, by simpa using a7, ⟨m1', u1 ++ u2, rfl, lm, by simpa using row.more qs3, ?_⟩⟩
              exact Rows.append _ _ (by simpa using Rows.more _ i8 qs3) (by simpa using a8)
        | _ =>
          simp only
          have ne : code ≠ 123 := fun h => by obtain ⟨_, q⟩ := rc.1 h; rw [hact] at q; cases q
          have := plain (fun m0 h => by rw [hact] at h; cases h) ne
          simp only [beq_eq_false_iff_ne.2 ne, Bool.false_eq_true, if_false]
          exact this
theorem at_of {x : List UInt8} {p j : UInt64} {a : List UInt8} (h0 : 0 < p.toNat) (hz : 0 ∉ a) (h : Seg x p j a) (hj : rd x j = 0) : At x j p a := ⟨h, ⟨j, Seg.none h.1 h.le.2.1, hj⟩, by simpa using hz, h0⟩
/-- what the program knows after reading: the commands `cs` stand in the table `t`, their patterns in `b` -/
def Known' (x : List UInt8) (b t : Buf) (cs : List Cmd) : Prop := b.length = (cs.map Cmd.room).sum ∧ ∃ ps, Pats 0 b ps ∧ Rows x ps (cs.map (·, .before)) t
theorem scripts_eq {x F} (hF : 101 ∉ F) (hx : x.length < 2 ^ 32) (k : Kind) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (j : UInt64) (s u b t : Buf) (cs : List Cmd) (M : Nat), Listed x F l u → t.length ≤ M → j.toNat = s.length → (s ++ u).length < 2 ^ 60 → l.length < n →
    2 ^ 40 ≤ M → M + (l.filter (·.1 = 101)).length * 2 ^ 38 ≤ 2 ^ 49 → b.length ≤ M → Known' x b t cs →
    match readScripts k ((l.filter (·.1 = 101)).map (·.2)) with
    | none => (scripts n x k.code j (s ++ u) b t).i = 0
    | some ds => (scripts n x k.code j (s ++ u) b t).i = 0 ∧ 65536 < ((cs ++ ds).map Cmd.room).sum + 4 ∨ (scripts n x k.code j (s ++ u) b t).i ≠ 0 ∧ (scripts n x k.code j (s ++ u) b t).b.length ≤ 2 ^ 57 ∧ (scripts n x k.code j (s ++ u) b t).t.length ≤ 2 ^ 49 ∧ Known' x (scripts n x k.code j (s ++ u) b t).b (scripts n x k.code j (s ++ u) b t).t (cs ++ ds) := by
  induction l with
  | nil =>
    intro n j s u b t cs M h htl hj hl hn hM hM2 hb hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h : u = [] := h
    subst h; rw [scripts, if_neg (by rw [lt64, size_at _ hl, hj]; simp)]
    exact .inr ⟨by simp, by simp at hM2; show b.length ≤ _; omega, by simp at hM2; show t.length ≤ _; omega, by simpa using hk⟩
  | cons o l ih =>
    intro n j s u b t cs M h htl hj hl hn hM hM2 hb hk
    obtain ⟨c, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, u', rfl, hv, h'⟩ := h
    have j2 : (j + 2).toNat = (s ++ [c.toUInt64, p]).length := by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj]
    have e1 : bget (s ++ c.toUInt64 :: p :: u') j = c.toUInt64 := bget_at s _ _ rfl hj
    have e2 : bget (s ++ c.toUInt64 :: p :: u') (j + 1) = p := bget_at (s ++ [c.toUInt64]) _ u' (by simp) (by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj])
    have e3 : s ++ c.toUInt64 :: p :: u' = (s ++ [c.toUInt64, p]) ++ u' := by simp
    have hl' : ((s ++ [c.toUInt64, p]) ++ u').length < 2 ^ 60 := by rw [← e3]; exact hl
    have hn' : l.length < n := Nat.lt_of_succ_lt_succ hn
    simp only [scripts, if_pos (show j < bsize (s ++ c.toUInt64 :: p :: u') by rw [lt64, size_at _ hl, hj]; simp), e1, e2, is8 101 101 rfl]
    by_cases q : c = 101
    · subst q
      have hf : ((101, a) :: l).filter (·.1 = 101) = (101, a) :: l.filter (·.1 = 101) := by simp
      rw [hf, List.length_cons] at hM2
      rw [hf]
      simp only [decide_true, if_true, List.map_cons, readScripts]
      obtain ⟨p0, a0, j', a1, a2⟩ := hv hF
      have ha := a1.le
      have hA := at_of p0 a0 a1 a2
      obtain ⟨k1, ps, k2, k3⟩ := hk
      have al : a.length < 2 ^ 32 := by have := hA.fuel; unfold len' at this; omega
      have r1 := script_eq (M := M + 2 ^ 38) (by omega) k (len' x) (a.length + 1) 0 0 p a b t ps rfl (by omega) (by omega) hA hA.fuel (by omega) (by omega) k2
      generalize script (len' x) x k.code 0 p b t = y at r1 ⊢
      cases q1 : scriptAt k (a.length + 1) 0 a with
      | none => rw [q1] at r1; have r1 : y.i = 0 := r1; simp [r1]
      | some ds =>
        obtain ⟨ds, rr⟩ := ds
        rw [q1] at r1
        simp only
        rcases r1 with ⟨r1, r2⟩ | ⟨r1, _, r6, r2, r3, qs, u, rt, r4, r5⟩
        · simp only [r1, beq_self_eq_true, if_true]
          cases readScripts k ((l.filter (·.1 = 101)).map (·.2)) with
          | none => trivial
          | some es => exact .inl ⟨trivial, by simp only [List.map_append, List.sum_append]; omega⟩
        · simp only [beq_eq_false_iff_ne.2 r1, Bool.false_eq_true, if_false]
          have ul : y.t.length ≤ M + 2 ^ 38 := by rw [rt, List.length_append, Rows.length _ r5, List.length_map]; omega
          have := ih n (j + 2) (s ++ [101, p]) u' y.b y.t (cs ++ ds) (M + 2 ^ 38) h' ul j2 hl' hn' (by omega) (by omega) (by omega) ⟨by simp only [List.map_append, List.sum_append]; omega, _, r4, by rw [rt, List.map_append]; exact (k3.more _ qs).append _ _ r5⟩
          rw [show s ++ (101 : UInt8).toUInt64 :: p :: u' = (s ++ [101, p]) ++ u' from e3]
          cases q2 : readScripts k ((l.filter (·.1 = 101)).map (·.2)) with
          | none => rw [q2] at this; exact this
          | some es => rw [q2] at this; simp only [Option.map_some]; simpa only [List.append_assoc] using this
    · rw [show ((c, a) :: l).filter (·.1 = 101) = l.filter (·.1 = 101) by simp [q]] at hM2 ⊢
      simp only [q, decide_false, Bool.false_eq_true, if_false]
      rw [e3]; exact ih n (j + 2) (s ++ [c.toUInt64, p]) u' b t cs M h' htl j2 hl' hn' hM hM2 hb hk
