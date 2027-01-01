-- uses: Reading Pat Sets
/-! `[ ]` in lib/Read.lean reads what `inBrackets` says. -/
/-- The text `l` stands from i to e, and behind it `r`, up to a 0 byte: in an argument there is always one -/
structure Within (x : List UInt8) (i e : UInt64) (l r : List UInt8) : Prop where
  seg : Seg x i e l
  rest : ∃ j, Seg x e j r ∧ rd x j = 0
  zero : 0 ∉ l ++ r
  pos : 0 < i.toNat
theorem Within.next {x i e c l r} (h : Within x i e (c :: l) r) : Within x (i + 1) e l r := ⟨h.seg.cons.2.2.1, h.rest, fun q => h.zero (by simp at q ⊢; exact .inr q), by rw [h.seg.cons.2.2.2]; omega⟩
theorem Within.skip {x i e l r} (h : Within x i e l r) (k : UInt64) (hk : k.toNat ≤ l.length) : Within x (i + k) e (l.drop k.toNat) r :=
  ⟨h.seg.skip k hk, h.rest, fun q => h.zero (by simp only [List.mem_append] at q ⊢; exact q.imp List.mem_of_mem_drop id),
    by have := h.seg.le; have := h.pos; rw [add_nat _ _ (by omega)]; omega⟩
/-- the byte k places on -/
theorem Within.rd {x i e l r} (h : Within x i e l r) (k : UInt64) (hk : k.toNat ≤ (l ++ r).length) : rd x (i + k) = ((l ++ r).getD k.toNat 0).toUInt64 := by
  obtain ⟨j, h1, h2⟩ := h.rest; exact arg_rd (l ++ r) (h.seg.join h1) h2 k hk
theorem Within.lt {x i e l r} (h : Within x i e l r) (k : UInt64) (hk : k.toNat ≤ 2 ^ 20) : i + k < e ↔ k.toNat < l.length := by
  have := h.seg.le; rw [lt64, add_nat _ _ (by omega)]; omega
theorem Within.not_at {x i e l r} (h : Within x i e l r) (hl : l ≠ []) : i ≠ e := fun q => hl (h.seg.empty_iff.1 q)
/-- no class is the beginning of another -/
theorem classes_apart : ∀ a ∈ classes, ∀ b ∈ classes, a.1.isPrefixOf b.1 → a.1 = b.1 := by decide
theorem classes_len : ∀ a ∈ classes, a.1.length ≤ 10 ∧ 9 ≤ a.1.length := by decide
theorem prefix_cut {a l r : List UInt8} : a.isPrefixOf l = true ↔ a.isPrefixOf (l ++ r) = true ∧ a.length ≤ l.length := by
  simp only [List.isPrefixOf_iff_prefix]
  exact ⟨fun h => ⟨h.trans (List.prefix_append _ _), h.length_le⟩, fun ⟨h1, h2⟩ => List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) h2⟩
theorem find_unique {l : List UInt8} {e} (he : e ∈ classes) (h : e.1.isPrefixOf l = true) : ∃ e', classes.find? (fun k => k.1.isPrefixOf l) = some e' ∧ e'.1 = e.1 := by
  cases q : classes.find? (fun k => k.1.isPrefixOf l) with
  | none => rw [List.find?_eq_none] at q; exact absurd h (q e he)
  | some e' =>
    have h1 := List.find?_some q; have h2 := List.mem_of_find?_eq_some q
    refine ⟨e', rfl, ?_⟩
    simp only [List.isPrefixOf_iff_prefix] at h h1
    rcases Nat.le_total e'.1.length e.1.length with r | r
    · exact classes_apart _ h2 _ he (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h1 h r))
    · exact (classes_apart _ he _ h2 (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h h1 r))).symm
/-- the class at i, if it ends before e -/
theorem Within.cls {x i e l r} (h : Within x i e l r) :
    match classes.find? (fun k => k.1.isPrefixOf l) with
    | none => (classAt x i != 0 && decide ((if classAt x i == 12 then i + 10 else i + 9) ≤ e)) = false
    | some k => (classAt x i != 0 && decide ((if classAt x i == 12 then i + 10 else i + 9) ≤ e)) = true ∧ (∀ c : UInt8, (inClass (classAt x i) c.toUInt64 == 1) = k.2 c) ∧ k.1.length ≤ l.length ∧
        (if classAt x i == 12 then i + 10 else i + 9 : UInt64) = i + (if classAt x i == 12 then 10 else 9) ∧ k.1.length = (if classAt x i == 12 then (10 : UInt64) else 9).toNat := by
  obtain ⟨j, h1, h2⟩ := h.rest
  have hc := classAt_eq h.zero (h.seg.join h1) h2
  have hl := h.seg.le
  have big : ∀ q : Bool, (if q then i + 10 else i + 9 : UInt64) = i + (if q then 10 else 9) := by intro q; cases q <;> rfl
  have num : ∀ q : Bool, (if q then (10 : UInt64) else 9).toNat = if q then 10 else 9 := by intro q; cases q <;> rfl
  have le : ∀ q : Bool, decide ((if q then i + 10 else i + 9 : UInt64) ≤ e) = decide ((if q then 10 else 9) ≤ l.length) := by
    intro q; rw [big, decide_eq_decide, UInt64.le_iff_toNat_le, add_nat _ _ (by rw [num]; split <;> omega), num]; omega
  cases q : classes.find? (fun k => k.1.isPrefixOf l) with
  | none =>
    simp only
    cases q' : classes.find? (fun k => k.1.isPrefixOf (l ++ r)) with
    | none => rw [q'] at hc; simp only at hc; rw [hc]; rfl
    | some k =>
      rw [q'] at hc; simp only at hc
      have k1 := List.find?_some q'; have k2 := List.mem_of_find?_eq_some q'
      rw [le, ← hc.2.2]
      have : ¬ k.1.length ≤ l.length := fun s => by rw [List.find?_eq_none] at q; exact q k k2 (prefix_cut.2 ⟨k1, s⟩)
      simp [this]
  | some k =>
    have k1 := List.find?_some q; have k2 := List.mem_of_find?_eq_some q
    obtain ⟨k3, k4⟩ := (prefix_cut (r := r)).1 k1
    obtain ⟨k', q', q2⟩ := find_unique k2 k3
    have same : k' = k := by
      have : ∀ a ∈ classes, ∀ b ∈ classes, a.1 = b.1 → a.1.length = a.1.length ∧ classes.findIdx? (·.1 == a.1) = classes.findIdx? (·.1 == b.1) := fun a _ b _ h => ⟨rfl, by rw [h]⟩
      have e1 : (classes.find? fun k => k.1.isPrefixOf l) = classes.find? fun k => k.1.isPrefixOf (l ++ r) := by
        have key : ∀ L : List (List UInt8 × Bytewise), (∀ a ∈ L, a ∈ classes) → (L.find? fun k => k.1.isPrefixOf l) = L.find? fun k => k.1.isPrefixOf (l ++ r) := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons a L ih =>
            intro hL; simp only [List.find?_cons]
            have : a.1.isPrefixOf l = a.1.isPrefixOf (l ++ r) := by
              rw [Bool.eq_iff_iff]; refine ⟨fun s => (prefix_cut.1 s).1, fun s => ?_⟩
              obtain ⟨a', s1, s2⟩ := find_unique (hL a (by simp)) s
              rw [q'] at s1; cases s1
              exact prefix_cut.2 ⟨s, by rw [← s2, q2]; exact k4⟩
            rw [this, ih fun b hb => hL b (by simp [hb])]
        exact key _ fun _ h => h
      rw [q, q'] at e1; exact (Option.some.inj e1).symm
    subst same
    rw [q'] at hc; simp only at hc
    refine ⟨?_, hc.2.1, k4, big _, by rw [num]; exact hc.2.2⟩
    rw [le, ← hc.2.2]; simp [k4, hc.1]
theorem num8 {c : UInt8} {k : UInt64} (hk : k.toNat < 256) : (c.toUInt64 == k) = (c == k.toUInt8) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eqn c k hk]
/-- one character -/
theorem letter_eq (c : UInt8) : letter c.toUInt64 = ((letterC c).getD 0).toUInt64 := by revert c; exact allBytes (by decide)
theorem letter_none (c : UInt8) : (letter c.toUInt64 != 0) = (letterC c).isSome := by revert c; exact allBytes (by decide)
theorem oneIf1 (f : Bool) : (oneIf f == 1) = f := by cases f <;> rfl
theorem elem_eq {x i e l r} (ec : Bool) (h : Within x i e l r) :
    match oneIn ec l with
    | none => (elem x (oneIf ec) i e).to = 0
    | some (c, l') => (elem x (oneIf ec) i e).to ≠ 0 ∧ (elem x (oneIf ec) i e).c = c.toUInt64 ∧ Within x (elem x (oneIf ec) i e).to e l' r ∧ l'.length < l.length := by
  cases l with
  | nil => simp [oneIn, elem, h.seg.nil]
  | cons c l =>
    obtain ⟨g1, g2, g3, g4⟩ := h.seg.cons
    have hl := h.seg.le
    have hz : ∀ (k : UInt64), 0 < k.toNat → (i + k).toNat = i.toNat + k.toNat → i + k ≠ 0 := fun k h1 h2 q => by rw [q] at h2; simp at h2; omega
    have plain : c ≠ 10 → (ec && c == 92) = false → ((c == 91) && (if i + 1 < e then rd x (i + 1) else 0) == 58) = false → ((c == 91) && ((if i + 1 < e then rd x (i + 1) else 0) == 46 || (if i + 1 < e then rd x (i + 1) else 0) == 61)) = false →
        elem x (oneIf ec) i e = { c := c.toUInt64, to := i + 1 } := by
      intro h10 a0 a1 a2
      simp only [elem]
      rw [if_pos (by rw [g2, bne, num8 (by decide)]; simp [g1, h10]), g2, num8 (by decide), if_neg (by rw [show (91 : UInt64).toUInt8 = 91 from rfl, a1]; decide), if_neg (by rw [show (91 : UInt64).toUInt8 = 91 from rfl, a2]; decide), num8 (by decide), oneIf1, if_neg (by rw [show (92 : UInt64).toUInt8 = 92 from rfl, a0]; decide)]
    have good : elem x (oneIf ec) i e = { c := c.toUInt64, to := i + 1 } → (elem x (oneIf ec) i e).to ≠ 0 ∧ (elem x (oneIf ec) i e).c = c.toUInt64 ∧ Within x (elem x (oneIf ec) i e).to e l r ∧ l.length < (c :: l).length := by
      intro q; rw [q]; exact ⟨hz 1 (by decide) g4, rfl, h.next, by simp⟩
    rw [oneIn.eq_def]; simp only
    by_cases h10 : c = 10
    · subst h10; rw [if_pos rfl]; simp only [elem]; rw [if_neg (by rw [g2]; simp)]
    · rw [if_neg h10]
      by_cases h92 : ec = true ∧ c = 92
      · obtain ⟨rfl, rfl⟩ := h92
        rw [if_pos (by simp)]
        have q0 : elem x (oneIf true) i e = if letter (if i + 1 < e then rd x (i + 1) else 0) != 0 then { c := letter (if i + 1 < e then rd x (i + 1) else 0), to := i + 2 } else
            if (if i + 1 < e then rd x (i + 1) else 0) == 92 then { c := 92, to := i + 2 } else if (if i + 1 < e then rd x (i + 1) else 0) == 99 || (if i + 1 < e then rd x (i + 1) else 0) == 100 || (if i + 1 < e then rd x (i + 1) else 0) == 111 || (if i + 1 < e then rd x (i + 1) else 0) == 120 then { c := 0, to := 0 } else { c := 92, to := i + 1 } := by
          simp only [elem]
          rw [if_pos (by rw [g2]; simp [g1]), g2, if_neg (by rw [show ((92 : UInt8).toUInt64 == 91) = false from rfl, Bool.false_and]; decide), if_neg (by rw [show ((92 : UInt8).toUInt64 == 91) = false from rfl, Bool.false_and]; decide), if_pos (by decide)]
        rw [q0]
        cases l with
        | nil => rw [if_neg g3.nil]; exact ⟨hz 1 (by decide) g4, rfl, h.next, by simp⟩
        | cons d l =>
          obtain ⟨k1, k2, k3, k4⟩ := g3.cons
          rw [if_pos k1, k2, letter_none, letter_eq]
          have two : i + 2 ≠ 0 ∧ Within x (i + 2) e l r ∧ l.length < (92 :: d :: l).length := ⟨hz 2 (by decide) (add_nat _ _ (by simp at hl ⊢; omega)), h.skip 2 (by simp), by simp; omega⟩
          simp only [slashed]
          cases h1 : letterC d with
          | some b => simp only [Option.isSome_some, if_true, Option.getD_some]; exact ⟨two.1, trivial, two.2⟩
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            have nine : (d.toUInt64 == 92) = decide (d = 92) := by rw [num8 (by decide)]; rfl
            have bad : (d.toUInt64 == 99 || d.toUInt64 == 100 || d.toUInt64 == 111 || d.toUInt64 == 120) = decide (d ∈ [99, 100, 111, 120]) :=
              allBytes (P := fun d => (d.toUInt64 == 99 || d.toUInt64 == 100 || d.toUInt64 == 111 || d.toUInt64 == 120) = decide (d ∈ [99, 100, 111, 120])) (by decide) d
            simp only [nine, bad, decide_eq_true_eq]
            by_cases h2 : d = 92
            · simp only [if_pos h2]; exact ⟨two.1, rfl, two.2⟩
            · simp only [if_neg h2]
              by_cases h3 : d ∈ [99, 100, 111, 120]
              · simp only [if_pos h3]
              · simp only [if_neg h3]; exact ⟨hz 1 (by decide) g4, rfl, h.next, by simp⟩
      have h92' : (ec && c == 92) = false := by rw [Bool.eq_false_iff]; intro q; simp at q; exact h92 q
      rw [if_neg h92]; clear h92
      by_cases h91 : c = 91
      · subst h91; rw [if_neg (by decide)]
        cases l with
        | nil => exact good (plain h10 h92' (by rw [if_neg g3.nil]; rfl) (by rw [if_neg g3.nil]; rfl))
        | cons d l =>
          obtain ⟨k1, k2, k3, k4⟩ := g3.cons
          have hd : (if i + 1 < e then rd x (i + 1) else 0) = d.toUInt64 := by rw [if_pos k1, k2]
          simp only
          by_cases h58 : d = 58
          · subst h58; rw [if_pos rfl]; simp only [elem, hd]; rw [if_pos (by rw [g2]; simp [g1]), g2, if_pos (by decide)]
          · rw [if_neg h58]
            by_cases h46 : d = 46 ∨ d = 61
            · rw [if_pos h46]
              have q1 : (d.toUInt64 == 58) = false := by rw [num8 (by decide)]; simpa using h58
              have q2 : (d.toUInt64 == 46 || d.toUInt64 == 61) = true := by rw [num8 (by decide), num8 (by decide)]; simpa using h46
              have t4 := h.lt 4 (by decide)
              simp only [elem, hd]
              rw [if_pos (by rw [g2]; simp [g1]), g2, if_neg (by rw [q1]; decide), if_pos (by rw [q2]; decide)]
              have short : ¬ 4 < l.length + 2 → closedBy d l = none := by
                intro q; match l with | [] | [_] | [_, _] => rfl | _ :: _ :: _ :: _ => simp at q
              by_cases hs : 4 < l.length + 2
              · match l, hs with
                | a :: d' :: z :: l, _ =>
                  have r2 : rd x (i + 2) = a.toUInt64 := h.rd 2 (by simp)
                  have r3 : rd x (i + 3) = d'.toUInt64 := h.rd 3 (by simp)
                  have r4 : rd x (i + 4) = z.toUInt64 := h.rd 4 (by simp)
                  have c4 : decide (i + 4 < e) = true := by rw [decide_eq_true_eq, t4]; simp
                  have p2 : (d'.toUInt64 == d.toUInt64) = (d' == d) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, u8c]
                  rw [r2, r3, r4, c4, bne, num8 (show (10 : UInt64).toNat < 256 by decide), p2, num8 (show (93 : UInt64).toNat < 256 by decide), closedBy]
                  by_cases q : a ≠ 10 ∧ d' = d ∧ z = 93
                  · rw [if_pos q, if_pos (by obtain ⟨w1, w2, w3⟩ := q; subst w2; subst w3; simp; exact w1)]
                    exact ⟨hz 5 (by decide) (add_nat _ _ (by simp at hl ⊢; omega)), rfl, h.skip 5 (by simp), by simp; omega⟩
                  · rw [if_neg q, if_neg (by intro r; simp at r; exact q ⟨r.1.1, r.1.2, r.2⟩)]
              · rw [short hs, if_neg (by rw [show decide (i + 4 < e) = false by rw [decide_eq_false_iff_not, t4]; simpa using hs]; simp)]
            · rw [if_neg h46]
              refine good (plain h10 h92' ?_ ?_)
              · rw [hd, num8 (by decide)]; simpa using h58
              · rw [hd, num8 (by decide), num8 (by decide)]; simpa using h46
      · rw [if_pos h91]
        have : (c == 91) = false := by simpa using h91
        exact good (plain h10 h92' (by rw [this]; rfl) (by rw [this]; rfl))
/-- an answer of `inBrackets` and what nano has made of it: the set so far is `s` -/
def Read1 (x : List UInt8) (e : UInt64) (r : List UInt8) (n : Nat) (pre : Buf) (s : Bytewise) (q : Cur) : Option (Bytewise × List UInt8) → Prop
  | none => q.i = 0
  | some (s', l') => q.i ≠ 0 ∧ Within x q.i e l' r ∧ l'.length < n ∧ Open (fun c => s c || s' c) pre q.b
theorem Read1.or {x e r n m pre s s1 q o} (h : Read1 x e r m pre (fun c => s c || s1 c) q o) (hm : m ≤ n) : Read1 x e r n pre s q (orSet s1 o) := by
  rcases o with _ | ⟨s', l'⟩
  · exact h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hm, h4.congr fun c => by simp [Bool.or_assoc]⟩
theorem flag1 (f : Bool) : ((if f then (1 : UInt64) else 0) == 1) = f := by cases f <;> rfl
theorem items_eq {x e r pre} (ec f : Bool) (a0 : UInt64) (n : Nat) : ∀ (m : Nat) (i : UInt64) (l : List UInt8) (s : Bytewise) (b : Buf) (first : Bool), Within x i e l r → Open s pre b → l.length < n → l.length < m → (i == a0) = first → a0.toNat ≤ i.toNat →
    Read1 x e r l.length pre s (items n x (oneIf ec) (if f then 1 else 0) a0 i e b) (inBrackets ec f m first l) := by
  induction n with
  | zero => intro m i l s b first _ _ h; omega
  | succ n ih =>
    intro m i l s b first h ho hn hm hf ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    cases l with
    | nil => rw [items, if_neg h.seg.nil]; exact rfl
    | cons c l =>
      obtain ⟨g1, g2, g3, g4⟩ := h.seg.cons
      have hle := h.seg.le
      -- going on behind the first item
      have on : ∀ (i' : UInt64) (l' : List UInt8) (s1 : Bytewise) (b' : Buf), Within x i' e l' r → l'.length < (c :: l).length → Open (fun d => s d || s1 d) pre b' →
          Read1 x e r (c :: l).length pre s (items n x (oneIf ec) (if f then 1 else 0) a0 i' e b') (orSet s1 (inBrackets ec f m false l')) := by
        intro i' l' s1 b' h1 h2 h3
        have := h1.seg.le
        refine (ih m i' l' _ b' false h1 h3 (by omega) (by omega) ?_ (by omega)).or (Nat.le_of_lt h2)
        rw [beq_eq_false_iff_ne]; intro q; subst q; omega
      rw [items, if_pos g1, inBrackets]
      have e1 : (rd x i == 93 && i != a0) = decide (c = 93 ∧ (!first) = true) := by
        rw [g2, num8 (by decide), bne, hf, Bool.eq_iff_iff]; simp
      rw [e1]
      by_cases q1 : c = 93 ∧ (!first) = true
      · rw [if_pos (by simpa using q1), if_pos q1]
        exact ⟨fun q => by have q : i + 1 = 0 := q; rw [q] at g4; simp at g4, h.next, by simp, ho.congr fun d => by simp⟩
      · rw [if_neg (by simpa using q1), if_neg q1]
        have hc := h.cls
        cases q2 : classes.find? (fun k => k.1.isPrefixOf (c :: l)) with
        | some k =>
          rw [q2] at hc; simp only at hc
          obtain ⟨c1, c2, c3, c4, c5⟩ := hc
          simp only [c1, if_true]
          rw [c4]
          have hw := h.skip (if classAt x i == 12 then 10 else 9) (by rw [← c5]; exact c3)
          rw [← c5] at hw
          refine on _ _ _ _ hw ?_ ?_
          · rw [List.length_drop]; have := classes_len k (List.mem_of_find?_eq_some q2); omega
          · exact (Open.cls f _ k.2 c2 256 0 0 s b ho rfl rfl).congr fun d => by simp [cased]
        | none =>
          rw [q2] at hc; simp only at hc
          simp only [hc, Bool.false_eq_true, if_false]
          have next : l.head? ≠ some 93 ↔ (rd x (i + 1) != 93) = true ∨ l = [] := by
            cases l with
            | nil => simp
            | cons d l => rw [g3.cons.2.1, bne, num8 (by decide)]; simp
          by_cases q3 : c = 45 ∧ (!first) = true ∧ l.head? ≠ some 93
          · rw [if_pos q3]
            obtain ⟨r1, r2, r3⟩ := q3
            by_cases q4 : (rd x (i + 1) != 93) = true
            · rw [if_pos (by rw [g2, r1, q4, bne, hf, r2]; rfl)]; exact rfl
            · -- the text ends behind the `-`
              have hl : l = [] := (next.1 r3).resolve_left q4
              subst hl; subst r1
              rw [if_neg (by simp only [Bool.and_eq_true]; exact fun q => q4 q.2)]
              have he := elem_eq ec h
              rw [show oneIn ec [45] = some (45, []) by cases ec <;> rfl] at he
              obtain ⟨p1, p2, p3, p4⟩ := he
              have pe : (elem x (oneIf ec) i e).to = e := p3.seg.nil_eq
              simp only [beq_eq_false_iff_ne.2 p1, Bool.false_eq_true, if_false]
              have big : ¬ ((elem x (oneIf ec) i e).to + 1 < e) := by
                rw [pe, lt64, add_nat _ _ (by simp; omega)]; simp
              rw [if_neg (by simp [big])]
              have : n ≠ 0 := by simp at hn; omega
              obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero this
              rw [items, if_neg p3.seg.nil]; exact rfl
          · rw [if_neg q3]
            have : ¬ ((rd x i == 45 && i != a0 && rd x (i + 1) != 93) = true) := by
              intro r1; simp only [Bool.and_eq_true] at r1
              rw [g2, num8 (by decide), bne, hf] at r1
              exact q3 ⟨by simpa using r1.1.1, r1.1.2, next.2 (.inl r1.2)⟩
            rw [if_neg this]
            have he := elem_eq ec h
            cases q5 : oneIn ec (c :: l) with
            | none => rw [q5] at he; simp only at he ⊢; simp only [he, beq_self_eq_true, if_true]; exact rfl
            | some p =>
              obtain ⟨a, l'⟩ := p
              rw [q5] at he; simp only at he
              obtain ⟨p1, p2, p3, p4⟩ := he
              have hle' := p3.seg.le
              simp only [beq_eq_false_iff_ne.2 p1, Bool.false_eq_true, if_false]
              have single : rangeEnd l' = none → ((decide ((elem x (oneIf ec) i e).to + 1 < e) && rd x (elem x (oneIf ec) i e).to == 45 && rd x ((elem x (oneIf ec) i e).to + 1) != 93) = false) := by
                intro r1
                have t1 := p3.lt 1 (by decide)
                match l' with
                | [] => rw [show decide ((elem x (oneIf ec) i e).to + 1 < e) = false by rw [decide_eq_false_iff_not, t1]; simp]; rfl
                | [_] => rw [show decide ((elem x (oneIf ec) i e).to + 1 < e) = false by rw [decide_eq_false_iff_not, t1]; simp]; rfl
                | d :: d' :: l' =>
                  obtain ⟨_, u2, u3, _⟩ := p3.seg.cons
                  rw [u2, u3.cons.2.1, num8 (by decide), bne, num8 (by decide)]
                  by_cases r2 : d = 45
                  · subst r2; simp only [rangeEnd] at r1; split at r1
                    · next r3 => subst r3; simp
                    · simp at r1
                  · simp [r2]
              cases q6 : rangeEnd l' with
              | none =>
                rw [single q6]; simp only [Bool.false_eq_true, if_false]
                rw [p2]; exact on _ _ _ _ p3 p4 (ho.one f a)
              | some l2 =>
                obtain ⟨d, d', l', rfl⟩ : ∃ d d' l'', l' = d :: d' :: l'' := by
                  match l', q6 with
                  | [], q => simp [rangeEnd] at q
                  | [_], q => simp [rangeEnd] at q
                  | d :: d' :: l'', _ => exact ⟨d, d', l'', rfl⟩
                obtain ⟨u1, u2, u3, u4⟩ := p3.seg.cons
                have t1 := p3.lt 1 (by decide)
                have : d = 45 ∧ d' ≠ 93 ∧ l2 = d' :: l' := by
                  unfold rangeEnd at q6; split at q6
                  · next h1 => cases h1; split at q6
                               · simp at q6
                               · next h2 => exact ⟨rfl, h2, (Option.some.inj q6).symm⟩
                  · simp at q6
                obtain ⟨rfl, r2, rfl⟩ := this
                have cond : (decide ((elem x (oneIf ec) i e).to + 1 < e) && rd x (elem x (oneIf ec) i e).to == 45 && rd x ((elem x (oneIf ec) i e).to + 1) != 93) = true := by
                  rw [u2, u3.cons.2.1, bne, num8 (show (93 : UInt64).toNat < 256 by decide), show decide ((elem x (oneIf ec) i e).to + 1 < e) = true by rw [decide_eq_true_eq, t1]; simp]
                  simp [r2]
                rw [cond]; simp only [if_true]
                have he := elem_eq ec p3.next
                cases q7 : oneIn ec (d' :: l') with
                | none => rw [q7] at he; simp only at he ⊢; simp only [he, beq_self_eq_true, Bool.true_or, if_true]; exact rfl
                | some p =>
                  obtain ⟨z, l3⟩ := p
                  rw [q7] at he; simp only at he ⊢
                  obtain ⟨y1, y2, y3, y4⟩ := he
                  rw [beq_eq_false_iff_ne.2 y1, Bool.false_or, y2, p2]
                  by_cases q8 : z < a
                  · rw [if_pos q8, if_pos (by rw [decide_eq_true_eq, lt8]; exact q8)]; exact rfl
                  · rw [if_neg q8, if_neg (by rw [decide_eq_true_eq, lt8]; exact q8)]
                    refine on _ _ _ _ y3 (by simp at p4 y4 ⊢; omega) ?_
                    exact (Open.range f z 256 a.toNat a.toUInt64 s b ho (by simp) (by have := a.toNat_lt; omega) (by omega)).congr fun d => by simp only [cased, UInt8.le_iff_toNat_le]
