-- uses: WordText First Read ReadIn
/-! ### The text of a pattern
`ereAt` writes the text that `ereText` gives into free room t .. m - 1 of the heap. -/
theorem all_bytes {p : UInt8 → Prop} (h : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (c : UInt8) : p c := by
  have := h ⟨c.toNat, c.toNat_lt⟩; simpa using this
def metas (c : UInt8) : Bool := (txt ".[]()*+?{}|^$\\").contains c
theorem isMeta_eq (c : UInt8) : (isMeta c.toUInt64 == 1) = metas c := all_bytes (p := fun c => (isMeta c.toUInt64 == 1) = metas c) (by decide +kernel) c
def itself (c : UInt8) : Bool := (txt ".[]()*+?{}|^$\\ !#%&,-:;=@_~").contains c
theorem itself_eq (c : UInt8) : (isMeta c.toUInt64 == 1 || isMild c.toUInt64 == 1) = itself c := all_bytes (p := fun c => (isMeta c.toUInt64 == 1 || isMild c.toUInt64 == 1) = itself c) (by decide +kernel) c
theorem octal_le {l b r} (h : octal l = some (b, r)) : r.length ≤ l.length ∧ b ≠ 0 := by
  rw [octal] at h; split at h
  · cases h
  · rename_i q; cases h
    refine ⟨by simp, fun z => ?_⟩
    have := congrArg UInt8.toNat z; simp at this q; omega
theorem slash_ne {c b} (h : slash c = some b) : b ≠ 0 := by have := slashByte_eq c; rw [h] at this; exact this.2
theorem back_le {l b r} (h : back l = some (b, r)) : r.length ≤ l.length := by
  rw [back.eq_def] at h
  cases o : octal l with
  | some p => rw [o] at h; simp only [Option.some.injEq] at h; subst h; exact (octal_le o).1
  | none =>
    rw [o] at h; cases l with
    | nil => cases h
    | cons d l =>
      simp only at h; split at h
      · cases h; simp
      · cases q : slash d with
        | none => rw [q] at h; cases h
        | some => rw [q] at h; cases h; simp
theorem back_part {l b r} (h : back l = some (b, r)) : ∃ p, l = p ++ r := by
  rw [back.eq_def] at h
  cases o : octal l with
  | some p =>
    rw [o] at h; simp only [Option.some.injEq] at h; subst h
    rw [octal] at o; split at o; cases o; cases o; exact ⟨_, (List.take_append_drop _ l).symm⟩
  | none =>
    rw [o] at h; cases l with
    | nil => cases h
    | cons d l =>
      simp only at h; split at h
      · cases h; exact ⟨[_], rfl⟩
      · cases q : slash d with
        | none => rw [q] at h; cases h
        | some => rw [q] at h; cases h; exact ⟨[_], rfl⟩
theorem backAt_eq {h i e l} (s : Str h (i + 1) e l) (z : 0 ∉ l) (i2 : i + 1 + 1 = i + 2) : match back l with
    | some (b, r) => (backAt h i e).k = b.toUInt64 ∧ Str h (backAt h i e).to e r
    | none => (backAt h i e).k = 256 := by
  have oc := octAt_eq s
  rw [backAt, back.eq_def]; dsimp only
  generalize octAt h (i + 1) e = o at oc ⊢
  cases ho : octal l with
  | some p =>
    obtain ⟨b, r⟩ := p
    rw [ho] at oc; obtain ⟨o1, o2, o3, o4⟩ := oc
    rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨by simpa using o2, by simpa using o3⟩)]; exact ⟨o1, o4⟩
  | none =>
    rw [ho] at oc
    rw [if_neg (by rw [Bool.and_eq_true]; rintro ⟨z1, z2⟩; rcases oc with z | z; exact absurd z (by simpa using z1); exact z (by simpa using z2))]
    cases l with
    | nil => rw [if_pos (by simp [s.nil.2])]
    | cons d l =>
      obtain ⟨d1, d2, d3, _⟩ := s.cons
      rw [if_neg (by simp [d1]), d2, itself_eq]
      have d0 : d ≠ 0 := fun q => z (by simp [q])
      show match (if itself d then some (d, l) else (slash d).map fun b => (b, l)) with | some (b, r) => _ | none => _
      by_cases q : itself d = true
      · rw [if_pos q, if_pos q]; dsimp only
        rw [if_neg (by rw [beq_iff_eq]; exact fun r => d0 ((u64_eq d 0).1 r))]; exact ⟨rfl, i2 ▸ d3⟩
      · rw [if_neg q, if_neg q]
        have sl := slashByte_eq d
        cases hs : slash d with
        | none => rw [hs] at sl; rw [show slashByte d.toUInt64 = 0 from sl]; rfl
        | some b =>
          rw [hs] at sl; obtain ⟨s1, s2⟩ := sl
          rw [s1, if_neg (by rw [beq_iff_eq]; exact fun r => s2 ((u64_eq b 0).1 r))]; exact ⟨rfl, i2 ▸ d3⟩
/-! ### Writing one or two bytes -/
/-- the bytes w stand at t now, and nothing else has changed -/
def Put2 (h : Buf) (t : UInt64) (w : Bytes) (r : Top) : Prop := Str r.h t r.t w ∧ Keep h r.h t.toNat r.t.toNat
theorem put_one {h : Buf} {t : UInt64} (c : UInt8) (ht : t.toNat + 1 ≤ h.length) (hh : h.length < 2 ^ 32) : Put2 h t [c] ⟨bset h t c.toUInt64, t + 1⟩ := by
  have := (Str.empty (h := h) (i := t) (by omega)).push c (by omega) hh
  exact ⟨by simpa using this, by have := bset_keep h t c.toUInt64; rwa [show (t + 1).toNat = t.toNat + 1 by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl]⟩
theorem put_two {h : Buf} {t : UInt64} (c d : UInt8) (ht : t.toNat + 2 ≤ h.length) (hh : h.length < 2 ^ 32) : Put2 h t [c, d] ⟨bset (bset h t c.toUInt64) (t + 1) d.toUInt64, t + 2⟩ := by
  obtain ⟨a1, a2⟩ := put_one c (h := h) (t := t) (by omega) hh
  have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have t2 : t + 1 + 1 = t + 2 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨b1, b2⟩ := put_one d (h := bset h t c.toUInt64) (t := t + 1) (by rw [bset_len]; omega) (by rw [bset_len]; exact hh)
  rw [t2] at b1 b2
  exact ⟨(b2.str a1 (.inl (Nat.le_refl _))).join b1, a2.then b2 (by dsimp only; omega) (by have := b1.1; dsimp only at this ⊢; omega)⟩
theorem plainTo_eq {h : Buf} {t : UInt64} (c : UInt8) (ht : t.toNat + 2 ≤ h.length) (hh : h.length < 2 ^ 32) : Put2 h t (plain c) (plainTo c.toUInt64 t h) := by
  rw [plainTo, isMeta_eq, plain]
  by_cases q : metas c = true
  · rw [if_pos q, if_pos (by simpa [metas] using q)]; exact put_two 92 c ht hh
  · rw [if_neg q, if_neg (by simpa [metas] using q)]; exact put_one c (by omega) hh
theorem put_add {h : Buf} {t : UInt64} {v w : Bytes} {r r' : Top} (a : Put2 h t v r) (b : Put2 r.h r.t w r') : Put2 h t (v ++ w) r' :=
  ⟨(b.2.str a.1 (.inl (Nat.le_refl _))).join b.1, a.2.then b.2 (by have := a.1.1; omega) (by have := b.1.1; omega)⟩
theorem add11 (t : UInt64) : t + 1 + 1 = t + 2 ∧ t + 2 + 1 = t + 3 ∧ t + 3 + 1 = t + 4 ∧ t + 4 + 1 = t + 5 := by simp only [UInt64.add_assoc]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem setTo_eq {h : Buf} {t : UInt64} (c : UInt8) (ht : t.toNat + 5 ≤ h.length) (hh : h.length < 2 ^ 32) : Put2 h t (inSed c) (setTo c.toUInt64 t h) := by
  rw [setTo, byte_is c 10 (by decide), show (10 : UInt64).toUInt8 = 10 from rfl, inSed]
  by_cases a : c = 10
  · rw [if_pos a, if_pos (by simpa using a)]; exact put_two 92 110 (by omega) hh
  rw [if_neg a, if_neg (show ¬ decide (c = 10) = true by simpa using a)]
  obtain ⟨t2, t3, t4, t5⟩ := add11 t
  have p1 := put_two 91 46 (h := h) (t := t) (by omega) hh
  have q1 := p1.1.1; have k1 := p1.2.1; dsimp only at q1 k1; simp only [List.length_cons, List.length_nil] at q1
  simp only [show (91 : UInt8).toUInt64 = 91 from rfl, show (46 : UInt8).toUInt64 = 46 from rfl] at p1 k1
  have p2 := put_two c 46 (h := bset (bset h t 91) (t + 1) 46) (t := t + 2) (by rw [k1]; omega) (by rw [k1]; exact hh)
  have q2 := p2.1.1; have k2 := p2.2.1; dsimp only at q2 k2; simp only [List.length_cons, List.length_nil] at q2
  simp only [show (46 : UInt8).toUInt64 = 46 from rfl] at p2 k2
  rw [t3] at p2 k2
  rw [show t + 2 + 2 = t + 4 by rw [UInt64.add_assoc]; rfl] at p2 q2
  have p3 := put_one 93 (h := bset (bset (bset (bset h t 91) (t + 1) 46) (t + 2) c.toUInt64) (t + 3) 46) (t := t + 4) (by rw [k2, k1]; omega) (by rw [k2, k1]; exact hh)
  rw [t5] at p3
  exact put_add (put_add p1 p2) p3
/-- what is written for a text: 0 the specification refuses it too, 1 it is there, 3 no room -/
structure Wrote (h : Buf) (t m : UInt64) (o : Option Bytes) (r : Ere) : Prop where
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  keep : Keep h r.h t.toNat m.toNat
  up : t.toNat ≤ r.t.toNat ∧ r.t.toNat ≤ m.toNat
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ s, o = some s ∧ Str r.h t r.t s ∧ r.t.toNat + 8 < m.toNat
theorem Wrote.halt {h t m o} (up : t.toNat ≤ m.toNat) (ho : o = none) : Wrote h t m o ⟨h, t, 0⟩ :=
  ⟨.inl rfl, Keep.refl _ _ _, ⟨Nat.le_refl _, up⟩, fun _ => ho, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
theorem Wrote.full {h t m o} (up : t.toNat ≤ m.toNat) : Wrote h t m o ⟨h, t, 3⟩ :=
  ⟨.inr (.inr rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, up⟩, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
/-- first the bytes w, then the rest -/
theorem Wrote.before {h h' : Buf} {t u m : UInt64} {w o r} (s : Str h' t u w) (k : Keep h h' t.toNat u.toNat) (um : u.toNat ≤ m.toNat) (p : Wrote h' u m o r) : Wrote h t m (o.map (w ++ ·)) r := by
  have l1 := s.1
  refine ⟨p.small, k.then p.keep (by omega) um, ⟨by have := p.up.1; omega, p.up.2⟩, fun z => by rw [p.refused z]; rfl, fun z => ?_⟩
  obtain ⟨s', h1, h2, h3⟩ := p.fine z
  exact ⟨w ++ s', by rw [h1]; rfl, (p.keep.str s (.inl (Nat.le_refl _))).join h2, h3⟩
/-- `[:`, `[.` or `[=` -/
def named (c : UInt8) (l : Bytes) : Bool := c == 91 && (l.head? == some 58 || l.head? == some 46 || l.head? == some 61)
theorem named_iff (c : UInt8) (l : Bytes) : named c l = true ↔ c = 91 ∧ (l.head? = some 58 ∨ l.head? = some 46 ∨ l.head? = some 61) := by simp [named, or_assoc]
/-- up to the ] -/
theorem charNext_eq {h : Buf} {e : UInt64} (c : UInt8) (l : Bytes) (n : Nat) (i : UInt64) (s : Str h i e l) (hn : l.length ≤ n) :
    Str h i (charNext n h c.toUInt64 i e) (l.takeWhile (· ≠ c)) ∧ Str h (charNext n h c.toUInt64 i e) e (l.dropWhile (· ≠ c)) := by
  obtain ⟨r1, r2⟩ := passing (h := h) (e := e) (fun d => decide (d ≠ c)) (fun n i => charNext n h c.toUInt64 i e) (fun _ => by simp only [charNext]) (fun n i z => by simp only [charNext]; rw [if_neg (by simp [z])])
      (fun n i d z g => by simp only [charNext]; rw [g]; by_cases e : d = c <;> simp [e, z, bne, u64_eq]) l n i s hn
  exact ⟨r1, r2⟩
theorem headOf {h : Buf} {i e : UInt64} {l : Bytes} (s : Str h i e l) : (if i < e then bget h i else 0) = (l.headD 0).toUInt64 := by
  cases l with
  | nil => rw [if_neg s.nil.2]; rfl
  | cons c l => rw [if_pos s.cons.1, s.cons.2.1]; rfl
theorem head_is {l : Bytes} (z : 0 ∉ l) (k : UInt64) (hk : k.toNat < 256) (k0 : k.toUInt8 ≠ 0) : ((l.headD 0).toUInt64 == k) = (l.head? == some k.toUInt8) := by
  rw [byte_is _ k hk]
  cases l with
  | nil => simp; exact fun q => k0 q.symm
  | cons c l => rw [Bool.eq_iff_iff]; simp
theorem namedAt_eq {h : Buf} {i e : UInt64} {c l} (s : Str h i e (c :: l)) (z : 0 ∉ l) : (namedAt h i e == 1) = named c l := by
  obtain ⟨c1, c2, c3, _⟩ := s.cons
  have : namedAt h i e = if bget h i == 91 && ((if i + 1 < e then bget h (i + 1) else 0) == 58 || (if i + 1 < e then bget h (i + 1) else 0) == 46 || (if i + 1 < e then bget h (i + 1) else 0) == 61) then 1 else 0 := by
    rw [namedAt]; by_cases q : i + 1 < e <;> simp [q]
  rw [this, headOf c3, head_is z 58 (by decide) (by decide), head_is z 46 (by decide) (by decide), head_is z 61 (by decide) (by decide), c2, byte_is c 91 (by decide)]
  have b1 : ∀ b : Bool, ((if b then (1 : UInt64) else 0) == 1) = b := by decide
  rw [b1, named]; congr 1
theorem ereAt_eq (n : Nat) : ∀ (N : Nat) (a i e t m : UInt64) (h : Buf) (l : Bytes), Str h i e l → 0 ∉ l → l.length < n → l.length < N → e.toNat ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ h.length → h.length < 2 ^ 32 →
    Wrote h t m (ereText n a.toNat l) (ereAt N a i e t m h) := by
  induction n with
  | zero => intro N a i e t m h l _ _ hn; omega
  | succ n ih =>
    intro N a i e t m h l s z hn hN he tm mh hh
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    rw [ereAt]
    by_cases room : 8 < m - t
    rotate_left
    · rw [if_pos (by simpa using room)]; exact Wrote.full tm
    rw [if_neg (by simpa using room)]
    rw [lt64, sub_nat _ _ tm] at room; simp only [UInt64.reduceToNat] at room
    have a0 : (a == 0) = decide (a.toNat = 0) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
    have a1 : (a != 1) = decide (a.toNat ≠ 1) := by rw [bne, Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
    rw [a0, a1]
    cases l with
    | nil =>
      rw [if_pos (by simp [s.nil.2]), ereText.eq_def]; dsimp only
      by_cases q : a.toNat = 0
      · rw [if_pos q, if_pos (by simpa using q)]
        exact ⟨.inr (.inl rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, tm⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨[], rfl, Str.empty (by show t.toNat ≤ h.length; omega), by dsimp only; omega⟩⟩
      · rw [if_neg q, if_neg (by simpa using q)]; exact Wrote.halt tm rfl
    | cons c l =>
      obtain ⟨c1, c2, c3, c4⟩ := s.cons
      rw [if_neg (by simp [c1])]
      have zl : 0 ∉ l := fun q => z (by simp [q])
      have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
      simp only [List.length_cons] at hn hN
      dsimp only
      rw [namedAt_eq s zl, c2, byte_is c 92 (by decide), byte_is c 93 (by decide), bne, byte_is c 91 (by decide), show (92 : UInt64).toUInt8 = 92 from rfl, show (93 : UInt64).toUInt8 = 93 from rfl, show (91 : UInt64).toUInt8 = 91 from rfl, ereText.eq_def]
      dsimp only
      have one : ∀ (a' : UInt64), Wrote h t m ((ereText n a'.toNat l).map ([c] ++ ·)) (ereAt N a' (i + 1) e (t + 1) m (bset h t c.toUInt64)) := by
        intro a'
        obtain ⟨w1, w2⟩ := put_one c (h := h) (t := t) (by omega) hh
        have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
        exact Wrote.before w1 w2 (by dsimp only; omega) (ih N a' (i + 1) e (t + 1) m _ l (w2.str c3 (.inl he)) zl (by omega) (by omega) (by omega) (by omega) (by rw [bset_len]; exact mh) (by rw [bset_len]; exact hh))
      by_cases q : c = 92
      · rw [if_pos q, if_pos (show decide (c = 92) = true by simpa using q)]
        have bk := backAt_eq c3 zl i2
        cases hb : back l with
        | none => rw [hb] at bk; rw [show (backAt h i e).k = 256 from bk, if_pos (show ((256 : UInt64) == 256) = true by decide)]; exact Wrote.halt tm rfl
        | some p =>
          obtain ⟨b, r⟩ := p
          rw [hb] at bk; obtain ⟨b1, b2⟩ := bk
          have rl := back_le hb
          have zr : 0 ∉ r := by obtain ⟨p, hp⟩ := back_part hb; intro z; exact zl (by rw [hp]; simp [z])
          generalize backAt h i e = o at b1 b2 ⊢
          have b256 : (b.toUInt64 == 256) = false := by rw [beq_eq_false_iff_ne]; intro z; have := congrArg UInt64.toNat z; have := UInt8.toNat_lt b; simp at *; omega
          rw [b1, b256, if_neg (show ¬ false = true by decide), Option.bind_some]; dsimp only
          have go : ∀ (a' : UInt64) (w : Bytes) (y : Top), w.length ≤ 5 → Put2 h t w y → Wrote h t m ((ereText n a'.toNat r).map (w ++ ·)) (ereAt N a' o.to e y.t m y.h) := by
            rintro a' w y lw ⟨w1, w2⟩
            have w3 := w1.1
            exact Wrote.before w1 w2 (by omega) (ih N a' o.to e y.t m _ r (w2.str b2 (.inl he)) zr (by omega) (by omega) (by omega) (by omega) (by rw [w2.1]; exact mh) (by rw [w2.1]; exact hh))
          by_cases k : a.toNat = 0
          · simp only [k, if_true, decide_true]
            exact go 0 _ _ (by rw [plain]; split <;> simp) (plainTo_eq b (by omega) hh)
          · simp only [k, if_false, decide_false, Bool.false_eq_true]
            exact go 2 _ _ (by rw [inSed]; split; decide; simp) (setTo_eq b (by omega) hh)
      rw [if_neg q, if_neg (show ¬ decide (c = 92) = true by simpa using q)]
      by_cases k : a.toNat = 0
      · rw [if_pos k, if_pos (show decide (a.toNat = 0) = true by simpa using k)]
        by_cases q1 : c = 91
        rotate_left
        · rw [if_pos (show c ≠ 91 from q1), if_pos (show (!decide (c = 91)) = true by simpa using q1)]; exact one 0
        rw [if_neg (show ¬ c ≠ 91 by simpa using q1), if_neg (show ¬ (!decide (c = 91)) = true by simpa using q1)]
        subst q1
        cases l with
        | nil =>
          rw [if_neg (by simp), if_neg (by simp [c3.nil.2])]; exact one 1
        | cons d l =>
          obtain ⟨d1, d2, d3, _⟩ := c3.cons
          rw [d2, byte_is d 94 (by decide), show (94 : UInt64).toUInt8 = 94 from rfl]
          by_cases q2 : d = 94
          · subst q2
            rw [if_pos (show ((94 : UInt8) :: l).head? = some 94 from rfl), if_pos (show (decide (i + 1 < e) && decide ((94 : UInt8) = 94)) = true by simp [d1]), List.tail_cons]
            obtain ⟨w1, w2⟩ := put_two 91 94 (h := h) (t := t) (by omega) hh
            have w3 := w1.1; dsimp only at w3; simp only [List.length_cons, List.length_nil] at w3 hn hN
            exact Wrote.before w1 w2 (by dsimp only; omega) (ih N 1 (i + 2) e (t + 2) m _ l (w2.str (i2 ▸ d3) (.inl he)) (fun q => zl (by simp [q])) (by omega) (by omega) (by omega) (by omega) (by rw [w2.1]; exact mh) (by rw [w2.1]; exact hh))
          · rw [if_neg (show ¬ (d :: l).head? = some 94 by simpa using q2), if_neg (show ¬ (decide (i + 1 < e) && decide (d = 94)) = true by simp [q2])]; exact one 1
      rw [if_neg k, if_neg (show ¬ decide (a.toNat = 0) = true by simpa using k)]
      by_cases q1 : named c l = true
      · rw [if_pos q1, if_pos ((named_iff c l).1 q1)]
        obtain ⟨rfl, hd⟩ := (named_iff c l).1 q1
        cases l with
        | nil => simp at hd
        | cons d l =>
          obtain ⟨d1, d2, d3, d4⟩ := c3.cons
          rw [i2] at d3
          simp only [List.length_cons] at hn hN
          obtain ⟨M, hM, m40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
          rw [hM]
          have el := s.le; simp only [List.length_cons] at el
          obtain ⟨j1, j2⟩ := charNext_eq 93 l M (i + 2) d3 (by omega)
          rw [show (93 : UInt8).toUInt64 = 93 from rfl] at j1 j2
          generalize charNext M h 93 (i + 2) e = j at j1 j2 ⊢
          have tl := (List.takeWhile_append_dropWhile (p := (fun x : UInt8 => decide (x ≠ 93))) (l := l))
          have dl : l.drop ((l.takeWhile (fun x : UInt8 => decide (x ≠ 93))).length + 1) = (l.dropWhile (fun x : UInt8 => decide (x ≠ 93))).tail := by
            conv => lhs; arg 2; rw [← tl]
            rw [← List.drop_drop, List.drop_left, List.drop_one]
          dsimp only
          rw [dl]
          have ln : (l.takeWhile (fun x : UInt8 => decide (x ≠ 93))).length = l.length ↔ l.dropWhile (fun x : UInt8 => decide (x ≠ 93)) = [] := by
            have := congrArg List.length tl; rw [List.length_append] at this
            rw [← List.length_eq_zero_iff]; omega
          cases hw : l.dropWhile (fun x : UInt8 => decide (x ≠ 93)) with
          | nil => rw [if_pos (ln.2 hw)]; rw [hw] at j2; rw [if_pos (by simp [j2.nil.2])]; exact Wrote.halt tm rfl
          | cons b r =>
            have b93 : b = 93 := by have := List.head?_dropWhile_not (p := (fun x : UInt8 => decide (x ≠ 93))) l; rw [hw] at this; simpa using this
            subst b93
            rw [if_neg (fun z => by rw [ln.1 z] at hw; cases hw)]
            rw [hw] at j2 tl
            obtain ⟨k1, k2, k3, k4⟩ := j2.cons
            rw [if_neg (by simp [k1]), List.tail_cons]
            have whole : Str h i (j + 1) ([91, d] ++ l.takeWhile (fun x : UInt8 => decide (x ≠ 93)) ++ [93]) := by
              have : Str h i e (([91, d] ++ l.takeWhile (fun x : UInt8 => decide (x ≠ 93)) ++ [93]) ++ r) := s.of_eq (by rw [List.append_assoc, List.append_assoc, List.singleton_append, tl]; rfl)
              obtain ⟨k, g1, g2⟩ := this.append
              have : k = j + 1 := UInt64.toNat_inj.1 (by have := g1.1; have := g2.1; have := k3.1; omega)
              rw [← this]; exact g1
            have wl := whole.len; have wl' := whole.1; have jl := whole.le
            by_cases rm : j + 1 - i < m - t
            rotate_left
            · rw [if_pos (by simpa using rm)]; exact Wrote.full tm
            rw [if_neg (by simpa using rm)]
            rw [lt64, wl, sub_nat _ _ tm] at rm
            have ut : (t + (j + 1 - i)).toNat = t.toNat + ([91, d] ++ l.takeWhile (fun x : UInt8 => decide (x ≠ 93)) ++ [93]).length := by rw [add_nat _ _ (by rw [wl]; omega), wl]
            obtain ⟨a3, a4⟩ := again_eq _ M i (j + 1) t h whole (by omega) hh (by omega) (.inl (by have := k3.1; omega)) _ ut
            have rl : r.length ≤ l.length := by rw [← tl]; simp; omega
            exact Wrote.before a3 a4 (by omega) (ih N 2 (j + 1) e _ m _ r (a4.str k3 (.inl he)) (fun q => zl (by rw [← tl]; simp [q])) (by omega) (by omega) (by omega) (by omega) (by rw [a4.1]; exact mh) (by rw [a4.1]; exact hh))
      rw [if_neg q1, if_neg (fun z => q1 ((named_iff c l).2 z))]
      have := one (if decide (c = 93) && decide (a.toNat ≠ 1) then 0 else 2)
      have e2 : (if decide (c = 93) && decide (a.toNat ≠ 1) then (0 : UInt64) else 2).toNat = if c = 93 ∧ a.toNat ≠ 1 then 0 else 2 := by
        by_cases x : c = 93 ∧ a.toNat ≠ 1
        · rw [if_pos x, if_pos (by simpa using x)]; rfl
        · rw [if_neg x, if_neg (by simpa using x)]; rfl
      rw [e2] at this; exact this
