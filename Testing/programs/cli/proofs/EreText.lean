-- uses: WordText First Read ReadIn
/-! ### The text of a pattern
`ereAt` writes the text that `ereText` gives into free room t .. m - 1 of the heap. -/
theorem all_bytes {p : UInt8 → Prop} (h : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (c : UInt8) : p c := by
  have := h ⟨c.toNat, c.toNat_lt⟩; simpa using this
def metas (g : Bool) (c : UInt8) : Bool := (txt ".[]()*+?{}|^$\\").contains c || g && c == 45
theorem isMeta_eq (c : UInt8) : (isMeta c.toUInt64 == 1) = metas false c := all_bytes (p := fun c => (isMeta c.toUInt64 == 1) = metas false c) (by decide +kernel) c
/-- what a backslash stands for, with the text behind it -/
def back (g : Bool) (l : Bytes) : Option (UInt8 × Bytes) := match octal l with
  | some r => some r
  | none => match l with
    | [] => none
    | d :: l => if metas g d then some (d, l) else (slash d).map fun b => (b, l)
theorem octal_le {l b r} (h : octal l = some (b, r)) : r.length ≤ l.length ∧ b ≠ 0 := by
  rw [octal] at h; split at h
  · cases h
  · rename_i q; cases h
    refine ⟨by simp, fun z => ?_⟩
    have := congrArg UInt8.toNat z; simp at this q; omega
theorem slash_ne {c b} (h : slash c = some b) : b ≠ 0 := by have := slashByte_eq c; rw [h] at this; exact this.2
theorem back_le {g l b r} (h : back g l = some (b, r)) : r.length ≤ l.length := by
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
theorem back_part {g l b r} (h : back g l = some (b, r)) : ∃ p, l = p ++ r := by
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
theorem backAt_eq (g : Bool) {h i e l} (s : Str h (i + 1) e l) (z : 0 ∉ l) (i2 : i + 1 + 1 = i + 2) : match back g l with
    | some (b, r) => (backAt (if g then 1 else 0) h i e).k = b.toUInt64 ∧ Str h (backAt (if g then 1 else 0) h i e).to e r
    | none => (backAt (if g then 1 else 0) h i e).k = 256 := by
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
      rw [if_neg (by simp [d1]), d2, isMeta_eq, byte_is d 45 (by decide)]
      have m : (metas false d || (if g then (1 : UInt64) else 0) == 1 && decide (d = (45 : UInt64).toUInt8)) = metas g d := by
        cases g <;> simp [metas] <;> rw [Bool.eq_iff_iff] <;> simp
      rw [m]
      have d0 : d ≠ 0 := fun q => z (by simp [q])
      by_cases q : metas g d = true
      · rw [if_pos q]; simp only [q, if_true]
        rw [if_neg (by rw [beq_iff_eq]; exact fun r => d0 ((u64_eq d 0).1 r))]; exact ⟨rfl, i2 ▸ d3⟩
      · rw [if_neg q]; simp only [q, if_false, Bool.false_eq_true]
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
  by_cases q : metas false c = true
  · rw [if_pos q, if_pos (by simpa [metas] using q)]; exact put_two 92 c ht hh
  · rw [if_neg q, if_neg (by simpa [metas] using q)]; exact put_one c (by omega) hh
theorem setTo_eq {h : Buf} {t : UInt64} (c : UInt8) (ht : t.toNat + 2 ≤ h.length) (hh : h.length < 2 ^ 32) : Put2 h t (inSed c) (setTo c.toUInt64 t h) := by
  rw [setTo, byte_is c 10 (by decide), byte_is c 92 (by decide), show (10 : UInt64).toUInt8 = 10 from rfl, show (92 : UInt64).toUInt8 = 92 from rfl, inSed]
  by_cases a : c = 10
  · rw [if_pos a, if_pos (by simpa using a)]; exact put_two 92 110 ht hh
  rw [if_neg a, if_neg (show ¬ decide (c = 10) = true by simpa using a)]
  by_cases b : c = 92
  · rw [if_pos b, if_pos (by simpa using b)]; exact put_two 92 92 ht hh
  · rw [if_neg b, if_neg (by simpa using b)]; exact put_one c (by omega) hh
/-! ### The inside of `[ ]` -/
/-- `[:`, `[.` or `[=` -/
def named (c : UInt8) (l : Bytes) : Bool := c == 91 && (l.head? == some 58 || l.head? == some 46 || l.head? == some 61)
def before' (w : Bytes) (o : Option (List UInt8 × Bytes × Bytes)) : Option (List UInt8 × Bytes × Bytes) := o.map fun (sp, s, r) => (sp, w ++ s, r)
/-- the byte b came with a backslash -/
def quotedIn (n a : Nat) (sp : List UInt8) (b : UInt8) (l : Bytes) : Option (List UInt8 × Bytes × Bytes) :=
  if b = 93 ∨ b = 94 ∨ b = 45 then (if a = 1 ∨ l.head? = some 45 then none else inSet n 2 (b :: sp) l) else
  if named b l then none else before' (inSed b) (inSet n 2 sp l)
theorem named_iff (c : UInt8) (l : Bytes) : named c l = true ↔ c = 91 ∧ (l.head? = some 58 ∨ l.head? = some 46 ∨ l.head? = some 61) := by simp [named, or_assoc]
theorem inSet_nil (n a sp) : inSet n a sp [] = none := by cases n <;> rfl
theorem inSet_cons (n a : Nat) (sp : List UInt8) (c : UInt8) (l : Bytes) : inSet (n + 1) a sp (c :: l) =
    if c = 92 then (back true l).bind fun (b, r) => quotedIn n a sp b r else
    if named c l then (match l with
      | d :: l => before' ([91, d] ++ l.takeWhile (· ≠ 93) ++ [93]) (inSet n 2 sp (l.drop ((l.takeWhile (· ≠ 93)).length + 1)))
      | [] => none) else
    if c = 93 ∧ a ≠ 0 then some (sp, [], l) else before' [c] (inSet n (if c = 45 ∧ a ≠ 0 then 1 else 2) sp l) := by
  have one : ∀ b l, quotedIn n a sp b l = (if b = 93 ∨ b = 94 ∨ b = 45 then (if a = 1 ∨ l.head? = some 45 then none else inSet n 2 (b :: sp) l) else
      if b = 91 ∧ (l.head? = some 58 ∨ l.head? = some 46 ∨ l.head? = some 61) then none else (inSet n 2 sp l).map fun (sp, s, r) => (sp, inSed b ++ s, r)) := by
    intro b l; rw [quotedIn]; simp only [named_iff]; rfl
  have h1 := named_iff c l
  rw [inSet.eq_def]; dsimp only
  by_cases q : c = 92
  · rw [if_pos q, if_pos q, back.eq_def]
    cases o : octal l with
    | some p => obtain ⟨b, r⟩ := p; simp only [Option.bind_some, one]
    | none =>
      cases l with
      | nil => rfl
      | cons d l =>
        have m : metas true d = ((txt ".[]()*+?{}|^$-").contains d || d == 92) := all_bytes (p := fun d => metas true d = ((txt ".[]()*+?{}|^$-").contains d || d == 92)) (by decide +kernel) d
        by_cases q1 : (txt ".[]()*+?{}|^$-").contains d = true
        · simp only [q1, if_true, m, Bool.true_or, Option.bind_some, one]
        · simp only [q1, if_false, m, Bool.false_or, Bool.false_eq_true]
          by_cases q2 : d = 92
          · subst q2; simp only [beq_self_eq_true, if_true, show slash 92 = some 92 from rfl, Option.bind_some, one]
          · simp only [beq_eq_false_iff_ne.2 q2, Bool.false_eq_true, if_false]
            cases slash d <;> simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, one]
  · rw [if_neg q, if_neg q]
    by_cases q1 : named c l = true
    · rw [if_pos (h1.1 q1), if_pos q1]
      cases l with
      | nil => rfl
      | cons d l => rfl
    · rw [if_neg (fun z => q1 (h1.2 z)), if_neg q1]; rfl
/-- which of ] ^ - are in the list -/
def mask (a b c : Bool) : UInt64 := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)
def SpIs (x : UInt64) (sp : List UInt8) : Prop := x = mask (sp.contains 93) (sp.contains 94) (sp.contains 45)
theorem mask_and : ∀ a b c, (mask a b c &&& 1 == 0) = !a ∧ (mask a b c &&& 2 == 0) = !b ∧ (mask a b c &&& 4 == 0) = !c := by decide
theorem mask_or : ∀ a b c, mask a b c ||| 1 = mask true b c ∧ mask a b c ||| 2 = mask a true c ∧ mask a b c ||| 4 = mask a b true := by decide
/-- what is written for a text: 0 the specification refuses it too, 1 it is there, 3 no room -/
structure Wrote (h : Buf) (t m e : UInt64) (o : Option (List UInt8 × Bytes × Bytes)) (r : Ere) : Prop where
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  keep : Keep h r.h t.toNat m.toNat
  up : t.toNat ≤ r.t.toNat ∧ r.t.toNat ≤ m.toNat
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ sp s l, o = some (sp, s, l) ∧ Str r.h t r.t s ∧ Str r.h r.i e l ∧ SpIs r.sp sp
theorem Wrote.halt {h t m e o i sp} (up : t.toNat ≤ m.toNat) (ho : o = none) : Wrote h t m e o ⟨h, t, i, sp, 0⟩ :=
  ⟨.inl rfl, Keep.refl _ _ _, ⟨Nat.le_refl _, up⟩, fun _ => ho, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
theorem Wrote.full {h t m e o i sp} (up : t.toNat ≤ m.toNat) : Wrote h t m e o ⟨h, t, i, sp, 3⟩ :=
  ⟨.inr (.inr rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, up⟩, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
theorem Wrote.before2 {h h' : Buf} {t u m e : UInt64} {w o r} (s : Str h' t u w) (k : Keep h h' t.toNat m.toNat) (p : Wrote h' u m e o r) : Wrote h t m e (before' w o) r := by
  have l1 := s.1
  refine ⟨p.small, (k.trans p.keep).wide _ _ (by omega) (by omega), ⟨by have := p.up.1; omega, p.up.2⟩, fun z => by rw [p.refused z]; rfl, fun z => ?_⟩
  obtain ⟨sp, s', l, h1, h2, h3, h4⟩ := p.fine z
  exact ⟨sp, w ++ s', l, by rw [h1]; rfl, (p.keep.str s (.inl (Nat.le_refl _))).join h2, h3, h4⟩
/-- first the bytes w, then the rest -/
theorem Wrote.before {h h' : Buf} {t u m e : UInt64} {w o r} (s : Str h' t u w) (k : Keep h h' t.toNat u.toNat) (um : u.toNat ≤ m.toNat) (p : Wrote h' u m e o r) : Wrote h t m e (before' w o) r := by
  have l1 := s.1
  refine ⟨p.small, k.then p.keep (by omega) um, ⟨by have := p.up.1; omega, p.up.2⟩, fun z => by rw [p.refused z]; rfl, fun z => ?_⟩
  obtain ⟨sp, s', l, h1, h2, h3, h4⟩ := p.fine z
  exact ⟨sp, w ++ s', l, by rw [h1]; rfl, (p.keep.str s (.inl (Nat.le_refl _))).join h2, h3, h4⟩
theorem before_nil (o) : before' [] o = o := by cases o <;> rfl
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
theorem setAt_eq (n : Nat) : ∀ (N : Nat) (a : UInt64) (sp : UInt64) (sps : List UInt8) (i e t m : UInt64) (h : Buf) (l : Bytes), Str h i e l → 0 ∉ l → l.length < n → l.length < N → a.toNat ≤ 2 → SpIs sp sps → e.toNat ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ h.length → h.length < 2 ^ 32 →
    Wrote h t m e (inSet n a.toNat sps l) (setAt N i e a sp t m h) := by
  induction n with
  | zero => intro N a sp sps i e t m h l _ _ hn; omega
  | succ n ih =>
    intro N a sp sps i e t m h l s z hn hN ha sq he tm mh hh
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    rw [setAt]
    cases l with
    | nil => rw [if_pos (by simp [s.nil.2]), inSet_nil]; exact Wrote.halt tm rfl
    | cons c l =>
      obtain ⟨c1, c2, c3, c4⟩ := s.cons
      rw [if_neg (by simp [c1])]
      by_cases room : 8 < m - t
      rotate_left
      · rw [if_pos (by simpa using room)]; exact Wrote.full tm
      rw [if_neg (by simpa using room)]
      rw [lt64, sub_nat _ _ tm] at room; simp only [UInt64.reduceToNat] at room
      have zl : 0 ∉ l := fun q => z (by simp [q])
      simp only [List.length_cons] at hn hN
      dsimp only
      rw [namedAt_eq s zl, c2, byte_is c 92 (by decide), byte_is c 93 (by decide), byte_is c 45 (by decide), show (92 : UInt64).toUInt8 = 92 from rfl, show (93 : UInt64).toUInt8 = 93 from rfl, show (45 : UInt64).toUInt8 = 45 from rfl, inSet_cons]
      have a0 : (a != 0) = decide (a.toNat ≠ 0) := by rw [bne, Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
      have a1 : (a == 1) = decide (a.toNat = 1) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
      by_cases q : c = 92
      · rw [if_pos q, if_pos (by simpa using q)]
        have bk := backAt_eq true c3 zl (by rw [UInt64.add_assoc]; rfl)
        rw [if_pos rfl] at bk
        cases hb : back true l with
        | none => rw [hb] at bk; rw [show (backAt 1 h i e).k = 256 from bk]; exact Wrote.halt tm rfl
        | some p =>
          obtain ⟨b, r⟩ := p
          rw [hb] at bk; obtain ⟨b1, b2⟩ := bk
          have rl := back_le hb
          have zr : 0 ∉ r := by obtain ⟨p, hp⟩ := back_part hb; intro z; exact zl (by rw [hp]; simp [z])
          generalize backAt 1 h i e = o at b1 b2 ⊢
          rw [b1, headOf b2, head_is zr 45 (by decide) (by decide), head_is zr 58 (by decide) (by decide), head_is zr 46 (by decide) (by decide), head_is zr 61 (by decide) (by decide), byte_is b 93 (by decide), byte_is b 94 (by decide), byte_is b 45 (by decide), byte_is b 91 (by decide), Option.bind_some]
          have b256 : (b.toUInt64 == 256) = false := by rw [beq_eq_false_iff_ne]; intro z; have := congrArg UInt64.toNat z; have := UInt8.toNat_lt b; simp at *; omega
          have sq0 := sq
          -- a quoted ] ^ or -
          have sign : ∀ (x : UInt64), x ≠ 0 → (b = 93 ∨ b = 94 ∨ b = 45) → SpIs (sp ||| x) (b :: sps) →
              Wrote h t m e (quotedIn n a.toNat sps b r) (if (b.toUInt64 == 256 || x != 0 && (a == 1 || r.head? == some (45 : UInt64).toUInt8) || false) = true then ⟨h, t, i, sp, 0⟩ else if x != 0 then setAt N o.to e 2 (sp ||| x) t m h else
                setAt N o.to e 2 sp (setTo b.toUInt64 t h).t m (setTo b.toUInt64 t h).h) := by
            intro x x0 hb3 hx
            have x1 : (x != 0) = true := by simpa using x0
            rw [quotedIn, if_pos hb3, b256, x1, a1]; simp only [Bool.false_or, Bool.true_and, Bool.or_false]
            by_cases w : a.toNat = 1 ∨ r.head? = some 45
            · rw [if_pos w, if_pos (by simpa using w)]; exact Wrote.halt tm rfl
            · rw [if_neg w, if_neg (by simpa using w), if_pos (by first | rfl | trivial)]
              exact ih N 2 (sp ||| x) (b :: sps) o.to e t m h r b2 zr (by omega) (by omega) (by decide) hx he tm mh hh
          have or3 := mask_or (sps.contains 93) (sps.contains 94) (sps.contains 45)
          unfold SpIs at sq0
          by_cases s1 : b = 93
          · have := sign 1 (by decide) (.inl s1) (by subst s1; unfold SpIs; rw [sq0, or3.1]; simp)
            subst s1; simpa using this
          by_cases s2 : b = 94
          · have := sign 2 (by decide) (.inr (.inl s2)) (by subst s2; unfold SpIs; rw [sq0, or3.2.1]; simp)
            subst s2; simpa using this
          by_cases s3 : b = 45
          · have := sign 4 (by decide) (.inr (.inr s3)) (by subst s3; unfold SpIs; rw [sq0, or3.2.2]; simp)
            subst s3; simpa using this
          have x0 : (if decide (b = (93 : UInt64).toUInt8) = true then (1 : UInt64) else if decide (b = (94 : UInt64).toUInt8) = true then 2 else if decide (b = (45 : UInt64).toUInt8) = true then 4 else 0) = 0 := by
            rw [if_neg (by simpa using s1), if_neg (by simpa using s2), if_neg (by simpa using s3)]
          have qe : quotedIn n a.toNat sps b r = if named b r then none else before' (inSed b) (inSet n 2 sps r) := if_neg (by simp [s1, s2, s3])
          dsimp only
          rw [x0, b256, qe]
          have nm : (false || (0 : UInt64) != 0 && (a == 1 || r.head? == some (45 : UInt64).toUInt8) || decide (b = (91 : UInt64).toUInt8) && (r.head? == some (58 : UInt64).toUInt8 || r.head? == some (46 : UInt64).toUInt8 || r.head? == some (61 : UInt64).toUInt8)) = named b r := by
            simp [named]; rfl
          rw [nm]
          by_cases w : named b r = true
          · rw [if_pos w, if_pos w]; exact Wrote.halt tm rfl
          · rw [if_neg w, if_neg w, if_neg (by decide)]
            obtain ⟨w1, w2⟩ := setTo_eq b (h := h) (t := t) (by omega) hh
            have lt2 : (inSed b).length ≤ 2 := by rw [inSed]; split; decide; split; decide; simp
            have w3 := w1.1
            exact Wrote.before w1 w2 (by omega) (ih N 2 sp sps o.to e _ m _ r (w2.str b2 (.inl he)) zr (by omega) (by omega) (by decide) sq (by omega) (by omega) (by rw [w2.1]; exact mh) (by rw [w2.1]; exact hh))
      rw [if_neg q, if_neg (show ¬ decide (c = 92) = true by simpa using q)]
      by_cases q1 : named c l = true
      · rw [if_pos q1, if_pos q1]
        obtain ⟨rfl, hd⟩ := (named_iff c l).1 q1
        cases l with
        | nil => simp at hd
        | cons d l =>
          obtain ⟨d1, d2, d3, d4⟩ := c3.cons
          have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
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
          cases hw : l.dropWhile (fun x : UInt8 => decide (x ≠ 93)) with
          | nil => rw [hw] at j2; rw [if_pos (by simp [j2.nil.2]), List.tail_nil, inSet_nil]; exact Wrote.halt tm rfl
          | cons b r =>
            have b93 : b = 93 := by have := List.head?_dropWhile_not (p := (fun x : UInt8 => decide (x ≠ 93))) l; rw [hw] at this; simpa using this
            subst b93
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
            exact Wrote.before a3 a4 (by omega) (ih N 2 sp sps (j + 1) e _ m _ r (a4.str k3 (.inl he)) (fun q => zl (by rw [← tl]; simp [q])) (by omega) (by omega) (by decide) sq (by omega) (by omega) (by rw [a4.1]; exact mh) (by rw [a4.1]; exact hh))
      rw [if_neg q1, if_neg q1, a0]
      by_cases q2 : c = 93 ∧ a.toNat ≠ 0
      · rw [if_pos q2, if_pos (by simpa using q2)]
        exact ⟨.inr (.inl rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, tm⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨sps, [], l, rfl, Str.empty (by show t.toNat ≤ h.length; omega), c3, sq⟩⟩
      · rw [if_neg q2, if_neg (show ¬ (decide (c = 93) && decide (a.toNat ≠ 0)) = true by simpa using q2)]
        obtain ⟨w1, w2⟩ := put_one c (h := h) (t := t) (by omega) hh
        have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
        have r := ih N (if c = 45 ∧ a.toNat ≠ 0 then 1 else 2) sp sps (i + 1) e (t + 1) m _ l (w2.str c3 (.inl he)) zl (by omega) (by omega) (by split <;> decide) sq (by omega) (by omega) (by rw [bset_len]; exact mh) (by rw [bset_len]; exact hh)
        have r := Wrote.before w1 w2 (by dsimp only; omega) r
        have e1 : (if decide (c = 45) && decide (a.toNat ≠ 0) then (1 : UInt64) else 2) = if c = 45 ∧ a.toNat ≠ 0 then 1 else 2 := by simp
        have e2 : (if c = 45 ∧ a.toNat ≠ 0 then (1 : UInt64) else 2).toNat = if c = 45 ∧ a.toNat ≠ 0 then 1 else 2 := by split <;> rfl
        rw [e1]; rw [e2] at r; exact r
/-! ### A whole set -/
theorem put_add {h : Buf} {t : UInt64} {v w : Bytes} {r r' : Top} (a : Put2 h t v r) (b : Put2 r.h r.t w r') : Put2 h t (v ++ w) r' :=
  ⟨(b.2.str a.1 (.inl (Nat.le_refl _))).join b.1, a.2.then b.2 (by have := a.1.1; omega) (by have := b.1.1; omega)⟩
theorem add11 (t : UInt64) : t + 1 + 1 = t + 2 ∧ t + 2 + 1 = t + 3 ∧ t + 3 + 1 = t + 4 := by simp only [UInt64.add_assoc]; exact ⟨rfl, rfl, rfl⟩
/-- the signs that stand at the end -/
theorem setTail_eq {h : Buf} {t sp : UInt64} {sps : List UInt8} (sq : SpIs sp sps) (ht : t.toNat + 3 ≤ h.length) (hh : h.length < 2 ^ 32) :
    Put2 h t ((if sps.contains 94 then [94] else []) ++ (if sps.contains 45 then [45] else []) ++ [93]) (setTail sp t h) := by
  have ma := mask_and (sps.contains 93) (sps.contains 94) (sps.contains 45)
  unfold SpIs at sq; rw [← sq] at ma
  rw [setTail, ma.2.1, ma.2.2]
  have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have t2 : (t + 2).toNat = t.toNat + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  obtain ⟨a1, a2, _⟩ := add11 t
  cases sps.contains 94 <;> cases sps.contains 45
  · exact put_one 93 (by omega) hh
  · have := put_two 45 93 (h := h) (t := t) (by omega) hh; simpa [a1] using this
  · have := put_two 94 93 (h := h) (t := t) (by omega) hh; simpa [a1] using this
  · have := put_add (put_two 94 45 (h := h) (t := t) (by omega) hh) (put_one 93 (by simp only [bset_len]; omega) (by simp only [bset_len]; exact hh)); simpa [a1, a2] using this
theorem setFew_eq {h : Buf} {t sp : UInt64} {sps : List UInt8} (sq : SpIs sp sps) (ht : t.toNat + 4 ≤ h.length) (hh : h.length < 2 ^ 32) :
    Put2 h t (if sps.contains 45 then (if sps.contains 94 then txt "[-^]" else txt "-") else txt "\\^") (setFew sp t h) := by
  have ma := mask_and (sps.contains 93) (sps.contains 94) (sps.contains 45)
  unfold SpIs at sq; rw [← sq] at ma
  rw [setFew, ma.2.1, ma.2.2]
  have t2 : (t + 2).toNat = t.toNat + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  obtain ⟨a1, a2, a3⟩ := add11 t
  cases sps.contains 94 <;> cases sps.contains 45
  · exact put_two 92 94 (by omega) hh
  · exact put_one 45 (by omega) hh
  · exact put_two 92 94 (by omega) hh
  · have := put_add (put_two 91 45 (h := h) (t := t) (by omega) hh) (put_two 94 93 (by simp only [bset_len]; omega) (by simp only [bset_len]; exact hh)); rw [show txt "[-^]" = [91, 45] ++ [94, 93] from rfl]; simpa [a1, a2, a3, UInt64.add_assoc] using this
def wholeSet (no : Bool) (o : Option (List UInt8 × Bytes × Bytes)) : Option (List UInt8 × Bytes × Bytes) := o.map fun (sp, s, r) => (sp, setText no sp s, r)
theorem bget_bset (h : Buf) (i j c : UInt64) (hi : i.toNat < h.length) : bget (bset h i c) j = if i = j then c else bget h j := by
  by_cases q : i = j
  · subst q; rw [if_pos rfl]; exact bset_get h i c hi
  · rw [if_neg q]; exact (bset_keep h i c).get j (by have : i.toNat ≠ j.toNat := fun z => q (UInt64.toNat_inj.1 z); omega)
theorem setR_eq {h : Buf} {i e t m : UInt64} {l : Bytes} (s : Str h i e l) (z : 0 ∉ l) (he : e.toNat ≤ t.toNat) (tm : t.toNat ≤ m.toNat) (mh : m.toNat ≤ h.length) (hh : h.length < 2 ^ 32) :
    Wrote h t m e (wholeSet (l.head? = some 94) (inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l))) (setR i e t m h) := by
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have ll := s.le
  rw [setR]; dsimp only; rw [hN]
  -- is there a ^ ?
  have hg : ∃ g l', (if (decide (i < e) && bget h i == 94) = true then (1 : UInt64) else 0) = (if g then 1 else 0) ∧ decide (l.head? = some 94) = g ∧ (if l.head? = some 94 then l.tail else l) = l' ∧ Str h (i + if g then 1 else 0) e l' ∧ 0 ∉ l' ∧ l'.length ≤ l.length := by
    cases l with
    | nil => exact ⟨false, [], by simp [s.nil.2], by simp, by simp, by simpa using s, by simp, by simp⟩
    | cons c l =>
      obtain ⟨c1, c2, c3, _⟩ := s.cons
      by_cases q : c = 94
      · subst q; exact ⟨true, l, by simp [c1, c2], by simp, by simp, by simpa using c3, fun q => z (by simp [q]), by simp⟩
      · exact ⟨false, c :: l, by simp [c1, c2, u64_eq c 94, q]; exact fun r => absurd ((u64_eq c 94).1 r) q, by simp [q], by simp [q], by simpa using s, z, by simp⟩
  obtain ⟨g, l', g1, g2, g3, g4, g5, g6⟩ := hg
  rw [g1, g2, g3]
  have p1 := setAt_eq (l.length + 1) N 0 0 [] _ e t m h l' g4 g5 (by omega) (by omega) (by decide) (show (0 : UInt64) = mask false false false by decide) he tm mh hh
  rw [show (0 : UInt64).toNat = 0 from rfl] at p1
  generalize setAt N (i + if g then 1 else 0) e 0 0 t m h = r at p1 ⊢
  generalize ho : inSet (l.length + 1) 0 [] l' = o at p1 ⊢
  by_cases ok : r.ok = 1
  rotate_left
  · rw [if_pos (by simpa using ok)]
    exact ⟨p1.small, p1.keep, p1.up, fun z => by rw [p1.refused z]; rfl, fun z => absurd z ok⟩
  rw [if_neg (by simpa using ok)]
  obtain ⟨sps, w, l2, o1, o2, o3, o4⟩ := p1.fine ok
  have ma := mask_and (sps.contains 93) (sps.contains 94) (sps.contains 45)
  have o5 := o4; unfold SpIs at o5; rw [← o5] at ma
  by_cases room : 8 < m - t
  rotate_left
  · rw [if_pos (by simpa using room)]; exact ⟨.inr (.inr rfl), p1.keep, ⟨Nat.le_refl _, tm⟩, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
  rw [if_neg (by simpa using room)]
  rw [lt64, sub_nat _ _ tm] at room; simp only [UInt64.reduceToNat] at room
  have hr : r.h.length = h.length := p1.keep.1
  have et : (r.t == t) = decide (w = []) := by
    have := o2.1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun q => List.length_eq_zero_iff.1 (by rw [q] at this; omega), fun q => UInt64.toNat_inj.1 (by rw [q] at this; simpa using this.symm)⟩
  rw [et, ma.1, o1]
  by_cases few : g = false ∧ w = [] ∧ sps.contains 93 = false
  · obtain ⟨rfl, rfl, f3⟩ := few
    rw [f3, if_pos (by decide)]
    obtain ⟨b1, b2⟩ := setFew_eq o4 (h := r.h) (t := t) (by omega) (by omega)
    have b3 := b1.1
    have lt4 : (if sps.contains 45 then (if sps.contains 94 then txt "[-^]" else txt "-") else txt "\\^").length ≤ 4 := by split; split; decide; decide; decide
    refine ⟨.inr (.inl rfl), (p1.keep.trans b2).wide _ _ (by omega) (by omega), ⟨by dsimp only; omega, by dsimp only; omega⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨sps, _, l2, rfl, ?_, b2.str o3 (.inl he), o4⟩⟩
    have : setText false sps [] = if sps.contains 45 then (if sps.contains 94 then txt "[-^]" else txt "-") else txt "\\^" := by
      rw [setText]; simp only [f3, Bool.false_eq_true, if_false, List.append_nil, Bool.not_false, true_and, if_true]
    rw [this]; exact b1
  · rw [if_neg (by intro q; apply few; simpa [and_assoc] using q)]
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    have t2 : (t + 2).toNat = t.toNat + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    have t3 : (t + 3).toNat = t.toNat + 3 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    obtain ⟨a1, a2, _⟩ := add11 t
    -- what stands in front
    have front : ∀ (q : UInt64), q = (t + 1 + if g then 1 else 0) → ∀ (h3 : Buf), h3 = bset (bset (bset r.h t 91) (t + 1) 94) q 93 → Keep r.h h3 t.toNat (t.toNat + 3) ∧
        Str h3 t (if (!sps.contains 93) = true then q else q + 1) ([91] ++ (if g then [94] else []) ++ (if sps.contains 93 then [93] else [])) := by
      intro q hq h3 e3
      have qn : q.toNat = t.toNat + 1 + (if g then 1 else 0) := by rw [hq]; cases g <;> simp [t1, a1, t2]
      have q1 : (q + 1).toNat = q.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; split at qn <;> omega)]; rfl
      have ql : q.toNat ≤ t.toNat + 2 := by split at qn <;> omega
      have hl : h3.length = h.length := by rw [e3]; simp only [bset_len]; exact hr
      have kk : Keep r.h h3 t.toNat (t.toNat + 3) := by
        rw [e3]
        have k1 := bset_keep r.h t 91; have k2 := bset_keep (bset r.h t 91) (t + 1) 94; have k3 := bset_keep (bset (bset r.h t 91) (t + 1) 94) q 93
        exact ((k1.trans k2).trans k3).wide _ _ (by omega) (by omega)
      have g0 : ∀ j, bget h3 j = if q = j then 93 else if t + 1 = j then 94 else if t = j then 91 else bget r.h j := by
        intro j; rw [e3, bget_bset _ _ _ _ (by simp only [bset_len]; omega), bget_bset _ _ _ _ (by simp only [bset_len]; omega), bget_bset _ _ _ _ (by omega)]
      have ne1 : q ≠ t := fun z => by rw [z] at qn; omega
      have ne2 : t + 1 ≠ t := fun z => by rw [z] at t1; omega
      have s1 : Str h3 t (t + 1) [91] := Str.one 91 (by omega) (by omega) (by rw [g0, if_neg ne1, if_neg ne2, if_pos rfl]; rfl)
      have s3 : Str h3 q (q + 1) [93] := Str.one 93 (by omega) (by omega) (by rw [g0, if_pos rfl]; rfl)
      have s2 : Str h3 t q ([91] ++ if g then [94] else []) := by
        cases g with
        | false => rw [hq]; simpa using s1
        | true =>
          have q2 : q = t + 2 := by rw [hq]; exact a1
          have ne3 : q ≠ t + 1 := fun z => by rw [z] at qn; simp only [if_true] at qn; omega
          have := Str.one (h := h3) (i := t + 1) 94 (by omega) (by omega) (by rw [g0, if_neg ne3, if_pos rfl]; rfl)
          rw [a1, ← q2] at this; exact s1.join this
      refine ⟨kk, ?_⟩
      cases sps.contains 93 with
      | false => simpa using s2
      | true => simpa using s2.join s3
    obtain ⟨f1, f2⟩ := front _ rfl _ rfl
    generalize (t + 1 + if g then 1 else 0) = q at f1 f2 ⊢
    generalize bset (bset (bset r.h t 91) (t + 1) 94) q 93 = h3 at f1 f2 ⊢
    generalize (if (!sps.contains 93) = true then q else q + 1) = u at f2 ⊢
    have hl3 : h3.length = h.length := f1.1.trans hr
    have fl := f2.1
    have len3 : ([91] ++ (if g then [94] else []) ++ (if sps.contains 93 then [93] else []) : Bytes).length ≤ 3 := by cases g <;> cases sps.contains 93 <;> decide
    have k13 : Keep h h3 t.toNat m.toNat := (p1.keep.trans f1).wide _ _ (by omega) (by omega)
    have p2 := setAt_eq (l.length + 1) N 0 0 [] _ e u m h3 l' (k13.str g4 (.inl he)) g5 (by omega) (by omega) (by decide) (show (0 : UInt64) = mask false false false by decide) (by omega) (by omega) (by omega) (by omega)
    rw [show (0 : UInt64).toNat = 0 from rfl] at p2
    have so : inSet (l.length + 1) 0 [] l' = some (sps, w, l2) := ho.trans o1
    rw [so] at p2
    generalize setAt N (i + if g then 1 else 0) e 0 0 u m h3 = r2 at p2 ⊢
    have k14 : Keep h r2.h t.toNat m.toNat := (k13.trans p2.keep).wide _ _ (by omega) (by omega)
    have up2 := p2.up
    by_cases ok2 : r2.ok = 1
    rotate_left
    · rw [if_pos (by simpa using ok2)]
      exact ⟨p2.small, k14, ⟨by omega, p2.up.2⟩, fun z => absurd (p2.refused z) (by simp), fun z => absurd z ok2⟩
    rw [if_neg (by simpa using ok2)]
    obtain ⟨_, _, _, x1, x2, x3, x4⟩ := p2.fine ok2
    cases x1
    by_cases rm : 8 < m - r2.t
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact ⟨.inr (.inr rfl), k14, ⟨by dsimp only; omega, by dsimp only; omega⟩, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
    rw [if_neg (by simpa using rm)]
    rw [lt64, sub_nat _ _ p2.up.2] at rm; simp only [UInt64.reduceToNat] at rm
    have l2h := k14.1
    obtain ⟨y1, y2⟩ := setTail_eq o4 (h := r2.h) (t := r2.t) (by omega) (by omega)
    have y3 := y1.1
    have tl3 : ((if sps.contains 94 then [94] else []) ++ (if sps.contains 45 then [45] else []) ++ [93] : Bytes).length ≤ 3 := by cases sps.contains 94 <;> cases sps.contains 45 <;> decide
    refine ⟨.inr (.inl rfl), (k14.trans y2).wide _ _ (by omega) (by omega), ⟨by dsimp only; omega, by dsimp only; omega⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨sps, _, l2, rfl, ?_, y2.str (p2.keep.str (f1.str o3 (.inl he)) (.inl (by omega))) (.inl (by omega)), o4⟩⟩
    have e : setText g sps w = ([91] ++ (if g then [94] else []) ++ (if sps.contains 93 then [93] else [])) ++ (w ++ ((if sps.contains 94 then [94] else []) ++ (if sps.contains 45 then [45] else []) ++ [93])) := by
      rw [setText]; dsimp only
      rw [if_neg (by
        rintro ⟨q1, q2⟩; apply few
        have g0 : g = false := by simpa using q1
        cases h93 : sps.contains 93 with
        | true => rw [h93] at q2; simp at q2
        | false => rw [h93] at q2; exact ⟨g0, by simpa using q2, rfl⟩)]
      cases g <;> simp [show txt "[" = [91] from rfl, show txt "[^" = [91, 94] from rfl]
    rw [e]; exact ((y2.str (p2.keep.str f2 (.inl (Nat.le_refl _))) (.inl (by omega))).join ((y2.str x2 (.inl (Nat.le_refl _))).join y1))
/-! ### The whole text -/
theorem ereText_cons (n : Nat) (c : UInt8) (l : Bytes) : ereText (n + 1) (c :: l) =
    if c = 92 then (back false l).bind fun (b, r) => (ereText n r).map (plain b ++ ·) else
    if c = 91 then (wholeSet (l.head? = some 94) (inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l))).bind fun (_, w, r) => (ereText n r).map (w ++ ·) else
    (ereText n l).map (c :: ·) := by
  rw [ereText.eq_def]; dsimp only
  by_cases q : c = 92
  · rw [if_pos q, if_pos q, back.eq_def]
    cases o : octal l with
    | some p => rfl
    | none =>
      cases l with
      | nil => rfl
      | cons d l =>
        by_cases q1 : (txt ".[]()*+?{}|^$\\").contains d = true
        · simp only [metas, q1, if_true, Bool.true_or, Option.bind_some, plain]
        · simp only [metas, q1, if_false, Bool.false_eq_true, Bool.false_or, Bool.false_and]
          cases slash d <;> rfl
  · rw [if_neg q, if_neg q]
    by_cases q1 : c = 91
    · rw [if_pos q1, if_pos q1]
      have e : (if decide (l.head? = some 94) = true then l.tail else l) = if l.head? = some 94 then l.tail else l := by simp
      rw [e]
      cases inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l) <;> rfl
    · rw [if_neg q1, if_neg q1]
theorem inSet_le (n : Nat) : ∀ a sp l sps w r, inSet n a sp l = some (sps, w, r) → ∃ p, l = p ++ r ∧ p ≠ [] := by
  induction n with
  | zero => intro a sp l sps w r h; cases l <;> cases h
  | succ n ih =>
    intro a sp l sps w r h
    cases l with
    | nil => rw [inSet_nil] at h; cases h
    | cons c l =>
      have pre : ∀ (v : Bytes) (a sp l'), (∃ p, l = p ++ l') → before' v (inSet n a sp l') = some (sps, w, r) → ∃ p, c :: l = p ++ r ∧ p ≠ [] := by
        rintro v a sp l' ⟨p, hp⟩ h
        cases o : inSet n a sp l' with
        | none => rw [o] at h; cases h
        | some x =>
          obtain ⟨x1, x2, x3⟩ := x; rw [o] at h; cases h
          obtain ⟨p', h1, _⟩ := ih _ _ _ _ _ _ o
          exact ⟨c :: p ++ p', by rw [hp, h1]; simp, by simp⟩
      rw [inSet_cons] at h
      split at h
      · cases hb : back true l with
        | none => rw [hb] at h; cases h
        | some p =>
          obtain ⟨b, r'⟩ := p; rw [hb, Option.bind_some] at h; dsimp only at h; rw [quotedIn] at h
          have part := back_part hb
          split at h
          · split at h
            · cases h
            · exact pre [] _ _ _ part (by rw [before_nil]; exact h)
          · split at h
            · cases h
            · exact pre _ _ _ _ part h
      · split at h
        · cases l with
          | nil => cases h
          | cons d l => exact pre _ _ _ _ ⟨d :: l.take ((l.takeWhile (· ≠ 93)).length + 1), by rw [List.cons_append, List.take_append_drop]⟩ h
        · split at h
          · cases h; exact ⟨[c], rfl, by simp⟩
          · exact pre _ _ _ _ ⟨[], rfl⟩ h
/-- the text alone -/
def alone (o : Option Bytes) : Option (List UInt8 × Bytes × Bytes) := o.map fun s => ([], s, [])
theorem alone_map (w : Bytes) (o : Option Bytes) : alone (o.map (w ++ ·)) = before' w (alone o) := by cases o <;> rfl
theorem ereAt_eq (n : Nat) : ∀ (N : Nat) (i e t m : UInt64) (h : Buf) (l : Bytes), Str h i e l → 0 ∉ l → l.length < n → l.length < N → e.toNat ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ h.length → h.length < 2 ^ 32 →
    Wrote h t m e (alone (ereText n l)) (ereAt N i e t m h) ∧ ((ereAt N i e t m h).ok = 1 → (ereAt N i e t m h).t.toNat + 8 < m.toNat) := by
  induction n with
  | zero => intro N i e t m h l _ _ hn; omega
  | succ n ih =>
    intro N i e t m h l s z hn hN he tm mh hh
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    have no : ∀ {k : UInt64} {P : Prop}, k ≠ 1 → k = 1 → P := fun a b => absurd b a
    rw [ereAt]
    by_cases room : 8 < m - t
    rotate_left
    · rw [if_pos (by simpa using room)]; exact ⟨Wrote.full tm, fun z => absurd (show (3 : UInt64) = 1 from z) (by decide)⟩
    rw [if_neg (by simpa using room)]
    rw [lt64, sub_nat _ _ tm] at room; simp only [UInt64.reduceToNat] at room
    cases l with
    | nil =>
      rw [if_pos (by simp [s.nil.2])]
      exact ⟨⟨.inr (.inl rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, tm⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨[], [], [], rfl, Str.empty (by show t.toNat ≤ h.length; omega), s, show (0 : UInt64) = mask false false false by decide⟩⟩, fun _ => by dsimp only; omega⟩
    | cons c l =>
      obtain ⟨c1, c2, c3, c4⟩ := s.cons
      rw [if_neg (by simp [c1])]
      have zl : 0 ∉ l := fun q => z (by simp [q])
      simp only [List.length_cons] at hn hN
      dsimp only
      rw [c2, byte_is c 92 (by decide), byte_is c 91 (by decide), show (92 : UInt64).toUInt8 = 92 from rfl, show (91 : UInt64).toUInt8 = 91 from rfl, ereText_cons]
      by_cases q : c = 92
      · rw [if_pos q, if_pos (by simpa using q)]
        have bk := backAt_eq false c3 zl (by rw [UInt64.add_assoc]; rfl)
        rw [if_neg (by decide)] at bk
        cases hb : back false l with
        | none => rw [hb] at bk; rw [show (backAt 0 h i e).k = 256 from bk]; rw [if_pos (by decide)]; exact ⟨Wrote.halt tm rfl, fun z => absurd (show (0 : UInt64) = 1 from z) (by decide)⟩
        | some p =>
          obtain ⟨b, r⟩ := p
          rw [hb] at bk; obtain ⟨b1, b2⟩ := bk
          have rl := back_le hb
          have zr : 0 ∉ r := by obtain ⟨p, hp⟩ := back_part hb; intro z; exact zl (by rw [hp]; simp [z])
          generalize backAt 0 h i e = o at b1 b2 ⊢
          have b256 : (b.toUInt64 == 256) = false := by rw [beq_eq_false_iff_ne]; intro z; have := congrArg UInt64.toNat z; have := UInt8.toNat_lt b; simp at *; omega
          rw [b1, b256, if_neg (by decide), Option.bind_some, alone_map]
          obtain ⟨w1, w2⟩ := plainTo_eq b (h := h) (t := t) (by omega) hh
          have lt2 : (plain b).length ≤ 2 := by rw [plain]; split; exact Nat.le_refl _; simp
          have w3 := w1.1
          have r := ih N o.to e (plainTo b.toUInt64 t h).t m _ r (w2.str b2 (.inl he)) zr (by omega) (by omega) (by omega) (by omega) (by rw [w2.1]; exact mh) (by rw [w2.1]; exact hh)
          exact ⟨Wrote.before w1 w2 (by omega) r.1, r.2⟩
      rw [if_neg q, if_neg (show ¬ decide (c = 92) = true by simpa using q)]
      by_cases q1 : c = 91
      · rw [if_pos q1, if_pos (show decide (c = 91) = true by simpa using q1)]
        have p := setR_eq c3 zl he tm mh hh
        have part : ∀ sps w r, wholeSet (l.head? = some 94) (inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l)) = some (sps, w, r) → r.length ≤ l.length ∧ 0 ∉ r := by
          intro sps w r h
          cases o : inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l) with
          | none => rw [o] at h; cases h
          | some x =>
            obtain ⟨x1, x2, x3⟩ := x; rw [o] at h; simp only [wholeSet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            obtain ⟨p0, h1, _⟩ := inSet_le _ _ _ _ _ _ _ o
            have : ∃ p, l = p ++ x3 := by
              split at h1
              · cases l with
                | nil => simp at h1; exact ⟨[], by simp [h1]⟩
                | cons d l => exact ⟨d :: p0, by simpa using h1⟩
              · exact ⟨p0, h1⟩
            obtain ⟨p, hp⟩ := this
            exact ⟨by rw [hp]; simp, fun q => zl (by rw [hp]; simp [q])⟩
        generalize wholeSet (l.head? = some 94) (inSet (l.length + 1) 0 [] (if l.head? = some 94 then l.tail else l)) = o at p part ⊢
        generalize setR (i + 1) e t m h = r at p ⊢
        by_cases ok : r.ok = 1
        rotate_left
        · rw [if_pos (by simpa using ok)]
          exact ⟨⟨p.small, p.keep, p.up, fun z => by rw [p.refused z]; rfl, fun z => absurd z ok⟩, no ok⟩
        rw [if_neg (by simpa using ok)]
        obtain ⟨sps, w, r', o1, o2, o3, _⟩ := p.fine ok
        obtain ⟨l1, l2⟩ := part _ _ _ o1
        have up := p.up; have k := p.keep.1
        rw [o1, Option.bind_some, alone_map]
        have r2 := ih N r.i e r.t m r.h r' o3 l2 (by omega) (by omega) (by omega) up.2 (by omega) (by omega)
        exact ⟨Wrote.before2 o2 p.keep r2.1, r2.2⟩
      · rw [if_neg q1, if_neg (show ¬ decide (c = 91) = true by simpa using q1)]
        obtain ⟨w1, w2⟩ := put_one c (h := h) (t := t) (by omega) hh
        have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
        have r := ih N (i + 1) e (t + 1) m _ l (w2.str c3 (.inl he)) zl (by omega) (by omega) (by omega) (by omega) (by rw [bset_len]; exact mh) (by rw [bset_len]; exact hh)
        rw [show (ereText n l).map (c :: ·) = (ereText n l).map ([c] ++ ·) from rfl, alone_map]
        exact ⟨Wrote.before w1 w2 (by dsimp only; omega) r.1, r.2⟩
