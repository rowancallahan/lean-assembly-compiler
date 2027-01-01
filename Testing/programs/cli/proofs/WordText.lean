-- uses: WordSigns
/-! ### Texts between quotes -/
theorem isOct_eq (c : UInt8) : (isOct c.toUInt64 == 1) = isOctal c := by
  rw [isOct, isOctal, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, show (55 : UInt64) = (55 : UInt8).toUInt64 from rfl]; simp only [le8]; cases h : (decide (48 ≤ c) && decide (c ≤ 55)) <;> simp
theorem oct_val {c : UInt8} (h : isOctal c = true) : (c.toUInt64 - 48).toNat = c.toNat - 48 ∧ c.toNat - 48 < 8 := by
  rw [isOctal, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at h
  have h1 : 48 ≤ c.toNat := h.1; have h2 : c.toNat ≤ 55 := h.2
  exact ⟨by rw [sub_nat _ _ (by simpa using h1)]; simp, by omega⟩
/-- `octAt` finds what `octal` finds; if it is no byte, `k` is 0 or too large -/
theorem octAt_eq {h i e l} (s : Str h i e l) : match octal l with
    | some (b, r) => (octAt h i e).k = b.toUInt64 ∧ (octAt h i e).k ≠ 0 ∧ (octAt h i e).k < 256 ∧ Str h (octAt h i e).to e r
    | none => (octAt h i e).k = 0 ∨ ¬ (octAt h i e).k < 256 := by
  -- the number n in the digits d, with r behind them
  have fin : ∀ (n : Nat) (k to : UInt64) (d r : Bytes), octAt h i e = ⟨k, to⟩ → k.toNat = n → d ≠ [] → l = d ++ r → (l.take 3).takeWhile isOctal = d → d.foldl (fun n c => n * 8 + (c.toNat - 48)) 0 = n → Str h to e r →
      match octal l with
      | some (b, r) => (octAt h i e).k = b.toUInt64 ∧ (octAt h i e).k ≠ 0 ∧ (octAt h i e).k < 256 ∧ Str h (octAt h i e).to e r
      | none => (octAt h i e).k = 0 ∨ ¬ (octAt h i e).k < 256 := by
    intro n k to d r ho hk hd hl ht hv st
    rw [ho, octal, ht]; simp only [hv]
    have lk : (k < 256) = (n < 256) := by rw [lt64, hk]; rfl
    have k0 : (k = 0) = (n = 0) := by rw [← UInt64.toNat_inj, hk]; rfl
    by_cases q : n = 0 ∨ 255 < n
    · rw [if_pos (.inr q)]; simp only [lk, k0]; omega
    · rw [if_neg (by simp only [hd, false_or]; exact q)]; simp only [lk, k0, ne_eq]
      refine ⟨UInt64.toNat_inj.1 (by rw [hk]; simp; omega), by omega, by omega, ?_⟩
      rw [hl]; simpa using st
  have no : ∀ l : Bytes, (∀ c t, l = c :: t → isOctal c = false) → octal l = none := by
    intro l hl; rw [octal]; cases l with
    | nil => rfl
    | cons c t => simp [hl c t rfl]
  -- one more digit?
  have dig : ∀ {j l}, Str h j e l → (decide (j < e) && isOct (bget h j) == 1) = match l with | c :: _ => isOctal c | [] => false := by
    intro j l s; cases l with
    | nil => simp [s.nil.2]
    | cons c l => obtain ⟨c1, c2, _⟩ := s.cons; rw [c2, isOct_eq]; simp [c1]
  have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
  cases l with
  | nil => rw [no [] (by simp)]; left; rw [octAt, dig s]; rfl
  | cons a l =>
    have d1 := dig s
    cases qa : isOctal a with
    | false => rw [no _ (by intro c t h; cases h; exact qa)]; left; rw [octAt, d1]; simp [qa]
    | true =>
      obtain ⟨a1, a2, a3, _⟩ := s.cons
      have va := oct_val qa
      cases l with
      | nil =>
        have d2 := dig a3
        refine fin (a.toNat - 48) (a.toUInt64 - 48) (i + 1) [a] [] ?_ va.1 (by simp) rfl (by simp [qa]) (by simp) a3
        rw [octAt, d1, d2, a2]; simp [qa]
      | cons b l =>
        have d2 := dig a3
        cases qb : isOctal b with
        | false =>
          refine fin (a.toNat - 48) (a.toUInt64 - 48) (i + 1) [a] (b :: l) ?_ va.1 (by simp) rfl (by simp [qa, qb]) (by simp) a3
          rw [octAt, d1, d2, a2]; simp [qa, qb]
        | true =>
          obtain ⟨b1, b2, b3, _⟩ := a3.cons
          rw [e2] at b3
          have vb := oct_val qb
          have vab : ((a.toUInt64 - 48) * 8 + (b.toUInt64 - 48)).toNat = (a.toNat - 48) * 8 + (b.toNat - 48) := by rw [UInt64.toNat_add, UInt64.toNat_mul, va.1, vb.1]; simp only [UInt64.reduceToNat]; omega
          have d3 := dig b3
          cases l with
          | nil =>
            refine fin _ _ (i + 2) [a, b] [] ?_ vab (by simp) rfl (by simp [qa, qb]) (by simp) b3
            rw [octAt, d1, d2, a2, b2, d3]; simp [qa, qb]
          | cons c l =>
            cases qc : isOctal c with
            | false =>
              refine fin _ _ (i + 2) [a, b] (c :: l) ?_ vab (by simp) rfl (by simp [qa, qb, qc]) (by simp) b3
              rw [octAt, d1, d2, a2, b2, d3]; simp [qa, qb, qc]
            | true =>
              obtain ⟨c1, c2, c3, _⟩ := b3.cons
              rw [e3] at c3
              have vc := oct_val qc
              refine fin (((a.toNat - 48) * 8 + (b.toNat - 48)) * 8 + (c.toNat - 48)) (((a.toUInt64 - 48) * 8 + (b.toUInt64 - 48)) * 8 + (c.toUInt64 - 48)) (i + 3) [a, b, c] l ?_ ?_ (by simp) rfl (by simp [qa, qb, qc]) (by simp) c3
              · rw [octAt, d1, d2, a2, b2, d3, c2]; simp [qa, qb, qc]
              · rw [UInt64.toNat_add, UInt64.toNat_mul, vab, vc.1]; simp only [UInt64.reduceToNat]; omega
theorem slashByte_eq (c : UInt8) : match slash c with
    | some b => slashByte c.toUInt64 = b.toUInt64 ∧ b ≠ 0
    | none => slashByte c.toUInt64 = 0 := by
  by_cases h110 : c = 110
  · subst h110; exact ⟨by decide, by decide⟩
  by_cases h116 : c = 116
  · subst h116; exact ⟨by decide, by decide⟩
  by_cases h114 : c = 114
  · subst h114; exact ⟨by decide, by decide⟩
  by_cases h97 : c = 97
  · subst h97; exact ⟨by decide, by decide⟩
  by_cases h98 : c = 98
  · subst h98; exact ⟨by decide, by decide⟩
  by_cases h102 : c = 102
  · subst h102; exact ⟨by decide, by decide⟩
  by_cases h118 : c = 118
  · subst h118; exact ⟨by decide, by decide⟩
  by_cases h92 : c = 92
  · subst h92; exact ⟨by decide, by decide⟩
  by_cases h34 : c = 34
  · subst h34; exact ⟨by decide, by decide⟩
  by_cases h47 : c = 47
  · subst h47; exact ⟨by decide, by decide⟩
  have e : ∀ (d : UInt64), d.toNat < 256 → c ≠ d.toUInt8 → (c.toUInt64 == d) = false := fun d h q => by rw [byte_is c d h]; simp [q]
  rw [slashByte, slash]; simp only [h110, e 110 (by decide) h110, h116, e 116 (by decide) h116, h114, e 114 (by decide) h114, h97, e 97 (by decide) h97, h98, e 98 (by decide) h98, h102, e 102 (by decide) h102, h118, e 118 (by decide) h118, h92, e 92 (by decide) h92, h34, e 34 (by decide) h34, h47, e 47 (by decide) h47, Bool.or_self, or_self, Bool.false_eq_true, if_false]
theorem quoted_cons (q : Bool) (n : Nat) (c : UInt8) (l : Bytes) : quoted q (n + 1) (c :: l) =
    if q && c == 34 then some ([], l) else if q && c == 10 then none else
    if c = 92 then (match octal l with
      | some (b, l) => (quoted q n l).map fun r => (b :: r.1, r.2)
      | none => match l with
        | [] => none
        | d :: l => match slash d with
          | none => none
          | some b => (quoted q n l).map fun r => (b :: r.1, r.2)) else
    (quoted q n l).map fun r => (c :: r.1, r.2) := by rfl
/-- what `unquote` leaves behind: 0 the specification refuses it too, 1 the text is there, 3 no room -/
structure Quoted (h : Buf) (t e : UInt64) (o : Option (Bytes × Bytes)) (l : Bytes) (r : Cut3) : Prop where
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  keep : Keep h r.h t.toNat r.t.toNat
  up : t.toNat ≤ r.t.toNat ∧ r.t.toNat ≤ h.length
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ s w, o = some (s, w) ∧ Str r.h t r.t s ∧ Str r.h r.i e w ∧ ∃ p, l = p ++ w
theorem unquote_eq (q : Bool) (n : Nat) : ∀ (i e t : UInt64) (h : Buf) (l : Bytes), Str h i e l → e.toNat ≤ t.toNat → t.toNat ≤ h.length → h.length < 2 ^ 32 → Quoted h t e (quoted q n l) l (unquote n (if q then 1 else 0) i e t h) := by
  induction n with
  | zero => intro i e t h l s he ht hh; exact ⟨.inl rfl, Keep.refl _ _ _, ⟨Nat.le_refl _, ht⟩, fun _ => rfl, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
  | succ n ih =>
    intro i e t h l s he ht hh
    have halt : ∀ (o : Option (Bytes × Bytes)) (j : UInt64), o = none → Quoted h t e o l ⟨h, t, j, 0⟩ := fun o j ho => ⟨.inl rfl, Keep.refl _ _ _, ⟨Nat.le_refl _, ht⟩, fun _ => ho, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
    rw [unquote]
    cases l with
    | nil =>
      rw [if_pos (by simp [s.nil.2])]
      cases q
      · exact ⟨.inr (.inl rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, ht⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨[], [], rfl, Str.empty ht, s, [], rfl⟩⟩
      · exact halt _ _ rfl
    | cons c l =>
      obtain ⟨c1, c2, c3, c4⟩ := s.cons
      rw [if_neg (by simp [c1])]
      have sz := size_at h (by omega)
      by_cases full : bsize h ≤ t
      · rw [if_pos full]; exact ⟨.inr (.inr rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, ht⟩, fun r => absurd (show (3 : UInt64) = 0 from r) (by decide), fun r => absurd (show (3 : UInt64) = 1 from r) (by decide)⟩
      rw [if_neg full, c2]; rw [UInt64.le_iff_toNat_le, sz] at full
      have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
      -- one byte, then the rest
      have one : ∀ (b : UInt8) (j : UInt64) (l' p : Bytes), Str h j e l' → c :: l = p ++ l' → Quoted h t e ((quoted q n l').map fun r => (b :: r.1, r.2)) (c :: l) (unquote n (if q then 1 else 0) j e (t + 1) (bset h t b.toUInt64)) := by
        intro b j l' p sj hp
        have k0 := bset_keep h t b.toUInt64
        have r := ih j e (t + 1) (bset h t b.toUInt64) l' (k0.str sj (.inl he)) (by omega) (by rw [bset_len]; omega) (by rw [bset_len]; exact hh)
        generalize unquote n (if q then 1 else 0) j e (t + 1) (bset h t b.toUInt64) = r' at r ⊢
        have up := r.up; have ke := r.keep; rw [t1] at up ke; rw [bset_len] at up
        refine ⟨r.small, k0.then ke (by omega) (by omega), ⟨by omega, up.2⟩, fun z => by rw [r.refused z]; rfl, fun z => ?_⟩
        obtain ⟨w, x, h1, h2, h3, p', h4⟩ := r.fine z
        refine ⟨b :: w, x, by rw [h1]; rfl, ?_, h3, p ++ p', by rw [hp, h4]; simp⟩
        refine (Str.one b (by rw [ke.1, bset_len]; omega) (by rw [ke.1, bset_len]; exact hh) ?_).join h2
        rw [ke.get t (.inl (by omega))]; exact bset_get _ _ _ (by omega)
      simp only
      rw [byte_is c 34 (by decide), byte_is c 10 (by decide), byte_is c 92 (by decide), show (34 : UInt64).toUInt8 = 34 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl, show (92 : UInt64).toUInt8 = 92 from rfl, quoted_cons]
      have eq1 (d : UInt8) : (c == d) = decide (c = d) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      have qq : ((if q then 1 else 0 : UInt64) == 1) = q := by cases q <;> rfl
      rw [eq1, eq1, qq]
      by_cases a1 : (q && decide (c = 34)) = true
      · rw [if_pos a1, if_pos a1]
        exact ⟨.inr (.inl rfl), Keep.refl _ _ _, ⟨Nat.le_refl _, ht⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨[], l, rfl, Str.empty ht, c3, [c], rfl⟩⟩
      rw [if_neg a1, if_neg a1]
      by_cases a2 : (q && decide (c = 10)) = true
      · rw [if_pos a2, if_pos a2]; exact halt _ _ rfl
      rw [if_neg a2, if_neg a2]
      by_cases a3 : c = 92
      · rw [if_pos a3, if_pos (by simpa using a3)]
        have oc := octAt_eq c3
        generalize octAt h (i + 1) e = o at oc ⊢
        cases ho : octal l with
        | some p =>
          obtain ⟨b, r⟩ := p
          rw [ho] at oc; obtain ⟨o1, o2, o3, o4⟩ := oc
          rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨by simpa using o2, by simpa using o3⟩), o1]
          obtain ⟨p, hp⟩ : ∃ p, l = p ++ r := by
            rw [octal] at ho; split at ho
            · cases ho
            · cases ho; exact ⟨_, (List.take_append_drop _ l).symm⟩
          exact one b o.to r (c :: p) o4 (by rw [hp]; rfl)
        | none =>
          rw [ho] at oc
          rw [if_neg (by rw [Bool.and_eq_true]; rintro ⟨z1, z2⟩; rcases oc with z | z; exact absurd z (by simpa using z1); exact z (by simpa using z2))]
          cases l with
          | nil => rw [if_pos (by simp [c3.nil.2])]; exact halt _ _ rfl
          | cons d l =>
            obtain ⟨d1, d2, d3, _⟩ := c3.cons
            rw [if_neg (by simp [d1]), d2]
            have sl := slashByte_eq d
            cases hs : slash d with
            | none => rw [hs] at sl; rw [show slashByte d.toUInt64 = 0 from sl]; simp only [hs]; exact halt _ _ rfl
            | some b =>
              rw [hs] at sl; obtain ⟨s1, s2⟩ := sl
              rw [s1]; simp only [hs]
              rw [if_neg (by rw [beq_iff_eq]; intro z; exact s2 ((u64_eq b 0).1 z))]
              exact one b (i + 2) l [c, d] (by rw [show i + 2 = i + 1 + 1 by rw [UInt64.add_assoc]; rfl]; exact d3) rfl
      · rw [if_neg a3, if_neg (by simpa using a3)]
        exact one c (i + 1) l [c] c3 rfl
