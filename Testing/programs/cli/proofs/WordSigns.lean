-- uses: WordRead
/-! ### Signs -/
/-- the sign that the specification finds; `none` for one that it refuses -/
def specSign (l : Bytes) : Option String := match signs.find? (fun s => (txt s).isPrefixOf l) with
  | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else some s
  | none => none
def SignOk (g : Option String) (k len : UInt64) : Prop := match g with
  | none => k = 0 ∨ k = 2
  | some s => k = 2 ∨ (s, k) ∈ signCodes ∧ len.toNat = (txt s).length
instance (g k n) : Decidable (SignOk g k n) := by unfold SignOk; split <;> infer_instance
def firsts : List UInt8 := [42, 62, 38, 124, 43, 45, 47, 37, 94, 61, 60, 33, 123, 125, 40, 41, 59, 44, 63, 58, 36, 93, 91, 126]
def seconds : List UInt8 := [42, 62, 38, 124, 43, 61, 45, 126]
theorem signs_table : ∀ c ∈ firsts, ∀ d ∈ 0 :: seconds, SignOk (specSign [c, d]) (signAt c.toUInt64 d.toUInt64 0).k (signAt c.toUInt64 d.toUInt64 0).to := by decide +kernel
theorem prefix_cut (s l t : Bytes) (h : s.length ≤ l.length) : s.isPrefixOf (l ++ t) = s.isPrefixOf l := by
  induction s generalizing l with
  | nil => simp
  | cons c s ih => cases l with
    | nil => simp at h
    | cons d l => simp only [List.cons_append, List.isPrefixOf_cons₂]; rw [ih l (by simpa using h)]
theorem find_congr {l : List String} {f g : String → Bool} (h : ∀ s ∈ l, f s = g s) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.find?_cons, List.find?_cons, h s (by simp), ih fun t ht => h t (by simp [ht])]
theorem signs_shape : ∀ s ∈ signs, s ≠ "**=" → (∃ a ∈ firsts, txt s = [a]) ∨ ∃ a ∈ firsts, ∃ b ∈ seconds, txt s = [a, b] := by decide
theorem signAt_from (c d i : UInt64) : (signAt c d i).k = (signAt c d 0).k ∧ (signAt c d i).to = i + (signAt c d 0).to := by
  have e : signAt c d i = (fun s : Sig => ⟨s.k, i + s.to⟩ : Sig → Sig) (signAt c d 0) := by
    unfold signAt; simp only [apply_ite (fun s : Sig => (⟨s.k, i + s.to⟩ : Sig)), UInt64.zero_add, UInt64.add_zero]
  rw [e]; exact ⟨rfl, rfl⟩
theorem signAt_none (c : UInt8) (d : UInt64) (h : c ∉ firsts) : (signAt c.toUInt64 d 0).k = 0 := by
  have e : ∀ a ∈ firsts, (c.toUInt64 == a.toUInt64) = false := by
    intro a ha; rw [beq_eq_false_iff_ne, ne_eq, u64_eq]; intro q; exact h (q ▸ ha)
  have e42 : (c.toUInt64 == 42) = false := e 42 (by decide)
  have e62 : (c.toUInt64 == 62) = false := e 62 (by decide)
  have e38 : (c.toUInt64 == 38) = false := e 38 (by decide)
  have e124 : (c.toUInt64 == 124) = false := e 124 (by decide)
  have e43 : (c.toUInt64 == 43) = false := e 43 (by decide)
  have e45 : (c.toUInt64 == 45) = false := e 45 (by decide)
  have e47 : (c.toUInt64 == 47) = false := e 47 (by decide)
  have e37 : (c.toUInt64 == 37) = false := e 37 (by decide)
  have e94 : (c.toUInt64 == 94) = false := e 94 (by decide)
  have e61 : (c.toUInt64 == 61) = false := e 61 (by decide)
  have e60 : (c.toUInt64 == 60) = false := e 60 (by decide)
  have e33 : (c.toUInt64 == 33) = false := e 33 (by decide)
  have e123 : (c.toUInt64 == 123) = false := e 123 (by decide)
  have e125 : (c.toUInt64 == 125) = false := e 125 (by decide)
  have e40 : (c.toUInt64 == 40) = false := e 40 (by decide)
  have e41 : (c.toUInt64 == 41) = false := e 41 (by decide)
  have e59 : (c.toUInt64 == 59) = false := e 59 (by decide)
  have e44 : (c.toUInt64 == 44) = false := e 44 (by decide)
  have e63 : (c.toUInt64 == 63) = false := e 63 (by decide)
  have e58 : (c.toUInt64 == 58) = false := e 58 (by decide)
  have e36 : (c.toUInt64 == 36) = false := e 36 (by decide)
  have e93 : (c.toUInt64 == 93) = false := e 93 (by decide)
  have e91 : (c.toUInt64 == 91) = false := e 91 (by decide)
  have e126 : (c.toUInt64 == 126) = false := e 126 (by decide)
  unfold signAt; simp only [*, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false]
theorem signAt_other (c : UInt8) (d : UInt8) (h : d ∉ seconds) : signAt c.toUInt64 d.toUInt64 0 = signAt c.toUInt64 0 0 := by
  have e : ∀ a ∈ seconds, (d.toUInt64 == a.toUInt64) = false := by
    intro a ha; rw [beq_eq_false_iff_ne, ne_eq, u64_eq]; intro q; exact h (q ▸ ha)
  have e42 : (d.toUInt64 == 42) = false := e 42 (by decide)
  have e62 : (d.toUInt64 == 62) = false := e 62 (by decide)
  have e38 : (d.toUInt64 == 38) = false := e 38 (by decide)
  have e124 : (d.toUInt64 == 124) = false := e 124 (by decide)
  have e43 : (d.toUInt64 == 43) = false := e 43 (by decide)
  have e61 : (d.toUInt64 == 61) = false := e 61 (by decide)
  have e45 : (d.toUInt64 == 45) = false := e 45 (by decide)
  have e126 : (d.toUInt64 == 126) = false := e 126 (by decide)
  unfold signAt; simp only [*, show ((0 : UInt64) == 42) = false from rfl, show ((0 : UInt64) == 62) = false from rfl, show ((0 : UInt64) == 38) = false from rfl, show ((0 : UInt64) == 124) = false from rfl, show ((0 : UInt64) == 43) = false from rfl, show ((0 : UInt64) == 61) = false from rfl, show ((0 : UInt64) == 45) = false from rfl, show ((0 : UInt64) == 126) = false from rfl]
theorem specSign_congr {l l' : Bytes} (h : ∀ s ∈ signs, (txt s).isPrefixOf l = (txt s).isPrefixOf l') : specSign l = specSign l' := by rw [specSign, specSign, find_congr h]
theorem signAt_eq (c : UInt8) (t : Bytes) (i : UInt64) : SignOk (specSign (c :: t)) (signAt c.toUInt64 (t.headD 0).toUInt64 i).k ((signAt c.toUInt64 (t.headD 0).toUInt64 0).to) ∧
    (signAt c.toUInt64 (t.headD 0).toUInt64 i).to = i + (signAt c.toUInt64 (t.headD 0).toUInt64 0).to := by
  refine ⟨?_, (signAt_from _ _ _).2⟩
  rw [(signAt_from _ _ _).1]
  by_cases hc : c ∈ firsts
  · by_cases star : c = 42 ∧ t.headD 0 = 42
    · obtain ⟨rfl, h2⟩ := star
      obtain ⟨t, rfl⟩ : ∃ t', t = 42 :: t' := by cases t with | nil => exact absurd h2 (by decide) | cons d t => exact ⟨t, by rw [show d = 42 from h2]⟩
      have : specSign (42 :: 42 :: t) = none := by
        have e : ∀ x : Bool, (match (if x then some "**=" else some "**") with | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else some s | none => none) = (none : Option String) := by decide
        have : signs.find? (fun s => (txt s).isPrefixOf (42 :: 42 :: t)) = if (txt "**=").isPrefixOf (42 :: 42 :: t) then some "**=" else some "**" := by
          rw [signs, List.find?_cons]
          cases (txt "**=").isPrefixOf (42 :: 42 :: t)
          · have : ∀ s : String, ((txt s).length ≤ 2) → (txt s).isPrefixOf (42 :: 42 :: t) = (txt s).isPrefixOf [42, 42] := fun s h => prefix_cut (txt s) [42, 42] t h
            simp only [List.find?_cons]
            repeat (rw [this _ (by decide)])
            rfl
          · rfl
        rw [specSign, this]; exact e _
      rw [this]; exact .inl (by rw [show (42 :: t).headD 0 = 42 from rfl]; decide)
    · -- the third byte does not matter, nor a second one that is in no sign
      have go : ∀ d : UInt8, ¬ (c = 42 ∧ d = 42) → ∀ t, (∀ s ∈ signs, (txt s).isPrefixOf (c :: t) = (txt s).isPrefixOf [c, d]) → SignOk (specSign (c :: t)) (signAt c.toUInt64 d.toUInt64 0).k (signAt c.toUInt64 d.toUInt64 0).to := by
        intro d hd t ht
        rw [specSign_congr ht]
        by_cases q : d ∈ seconds
        · exact signs_table c hc d (by simp [q])
        · rw [signAt_other c d q]
          rw [specSign_congr (l' := [c, 0])]
          · exact signs_table c hc 0 (by simp)
          · intro s hs
            by_cases s3 : s = "**="
            · subst s3; simp [show txt "**=" = [42, 42, 61] from rfl, List.isPrefixOf]
            · rcases signs_shape s hs s3 with ⟨a, _, e⟩ | ⟨a, _, b, hb, e⟩
              · rw [e]; rfl
              · rw [e]
                have n1 : (b == d) = false := by rw [beq_eq_false_iff_ne]; intro r; exact q (r ▸ hb)
                have n2 : (b == 0) = false := (by decide : ∀ b ∈ seconds, (b == 0) = false) b hb
                simp [List.isPrefixOf, n1, n2]
      cases t with
      | nil =>
        refine go 0 (by simp) [] fun s hs => ?_
        by_cases s3 : s = "**="
        · subst s3; simp [show txt "**=" = [42, 42, 61] from rfl, List.isPrefixOf]
        · rcases signs_shape s hs s3 with ⟨a, _, e⟩ | ⟨a, _, b, hb, e⟩
          · rw [e]; rfl
          · rw [e]; have n2 : (b == 0) = false := (by decide : ∀ b ∈ seconds, (b == 0) = false) b hb
            simp [List.isPrefixOf, n2]
      | cons d t =>
        refine go d (by simpa using star) (d :: t) fun s hs => ?_
        by_cases s3 : s = "**="
        · subst s3; simp only [show txt "**=" = [42, 42, 61] from rfl, List.isPrefixOf]
          have : ¬ (42 = c ∧ 42 = d) := fun ⟨a, b⟩ => star ⟨a.symm, b.symm⟩
          by_cases q : 42 = c
          · have : (42 == d) = false := by rw [beq_eq_false_iff_ne]; exact fun r => this ⟨q, r⟩
            simp [this]
          · simp [q]
        · have : (txt s).length ≤ 2 := by rcases signs_shape s hs s3 with ⟨a, _, e⟩ | ⟨a, _, b, _, e⟩ <;> simp [e]
          exact prefix_cut _ [c, d] t this
  · rw [signAt_none c _ hc]
    have : specSign (c :: t) = none := by
      rw [specSign, List.find?_eq_none.2]
      intro s hs
      have hf : ∃ a ∈ firsts, ∃ r, txt s = a :: r := by
        by_cases s3 : s = "**="
        · subst s3; exact ⟨42, by decide, [42, 61], rfl⟩
        · rcases signs_shape s hs s3 with ⟨a, ha, e⟩ | ⟨a, ha, b, _, e⟩
          · exact ⟨a, ha, [], e⟩
          · exact ⟨a, ha, [b], e⟩
      obtain ⟨a, ha, r, e⟩ := hf
      have : (a == c) = false := by rw [beq_eq_false_iff_ne]; intro r; exact hc (r ▸ ha)
      rw [e]; simp [List.isPrefixOf, this]
    rw [this]; exact .inl rfl
