-- uses: Args
/-! ## Options, as POSIX utilities read them (getopt)
`options F W cs as`: `cs` is what is left of the argument that is being read, `as` are the arguments after it; `F` are the letters without a value, `W` those with one.
The result: the options with their values, and the operands. `none`: a letter that is in neither list, or a value is missing. -/
def add (o : UInt8 × List UInt8) : Option (List (UInt8 × List UInt8) × List (List UInt8)) → Option (List (UInt8 × List UInt8) × List (List UInt8))
  | none => none
  | some (l, ops) => some (o :: l, ops)
def options (F W : List UInt8) : List UInt8 → List (List UInt8) → Option (List (UInt8 × List UInt8) × List (List UInt8))
  | c :: cs, as =>
    if c ∈ F then add (c, []) (options F W cs as)
    else if c ∈ W then
      (if cs ≠ [] then add (c, cs) (options F W [] as) else match as with
        | [] => none
        | a :: as => add (c, a) (options F W [] as))
    else none
  | [], [] => some ([], [])
  | [], [45, 45] :: as => some ([], as)
  | [], (45 :: c :: cs) :: as => options F W (c :: cs) as
  | [], a :: as => some ([], a :: as)
termination_by cs as => cs.length + (as.map (fun a => a.length + 1)).sum
decreasing_by all_goals simp <;> omega
/-- the value of the option `c`: the last one counts -/
def valueOf (c : UInt8) : List (UInt8 × List UInt8) → Option (List UInt8)
  | [] => none
  | (b, a) :: l => match valueOf c l with
    | some a => some a
    | none => if b = c then some a else none

/-! The proof of lib/Opts.lean. -/
theorem options_cons (F W : List UInt8) (c : UInt8) (cs : List UInt8) (as : List (List UInt8)) : options F W (c :: cs) as =
    if c ∈ F then add (c, []) (options F W cs as) else if c ∈ W then
      (if cs ≠ [] then add (c, cs) (options F W [] as) else match as with | [] => none | a :: as => add (c, a) (options F W [] as)) else none := by
  cases as <;> rw [options.eq_def]
/-- the packed letters `s` are the list `L` -/
def Packed (s : UInt64) (L : List UInt8) : Prop := ∀ b : UInt8, b ≠ 0 → (inSet 8 s b.toUInt64 = 1 ↔ b ∈ L)
theorem packed (s : UInt64) (L : List UInt8) (h : ∀ k : Fin 256, UInt8.ofFin k ≠ 0 → (inSet 8 s (UInt8.ofFin k).toUInt64 = 1 ↔ UInt8.ofFin k ∈ L)) : Packed s L := fun b => h b.toFin
/-- the answer `p` of `getOpt` for the letter `q` is right; `r` was its value before -/
def Right (x : List UInt8) (e : UInt64) (F : List UInt8) (q : UInt8) (r : UInt64) (p : Opt) : Option (List (UInt8 × List UInt8) × List (List UInt8)) → Prop
  | none => p.ops = 0
  | some (l, ops) => p.ops ≠ 0 ∧ Seg x p.ops e (words ops) ∧ (∀ a ∈ ops, 0 ∉ a) ∧ match valueOf q l with
    | none => p.val = r
    | some a => p.val ≠ 0 ∧ 0 ∉ a ∧ (q ∉ F → ∃ j, Seg x p.val j a ∧ rd x j = 0)
theorem right_add {x e F q r r' p c a o} (h : Right x e F q r' p o) (h1 : c ≠ q → r' = r) (h2 : c = q → r' ≠ 0 ∧ 0 ∉ a ∧ (q ∉ F → ∃ j, Seg x r' j a ∧ rd x j = 0)) : Right x e F q r p (add (c, a) o) := by
  rcases o with _ | ⟨l, ops⟩
  · exact h
  · obtain ⟨h3, h4, h5, h6⟩ := h
    refine ⟨h3, h4, h5, ?_⟩
    simp only [valueOf]
    cases hv : valueOf q l with
    | some b => simpa [hv] using h6
    | none =>
      simp only [hv] at h6
      by_cases hc : c = q
      · simp only [if_pos hc, h6]; exact h2 hc
      · simp only [if_neg hc, h6]; exact h1 hc
theorem ne_zero_of_seg {x i e l} (h : Seg x i e l) (hi : 0 < i.toNat) : i ≠ 0 := fun q => by subst q; simp at hi
theorem getOpt_right {x e f w F W} (hF : Packed f F) (hW : Packed w W) (q : UInt8) (n : Nat) : ∀ (i s r : UInt64) (cs : List UInt8) (as : List (List UInt8)), 0 < i.toNat → 0 ∉ cs → (∀ a ∈ as, 0 ∉ a) →
    (s = 1 ∧ Seg x i e (cs ++ 0 :: words as) ∨ s = 0 ∧ cs = [] ∧ Seg x i e (words as)) → e.toNat - i.toNat < n → Right x e F q r (getOpt n x i e f w q.toUInt64 s r) (options F W cs as) := by
  induction n with
  | zero => intro i s r cs as _ _ _ _ h; omega
  | succ n ih =>
    intro i s r cs as hi hcs has h hn
    rw [getOpt]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rw [if_neg (by decide)]
      have hle := h.le
      cases cs with
      | nil =>
        obtain ⟨h1, h2, h3, h4⟩ := h.cons
        rw [if_pos (by simp [h2])]
        exact ih _ 0 r [] as (by omega) (by simp) has (.inr ⟨rfl, rfl, h3⟩) (by simp at hle; omega)
      | cons c cs =>
        obtain ⟨h1, h2, h3, h4⟩ := h.cons
        simp only [List.mem_cons, not_or] at hcs
        have hc : c ≠ 0 := Ne.symm hcs.1
        rw [h2, if_neg (by simp [zero8, hc]), options_cons]
        simp only [List.length_cons, List.cons_append, List.length_append] at hle
        by_cases hf : c ∈ F
        · rw [if_pos (by simpa using (hF c hc).2 hf), if_pos hf]
          refine right_add (ih _ 1 _ cs as (by omega) hcs.2 has (.inl ⟨rfl, h3⟩) (by omega)) (fun q => by simp [u8c, q]) (fun q => ?_)
          subst q; simp only [beq_self_eq_true, if_true]
          exact ⟨ne_zero_of_seg h hi, by simp, fun q => absurd hf q⟩
        · rw [if_neg (by simpa using fun q => hf ((hF c hc).1 q)), if_neg hf]
          by_cases hw : c ∈ W
          · rw [if_pos (by simpa using (hW c hc).2 hw), if_pos hw]
            -- the value `a` starts at p
            have value : ∀ (p : UInt64) (a : List UInt8) (as : List (List UInt8)), 0 < p.toNat → i.toNat < p.toNat → 0 ∉ a → (∀ a ∈ as, 0 ∉ a) → Seg x p e (words (a :: as)) →
                Right x e F q r (if p < e then getOpt n x (argEnd (len' x) x p + 1) e f w q.toUInt64 0 (if c.toUInt64 == q.toUInt64 then p else r) else { ops := 0, val := r }) (add (c, a) (options F W [] as)) := by
              intro p a as hp hip ha has h
              obtain ⟨g1, g2, g3, g4⟩ := arg_step h ha
              have l1 := g1.le; have l2 := g3.le; have l3 := h.le
              have e1 := suc x (argEnd (len' x) x p) (by rw [lt64] at g4; simp [words] at l3; omega) (by omega)
              rw [if_pos g4]
              refine right_add (ih _ 0 _ [] as (by omega) (by simp) has (.inr ⟨rfl, rfl, g3⟩) (by omega)) (fun q => by simp [u8c, q]) (fun q => ?_)
              subst q; simp only [beq_self_eq_true, if_true]
              exact ⟨ne_zero_of_seg g1 hp, ha, fun _ => ⟨_, g1, g2⟩⟩
            cases cs with
            | nil =>
              obtain ⟨g1, g2, g3, g4⟩ := h3.cons
              have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
              rw [e2] at g3 g4
              rw [show (if rd x (i + 1) == 0 then i + 2 else i + 1) = i + 2 by rw [g2]; rfl]
              simp only [ne_eq, not_true_eq_false, if_false]
              cases as with
              | nil => simp only [if_neg (Seg.nil g3)]; rfl
              | cons a as => exact value _ a as (by omega) (by omega) (has a (by simp)) (fun b hb => has b (by simp [hb])) g3
            | cons d cs =>
              obtain ⟨g1, g2, g3, g4⟩ := h3.cons
              have hd : d ≠ 0 := by simp at hcs; exact Ne.symm hcs.2.1
              rw [show (if rd x (i + 1) == 0 then i + 2 else i + 1) = i + 1 by rw [g2, if_neg (by simp [zero8, hd])], if_pos (show d :: cs ≠ [] by simp)]
              exact value _ (d :: cs) as (by omega) (by omega) hcs.2 has (by simpa [words] using h3)
          · rw [if_neg (by simpa using fun q => hw ((hW c hc).1 q)), if_neg hw]; rfl
    · rw [if_pos (by decide)]
      have stop : ∀ as : List (List UInt8), (∀ a ∈ as, 0 ∉ a) → Seg x i e (words as) → Right x e F q r { ops := i, val := r } (some ([], as)) := fun as has h => ⟨ne_zero_of_seg h hi, h, has, rfl⟩
      cases as with
      | nil => rw [if_neg (by simp [h.nil])]; simp only [options]; exact stop [] has h
      | cons a as =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h (has a (by simp))
        have ha := has a (by simp)
        have h' := h
        have hw : words (a :: as) = a ++ 0 :: words as := by simp [words]
        rw [hw] at h'
        have hle := h'.le
        cases a with
        | nil => rw [if_neg (by simp [h'.cons.2.1])]; simp only [options]; exact stop _ has h
        | cons b a =>
          obtain ⟨k1, k2, k3, k4⟩ := h'.cons
          simp only [List.length_cons, List.cons_append, List.length_append] at hle
          by_cases hb : b = 45
          · subst hb
            cases a with
            | nil => rw [if_neg (by simp [k3.cons.2.1])]; simp only [options]; exact stop _ has h
            | cons c a =>
              obtain ⟨m1, m2, m3, m4⟩ := k3.cons
              have hc : c ≠ 0 := by simp at ha; exact Ne.symm ha.1
              have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
              rw [if_pos (by simp [g4, k2, m2, zero8, hc])]
              have go : ¬ (c = 45 ∧ a = []) → Right x e F q r (getOpt n x (i + 1) e f w q.toUInt64 1 r) (options F W (c :: a) as) := fun _ =>
                ih _ 1 r (c :: a) as (by omega) (by simp at ha ⊢; exact ha) (fun b hb => has b (by simp [hb])) (.inl ⟨rfl, k3⟩) (by omega)
              rw [e2] at m3 m4
              cases a with
              | nil =>
                obtain ⟨n1, n2, n3, n4⟩ := m3.cons
                by_cases hc4 : c = 45
                · subst hc4
                  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
                  rw [if_pos (by simp [m2, n2])]; simp only [options]
                  rw [e3] at n3 n4
                  have n5 : 0 < (i + 3).toNat := by omega
                  exact ⟨ne_zero_of_seg n3 n5, n3, fun b hb => has b (by simp [hb]), rfl⟩
                · rw [if_neg (by rw [m2]; simp [eqn, hc4])]
                  rw [options]; exact go (by simp [hc4]); simp [hc4]
              | cons d a =>
                have hd : d ≠ 0 := by simp at ha; exact Ne.symm ha.2.1
                rw [if_neg (by rw [m3.cons.2.1]; simp [zero8, hd])]
                rw [options]; exact go (by simp); simp
          · rw [if_neg (by rw [k2]; simp [eqn, hb])]
            rw [options]; exact stop _ has h
            all_goals simp [hb]
/-- `getOpt` on the arguments of the block: `L` and `W` are the letters, `q` one of them -/
theorem opt_eq {args files inp f w F W} (h : Fine args files inp) (hF : Packed f F) (hW : Packed w W) (q : UInt8) :
    Right (block args files inp) (argsEnd (block args files inp)) F q 0 (optOf (block args files inp) f w q.toUInt64) (options F W [] args) := by
  have hb := (block_at h).1; have hl := hb.le
  exact getOpt_right hF hW q _ _ _ _ _ _ (by decide) (by simp) h.zero (.inr ⟨rfl, rfl, hb⟩) (by simp [len'] at hl ⊢; omega)
/-- no operands -/
theorem ops_end {x i e as} (h : Seg x i e (words as)) : (i = e) ↔ as = [] := by
  constructor
  · intro q; subst q; have := h.le; cases as with
    | nil => rfl
    | cons a as => simp [words] at this
  · intro q; subst q; exact h.nil_eq
/-- stdin in the block of a tool without files -/
theorem stdin_at {args fs inp} (hf : fs.length = 0) (h : Fine args fs inp) : Seg (block args fs inp) (argsEnd (block args fs inp)) (len (block args fs inp)) inp := by
  have := (block_at h).2.1; rw [List.length_eq_zero_iff.1 hf] at *; exact this
theorem Right.given {x e F q p l ops} (h : Right x e F q 0 p (some (l, ops))) : p.val = 0 ↔ valueOf q l = none := by
  obtain ⟨_, _, _, h⟩ := h; cases hv : valueOf q l <;> simp [hv] at h ⊢
  · exact h
  · exact h.1
theorem Right.value {x e F q p l ops a} (h : Right x e F q 0 p (some (l, ops))) (hv : valueOf q l = some a) (hq : q ∉ F) : p.val ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x p.val j a ∧ rd x j = 0 := by
  obtain ⟨_, _, _, h⟩ := h; simp only [hv] at h; exact ⟨h.1, h.2.1, h.2.2 hq⟩
/-- wrong options, or operands where there may be none: `p.ops` is not the end -/
theorem Right.bad {x i e F q p o l0} (h0 : Seg x i e l0) (hi : 0 < i.toNat) (h : Right x e F q 0 p o) : p.ops = e ↔ ∃ l, o = some (l, []) := by
  rcases o with _ | ⟨l, ops⟩
  · have h : p.ops = 0 := h
    have : e ≠ 0 := fun q => by subst q; have := h0.le; simp at this; omega
    simp [h, Ne.symm this]
  · rw [ops_end h.2.1]; simp
/-- the option `c` was given -/
def has (c : UInt8) (l : List (UInt8 × List UInt8)) : Bool := (valueOf c l).isSome
theorem Right.flag {x e F q p l ops} (h : Right x e F q 0 p (some (l, ops))) : (if p.val == 0 then 0 else 1 : UInt64) = if has q l then 1 else 0 := by
  have := h.given; unfold has; cases hv : valueOf q l <;> simp [hv] at this ⊢ <;> simp [this]
theorem bit (b : Bool) : ((if b then 1 else 0 : UInt64) == 1) = b := by cases b <;> rfl
theorem bit' (b : Bool) : ((if b then 1 else 0 : UInt64) = 1) = (b = true) := by cases b <;> simp
theorem bit0 (b : Bool) : ((if b then 1 else 0 : UInt64) = 0) = (b = false) := by cases b <;> simp
/-- the options are right and there are no operands, or the program stops at once -/
theorem Right.start {x i e F q p o l0} (h0 : Seg x i e l0) (hi : 0 < i.toNat) (h : Right x e F q 0 p o) : (∃ l, o = some (l, []) ∧ p.ops = e) ∨ ((p.ops != e) = true ∧ ∀ l, o ≠ some (l, [])) := by
  have := h.bad h0 hi
  by_cases q : p.ops = e
  · obtain ⟨l, h⟩ := this.1 q; exact .inl ⟨l, h, q⟩
  · exact .inr ⟨by simpa using q, fun l h => q (this.2 ⟨l, h⟩)⟩
theorem wrong {o : Option (List (UInt8 × List UInt8) × List (List UInt8))} {A : List (UInt8 × List UInt8) → UInt8 × List UInt8} {B} (h : ∀ l, o ≠ some (l, [])) :
    (match o with | some (l, []) => A l | _ => B) = B := by
  match o, h with
  | none, _ => rfl
  | some (l, []), h => exact absurd rfl (h l)
  | some (_, _ :: _), _ => rfl
