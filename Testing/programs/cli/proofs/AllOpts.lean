-- uses: OptSpec Cell
/-! The proof of lib/AllOpts.lean: `getAll` finds all options, in their order, each with the place of its value. -/
def Masked (s : UInt64) (L : List UInt8) : Prop := ∀ b : UInt8, (inMask s b.toUInt64 = 1 ↔ b ∈ L)
theorem masked (s : UInt64) (L : List UInt8) (h : ∀ k : Fin 256, (inMask s (UInt8.ofFin k).toUInt64 = 1 ↔ UInt8.ofFin k ∈ L)) : Masked s L := fun b => h b.toFin
/-- the numbers `l` are the letters of the options, and behind each letter the place of its value -/
def Listed (x : List UInt8) (F : List UInt8) : List (UInt8 × List UInt8) → Buf → Prop
  | [], l => l = []
  | (c, a) :: o, l => ∃ p t, l = c.toUInt64 :: p :: t ∧ (c ∉ F → 0 < p.toNat ∧ 0 ∉ a ∧ ∃ j, Seg x p j a ∧ rd x j = 0) ∧ Listed x F o t
/-- the answer `g` of `getAll`, which appends to `b` -/
def AllRight (x : List UInt8) (e : UInt64) (F : List UInt8) (b : Buf) (g : Given) : Option (List (UInt8 × List UInt8) × List (List UInt8)) → Prop
  | none => g.ops = 0
  | some (l, ops) => g.ops ≠ 0 ∧ Seg x g.ops e (words ops) ∧ (∀ a ∈ ops, 0 ∉ a) ∧ ∃ t, g.b = b ++ t ∧ Listed x F l t
theorem all_add {x e F b g c a o p} (h : AllRight x e F (bpush (bpush b c.toUInt64) p) g o) (hp : c ∉ F → 0 < p.toNat ∧ 0 ∉ a ∧ ∃ j, Seg x p j a ∧ rd x j = 0) : AllRight x e F b g (add (c, a) o) := by
  rcases o with _ | ⟨l, ops⟩
  · exact h
  · obtain ⟨h1, h2, h3, t, h4, h5⟩ := h
    exact ⟨h1, h2, h3, c.toUInt64 :: p :: t, by rw [h4]; simp [bpush], p, t, rfl, hp, h5⟩
theorem getAll_eq {x e f w F W} (hF : Masked f F) (hW : Masked w W) (n : Nat) : ∀ (i s : UInt64) (b : Buf) (cs : List UInt8) (as : List (List UInt8)), 0 < i.toNat → 0 ∉ cs → (∀ a ∈ as, 0 ∉ a) →
    (s = 1 ∧ Seg x i e (cs ++ 0 :: words as) ∨ s = 0 ∧ cs = [] ∧ Seg x i e (words as)) → e.toNat - i.toNat < n → AllRight x e F b (getAll n x i e f w s b) (options F W cs as) := by
  induction n with
  | zero => intro i s b cs as _ _ _ _ h; omega
  | succ n ih =>
    intro i s b cs as hi hcs has h hn
    rw [getAll]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rw [if_neg (by decide)]
      have hle := h.le
      cases cs with
      | nil =>
        obtain ⟨h1, h2, h3, h4⟩ := h.cons
        rw [if_pos (by simp [h2])]
        exact ih _ 0 b [] as (by omega) (by simp) has (.inr ⟨rfl, rfl, h3⟩) (by simp at hle; omega)
      | cons c cs =>
        obtain ⟨h1, h2, h3, h4⟩ := h.cons
        simp only [List.mem_cons, not_or] at hcs
        have hc : c ≠ 0 := Ne.symm hcs.1
        rw [h2, if_neg (by simp [zero8, hc]), options_cons]
        simp only [List.length_cons, List.cons_append, List.length_append] at hle
        by_cases hf : c ∈ F
        · rw [if_pos (by simpa using (hF c).2 hf), if_pos hf]
          exact all_add (ih _ 1 _ cs as (by omega) hcs.2 has (.inl ⟨rfl, h3⟩) (by omega)) fun q => absurd hf q
        · rw [if_neg (by simpa using fun q => hf ((hF c).1 q)), if_neg hf]
          by_cases hw : c ∈ W
          · rw [if_pos (by simpa using (hW c).2 hw), if_pos hw]
            have value : ∀ (p : UInt64) (a : List UInt8) (as : List (List UInt8)), 0 < p.toNat → i.toNat < p.toNat → 0 ∉ a → (∀ a ∈ as, 0 ∉ a) → Seg x p e (words (a :: as)) →
                AllRight x e F b (if p < e then getAll n x (argEnd (len' x) x p + 1) e f w 0 (bpush (bpush b c.toUInt64) p) else { b := b, ops := 0 }) (add (c, a) (options F W [] as)) := by
              intro p a as hp hip ha has h
              obtain ⟨g1, g2, g3, g4⟩ := arg_step h ha
              have l1 := g1.le; have l2 := g3.le; have l3 := h.le
              have e1 := suc x (argEnd (len' x) x p) (by rw [lt64] at g4; simp [words] at l3; omega) (by omega)
              rw [if_pos g4]
              exact all_add (ih _ 0 _ [] as (by omega) (by simp) has (.inr ⟨rfl, rfl, g3⟩) (by omega)) fun _ => ⟨hp, ha, _, g1, g2⟩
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
          · rw [if_neg (by simpa using fun q => hw ((hW c).1 q)), if_neg hw]; rfl
    · rw [if_pos (by decide)]
      have stop : ∀ (as : List (List UInt8)) (i : UInt64), 0 < i.toNat → (∀ a ∈ as, 0 ∉ a) → Seg x i e (words as) → AllRight x e F b { b := b, ops := i } (some ([], as)) := fun as i hi has h => ⟨ne_zero_of_seg h hi, h, has, [], by simp, rfl⟩
      cases as with
      | nil => rw [if_neg (by simp [h.nil])]; simp only [options]; exact stop [] _ hi has h
      | cons a as =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h (has a (by simp))
        have ha := has a (by simp)
        have h' := h
        have hw : words (a :: as) = a ++ 0 :: words as := by simp [words]
        rw [hw] at h'
        have hle := h'.le
        cases a with
        | nil => rw [if_neg (by simp [h'.cons.2.1])]; simp only [options]; exact stop _ _ hi has h
        | cons c0 a =>
          obtain ⟨k1, k2, k3, k4⟩ := h'.cons
          simp only [List.length_cons, List.cons_append, List.length_append] at hle
          by_cases hb : c0 = 45
          · subst hb
            cases a with
            | nil => rw [if_neg (by simp [k3.cons.2.1])]; simp only [options]; exact stop _ _ hi has h
            | cons c a =>
              obtain ⟨m1, m2, m3, m4⟩ := k3.cons
              have hc : c ≠ 0 := by simp at ha; exact Ne.symm ha.1
              have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
              rw [if_pos (by simp [g4, k2, m2, zero8, hc])]
              have go : AllRight x e F b (getAll n x (i + 1) e f w 1 b) (options F W (c :: a) as) :=
                ih _ 1 b (c :: a) as (by omega) (by simp at ha ⊢; exact ha) (fun b hb => has b (by simp [hb])) (.inl ⟨rfl, k3⟩) (by omega)
              rw [e2] at m3 m4
              cases a with
              | nil =>
                obtain ⟨n1, n2, n3, n4⟩ := m3.cons
                by_cases hc4 : c = 45
                · subst hc4
                  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
                  rw [if_pos (by simp [m2, n2])]; simp only [options]
                  rw [e3] at n3 n4
                  exact stop _ _ (by omega) (fun b hb => has b (by simp [hb])) n3
                · rw [if_neg (by rw [m2]; simp [eqn, hc4])]
                  rw [options]; exact go; simp [hc4]
              | cons d a =>
                have hd : d ≠ 0 := by simp at ha; exact Ne.symm ha.2.1
                rw [if_neg (by rw [m3.cons.2.1]; simp [zero8, hd])]
                rw [options]; exact go; simp
          · rw [if_neg (by rw [k2]; simp [eqn, hb])]
            rw [options]; exact stop _ _ hi has h
            all_goals simp [hb]
/-- `getAll` on the arguments of the block -/
theorem all_eq {args files inp f w F W} (h : Fine args files inp) (hF : Masked f F) (hW : Masked w W) :
    AllRight (block args files inp) (argsEnd (block args files inp)) F [] (getAll (len' (block args files inp)) (block args files inp) 1 (argsEnd (block args files inp)) f w 0 bnew) (options F W [] args) := by
  have hb := (block_at h).1; have hl := hb.le
  exact getAll_eq hF hW _ _ _ _ _ _ (by decide) (by simp) h.zero (.inr ⟨rfl, rfl, hb⟩) (by simp [len'] at hl ⊢; omega)
theorem listed_len {x F} (l : List (UInt8 × List UInt8)) : ∀ t, Listed x F l t → t.length = 2 * l.length := by
  induction l with
  | nil => intro t h; simp [Listed] at h; simp [h]
  | cons o l ih => obtain ⟨c, a⟩ := o; rintro t ⟨p, t', rfl, _, h⟩; have := ih _ h; simp; omega
theorem has_cons (c d : UInt8) (a l) : has c ((d, a) :: l) = (has c l || d == c) := by
  simp only [has, valueOf]; cases valueOf c l <;> by_cases h : d = c <;> simp [h]
/-- is the letter `c` among the options? -/
theorem flagIn_eq {x F} (c : UInt8) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t : Buf), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n → flagIn n c.toUInt64 k (s ++ t) = if has c l then 1 else 0 := by
  induction l with
  | nil =>
    intro n k s t h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [flagIn, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; rfl
  | cons o l ih =>
    intro n k s t h hk hl hn
    obtain ⟨d, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, _, h'⟩ := h
    rw [flagIn, if_pos (by rw [lt64, size_at _ hl, hk]; simp), bget_at s _ _ rfl hk, has_cons]
    have := ih n (k + 2) (s ++ [d.toUInt64, p]) t' h' (by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hk]) (by simpa using hl) (by simpa using hn)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [this]
    by_cases q : d = c
    · subst q; simp
    · rw [if_neg (by simp [u8c, q])]; simp [q]
/-- there are not more options than bytes in the arguments -/
theorem options_count (F W : List UInt8) (cs : List UInt8) (as : List (List UInt8)) : ∀ l ops, options F W cs as = some (l, ops) → l.length ≤ cs.length + (words as).length := by
  have hadd : ∀ (o : UInt8 × List UInt8) r l ops, add o r = some (l, ops) → ∃ l', r = some (l', ops) ∧ l.length = l'.length + 1 := by
    intro o r l ops h; rcases r with _ | ⟨l', ops'⟩
    · simp [add] at h
    · simp only [add, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨l', by rw [h.2], by rw [← h.1]; rfl⟩
  have hw : ∀ (a : List UInt8) as, (words (a :: as)).length = a.length + 1 + (words as).length := by intro a as; simp [words]; omega
  induction cs, as using options.induct F W with
  | case1 as c cs h ih => intro l ops h'; rw [options_cons, if_pos h] at h'; obtain ⟨l', h1, h2⟩ := hadd _ _ _ _ h'; have := ih _ _ h1; simp; omega
  | case2 as c cs h h1 h2 ih => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_pos h2] at h'; obtain ⟨l', h3, h4⟩ := hadd _ _ _ _ h'; have := ih _ _ h3; simp at this ⊢; omega
  | case3 c cs h h1 h2 => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; simp at h'
  | case4 c cs h h1 h2 a as ih => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; obtain ⟨l', h3, h4⟩ := hadd _ _ _ _ h'; have := ih _ _ h3; rw [hw]; simp at this ⊢; omega
  | case5 as c cs h h1 => intro l ops h'; rw [options_cons, if_neg h, if_neg h1] at h'; simp at h'
  | case6 => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp
  | case7 as => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp
  | case8 c cs as h ih => intro l ops h'; rw [options] at h'; have := ih _ _ h'; rw [hw]; simp at this ⊢; omega; exact h
  | case9 a as h1 h2 => intro l ops h'; rw [options] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp; exact h1; exact h2
/-- an option with a value ends its argument: there are not more of them than arguments -/
theorem values_count (F W : List UInt8) (v : UInt8) (hv : v ∉ F) (cs : List UInt8) (as : List (List UInt8)) : ∀ l ops, options F W cs as = some (l, ops) → (l.filter (·.1 = v)).length ≤ (if cs = [] then 0 else 1) + as.length := by
  have hadd : ∀ (o : UInt8 × List UInt8) r l ops, add o r = some (l, ops) → ∃ l', r = some (l', ops) ∧ l = o :: l' := by
    intro o r l ops h; rcases r with _ | ⟨l', ops'⟩
    · simp [add] at h
    · simp only [add, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨l', by rw [h.2], h.1.symm⟩
  have one : ∀ (o : UInt8 × List UInt8) l, ((o :: l).filter (·.1 = v)).length ≤ (l.filter (·.1 = v)).length + 1 := by intro o l; rw [List.filter_cons]; split <;> simp
  induction cs, as using options.induct F W with
  | case1 c cs as h ih =>
    intro l ops h'; rw [options_cons, if_pos h] at h'; obtain ⟨l', h1, rfl⟩ := hadd _ _ _ _ h'
    have := ih _ _ h1
    have hc : ¬ c = v := fun q => hv (q ▸ h)
    simp only [List.filter_cons, hc, decide_false, Bool.false_eq_true, if_false, reduceCtorEq]
    refine Nat.le_trans this (Nat.add_le_add_right ?_ _); split <;> simp
  | case2 c cs as h h1 h2 ih =>
    intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_pos h2] at h'; obtain ⟨l', h3, rfl⟩ := hadd _ _ _ _ h'
    have := ih _ _ h3; have := one (c, cs) l'; simp at *; omega
  | case3 c cs h h1 h2 => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; simp at h'
  | case4 c cs h h1 h2 a as ih =>
    intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; obtain ⟨l', h3, rfl⟩ := hadd _ _ _ _ h'
    have := ih _ _ h3; have := one (c, a) l'; simp at *; omega
  | case5 c cs as h h1 => intro l ops h'; rw [options_cons, if_neg h, if_neg h1] at h'; simp at h'
  | case6 => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp
  | case7 as => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp
  | case8 c cs as h ih => intro l ops h'; rw [options] at h'; have := ih _ _ h'; simp at this ⊢; omega; exact h
  | case9 a as h1 h2 => intro l ops h'; rw [options] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp; exact h1; exact h2
