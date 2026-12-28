-- uses: Opts Num
/-- the number given for an option, or `d` -/
def numberOr (d : Nat) : Option (List UInt8) → Option Nat
  | none => some d
  | some a => number a
theorem numOpt_eq {x e F l ops p} (q : UInt8) (d : UInt64) (hq : q ∉ F) (h : Right x e F q 0 p (some (l, ops))) :
    (if p.val == 0 then d else num x p.val).toNat = (numberOr d.toNat (valueOf q l)).getD 2199023255552 := by
  cases hv : valueOf q l with
  | none => rw [if_pos (by simp [h.given.2 hv])]; rfl
  | some a => obtain ⟨z1, z2, j, z3, z4⟩ := h.value hv hq; rw [if_neg (by simpa using z1), num_eq z2 z3 z4]; rfl
/-- the same, if it is at least 1 and at most `M` -/
def numberTo (M d : Nat) (a : Option (List UInt8)) : Option Nat := (numberOr d a).filter fun n => 0 < n && n ≤ M
theorem numberTo_eq {t M : UInt64} {d : Nat} {a : Option (List UInt8)} (hM : M.toNat ≤ 1099511627776) (h : t.toNat = (numberOr d a).getD 2199023255552) :
    (numberTo M.toNat d a = some t.toNat ∧ 0 < t.toNat ∧ t.toNat ≤ M.toNat ∧ (t == 0 || decide (M < t)) = false) ∨ (numberTo M.toNat d a = none ∧ (t == 0 || decide (M < t)) = true) := by
  have h0 : (t = 0) ↔ t.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  unfold numberTo
  cases ho : numberOr d a with
  | none => rw [ho] at h; simp at h; exact .inr ⟨rfl, by simp [lt64]; omega⟩
  | some n =>
    rw [ho] at h; simp at h; subst h
    by_cases q : 0 < t.toNat ∧ t.toNat ≤ M.toNat
    · exact .inl ⟨by simp [Option.filter, q], q.1, q.2, by simp [h0, lt64]; omega⟩
    · exact .inr ⟨by simp [Option.filter]; omega, by simp [h0, lt64]; omega⟩
