-- uses: Text Lit
/-- the last of one or two arguments -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 := match args with | [a] => (0, a) | [_, a] => (0, a) | _ => (1, [])
theorem gettext_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have h0 := h.zero
  generalize block args fs inp = x at *
  have k : ∀ n : UInt64, n.toNat = args.length → rd x 0 = n := fun n hn => UInt64.toNat_inj.1 (by omega)
  have no : ∀ n : UInt64, n.toNat ≠ args.length → (rd x 0 == n) = false := fun n hn => by simp; intro r; rw [r] at h3; exact hn h3
  rw [m]
  match args, h1, h3, h0, k, no with
  | [], _, _, _, _, no => simp only [no 1 (by decide), no 2 (by decide), Bool.or_self, Bool.false_eq_true, if_false]; rfl
  | [a], h1, _, h0, k, _ => obtain ⟨g1, _⟩ := arg_step h1 (h0 a (by simp)); simp only [k 1 rfl, beq_self_eq_true, Bool.true_or, if_true, copy_all g1]; rfl
  | [a, b], h1, _, h0, k, no =>
    obtain ⟨_, _, h1, _⟩ := arg_step h1 (h0 a (by simp)); obtain ⟨g1, _⟩ := arg_step h1 (h0 b (by simp))
    simp only [no 1 (by simp), k 2 rfl, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, if_false, if_true, show ((2 : UInt64) == 1) = false from rfl, copy_all g1]; rfl
  | a :: b :: c :: t, _, _, _, _, no => simp only [no 1 (by simp), no 2 (by simp), Bool.or_self, Bool.false_eq_true, if_false]; rfl
