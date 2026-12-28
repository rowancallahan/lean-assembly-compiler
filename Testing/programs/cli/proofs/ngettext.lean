-- uses: Text Num
def chosen (a b n : List UInt8) : UInt8 × List UInt8 := (0, if number n = some 1 then a else b)
/-- with or without the name of a catalogue in front -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 := match args with | [a, b, n] => chosen a b n | [_, a, b, n] => chosen a b n | _ => (1, [])
theorem three {x p e a b n as} (h : Seg x p e (words (a :: b :: n :: as))) (hz : 0 ∉ a ∧ 0 ∉ b ∧ 0 ∉ n) :
    (if num x (argEnd (len' x) x (argEnd (len' x) x p + 1) + 1) == 1 then copy (len' x) x p (argEnd (len' x) x p + 1 - 1) (put [] 0)
      else copy (len' x) x (argEnd (len' x) x p + 1) (argEnd (len' x) x (argEnd (len' x) x p + 1) + 1 - 1) (put [] 0)) = (chosen a b n).1 :: (chosen a b n).2 := by
  obtain ⟨g1, _, h, _⟩ := arg_step h hz.1; obtain ⟨k1, _, h, _⟩ := arg_step h hz.2.1; obtain ⟨n1, n2, _⟩ := arg_step h hz.2.2
  have e := num_eq hz.2.2 n1 n2
  have c : ∀ a : UInt64, a + 1 - 1 = a := fun a => by simp
  rw [c, c, copy_all g1, copy_all k1]
  have : (num x (argEnd (len' x) x (argEnd (len' x) x p + 1) + 1) = 1) = (number n = some 1) := by
    rw [← UInt64.toNat_inj, e]; cases number n <;> simp
  simp only [beq_iff_eq, this, chosen]; split <;> rfl
theorem ngettext_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have h0 := h.zero
  generalize block args fs inp = x at *
  have k : ∀ n : UInt64, n.toNat = args.length → rd x 0 = n := fun n hn => UInt64.toNat_inj.1 (by omega)
  have no : ∀ n : UInt64, n.toNat ≠ args.length → (rd x 0 == n) = false := fun n hn => by simp; intro r; rw [r] at h3; exact hn h3
  rw [m]
  match args, h1, h3, h0, k, no with
  | [], _, _, _, _, no => simp only [no 3 (by decide), no 4 (by decide), Bool.or_self, Bool.false_eq_true, if_false]; rfl
  | [_], _, _, _, _, no => simp only [no 3 (by simp), no 4 (by simp), Bool.or_self, Bool.false_eq_true, if_false]; rfl
  | [_, _], _, _, _, _, no => simp only [no 3 (by simp), no 4 (by simp), Bool.or_self, Bool.false_eq_true, if_false]; rfl
  | [a, b, n], h1, _, h0, k, _ => simp only [k 3 rfl, beq_self_eq_true, Bool.true_or, if_true]; exact three h1 ⟨h0 a (by simp), h0 b (by simp), h0 n (by simp)⟩
  | [d, a, b, n], h1, _, h0, k, no =>
    obtain ⟨_, _, h1, _⟩ := arg_step h1 (h0 d (by simp))
    simp only [no 3 (by simp), k 4 rfl, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, if_false, if_true]; exact three h1 ⟨h0 a (by simp), h0 b (by simp), h0 n (by simp)⟩
  | _ :: _ :: _ :: _ :: _ :: t, _, _, _, _, no => simp only [no 3 (by simp), no 4 (by simp), Bool.or_self, Bool.false_eq_true, if_false]; rfl
