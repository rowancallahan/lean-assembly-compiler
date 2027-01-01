-- uses: Text Lit Opts Escape
/-- a blank between -/
def spaced : List (List UInt8) → List UInt8
  | [] => []
  | [a] => a
  | a :: l => a ++ 32 :: spaced l
/-- XCU gettext, without catalogues. 101 `e`: escapes; 69 `E`: taken, no effect; 100 `d`; 115 `s`: all operands are texts,
a newline at the end unless 110 `n` -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [101, 69, 110, 115] [100] [] args with
  | some (l, ops@(a :: rest)) =>
    let f := textAs (has 101 l)
    if has 115 l then (0, spaced (ops.map f) ++ (if has 110 l then [] else [10])) else
    match rest with
    | [] => (0, f a)
    | [b] => (0, f b)
    | _ => (1, [])
  | _ => (1, [])
theorem all_eq {x e} (q : UInt64) (l : List (List UInt8)) : ∀ (n : Nat) (a : List UInt8) (p : UInt64) (o : List UInt8), Seg x p e (words (a :: l)) → (∀ b ∈ a :: l, 0 ∉ b) → l.length < n →
    all n x q p e o = o ++ spaced ((a :: l).map (textAs (q != 0))) := by
  induction l with
  | nil =>
    intro n a p o h hz hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have ha := hz a (by simp)
    obtain ⟨g1, g2, g3, _⟩ := arg_step h ha
    simp only [all, if_neg (Seg.nil g3), said_eq ⟨ha, _, g1, g2⟩, List.map, spaced]
  | cons b l ih =>
    intro n a p o h hz hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have ha := hz a (by simp)
    obtain ⟨g1, g2, g3, _⟩ := arg_step h ha
    have more := (arg_step g3 (hz b (by simp))).2.2.2
    simp only [all, if_pos more, said_eq ⟨ha, _, g1, g2⟩]
    rw [ih n b _ _ g3 (fun c hc => hz c (List.mem_cons_of_mem _ hc)) (by simpa using hn)]
    simp [spaced, put]
theorem gettext_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x736e4565) (w := 100) (F := [101, 69, 110, 115]) (W := [100]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  generalize block args fs inp = x at *
  rw [m, spec]
  have o0 := op 0
  have o1 := op 101
  have o2 := op 115
  have o3 := op 110
  simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 101 = 101 from rfl, show UInt8.toUInt64 115 = 115 from rfl, show UInt8.toUInt64 110 = 110 from rfl] at o0 o1 o2 o3
  cases r : options [101, 69, 110, 115] [100] [] args with
  | none =>
    rw [r] at o0
    have z : (optOf x 0x736e4565 100 0).ops = 0 := o0
    simp [z, put]
  | some v =>
    obtain ⟨l, ops⟩ := v
    rw [r] at o0 o1 o2 o3
    have f1 := flag_has o1; have f2 := flag_has o2; have f3 := flag_has o3
    obtain ⟨nz, seg, hz, _⟩ := o0
    have nz' : ((optOf x 0x736e4565 100 0).ops == 0) = false := by simpa using nz
    cases ops with
    | nil => simp [nz', Seg.nil seg, put]
    | cons a rest =>
      have ha := hz a (by simp)
      obtain ⟨g1, g2, g3, g4⟩ := arg_step seg ha
      have at1 : IsAt x (optOf x 0x736e4565 100 0).ops a := ⟨ha, _, g1, g2⟩
      simp only [nz', g4, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false, f1, f2, f3]
      by_cases s : has 115 l = true
      · simp only [s, if_true]
        have fuel : rest.length < len' x := by
          have := seg.fuel
          have le : ∀ w : List (List UInt8), w.length ≤ (words w).length := by
            intro w; induction w with
            | nil => simp
            | cons a w ih => simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
          have := le (a :: rest); simp only [List.length_cons] at this; omega
        have q1 : ((optOf x 0x736e4565 100 101).val != 0) = has 101 l := f1
        rw [all_eq _ rest (len' x) a _ _ seg hz fuel, q1]
        cases has 110 l <;> simp [put]
      · simp only [if_neg s]
        cases rest with
        | nil => simp only [Seg.nil g3, decide_false, Bool.not_false, if_true, said_eq at1, f1]; simp [put]
        | cons b rest =>
          have hb := hz b (by simp)
          obtain ⟨k1, k2, k3, k4⟩ := arg_step g3 hb
          simp only [k4, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
          cases rest with
          | nil => simp only [if_neg (Seg.nil k3), said_eq ⟨hb, _, k1, k2⟩, f1]; simp [put]
          | cons c rest =>
            have more := (arg_step k3 (hz c (by simp))).2.2.2
            simp only [if_pos more]; simp [put]
