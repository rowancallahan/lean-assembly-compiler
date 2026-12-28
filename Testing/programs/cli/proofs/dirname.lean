-- uses: Text Args Path
/-- 46 is `.`, 47 is `/` -/
def dirOf (p : List UInt8) : List UInt8 :=
  if noSlashes p = [] then (if p = [] then [46] else [47])
  else if dirPart (noSlashes p) = [] then [46] else if noSlashes (dirPart (noSlashes p)) = [] then [47] else noSlashes (dirPart (noSlashes p))
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match args with | [p] => (0, dirOf p ++ [10]) | _ => (1, [])
theorem dirname_correct : Correct m spec 0 := by
  intro args fs inp _ h
  obtain ⟨h1, _, h3⟩ := block_at h
  generalize block args fs inp = x at *
  rw [m]
  by_cases hc : args.length = 1
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hc
    have hr : rd x 0 = 1 := UInt64.toNat_inj.1 (by simpa using h3)
    obtain ⟨g1, _, _, _⟩ := arg_step h1 (h.zero p (by simp))
    have g2 := noSlash_seg g1
    have g3 := (lastName_seg g2).1
    have g4 := noSlash_seg g3
    have e1 := g1.empty_iff'; have e2 := g2.empty_iff'; have e3 := g3.empty_iff'; have e4 := g4.empty_iff'
    rw [if_neg (by simp [hr])]
    simp only [beq_iff_eq, e1, e2, e3, e4, copy_all g4, spec, dirOf, put_eq]
    split <;> (try split) <;> (try split) <;> simp_all <;> rfl
  · have hr : ¬ rd x 0 = 1 := fun q => hc (by rw [q] at h3; simpa using h3.symm)
    rw [if_pos (by simpa using hr)]
    match args, hc with
    | [], _ => rfl
    | [p], q => simp at q
    | _ :: _ :: _, _ => rfl
