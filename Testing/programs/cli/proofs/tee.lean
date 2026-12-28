-- uses: Text Opts
/-- 97 is `a`, 105 is `i`; an operand is a file that can't be written -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [97, 105] [] [] args with
  | none => (1, [])
  | some (_, ops) => (if ops = [] then 0 else 1, inp)
theorem tee_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hp := opt_eq (f := 0x6961) (w := 0) (F := [97, 105]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) 0
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at *
  rcases ho : options [97, 105] [] [] args with _ | ⟨l, ops⟩
  · rw [ho] at hp; have hp : (optOf x 0x6961 0 0).ops = 0 := hp; rw [if_pos (by rw [hp]; rfl)]; rfl
  · rw [ho] at hp; obtain ⟨h1, h2, _⟩ := hp
    simp only [beq_iff_eq, h1, if_false, ops_end h2, copy_all hi]; split <;> rfl
