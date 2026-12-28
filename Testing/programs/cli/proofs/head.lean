-- uses: Text Opts Num Skip
/-- 110 is `n`, 99 is `c` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [] [110, 99] [] args with
  | some (l, []) => match valueOf 110 l, valueOf 99 l with
    | none, none => (0, firstLines 10 inp)
    | some a, none => match number a with | some n => (0, firstLines n inp) | none => (1, [])
    | none, some a => match number a with | some n => (0, inp.take n) | none => (1, [])
    | some _, some _ => (1, [])
  | _ => (1, [])
theorem head_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hn := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 110
  have hc := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 99
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := hn.bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 99 = 99 from rfl] at *
  have lines := fun k => copy_all (skipLines_eq inp _ x _ _ k hi hi.fuel).1 (put [] 0)
  have bytes := fun k => copy_all (skipBytes_eq k hi).1 (put [] 0)
  match ho : options [] [110, 99] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at hn hc h1
    have h1 := h1.2 ⟨l, rfl⟩
    have g1 := hn.given; have g2 := hc.given
    simp only [h1]
    cases v1 : valueOf 110 l with
    | none =>
      have z1 := g1.2 v1
      cases v2 : valueOf 99 l with
      | none => have z2 := g2.2 v2; simp [z1, z2, lines]; rfl
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := hc.value v2 (by simp)
        have q1 := num_none z3 z4 z5; have q2 := num_eq z3 z4 z5
        cases hv : number a with
        | none => simp [z1, z2, q1.2 hv, hv]; rfl
        | some n => rw [hv] at q1 q2; simp [z1, z2, q1, hv, bytes]; simp at q2; rw [q2]; rfl
    | some a =>
      obtain ⟨z2, z3, j, z4, z5⟩ := hn.value v1 (by simp)
      cases v2 : valueOf 99 l with
      | some a => simp [z2, (hc.value v2 (by simp)).1]; rfl
      | none =>
        have z1 := g2.2 v2
        have q1 := num_none z3 z4 z5; have q2 := num_eq z3 z4 z5
        cases hv : number a with
        | none => simp [z1, z2, q1.2 hv, hv]; rfl
        | some n => rw [hv] at q1 q2; simp [z1, z2, q1, hv, lines]; simp at q2; rw [q2]; rfl
