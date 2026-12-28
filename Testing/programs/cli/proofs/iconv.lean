-- uses: Text Opts Lit
/-- a character from 128 on becomes two bytes -/
def utf8 (b : UInt8) : List UInt8 := if b < 128 then [b] else [192 + b / 64, 128 + b % 64]
/-- 102 is `f`, 116 `t`. Only this one pair -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [] [102, 116] [] args) with
  | none => (1, [])
  | some l => if valueOf 102 l = some (text "LATIN1") ∧ valueOf 116 l = some (text "UTF-8") then (0, inp.flatMap utf8) else (1, [])
theorem two (b : UInt8) (o : List UInt8) : (if b.toUInt64 < 128 then put o b.toUInt64 else put (put o (192 + b.toUInt64 / 64)) (128 + b.toUInt64 % 64)) = o ++ utf8 b := by
  have key : (if b.toUInt64 < 128 then [b.toUInt64.toUInt8] else [(192 + b.toUInt64 / 64).toUInt8, (128 + b.toUInt64 % 64).toUInt8]) = utf8 b :=
    allBytes (P := fun b => (if b.toUInt64 < 128 then [b.toUInt64.toUInt8] else [(192 + b.toUInt64 / 64).toUInt8, (128 + b.toUInt64 % 64).toUInt8]) = utf8 b) (by decide) b
  rw [← key]; split <;> simp [put]
theorem go_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → go n x i e o = o ++ l.flatMap utf8 := by
  induction l with
  | nil => intro n x i e o h _; cases n <;> simp [go, h.nil]
  | cons b l ih =>
    intro n x i e o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    rw [go, if_neg (by simp [g1]), g2, two, ih n x _ e _ g3 (by simpa using hn)]; simp
theorem iconv_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0) (w := 0x7466) (F := []) (W := [102, 116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases (op 0).start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, ho⟩
  · rw [ho] at op ⊢
    have h1 : (optOf x 0 0x7466 0).ops = argsEnd x := h1
    have ff : (optOf x 0 0x7466 102).val = 0 ↔ valueOf 102 l = none := (op 102).given
    have ft : (optOf x 0 0x7466 116).val = 0 ↔ valueOf 116 l = none := (op 116).given
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, show only (some (l, ([] : List (List UInt8)))) = some l from rfl]
    cases hv : valueOf 102 l with
    | none => rw [if_pos (by simp [ff.2 hv])]; simp [put]
    | some a => cases hw : valueOf 116 l with
      | none => rw [if_pos (by simp [ft.2 hw])]; simp [put]
      | some b =>
        obtain ⟨n0, a0, j, a1, a2⟩ : (optOf x 0 0x7466 102).val ≠ 0 ∧ _ := (op 102).value hv (by simp)
        obtain ⟨n1, b0, k, b1, b2⟩ : (optOf x 0 0x7466 116).val ≠ 0 ∧ _ := (op 116).value hw (by simp)
        have w1 := IsAt.word ⟨a0, j, a1, a2⟩ 0x314e4954414c (text "LATIN1") (by decide)
        have w2 := IsAt.word ⟨b0, k, b1, b2⟩ 0x382d465455 (text "UTF-8") (by decide)
        simp only [show UInt8.toUInt64 102 = 102 from rfl, show UInt8.toUInt64 116 = 116 from rfl] at w1 w2
        rw [if_neg (by simp [n0, n1]), w1, w2, go_eq inp _ x _ _ _ hi hi.fuel]
        by_cases q : a = text "LATIN1" ∧ b = text "UTF-8"
        · rw [if_pos (by simpa using q), if_pos (by simpa using q)]; rfl
        · rw [if_neg (by simpa using q), if_neg (by simpa using q)]; rfl
  · have h1 : ((optOf x 0 0x7466 0).ops != argsEnd x) = true := h1
    rw [if_pos h1, ho]; rfl
