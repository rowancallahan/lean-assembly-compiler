-- uses: Text Opts Lit Say
/-- a character from 128 on becomes two bytes -/
def utf8 (b : UInt8) : List UInt8 := if b < 128 then [b] else [192 + b / 64, 128 + b % 64]
/-- 102 is `f`, 116 `t`: from LATIN1 only, which is also what a name left out means, to UTF-8 or LATIN1. 99 `c` and 115 `s` change nothing, as no byte is invalid LATIN1. 108 `l` lists the names -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [99, 115, 108] [102, 116] [] args) with
  | none => (1, [])
  | some l => if has 108 l then (0, text "LATIN1\nUTF-8\n") else
    if (valueOf 102 l).getD (text "LATIN1") ≠ text "LATIN1" then (1, []) else
    let t := (valueOf 116 l).getD (text "LATIN1")
    if t = text "LATIN1" then (0, inp) else if t = text "UTF-8" then (0, inp.flatMap utf8) else (1, [])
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
  have op := fun q => opt_eq (f := 0x6c7363) (w := 0x7466) (F := [99, 115, 108]) (W := [102, 116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases (op 0).start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, ho⟩
  · rw [ho] at op ⊢
    have h1 : (optOf x 0x6c7363 0x7466 0).ops = argsEnd x := h1
    have ff : (optOf x 0x6c7363 0x7466 102).val = 0 ↔ valueOf 102 l = none := (op 102).given
    have ft : (optOf x 0x6c7363 0x7466 116).val = 0 ↔ valueOf 116 l = none := (op 116).given
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, show only (some (l, ([] : List (List UInt8)))) = some l from rfl]
    have fl : ((optOf x 0x6c7363 0x7466 108).val != 0) = has 108 l := by
      have e : (optOf x 0x6c7363 0x7466 108).val = 0 ↔ valueOf 108 l = none := (op 108).given
      cases v : valueOf 108 l with
      | none => rw [e.2 v]; simp [has, v]
      | some a => simp only [has, v, Option.isSome_some, bne_iff_ne, ne_eq]; exact fun q => by rw [e.1 q] at v; cases v
    rw [fl]
    by_cases hl : has 108 l = true
    · simp only [hl, if_true, say_eq, put]
      have t : unpack 8 0x0a314e4954414c ++ unpack 8 0x0a382d465455 = text "LATIN1\nUTF-8\n" := by decide
      simp [← t]
    simp only [hl, Bool.false_eq_true, if_false]
    -- each name, given or not, against the word
    have name : ∀ (q : UInt8) (v : UInt64), q ∉ [99, 115, 108] → Right x (argsEnd x) [99, 115, 108] q 0 (optOf x 0x6c7363 0x7466 v) (some (l, [])) →
        ((optOf x 0x6c7363 0x7466 v).val = 0 ∧ valueOf q l = none) ∨ ∃ a, (optOf x 0x6c7363 0x7466 v).val ≠ 0 ∧ valueOf q l = some a ∧ IsAt x (optOf x 0x6c7363 0x7466 v).val a := by
      intro q v hq r
      have g := r.given
      cases c : valueOf q l with
      | none => exact .inl ⟨g.2 c, rfl⟩
      | some a =>
        obtain ⟨n0, a0, j, a1, a2⟩ := r.value c hq
        exact .inr ⟨a, n0, rfl, a0, j, a1, a2⟩
    have latin : unpack 8 0x314e4954414c = text "LATIN1" := by decide
    have tail : (if ((optOf x 0x6c7363 0x7466 116).val == 0 || isArg 8 x (optOf x 0x6c7363 0x7466 116).val 0x314e4954414c == 1) = true then copy (len' x) x (argsEnd x) (len x) (put [] 0)
          else if (isArg 8 x (optOf x 0x6c7363 0x7466 116).val 0x382d465455 == 1) = true then go (len' x) x (argsEnd x) (len x) (put [] 0) else put [] 1) =
        (fun r => r.1 :: r.2) (if (valueOf 116 l).getD (text "LATIN1") = text "LATIN1" then ((0 : UInt8), inp) else if (valueOf 116 l).getD (text "LATIN1") = text "UTF-8" then (0, inp.flatMap utf8) else (1, [])) := by
      have raw : copy (len' x) x (argsEnd x) (len x) (put [] 0) = 0 :: inp := by rw [copy_all hi]; simp [put]
      have conv : go (len' x) x (argsEnd x) (len x) (put [] 0) = 0 :: inp.flatMap utf8 := by rw [go_eq inp _ x _ _ _ hi hi.fuel]; simp [put]
      rcases name 116 116 (by decide) (op 116) with ⟨z, v⟩ | ⟨a, z, v, at_⟩
      · rw [if_pos (by simp [z]), v, raw]; rfl
      · have w1 := IsAt.word at_ 0x314e4954414c (text "LATIN1") (by decide)
        have w2 := IsAt.word at_ 0x382d465455 (text "UTF-8") (by decide)
        have z' : ((optOf x 0x6c7363 0x7466 116).val == 0) = false := by simpa using z
        rw [v, Option.getD_some, z', Bool.false_or, w1, w2, raw, conv]
        by_cases q1 : a = text "LATIN1"
        · simp [q1]
        by_cases q2 : a = text "UTF-8"
        · simp [q2, show ¬ text "UTF-8" = text "LATIN1" by decide]
        · simp [q1, q2, put]
    rcases name 102 102 (by decide) (op 102) with ⟨z, v⟩ | ⟨a, z, v, at_⟩
    · rw [if_neg (by simp [z]), tail, v]; simp
    · have w := IsAt.word at_ 0x314e4954414c (text "LATIN1") (by decide)
      have z' : ((optOf x 0x6c7363 0x7466 102).val != 0) = true := by simpa using z
      rw [v, Option.getD_some, z', Bool.true_and, bne, w]
      by_cases q : a = text "LATIN1"
      · rw [if_neg (by simp [q]), tail]; simp [q]
      · rw [if_pos (by simp [q]), if_pos q]; rfl
  · have h1 : ((optOf x 0x6c7363 0x7466 0).ops != argsEnd x) = true := h1
    rw [if_pos h1, ho]; rfl
