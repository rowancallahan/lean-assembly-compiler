-- uses: Text NumOpt
def isBlank (b : UInt8) : Bool := b == 32 || b == 9
/-- the column after the byte `b`; `y`: count bytes. 8 is a backspace, 13 goes back to the start, 9 is a tab -/
def column (y : Bool) (c : Nat) (b : UInt8) : Nat :=
  if y then c + 1 else if b = 8 then c - 1 else if b = 13 then 0 else if b = 9 then c + (8 - c % 8) else c + 1
/-- may a newline stand before the rest `l`? Not before a backspace or a carriage return, which count only without `-b` -/
def breakable (y : Bool) (l : List UInt8) : Bool := y || l.head? != some 8 && l.head? != some 13
/-- how many bytes of the text go on this line: `n` so far, up to column `c`; `k` is the number up to the last blank where a
newline may be put (0: none), `s`: cut there -/
def fits (y s : Bool) (w : Nat) (c k n : Nat) : List UInt8 → Nat
  | [] => n
  | b :: l => if b = 10 then n else if w < column y c b ∧ 0 < n then (if s ∧ 0 < k then k else n) else fits y s w (column y c b) (if isBlank b && breakable y l then n + 1 else k) (n + 1) l
/-- a line, a newline, and so on. (`fits` is never 0, unless the line is empty.) -/
def folded (y s : Bool) (w : Nat) (l : List UInt8) : List UInt8 :=
  let n := fits y s w 0 0 0 l
  if n < l.length then l.take n ++ [10] ++ folded y s w (if l[n]? = some 10 then l.drop (n + 1) else l.drop (max n 1)) else l
termination_by l.length
decreasing_by split <;> simp <;> omega
/-- 119 is `w`, 98 `b`, 115 `s` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [98, 115] [119] [] args) with
  | none => (1, [])
  | some l => match numberTo (2 ^ 40) 80 (valueOf 119 l) with
    | none => (1, [])
    | some w => (0, folded (has 98 l) (has 115 l) w inp)
theorem blank_eq : ∀ b : UInt8, (b.toUInt64 == 32 || b.toUInt64 == 9) = isBlank b := allBytes (by decide)
theorem next_eq (y : Bool) (c : UInt64) (hc : c.toNat < 2 ^ 60) (b : UInt8) : (next (if y then 1 else 0) c b.toUInt64).toNat = column y c.toNat b := by
  have h1 := num_succ c (by omega)
  have h2 : (if c == 0 then 0 else c - 1).toNat = c.toNat - 1 := by
    by_cases q : c = 0
    · simp [q]
    · rw [if_neg (by simpa using q), (pred_nat c q).1]
  have hm : (c % 8).toNat = c.toNat % 8 := UInt64.toNat_mod _ _
  have h3 : (c + (8 - c % 8)).toNat = c.toNat + (8 - c.toNat % 8) := by
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hm]; simp; omega)), hm]; simp; omega
  rw [next, bit, column]
  cases y
  · simp only [Bool.false_eq_true, if_false]
    by_cases b1 : b = 8
    · subst b1; exact h2
    · by_cases b2 : b = 13
      · subst b2; rfl
      · by_cases b3 : b = 9
        · subst b3; exact h3
        · simp [eqn, b1, b2, b3, h1]
  · exact h1
theorem column_le (y c b) : column y c b ≤ c + 8 := by unfold column; split <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem cutAt_eq (y z : Bool) (w s : UInt64) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e c k : UInt64) (N K : Nat), Seg x i e l → l.length ≤ n → rd x e = 0 → i.toNat = s.toNat + N → k.toNat = s.toNat + K → K ≤ N → c.toNat + l.length * 8 < 2 ^ 50 →
    (cutAt n x (if y then 1 else 0) (if z then 1 else 0) w s i e c k).toNat = s.toNat + fits y z w.toNat c.toNat K N l := by
  induction l with
  | nil => intro n x i e c k N K h _ _ hi _ _ _; cases n <;> simp [cutAt, h.nil, fits, hi]
  | cons b l ih =>
    intro n x i e c k N K h hn he hi hk hK hc
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    simp only [List.length_cons] at hc hn
    cases n with
    | zero => omega
    | succ n =>
      rw [cutAt, fits, g2]
      by_cases h10 : b = 10
      · rw [if_neg (by simp [h10]), if_pos h10]; exact hi
      · have hx := next_eq y c (by omega) b
        have hle := column_le y c.toNat b
        have hlt : (w < next (if y then 1 else 0) c b.toUInt64) ↔ w.toNat < column y c.toNat b := by rw [lt64, hx]
        have hs : (s < i) ↔ 0 < N := by rw [lt64]; omega
        have hsk : (s < k) ↔ 0 < K := by rw [lt64]; omega
        rw [if_pos (by simp [g1, eqn, h10]), if_neg h10]
        simp only [hlt, hs, hsk, bit, Bool.and_eq_true, decide_eq_true_eq]
        by_cases q : w.toNat < column y c.toNat b ∧ 0 < N
        · rw [if_pos q, if_pos q]; split <;> assumption
        · rw [if_neg q, if_neg q]
          have cond : ((b.toUInt64 == 32 || b.toUInt64 == 9) && ((if y then 1 else 0 : UInt64) == 1 || rd x (i + 1) != 8 && rd x (i + 1) != 13)) = (isBlank b && breakable y l) := by
            have after : (rd x (i + 1) != 8 && rd x (i + 1) != 13) = (l.head? != some 8 && l.head? != some 13) := by
              cases l with
              | nil => rw [g3.nil_eq, he]; decide
              | cons f l =>
                have e1 : (f.toUInt64 = 8) = (f = 8) := u8c f 8
                have e2 : (f.toUInt64 = 13) = (f = 13) := u8c f 13
                rw [g3.cons.2.1, Bool.eq_iff_iff]; simp [e1, e2]
            rw [blank_eq, bit, after, breakable]
          have := ih n x (i + 1) e (next (if y then 1 else 0) c b.toUInt64) (if isBlank b && breakable y l then i + 1 else k) (N + 1) (if isBlank b && breakable y l then N + 1 else K) g3 (by omega) he (by omega) (by split <;> omega) (by split <;> omega) (by rw [hx]; omega)
          have both : ((b.toUInt64 == 32 || b.toUInt64 == 9) = true ∧ (y || rd x (i + 1) != 8 && rd x (i + 1) != 13) = true) = ((isBlank b && breakable y l) = true) := by
            rw [← cond, bit, Bool.and_eq_true]
          simp only [both]
          rw [this, hx]; simp only [Bool.and_eq_true]
theorem fits_ge (y z : Bool) (w : Nat) (l : List UInt8) : ∀ c k n, k ≤ n → (0 < n → 0 < fits y z w c k n l) ∧ fits y z w c k n l ≤ n + l.length := by
  induction l with
  | nil => intro c k n _; simp [fits]
  | cons b l ih =>
    intro c k n hk; rw [fits]; simp only [List.length_cons]
    split
    · exact ⟨id, by omega⟩
    · split
      · split <;> constructor <;> omega
      · have := ih (column y c b) (if isBlank b && breakable y l then n + 1 else k) (n + 1) (by split <;> omega)
        exact ⟨fun _ => this.1 (by omega), by omega⟩
theorem go_eq (y z : Bool) (w : UInt64) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (s e : UInt64) (o : List UInt8), Seg x s e l → l.length ≤ n → rd x e = 0 →
    go n x (if y then 1 else 0) (if z then 1 else 0) w s e o = o ++ folded y z w.toNat l := by
  have nil : ∀ (n : Nat) (x : List UInt8) (s e : UInt64) (o : List UInt8), Seg x s e [] → go n x (if y then 1 else 0) (if z then 1 else 0) w s e o = o ++ folded y z w.toNat [] := by
    intro n x s e o h; rw [folded]; cases n <;> simp [go, h.nil]
  induction N with
  | zero => intro l hl n x s e o h _ _; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)] at h ⊢; exact nil n x s e o h
  | succ N ih =>
    intro l hl n x s e o h hn he
    by_cases h0 : l = []
    · subst h0; exact nil n x s e o h
    · have hp := List.length_pos_iff.2 h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le hp hn))
      have hle := h.le
      have hj := cutAt_eq y z w s l (len' x) x s e 0 s 0 0 h h.fuel he rfl rfl (Nat.le_refl _) (by simp; omega)
      have hf := fits_ge y z w.toNat l 0 0 0 (Nat.le_refl _)
      rw [go, if_pos (h.pos h0), folded]
      simp only [UInt64.toNat_zero] at hj
      generalize cutAt (len' x) x (if y then 1 else 0) (if z then 1 else 0) w s s e 0 s = j at *
      have h1 : 0 < fits y z w.toNat 0 0 0 l ∨ l[fits y z w.toNat 0 0 0 l]? = some 10 := by
        cases l with
        | nil => exact absurd rfl h0
        | cons b l =>
          rw [fits]; split
          · rename_i q; exact .inr (by simp [q])
          · rw [if_neg (by omega)]; exact .inl ((fits_ge y z w.toNat l _ _ 1 (by split <;> omega)).1 (by omega))
      generalize fits y z w.toNat 0 0 0 l = k at *
      have hsp : Seg x s j (l.take k) ∧ Seg x j e (l.drop k) := by
        obtain ⟨j', j1, j2⟩ := (h.of_eq (List.take_append_drop k l).symm).append
        have := j1.le; simp only [List.length_take] at this
        have : j' = j := UInt64.toNat_inj.1 (by omega)
        rw [← this]; exact ⟨j1, j2⟩
      obtain ⟨j1, j2⟩ := hsp
      have hlt : (j < e) ↔ k < l.length := by rw [lt64]; omega
      by_cases hk : k < l.length
      · have hd : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hk
        obtain ⟨g1, g2, g3, _⟩ := (j2.of_eq hd).cons
        simp only [hlt, hk, if_true, copy_all j1, g2, List.getElem?_eq_getElem hk, Option.some.injEq]
        by_cases q : l[k] = 10
        · simp only [q, show (UInt8.toUInt64 10 == 10) = true from rfl, if_true]
          rw [ih _ (by simp; omega) n x _ e _ g3 (by simp; omega) he]; simp [put]
        · have hk0 : 0 < k := by
            rcases h1 with h1 | h1
            · exact h1
            · rw [List.getElem?_eq_getElem hk] at h1; exact absurd (by simpa using h1) q
          simp only [q, show (l[k].toUInt64 == 10) = false by simp [eqn, q], Bool.false_eq_true, if_false, Nat.max_eq_left hk0]
          rw [ih _ (by simp; omega) n x _ e _ j2 (by simp; omega) he]; simp [put]
      · simp only [hlt, hk, if_false, copy_all j1]; rw [List.take_of_length_le (by omega)]
theorem fold_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x7362) (w := 0x77) (F := [98, 115]) (W := [119]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 119
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hz := h.size
  generalize block args fs inp = x at *
  have he : rd x (len x) = 0 := by
    unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [len_nat x (by omega)]; omega)]; rfl
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ops ⊢
    have hn := numOpt_eq 119 80 (by decide) op
    have f1 := (ops 98).flag; have f2 := (ops 115).flag
    simp only [show UInt8.toUInt64 119 = 119 from rfl, show UInt8.toUInt64 98 = 98 from rfl, show UInt8.toUInt64 115 = 115 from rfl] at hn h1 f1 f2
    simp only [h1, bne_self_eq_false, Bool.false_or, only, f1, f2]
    rcases numberTo_eq (M := 1099511627776) (by decide) hn with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a4, show numberTo (2 ^ 40) 80 (valueOf 119 l) = _ from a1, if_neg (by simp), go_eq _ _ _ _ inp (Nat.le_refl _) _ x _ _ _ hi hi.fuel he]; rfl
    · rw [a2, show numberTo (2 ^ 40) 80 (valueOf 119 l) = _ from a1]; rfl
  · rw [show UInt8.toUInt64 119 = 119 from rfl] at h1
    rw [if_pos (by simp only [h1, Bool.true_or]), h2]; rfl
