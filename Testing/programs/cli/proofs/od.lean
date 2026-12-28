-- uses: Text Opts Print Same
/-- a digit; 97 is `a` -/
def figure (d : Nat) : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8
/-- `k` in base `b`, without zeros in front -/
def inBase (b k : Nat) : List UInt8 := if h : k < b ∨ b < 2 then [figure k] else inBase b (k / b) ++ [figure (k % b)]
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
/-- with zeros in front until it is `w` wide -/
def zeros (b w k : Nat) : List UInt8 := List.replicate (w - (inBase b k).length) 48 ++ inBase b k
/-- the bytes that -c writes as a backslash and a letter: \0 \a \b \t \n \v \f \r -/
def letters : List (UInt8 × UInt8) := [(0, 48), (7, 97), (8, 98), (9, 116), (10, 110), (11, 118), (12, 102), (13, 114)]
def character (b : UInt8) : List UInt8 := match letters.lookup b with | some l => [32, 92, l] | none => if 32 ≤ b ∧ b < 127 then [32, 32, b] else zeros 8 3 b.toNat
inductive Format where | octal | hex | unsigned
/-- a number of 1 byte, or of 2 bytes, as wide as the largest one -/
def number1 : Format → Nat → List UInt8 | .octal, k => zeros 8 3 k | .hex, k => zeros 16 2 k | .unsigned, k => padded 3 k
def number2 : Format → Nat → List UInt8 | .octal, k => zeros 8 6 k | .hex, k => zeros 16 4 k | .unsigned, k => padded 5 k
/-- in pairs the second byte is the high one; it is 0 if it is missing -/
def pairsOf : List UInt8 → List Nat | [] => [] | [a] => [a.toNat] | a :: b :: l => (a.toNat + b.toNat * 256) :: pairsOf l
def formats : List (List UInt8 × (List UInt8 → List UInt8)) :=
  let one := fun f (l : List UInt8) => l.flatMap fun b => 32 :: number1 f b.toNat
  let two := fun f (l : List UInt8) => (pairsOf l).flatMap fun k => 32 :: number2 f k
  [([111, 49], one .octal), ([111, 50], two .octal), ([120, 49], one .hex), ([120, 50], two .hex), ([117, 49], one .unsigned), ([117, 50], two .unsigned), ([99], fun l => l.flatMap fun b => 32 :: character b)]
/-- the place in front of a line; the letters are d, o, x, n -/
def places : List (List UInt8 × Option (Nat → List UInt8)) := [([100], some (zeros 10 7)), ([111], some (zeros 8 7)), ([120], some (zeros 16 6)), ([110], none)]
/-- the lines from the place `p` on. `before` is the line before this one; if this one is the same, there is a `*` (42) instead, but only the first time (`star`) -/
def dump (all : Bool) (line : List UInt8 → List UInt8) (place : Option (Nat → List UInt8)) (p : Nat) (before : Option (List UInt8)) (star : Bool) (l : List UInt8) : List UInt8 :=
  if h : l = [] then (match place with | some f => f p ++ [10] | none => []) else
  if ¬ all ∧ 16 ≤ l.length ∧ before = some (l.take 16) then (if star then [] else [42, 10]) ++ dump all line place (p + 16) before true (l.drop 16)
  else (match place with | some f => f p | none => []) ++ line (l.take 16) ++ [10] ++ dump all line place (p + (l.take 16).length) (some (l.take 16)) false (l.drop 16)
termination_by l.length
decreasing_by all_goals (have := List.length_pos_iff.2 h; simp; omega)
/-- letters: 118 `v`, 99 `c`, 98 `b`, 65 `A`, 116 `t`. Only one of -t, -c, -b -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [98, 99, 118] [65, 116] [] args) with
  | none => (1, [])
  | some l =>
    let f := if has 116 l then valueOf 116 l else if has 99 l then some [99] else if has 98 l then some [111, 49] else some [111, 50]
    if has 116 l ∧ has 99 l ∨ has 116 l ∧ has 98 l ∨ has 99 l ∧ has 98 l then (1, []) else
    match formats.lookup (f.getD []), places.lookup ((valueOf 65 l).getD [111]) with
    | some line, some place => (0, dump (has 118 l) line place 0 none false inp)
    | _, _ => (1, [])
theorem figure_eq (d : UInt64) (h : d.toNat < 16) : (if d < 10 then 48 + d else 87 + d).toUInt8 = figure d.toNat := by
  have key : ∀ k : Fin 16, (if UInt64.ofNat k.val < 10 then 48 + UInt64.ofNat k.val else 87 + UInt64.ofNat k.val).toUInt8 = figure k.val := by decide
  have := key ⟨d.toNat, h⟩; simpa using this
theorem inBase_len (b k : Nat) : 1 ≤ (inBase b k).length := by unfold inBase; split <;> simp
theorem zeros_step (b w k : Nat) (hb : 2 ≤ b) (h : 1 ≤ w ∨ 1 ≤ k) : zeros b w k = (if w - 1 = 0 ∧ k / b = 0 then [] else zeros b (w - 1) (k / b)) ++ [figure (k % b)] := by
  have h0 : inBase b 0 = [48] := by rw [inBase, dif_pos (by omega)]; rfl
  by_cases q : k < b
  · have e : inBase b k = [figure k] := by rw [inBase, dif_pos (.inl q)]
    rw [Nat.div_eq_of_lt q, Nat.mod_eq_of_lt q]
    by_cases r : w - 1 = 0
    · rw [if_pos ⟨r, rfl⟩, zeros, e]; simp [r]
    · rw [if_neg (by simp [r]), zeros, zeros, e, h0]
      obtain ⟨u, rfl⟩ : ∃ u, w = u + 2 := ⟨w - 2, by omega⟩
      simp [List.replicate_succ']
  · have e : inBase b k = inBase b (k / b) ++ [figure (k % b)] := by rw [inBase, dif_neg (by omega)]
    have : k / b ≠ 0 := by rw [Nat.ne_zero_iff_zero_lt]; exact Nat.div_pos (by omega) (by omega)
    rw [if_neg (by simp [this]), zeros, zeros, e]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show w - ((inBase b (k / b)).length + (0 + 1)) = w - 1 - (inBase b (k / b)).length by omega, List.append_assoc]
theorem based_eq (x : List UInt8) (b : UInt64) (hb : 2 ≤ b.toNat ∧ b.toNat ≤ 16) (n : Nat) : ∀ (w k : UInt64) (o : List UInt8), k.toNat < 2 ^ n → w.toNat ≤ n → based n x b w k o = o ++ if w = 0 ∧ k = 0 then [] else zeros b.toNat w.toNat k.toNat := by
  induction n with
  | zero => intro w k o h1 h2; have : w = 0 := UInt64.toNat_inj.1 (by simp; omega); have : k = 0 := UInt64.toNat_inj.1 (by simp at h1 ⊢; omega); simp_all [based]
  | succ n ih =>
    intro w k o h1 h2
    rw [based]
    by_cases q : w = 0 ∧ k = 0
    · rw [if_pos (by simpa using q), if_pos q]; simp
    · rw [if_neg (by simpa using q), if_neg q]
      have hw : (if w == 0 then 0 else w - 1).toNat = w.toNat - 1 := by
        by_cases r : w = 0
        · simp [r]
        · rw [if_neg (by simpa using r)]; exact (pred_nat w r).1
      have hk : (k / b).toNat = k.toNat / b.toNat := UInt64.toNat_div ..
      have hm : (k % b).toNat = k.toNat % b.toNat := UInt64.toNat_mod ..
      have l1 : k.toNat / b.toNat < 2 ^ n := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h1 (by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hb.1))
      have z : ∀ a : UInt64, a = 0 ↔ a.toNat = 0 := fun a => by rw [← UInt64.toNat_inj]; rfl
      rw [ih _ _ _ (by rw [hk]; exact l1) (by omega), put_eq, figure_eq _ (by rw [hm]; have := Nat.mod_lt k.toNat (show 0 < b.toNat by omega); omega), hm,
        zeros_step b.toNat w.toNat k.toNat hb.1 (by rw [z, z] at q; omega), List.append_assoc]
      simp only [z, hw, hk]
theorem based24 (x : List UInt8) (b w k : UInt64) (o : List UInt8) (hb : 2 ≤ b.toNat ∧ b.toNat ≤ 16) (h : k.toNat < 2 ^ 32) (hw : 0 < w.toNat ∧ w.toNat ≤ 32) : based 32 x b w k o = o ++ zeros b.toNat w.toNat k.toNat := by
  rw [based_eq x b hb 32 w k o h hw.2, if_neg (fun q => by rw [q.1] at hw; exact absurd hw.1 (by decide))]
theorem letter_eq (b : UInt8) : letter b.toUInt64 = ((letters.lookup b).getD 0).toUInt64 ∧ letters.lookup b ≠ some 0 := allBytes (P := fun b => letter b.toUInt64 = ((letters.lookup b).getD 0).toUInt64 ∧ letters.lookup b ≠ some 0) (by decide) b
theorem char_eq (x : List UInt8) (b : UInt8) (o : List UInt8) : char x b.toUInt64 o = o ++ character b := by
  obtain ⟨h1, h2⟩ := letter_eq b
  have hb := b.toNat_lt
  rw [char, h1, character]
  cases h : letters.lookup b with
  | some l => rw [if_pos (by simp; intro q; have := congrArg UInt64.toUInt8 q; simp at this; rw [this] at h; exact h2 h)]; simp [put]
  | none =>
    have e : (32 ≤ b.toUInt64 && b.toUInt64 < 127) = decide (32 ≤ b ∧ b < 127) := allBytes (P := fun b => (32 ≤ b.toUInt64 && b.toUInt64 < 127) = decide (32 ≤ b ∧ b < 127)) (by decide) b
    simp only [Option.getD_none, show (UInt8.toUInt64 0 != 0) = false from rfl, Bool.false_eq_true, if_false, e, decide_eq_true_eq]
    split
    · simp [put]
    · rw [based24 _ _ _ _ _ (by decide) (by simp; omega) (by decide)]; simp
/-- the format number `k` of the program writes a line as `line` -/
def Writes (k : UInt64) (line : List UInt8 → List UInt8) : Prop := ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (l o : List UInt8), Seg x i j l → l.length ≤ n → cells n x k i j o = o ++ line l
theorem cells_one (k : UInt64) (f : UInt8 → List UInt8) (hk : (k == 2 || k == 4 || k == 6) = false) (hf : ∀ (x : List UInt8) (b : UInt8) (o : List UInt8), cell x k b.toUInt64 o = o ++ f b) : Writes k fun l => l.flatMap fun b => 32 :: f b := by
  intro n; induction n with
  | zero => intro x i j l o _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [cells]
  | succ n ih =>
    intro x i j l o h hn
    cases l with
    | nil => rw [cells, if_pos (by simp [h.nil])]; simp
    | cons b l =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      rw [cells, if_neg (by simp [g1])]; simp only [hk, Bool.false_eq_true, if_false, g2, hf]
      rw [ih x _ j l _ g3 (by simpa using hn)]; simp [put]
theorem cells_two (k : UInt64) (f : Nat → List UInt8) (hk : (k == 2 || k == 4 || k == 6) = true) (hf : ∀ (x : List UInt8) (b : UInt64) (o : List UInt8), b.toNat < 65536 → cell x k b o = o ++ f b.toNat) : Writes k fun l => (pairsOf l).flatMap fun b => 32 :: f b := by
  intro n; induction n with
  | zero => intro x i j l o _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [cells, pairsOf]
  | succ n ih =>
    intro x i j l o h hn
    match l, h, hn with
    | [], h, _ => rw [cells, if_pos (by simp [h.nil])]; simp [pairsOf]
    | [a], h, _ =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      have ha := a.toNat_lt; have hle := h.le
      have i2 : ¬ i + 2 < j := by rw [lt64, UInt64.toNat_add]; simp at hle ⊢; omega
      have fin : ∀ o, cells n x k (i + 2) j o = o := fun o => by cases n <;> simp [cells, i2]
      rw [cells, if_neg (by simp [g1])]; simp only [hk, if_true, g2, g3.nil, if_false, UInt64.add_zero, fin]
      rw [hf _ _ _ (by simp; omega)]; simp [pairsOf, put]
    | a :: b :: l, h, hn =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      obtain ⟨k1, k2, k3, _⟩ := g3.cons
      have ha := a.toNat_lt; have hb := b.toNat_lt
      have e : (a.toUInt64 + b.toUInt64 * 256).toNat = a.toNat + b.toNat * 256 := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
      rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at k3
      rw [cells, if_neg (by simp [g1])]; simp only [hk, if_true, g2, k1, k2]
      rw [hf _ _ _ (by rw [e]; omega), e, ih x _ j l _ k3 (by simp at hn; omega)]; simp [pairsOf, put]
theorem byte32 (b : UInt8) : b.toUInt64.toNat < 2 ^ 32 := by have := b.toNat_lt; simp; omega
theorem no_entry {B : Type} (L : List (List UInt8 × B)) (a : List UInt8) (h : ∀ e ∈ L.map (·.1), a ≠ e) : L.lookup a = none := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    have : (a == e.1) = false := by rw [Bool.eq_false_iff]; simpa using h.1
    obtain ⟨e1, e2⟩ := e; simp only [List.lookup, this]; exact ih h.2
theorem format_names : formats.map (·.1) = [[111, 49], [111, 50], [120, 49], [120, 50], [117, 49], [117, 50], [99]] := rfl
theorem place_names : places.map (·.1) = [[100], [111], [120], [110]] := rfl
theorem format_eq {x p j a} (h : Seg x p j a) (h0 : rd x j = 0) (hz : 0 ∉ a) :
    match formats.lookup a with
    | some line => format x p ≠ 0 ∧ Writes (format x p) line
    | none => format x p = 0 := by
  have r := arg_rd a h h0
  have a1 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have w1 : Writes 1 _ := cells_one 1 (fun b => number1 .octal b.toNat) rfl fun x b o => based24 x 8 3 _ o (by decide) (byte32 b) (by decide)
  have w3 : Writes 3 _ := cells_one 3 (fun b => number1 .hex b.toNat) rfl fun x b o => based24 x 16 2 _ o (by decide) (byte32 b) (by decide)
  have w5 : Writes 5 _ := cells_one 5 (fun b => number1 .unsigned b.toNat) rfl fun x b o => decPad_eq x b.toUInt64 3 o (by decide)
  have w7 : Writes 7 _ := cells_one 7 character rfl char_eq
  have w2 : Writes 2 _ := cells_two 2 (number2 .octal) rfl fun x b o h => based24 x 8 6 b o (by decide) (by omega) (by decide)
  have w4 : Writes 4 _ := cells_two 4 (number2 .hex) rfl fun x b o h => based24 x 16 4 b o (by decide) (by omega) (by decide)
  have w6 : Writes 6 _ := cells_two 6 (number2 .unsigned) rfl fun x b o _ => decPad_eq x b 5 o (by decide)
  match a, r, h, hz with
  | [], r, h, _ => rw [format, h.nil_eq, h0, no_entry _ _ (by rw [format_names]; simp)]; simp
  | [c], r, h, _ =>
    have e0 : rd x p = c.toUInt64 := h.cons.2.1
    have e1 : rd x (p + 1) = 0 := r 1 (by simp)
    simp only [format, e0, e1]
    by_cases q : c = 99
    · subst q; exact ⟨by simp, w7⟩
    · have : (c.toUInt64 == 99) = false := by rw [Bool.eq_false_iff]; simpa [eqn] using q
      rw [no_entry _ _ (by rw [format_names]; simp [q])]; simp [this]
  | c :: d :: t, r, h, hz =>
    simp only [List.mem_cons, not_or] at hz
    have e0 : rd x p = c.toUInt64 := h.cons.2.1
    have e1 : rd x (p + 1) = d.toUInt64 := r 1 (by simp)
    have e2 : (rd x (p + 2) != 0) = decide (t ≠ []) := by
      have : rd x (p + 2) = (t.getD 0 0).toUInt64 := r 2 (by simp)
      rw [this]; cases t with
      | nil => rfl
      | cons b t => simp only [List.mem_cons, not_or] at hz; simp [zero8, Ne.symm hz.2.2.1]
    have d0 : ¬ d = 0 := Ne.symm hz.2.1
    simp only [format, e0, e1, e2]
    by_cases t0 : t = []
    · subst t0
      by_cases d1 : d = 49
      · subst d1
        by_cases c1 : c = 111
        · subst c1; exact ⟨by decide, w1⟩
        · by_cases c2 : c = 120
          · subst c2; exact ⟨by decide, w3⟩
          · by_cases c3 : c = 117
            · subst c3; exact ⟨by decide, w5⟩
            · rw [no_entry _ _ (by rw [format_names]; simp [c1, c2, c3])]; simp [eqn, c1, c2, c3]
      · by_cases d2 : d = 50
        · subst d2
          by_cases c1 : c = 111
          · subst c1; exact ⟨by decide, w2⟩
          · by_cases c2 : c = 120
            · subst c2; exact ⟨by decide, w4⟩
            · by_cases c3 : c = 117
              · subst c3; exact ⟨by decide, w6⟩
              · rw [no_entry _ _ (by rw [format_names]; simp [c1, c2, c3])]; simp [eqn, c1, c2, c3]
        · rw [no_entry _ _ (by rw [format_names]; simp [d1, d2])]; simp [eqn, d1, d2, d0, zero8]
    · rw [no_entry _ _ (by rw [format_names]; simp [t0])]; simp [t0, zero8, d0]
/-- the letter `a` of the program stands for `f` -/
def Places (a : UInt64) (f : Option (Nat → List UInt8)) : Prop := (a = 110 ↔ f = none) ∧ ∀ (x : List UInt8) (p : UInt64) (o : List UInt8), p.toNat < 2 ^ 32 → place x a p o = o ++ (match f with | some f => f p.toNat | none => [])
theorem place_o : Places 111 (some (zeros 8 7)) := ⟨by simp, fun x p o h => based24 x 8 7 p o (by decide) h (by decide)⟩
theorem place_eq {x p j a} (h : Seg x p j a) (h0 : rd x j = 0) (hz : 0 ∉ a) :
    match places.lookup a with
    | some f => Places (if rd x (p + 1) != 0 then 0 else rd x p) f ∧ ((if rd x (p + 1) != 0 then 0 else rd x p) = 100 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 111 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 120 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 110)
    | none => ¬ ((if rd x (p + 1) != 0 then 0 else rd x p) = 100 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 111 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 120 ∨ (if rd x (p + 1) != 0 then 0 else rd x p) = 110) := by
  have r := arg_rd a h h0
  match a, r, h, hz with
  | [], r, h, _ => have : rd x p = 0 := by rw [h.nil_eq, h0]
                   rw [this, no_entry _ _ (by rw [place_names]; simp)]; show ¬ _; split <;> simp
  | [c], r, h, _ =>
    have e0 : rd x p = c.toUInt64 := h.cons.2.1
    have e1 : rd x (p + 1) = 0 := r 1 (by simp)
    simp only [e0, e1, show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, if_false]
    by_cases c1 : c = 100
    · subst c1; exact ⟨⟨by simp, fun x p o h => based24 x 10 7 p o (by decide) h (by decide)⟩, by decide⟩
    · by_cases c2 : c = 111
      · subst c2; exact ⟨place_o, by decide⟩
      · by_cases c3 : c = 120
        · subst c3; exact ⟨⟨by simp, fun x p o h => based24 x 16 6 p o (by decide) h (by decide)⟩, by decide⟩
        · by_cases c4 : c = 110
          · subst c4; exact ⟨⟨by simp, fun x p o h => by simp [place]⟩, by decide⟩
          · rw [no_entry _ _ (by rw [place_names]; simp [c1, c2, c3, c4])]; simp [eqn, c1, c2, c3, c4]
  | c :: d :: t, r, h, hz =>
    simp only [List.mem_cons, not_or] at hz
    have e1 : rd x (p + 1) = d.toUInt64 := r 1 (by simp)
    rw [no_entry _ _ (by rw [place_names]; simp)]; simp [e1, zero8, Ne.symm hz.2.1]
/-- `pre` is what was read before; `before` is its last 16 bytes -/
theorem go_eq (all : Bool) {k a line f} (hk : Writes k line) (ha : Places a f) (n : Nat) : ∀ (x : List UInt8) (b i e : UInt64) (pre l o : List UInt8) (before : Option (List UInt8)) (star : Bool), Seg x b i pre → Seg x i e l → l.length < n →
    pre.length % 16 = 0 → (∀ w, before = some w ↔ 16 ≤ pre.length ∧ w = pre.drop (pre.length - 16)) →
    go n x k a (if all then 1 else 0) b i e (if star then 1 else 0) o = o ++ dump all line f pre.length before star l := by
  induction n with
  | zero => intro x b i e pre l o before star _ _ hn; omega
  | succ n ih =>
    intro x b i e pre l o before star hp h hn mult hb
    have hpz := hp.size; have hle := h.le; have hpl := hp.le
    obtain ⟨a1, a2⟩ := ha
    rw [go, dump.eq_def]
    by_cases h0 : l = []
    · subst h0
      rw [if_pos (by simp [h.nil]), dif_pos rfl, a2 _ _ _ (by omega), hpz]
      cases f with
      | none => simp [a1]
      | some f => have : ¬ a = 110 := fun q => by simpa using a1.1 q
                  simp [this, put]
    · rw [if_neg (by simp [h.pos h0]), dif_neg h0]
      obtain ⟨j, j1, j2⟩ := (h.of_eq (List.take_append_drop 16 l).symm).append
      have hs := h.size
      have hj1 := j1.le; simp only [List.length_take] at hj1
      have hl0 := List.length_pos_iff.2 h0
      have short : (e - i < 16) = (l.length < 16) := by rw [lt64, hs]; rfl
      have hj : (if e - i < 16 then e else i + 16) = j := by
        apply UInt64.toNat_inj.1; simp only [short]; split
        · omega
        · rw [UInt64.toNat_add]; simp; omega
      have hpl' : (pre ++ l.take 16).length = pre.length + (l.take 16).length := List.length_append ..
      have pj := hp.join j1
      -- the line before
      have same16 : (if (if all then 1 else 0 : UInt64) == 1 || i == b || e - i < 16 then 0 else same 16 x (i - 16) i i j) = if ¬ all ∧ 16 ≤ l.length ∧ before = some (l.take 16) then 1 else 0 := by
        simp only [bit, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, short]
        by_cases q : all = true
        · simp [q]
        · by_cases q2 : l.length < 16
          · rw [if_pos (.inr q2), if_neg (by omega)]
          · by_cases q3 : i = b
            · rw [if_pos (.inl (.inr q3)), if_neg]; rintro ⟨_, _, r⟩
              have := ((hb _).1 r).1; rw [q3] at hpl; omega
            · have hm := mult; have : pre.length ≠ 0 := fun r => q3 (UInt64.toNat_inj.1 (by omega))
              have h16 : 16 ≤ pre.length := by omega
              rw [if_neg (by simp [q, q3, q2])]
              obtain ⟨v, v1, v2⟩ := (hp.of_eq (List.take_append_drop (pre.length - 16) pre).symm).append
              have hv : i - 16 = v := UInt64.toNat_inj.1 (by have := v1.le; simp only [List.length_take] at this; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega)
              rw [hv, same_eq _ 16 x v i i j _ v2 j1 (by simp; omega)]
              have : before = some (pre.drop (pre.length - 16)) := (hb _).2 ⟨h16, rfl⟩
              rw [this]; simp only [q, Option.some.injEq, not_false_eq_true, true_and, show 16 ≤ l.length by omega]; simp
      simp only [hj, same16]
      by_cases q : ¬ all ∧ 16 ≤ l.length ∧ before = some (l.take 16)
      · have h16 := ((hb _).1 q.2.2).1
        have l16 : (l.take 16).length = 16 := by simp; omega
        rw [if_pos q, if_neg (by decide), if_pos q]
        refine (ih x b j e (pre ++ l.take 16) (l.drop 16) _ before true pj j2 (by simp; omega) (by omega) ?_).trans ?_
        rotate_left
        · rw [hpl', l16]; cases star <;> simp [put]
        · intro w; rw [q.2.2, hpl', l16]
          rw [show pre.length + 16 - 16 = pre.length by omega, List.drop_left]
          exact ⟨fun r => ⟨by omega, (Option.some.inj r).symm⟩, fun r => by rw [r.2]⟩
      · rw [if_neg q, if_pos (show ((0 : UInt64) == 0) = true from rfl), if_neg q, hk 16 x i j _ _ j1 (by simp; omega), a2 _ _ _ (by omega), hpz]
        by_cases r16 : 16 ≤ l.length
        · have l16 : (l.take 16).length = 16 := by simp; omega
          refine (ih x b j e (pre ++ l.take 16) (l.drop 16) _ (some (l.take 16)) false pj j2 (by simp; omega) (by omega) ?_).trans ?_
          rotate_left
          · rw [hpl']; simp [put]
          · intro w; rw [hpl', l16, show pre.length + 16 - 16 = pre.length by omega, List.drop_left]
            exact ⟨fun r => ⟨by omega, (Option.some.inj r).symm⟩, fun r => by rw [r.2]⟩
        · -- the last line, a short one
          have d0 : l.drop 16 = [] := List.drop_eq_nil_of_le (by omega)
          rw [d0] at j2 ⊢
          have je := j2.nil_eq; subst je
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          have pz := pj.size
          rw [go, if_pos (by simp), dump.eq_def, dif_pos rfl, a2 _ _ _ (by have := pj.le; omega), pz, hpl']
          cases f with
          | none => simp [a1, put]
          | some f => have : ¬ a = 110 := fun q => by simpa using a1.1 q
                      simp [this, put]
theorem od_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x766362) (w := 0x7441) (F := [98, 99, 118]) (W := [65, 116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  have run : ∀ (all : Bool) (k a : UInt64) (line f), Writes k line → Places a f → go (len' x) x k a (if all then 1 else 0) (argsEnd x) (argsEnd x) (len x) 0 (put [] 0) = 0 :: dump all line f 0 none false inp := by
    intro all k a line f hk ha
    have hh := hi.le; have hp := hb.le; have one : (1 : UInt64).toNat = 1 := rfl
    exact go_eq all hk ha (len' x) x _ _ _ [] inp [0] none false (Seg.none hi.1 (by omega)) hi (by unfold len'; omega) (by simp) (by simp)
  rw [m, spec]
  rcases (op 0).start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, ho⟩
  · rw [ho] at op ⊢
    have fl : ∀ q : UInt8, (optVal x q.toUInt64 = 0) = (has q l = false) := fun q => propext ((op q).given.trans (by simp [has]))
    have f0 := fl 65; have f1 := fl 116; have f2 := fl 99; have f3 := fl 98; have f4 := (op 118).flag
    have h1 : (optOf x 0x766362 0x7441 0).ops = argsEnd x := h1
    have w1 := fun a (hv : valueOf 116 l = some a) => (op 116).value hv (by decide)
    have w0 := fun a (hv : valueOf 65 l = some a) => (op 65).value hv (by decide)
    have f4 : (if optVal x 118 == 0 then 0 else 1 : UInt64) = if has 118 l then 1 else 0 := f4
    have f0 : (optVal x 65 = 0) = (has 65 l = false) := f0
    have f1 : (optVal x 116 = 0) = (has 116 l = false) := f1
    have f2 : (optVal x 99 = 0) = (has 99 l = false) := f2
    have f3 : (optVal x 98 = 0) = (has 98 l = false) := f3
    have w1 : ∀ a, valueOf 116 l = some a → optVal x 116 ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (optVal x 116) j a ∧ rd x j = 0 := w1
    have w0 : ∀ a, valueOf 65 l = some a → optVal x 65 ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (optVal x 65) j a ∧ rd x j = 0 := w0
    have e : only (some (l, ([] : List (List UInt8)))) = some l := rfl
    have hplace : match places.lookup ((valueOf 65 l).getD [111]) with
        | some f => ∃ a, (if optVal x 65 = 0 then 111 else if rd x (optVal x 65 + 1) != 0 then 0 else rd x (optVal x 65) : UInt64) = a ∧ Places a f ∧ (a = 100 ∨ a = 111 ∨ a = 120 ∨ a = 110)
        | none => ¬ ((if optVal x 65 = 0 then 111 else if rd x (optVal x 65 + 1) != 0 then 0 else rd x (optVal x 65) : UInt64) = 100 ∨ (if optVal x 65 = 0 then 111 else if rd x (optVal x 65 + 1) != 0 then 0 else rd x (optVal x 65) : UInt64) = 111 ∨
          (if optVal x 65 = 0 then 111 else if rd x (optVal x 65 + 1) != 0 then 0 else rd x (optVal x 65) : UInt64) = 120 ∨ (if optVal x 65 = 0 then 111 else if rd x (optVal x 65 + 1) != 0 then 0 else rd x (optVal x 65) : UInt64) = 110) := by
      cases hv : valueOf 65 l with
      | none => rw [if_pos (by rw [f0]; simp [has, hv])]; exact ⟨111, rfl, place_o, by decide⟩
      | some a =>
        obtain ⟨n0, a0, j, a1, a2⟩ := w0 a hv
        have := place_eq a1 a2 a0
        simp only [if_neg n0, Option.getD_some]
        cases hq : places.lookup a with
        | none => rw [hq] at this; exact this
        | some f => rw [hq] at this; exact ⟨_, rfl, this.1, this.2⟩
    have hform : ¬ (has 116 l ∧ has 99 l ∨ has 116 l ∧ has 98 l ∨ has 99 l ∧ has 98 l) →
        match formats.lookup ((if has 116 l then valueOf 116 l else if has 99 l then some [99] else if has 98 l then some [111, 49] else some [111, 50]).getD []) with
        | some line => ∃ k, (if has 116 l = true then format x (optVal x 116) else if has 99 l = true then 7 else if has 98 l = true then 1 else 2 : UInt64) = k ∧ k ≠ 0 ∧ Writes k line
        | none => (if has 116 l = true then format x (optVal x 116) else if has 99 l = true then 7 else if has 98 l = true then 1 else 2 : UInt64) = 0 := by
      intro _
      -- a format that the program knows by its name
      have known : ∀ (a : List UInt8) (k : UInt64), 0 ∉ a → a.length < 100 → format (a ++ [0]) 0 = k → match formats.lookup a with | some line => ∃ k', k = k' ∧ k' ≠ 0 ∧ Writes k' line | none => k = 0 := by
        intro a k ha hn hk
        have sg : Seg (a ++ [0]) 0 a.length.toUInt64 a := ⟨by simp; omega, by simp [Nat.mod_eq_of_lt (show a.length < 18446744073709551616 by omega)], by simp; omega, by simp; omega⟩
        have := format_eq sg (by rw [rd_at _ _ (by simp; omega)]; simp [Nat.mod_eq_of_lt (show a.length < 18446744073709551616 by omega)]) ha
        rw [hk] at this
        cases hq : formats.lookup a with
        | none => rw [hq] at this; exact this
        | some line => rw [hq] at this; exact ⟨k, rfl, this.1, this.2⟩
      by_cases c1 : has 116 l = true
      · simp only [if_pos c1]
        obtain ⟨a, hv⟩ := Option.isSome_iff_exists.1 c1
        obtain ⟨_, a0, j, a1, a2⟩ := w1 a hv
        have := format_eq a1 a2 a0
        rw [hv, Option.getD_some]
        cases hq : formats.lookup a with
        | none => rw [hq] at this; exact this
        | some line => rw [hq] at this; exact ⟨_, rfl, this.1, this.2⟩
      · simp only [if_neg c1]
        by_cases c2 : has 99 l = true
        · simp only [if_pos c2]; exact known [99] 7 (by decide) (by decide) (by decide)
        · simp only [if_neg c2]
          by_cases c3 : has 98 l = true
          · simp only [if_pos c3]; exact known [111, 49] 1 (by decide) (by decide) (by decide)
          · simp only [if_neg c3]; exact known [111, 50] 2 (by decide) (by decide) (by decide)
    simp only [h1, e, bne_self_eq_false, Bool.false_eq_true, if_false, f4]
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, f1, f2, f3, Bool.not_eq_false]
    simp only [bne_iff_ne, ne_eq] at hplace
    by_cases c : has 116 l = true ∧ has 99 l = true ∨ has 116 l = true ∧ has 98 l = true ∨ has 99 l = true ∧ has 98 l = true
    · rw [if_pos (or_assoc.2 c), if_pos c]; rfl
    · rw [if_neg (fun q => c (or_assoc.1 q)), if_neg c]
      have hform := hform c
      cases q1 : formats.lookup ((if has 116 l then valueOf 116 l else if has 99 l then some [99] else if has 98 l then some [111, 49] else some [111, 50]).getD []) with
      | none => rw [q1] at hform; rw [if_pos (.inl hform)]; rfl
      | some line =>
        rw [q1] at hform; obtain ⟨k, k1, k2, k3⟩ := hform
        cases q2 : places.lookup ((valueOf 65 l).getD [111]) with
        | none => rw [q2] at hplace; rw [if_pos (.inr (by simpa only [not_or, and_assoc] using hplace))]; rfl
        | some f =>
          rw [q2] at hplace; obtain ⟨a, a1, a2, a3⟩ := hplace
          rw [k1, a1, if_neg (by rintro (r | ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩) <;> first | exact k2 r | (rcases a3 with a3 | a3 | a3 | a3 <;> contradiction))]
          exact run (has 118 l) k a line f k3 a2
  · have h1 : ((optOf x 0x766362 0x7441 0).ops != argsEnd x) = true := h1
    rw [ho, if_pos h1]; rfl
