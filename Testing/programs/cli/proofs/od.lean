-- uses: Text AllOpts Print Same Slice
/-! ## What `od` writes -/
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
/-- the names of the characters 0 .. 32 -/
def nameList : List (List UInt8) := [
  [110, 117, 108],
  [115, 111, 104],
  [115, 116, 120],
  [101, 116, 120],
  [101, 111, 116],
  [101, 110, 113],
  [97, 99, 107],
  [98, 101, 108],
  [32, 98, 115],
  [32, 104, 116],
  [32, 110, 108],
  [32, 118, 116],
  [32, 102, 102],
  [32, 99, 114],
  [32, 115, 111],
  [32, 115, 105],
  [100, 108, 101],
  [100, 99, 49],
  [100, 99, 50],
  [100, 99, 51],
  [100, 99, 52],
  [110, 97, 107],
  [115, 121, 110],
  [101, 116, 98],
  [99, 97, 110],
  [32, 101, 109],
  [115, 117, 98],
  [101, 115, 99],
  [32, 102, 115],
  [32, 103, 115],
  [32, 114, 115],
  [32, 117, 115],
  [32, 115, 112]]
/-- -t a: the low 7 bits as a name, three wide -/
def namedChar (b : UInt8) : List UInt8 :=
  let c := b.toNat % 128
  if c < 33 then nameList.getD c [] else if c = 127 then [100, 101, 108] else [32, 32, c.toUInt8]
inductive Kind where | octal | signed | unsigned | hex | chars | names
deriving DecidableEq
/-- a type: its kind and the bytes of one number -/
abbrev Ty := Kind × Nat
/-- the number in bytes, the first one lowest -/
def valueIn (l : List UInt8) : Nat := l.foldr (fun b v => b.toNat + 256 * v) 0
/-- the widthOf of a number of the type -/
def widthOf : Kind → Nat → Nat
  | .chars, _ => 3
  | .names, _ => 3
  | .hex, s => 2 * s
  | .octal, s => if s = 1 then 3 else if s = 2 then 6 else if s = 4 then 11 else 22
  | .unsigned, s => if s = 1 then 3 else if s = 2 then 5 else if s = 4 then 10 else 20
  | .signed, s => if s = 1 then 4 else if s = 2 then 6 else if s = 4 then 11 else 20
/-- the textOf of the bytes `g` (at most `s`; missing ones are 0) -/
def textOf (k : Kind) (s : Nat) (g : List UInt8) : List UInt8 :=
  let v := valueIn g
  match k with
  | .octal => zeros 8 (widthOf k s) v
  | .hex => zeros 16 (widthOf k s) v
  | .unsigned => padded (widthOf k s) v
  | .signed => if v < 2 ^ (8 * s - 1) then padded (widthOf k s) v else
      let d := 45 :: digits (2 ^ (8 * s) - v)
      List.replicate (widthOf k s - d.length) 32 ++ d
  | .chars => character (g.getD 0 0)
  | .names => namedChar (g.getD 0 0)
/-- the numbersOf of a line: `f` fit into a block, `q` of them are left; `pad` spaces are shared among the `f` -/
def numbersOf (k : Kind) (s f pad : Nat) (q : Nat) (l : List UInt8) : List UInt8 :=
  if h : l = [] ∨ s = 0 then [] else List.replicate (pad * q / f - pad * (q - 1) / f + 1) 32 ++ textOf k s (l.take s) ++ numbersOf k s f pad (q - 1) (l.drop s)
termination_by l.length
decreasing_by (have := List.length_pos_iff.2 (fun e => h (.inl e)); have := Nat.pos_of_ne_zero (fun e => h (.inr e)); simp; omega)
/-- the widthOf of the line of a full block -/
def lineW (t : Ty) : Nat := 16 / t.2 * (widthOf t.1 t.2 + 1)
def widestOf (ts : List Ty) : Nat := ts.foldl (fun r t => max r (lineW t)) 0
/-- one line for each type; `lead` is in front of the first one, `blank` in front of the others -/
def rows (B : Nat) (block : List UInt8) (blank : List UInt8) : List Ty → List UInt8 → List UInt8
  | [], _ => []
  | t :: ts, lead => lead ++ numbersOf t.1 t.2 (16 / t.2) (B - lineW t) (16 / t.2) block ++ [10] ++ rows B block blank ts blank
/-- the lines from the place `p` on. `before` is the block before this one; if this one is the same, there is a `*` (42) instead, but only the first time (`star`) -/
def dump (all : Bool) (line : List UInt8 → Nat → List UInt8) (last : Nat → List UInt8) (p : Nat) (before : Option (List UInt8)) (star : Bool) (l : List UInt8) : List UInt8 :=
  if h : l = [] then last p else
  if ¬ all ∧ 16 ≤ l.length ∧ before = some (l.take 16) then (if star then [] else [42, 10]) ++ dump all line last (p + 16) before true (l.drop 16)
  else line (l.take 16) p ++ dump all line last (p + (l.take 16).length) (some (l.take 16)) false (l.drop 16)
termination_by l.length
decreasing_by all_goals (have := List.length_pos_iff.2 h; simp; omega)
/-- the place in front of a line, and the spaces where it is left out; the letters are d, o, x, n -/
structure Front where
  front : Nat → List UInt8
  blank : List UInt8
  last : Nat → List UInt8
def placeOf (f : Nat → List UInt8) (w : Nat) : Front := ⟨f, List.replicate w 32, fun p => f p ++ [10]⟩
def places : List (List UInt8 × Front) := [([100], placeOf (zeros 10 7) 7), ([111], placeOf (zeros 8 7) 7), ([120], placeOf (zeros 16 6) 6), ([110], ⟨fun _ => [], [], fun _ => []⟩)]
/-! ## The types and the numbersOf of the options -/
/-- the letters o d u x -/
def kindIn (c : UInt8) : Option Kind := if c = 111 then some .octal else if c = 100 then some .signed else if c = 117 then some .unsigned else if c = 120 then some .hex else none
/-- 1 2 4 8, and C S I L -/
def sizeIn (c : UInt8) : Option Nat := if c = 49 ∨ c = 67 then some 1 else if c = 50 ∨ c = 83 then some 2 else if c = 52 ∨ c = 73 then some 4 else if c = 56 ∨ c = 76 then some 8 else none
/-- the types of a type string; 99 is `c`, 97 `a`. No size: 4 -/
def typesOf : List UInt8 → Option (List Ty)
  | [] => some []
  | c :: l =>
    if c = 99 then (typesOf l).map ((.chars, 1) :: ·) else
    if c = 97 then (typesOf l).map ((.names, 1) :: ·) else
    match kindIn c with
    | none => none
    | some k => match h : l with
      | [] => some [(k, 4)]
      | d :: r => match sizeIn d with
        | some s => (typesOf r).map ((k, s) :: ·)
        | none => (typesOf (d :: r)).map ((k, 4) :: ·)
termination_by l => l.length
decreasing_by all_goals simp_all <;> omega
/-- what -b -c -d -o -s -x stand for -/
def short (c : UInt8) : Option Ty :=
  if c = 98 then some (.octal, 1) else if c = 99 then some (.chars, 1) else if c = 100 then some (.unsigned, 2) else if c = 111 then some (.octal, 2) else
  if c = 115 then some (.signed, 2) else if c = 120 then some (.hex, 2) else none
/-- the types of all options, in their order; 116 is `t` -/
def allTypes : List (UInt8 × List UInt8) → Option (List Ty)
  | [] => some []
  | (c, a) :: l => (if c = 116 then typesOf a else some (short c).toList).bind fun ts => (allTypes l).map (ts ++ ·)
def digitIn (c : UInt8) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c.toNat - 87) else if 65 ≤ c ∧ c ≤ 70 then some (c.toNat - 55) else none
/-- the digits to base `b` in front, and the rest -/
def digitsIn (b : Nat) : Nat → List UInt8 → Nat × List UInt8
  | v, [] => (v, [])
  | v, c :: l => match digitIn c with
    | some d => if d < b then digitsIn b (v * b + d) l else (v, c :: l)
    | none => (v, c :: l)
/-- nothing, b, k, m -/
def units : List (List UInt8 × Nat) := [([], 1), ([98], 512), ([107], 1024), ([109], 1048576)]
def numberIn (b : Nat) (r : List UInt8) : Option (Nat × Nat) :=
  let p := digitsIn b 0 r
  if p.2.length = r.length then none else (units.lookup p.2).map (p.1, ·)
/-- SKIP and COUNT: the number and its unit. Hexadecimal behind 0x (48 120) or 0X, octal behind a 0 -/
def numberParts : List UInt8 → Option (Nat × Nat)
  | [] => numberIn 10 []
  | c :: l => if c = 48 then (match l with
      | d :: r => if d = 120 ∨ d = 88 then numberIn 16 r else numberIn 8 (c :: l)
      | [] => numberIn 8 (c :: l)) else numberIn 10 (c :: l)
def numberOf (a : List UInt8) : Option Nat := (numberParts a).map fun p => p.1 * p.2
/-- the letters of the options: 98 99 100 111 115 118 120 (`bcdosvx`) without a valueIn, 65 `A`, 106 `j`, 78 `N`, 116 `t` with one -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [98, 99, 100, 111, 115, 118, 120] [65, 106, 78, 116] [] args with
  | some (l, []) =>
    match allTypes l, places.lookup ((valueOf 65 l).getD [111]), numberOf ((valueOf 106 l).getD [48]), (match valueOf 78 l with | none => some inp.length | some a => numberOf a) with
    | some ts, some place, some skip, some most =>
      if inp.length < skip then (1, []) else
      let ts := if ts = [] then [(Kind.octal, 2)] else ts
      (0, dump (has 118 l) (fun block p => rows (widestOf ts) block place.blank ts (place.front p)) place.last skip none false ((inp.drop skip).take most))
    | _, _, _, _ => (1, [])
  | _ => (1, [])
/-! ## The numbers -/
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
theorem byte32 (b : UInt8) : b.toUInt64.toNat < 2 ^ 32 := by have := b.toNat_lt; simp; omega
theorem based24 (x : List UInt8) (b w k : UInt64) (o : List UInt8) (hb : 2 ≤ b.toNat ∧ b.toNat ≤ 16) (h : k.toNat < 2 ^ 32) (hw : 0 < w.toNat ∧ w.toNat ≤ 32) : based 32 x b w k o = o ++ zeros b.toNat w.toNat k.toNat := by
  rw [based_eq x b hb 32 w k o h hw.2, if_neg (fun q => by rw [q.1] at hw; exact absurd hw.1 (by decide))]
theorem no_entry {B : Type} (L : List (List UInt8 × B)) (a : List UInt8) (h : ∀ e ∈ L.map (·.1), a ≠ e) : L.lookup a = none := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    have : (a == e.1) = false := by rw [Bool.eq_false_iff]; simpa using h.1
    obtain ⟨e1, e2⟩ := e; simp only [List.lookup, this]; exact ih h.2
theorem based64 (x : List UInt8) (b w k : UInt64) (o : List UInt8) (hb : 2 ≤ b.toNat ∧ b.toNat ≤ 16) (hw : 0 < w.toNat ∧ w.toNat ≤ 64) : based 64 x b w k o = o ++ zeros b.toNat w.toNat k.toNat := by
  rw [based_eq x b hb 64 w k o (UInt64.toNat_lt k) hw.2, if_neg (fun q => by rw [q.1] at hw; exact absurd hw.1 (by decide))]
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
    · rw [based_eq _ _ (by decide) 32 _ _ _ (by simp; omega) (by decide), if_neg (by simp)]; simp
theorem name_bytes (b : UInt8) : (let w := nameOf (b.toUInt64 &&& 127); [(w &&& 255).toUInt8, ((w >>> 8) &&& 255).toUInt8, (w >>> 16).toUInt8]) = namedChar b :=
  allBytes (P := fun b => (let w := nameOf (b.toUInt64 &&& 127); [(w &&& 255).toUInt8, ((w >>> 8) &&& 255).toUInt8, (w >>> 16).toUInt8]) = namedChar b) (by decide) b
theorem named_eq (b : UInt8) (o : List UInt8) : named b.toUInt64 o = o ++ namedChar b := by
  rw [← name_bytes b]; simp [named, put]
theorem load_eq (g : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j g → g.length ≤ n → g.length ≤ 8 → (load n x i j).toNat = valueIn g ∧ valueIn g < 256 ^ g.length := by
  induction g with
  | nil => intro n x i j h _ _; cases n <;> simp [load, h.nil, valueIn]
  | cons b g ih =>
    intro n x i j h hn h8
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hn h8
      obtain ⟨r1, r2⟩ := ih n x (i + 1) j g3 (by omega) (by omega)
      have hb := b.toNat_lt
      have v : valueIn (b :: g) = b.toNat + 256 * valueIn g := rfl
      have p : 256 ^ g.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have b7 : valueIn g < 72057594037927936 := Nat.lt_of_lt_of_le r2 (Nat.le_trans p (by decide))
      refine ⟨?_, ?_⟩
      · rw [load, if_pos g1, g2, v, UInt64.toNat_add, UInt64.toNat_mul, r1]; simp; omega
      · rw [v, List.length_cons, Nat.pow_succ]; omega
/-! ## The types -/
def Kind.code : Kind → Nat | .octal => 1 | .signed => 2 | .unsigned => 3 | .hex => 4 | .chars => 5 | .names => 6
def code (t : Ty) : UInt64 := (16 * t.1.code + t.2).toUInt64
def Fits (t : Ty) : Prop := (t.2 = 1 ∨ t.2 = 2 ∨ t.2 = 4 ∨ t.2 = 8) ∧ (t.1 = .chars ∨ t.1 = .names → t.2 = 1)
theorem code_facts (t : Ty) (h : Fits t) : code t % 16 = t.2.toUInt64 ∧ code t / 16 = t.1.code.toUInt64 ∧ width (code t / 16) (code t % 16) = (widthOf t.1 t.2).toUInt64 ∧ (code t == 0) = false := by
  obtain ⟨k, s⟩ := t
  rcases h.1 with r | r | r | r <;> simp only at r <;> subst r <;> cases k <;> decide
theorem kind_eq (c : UInt8) : kindOf c.toUInt64 = ((kindIn c).map (·.code.toUInt64)).getD 0 ∧ ∀ k, kindIn c = some k → k ≠ .chars ∧ k ≠ .names := by
  refine ⟨allBytes (P := fun c => kindOf c.toUInt64 = ((kindIn c).map (·.code.toUInt64)).getD 0) (by decide) c, fun k h => ?_⟩
  unfold kindIn at h
  by_cases a : c = 111
  · rw [if_pos a] at h; cases h; decide
  rw [if_neg a] at h
  by_cases b : c = 100
  · rw [if_pos b] at h; cases h; decide
  rw [if_neg b] at h
  by_cases d : c = 117
  · rw [if_pos d] at h; cases h; decide
  rw [if_neg d] at h
  by_cases e : c = 120
  · rw [if_pos e] at h; cases h; decide
  rw [if_neg e] at h; cases h
theorem bytes_eq (c : UInt8) : bytesOf c.toUInt64 = ((sizeIn c).map (·.toUInt64)).getD 0 :=
  allBytes (P := fun c => bytesOf c.toUInt64 = ((sizeIn c).map (·.toUInt64)).getD 0) (by decide) c
theorem size_cases {c s} (h : sizeIn c = some s) : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8 := by
  unfold sizeIn at h
  by_cases a : c = 49 ∨ c = 67
  · rw [if_pos a] at h; cases h; simp
  rw [if_neg a] at h
  by_cases b : c = 50 ∨ c = 83
  · rw [if_pos b] at h; cases h; simp
  rw [if_neg b] at h
  by_cases d : c = 52 ∨ c = 73
  · rw [if_pos d] at h; cases h; simp
  rw [if_neg d] at h
  by_cases e : c = 56 ∨ c = 76
  · rw [if_pos e] at h; cases h; simp
  rw [if_neg e] at h; cases h
/-- a type string at `i`: its types are appended, or a 0 among other things -/
def Appends (r : Buf) (acc : Buf) (o : Option (List Ty)) (n : Nat) : Prop :=
  ∃ u, r = acc ++ u ∧ u.length ≤ n ∧ match o with | some ts => u = ts.map code ∧ (∀ t ∈ ts, Fits t) | none => 0 ∈ u
theorem Appends.more {r acc o n m} (t : Ty) (ht : Fits t) (h : Appends r (bpush acc (code t)) o n) (hm : n + 1 ≤ m) : Appends r acc (o.map (t :: ·)) m := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨code t :: u, by rw [h1]; simp [bpush], by simp; omega, ?_⟩
  cases o with
  | none => exact List.mem_cons_of_mem _ h3
  | some ts => exact ⟨by simp [h3.1], fun a m => by rcases List.mem_cons.1 m with q | q <;> first | exact q ▸ ht | exact h3.2 a q⟩
theorem types_eq (N : Nat) : ∀ (a : List UInt8), a.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (acc : Buf), 0 ∉ a → Seg x i j a → rd x j = 0 → a.length ≤ n →
    Appends (types n x i acc) acc (typesOf a) a.length := by
  have stop : ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (acc : Buf), Seg x i j [] → rd x j = 0 → types n x i acc = acc := by
    intro n x i j acc h hj; cases n <;> simp [types, h.nil_eq, hj]
  induction N with
  | zero =>
    intro a hl n x i j acc _ h hj _
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [stop n x i j acc h hj, typesOf]; exact ⟨[], by simp, by simp, rfl, by simp⟩
  | succ N ih =>
    intro a hl n x i j acc h0 h hj hn
    match a, hl, h0, h, hn with
    | [], _, _, h, _ => rw [stop n x i j acc h hj, typesOf]; exact ⟨[], by simp, by simp, rfl, by simp⟩
    | c :: l, hl, h0, h, hn =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      simp only [List.mem_cons, not_or] at h0
      simp only [List.length_cons] at hl hn
      have nz : (rd x i == 0) = false := by rw [g2]; simp [zero8, Ne.symm h0.1]
      have e99 : (rd x i == 99) = decide (c = 99) := by rw [g2]; exact allBytes (P := fun c => (c.toUInt64 == 99) = decide (c = 99)) (by decide) c
      have e97 : (rd x i == 97) = decide (c = 97) := by rw [g2]; exact allBytes (P := fun c => (c.toUInt64 == 97) = decide (c = 97)) (by decide) c
      rw [types, typesOf.eq_def]; simp only [nz, Bool.false_eq_true, if_false, e99, e97, decide_eq_true_eq]
      by_cases c9 : c = 99
      · rw [if_pos c9, if_pos c9]
        exact Appends.more (.chars, 1) ⟨.inl rfl, fun _ => rfl⟩ (ih l (by omega) n x _ j (bpush acc 81) h0.2 g3 hj (by omega)) (by simp)
      rw [if_neg c9, if_neg c9]
      by_cases c7 : c = 97
      · rw [if_pos c7, if_pos c7]
        exact Appends.more (.names, 1) ⟨.inl rfl, fun _ => rfl⟩ (ih l (by omega) n x _ j (bpush acc 97) h0.2 g3 hj (by omega)) (by simp)
      rw [if_neg c7, if_neg c7]
      obtain ⟨k1, k2⟩ := kind_eq c
      rw [g2, k1]
      cases hk : kindIn c with
      | none =>
        simp only [Option.map_none, Option.getD_none, beq_self_eq_true, if_true]
        exact ⟨[0], rfl, by simp, by simp⟩
      | some k =>
        have kk := k2 k hk
        have knz : (k.code.toUInt64 == 0) = false := by cases k <;> rfl
        simp only [Option.map_some, Option.getD_some, knz, Bool.false_eq_true, if_false]
        have four : Fits (k, 4) := ⟨.inr (.inr (.inl rfl)), fun q => by rcases q with q | q <;> first | exact absurd q kk.1 | exact absurd q kk.2⟩
        have c4 : k.code.toUInt64 * 16 + 4 = code (k, 4) := by cases k <;> rfl
        cases l with
        | nil =>
          have e : rd x (i + 1) = 0 := by rw [g3.nil_eq, hj]
          rw [e, show bytesOf 0 = 0 from rfl]; simp only [beq_self_eq_true, if_true, c4]
          rw [stop n x (i + 1) j _ g3 hj]
          exact ⟨[code (k, 4)], rfl, by simp, rfl, by simpa using four⟩
        | cons d r =>
          obtain ⟨m1, m2, m3, _⟩ := g3.cons
          simp only [List.mem_cons, not_or] at h0
          simp only [List.length_cons] at hl hn
          rw [m2, bytes_eq]
          cases hs : sizeIn d with
          | none =>
            simp only [hs, Option.map_none, Option.getD_none, beq_self_eq_true, if_true, c4]
            exact Appends.more (k, 4) four (ih (d :: r) (by simp; omega) n x _ j _ (by simp only [List.mem_cons, not_or]; exact h0.2) g3 hj (by simp; omega)) (Nat.le_refl _)
          | some s =>
            have sc := size_cases hs
            have snz : (s.toUInt64 == 0) = false := by rcases sc with rfl | rfl | rfl | rfl <;> rfl
            have fs : Fits (k, s) := ⟨sc, fun q => by rcases q with q | q <;> first | exact absurd q kk.1 | exact absurd q kk.2⟩
            have cs : k.code.toUInt64 * 16 + s.toUInt64 = code (k, s) := by rcases sc with rfl | rfl | rfl | rfl <;> cases k <;> rfl
            have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
            rw [i2] at m3
            simp only [hs, Option.map_some, Option.getD_some, snz, Bool.false_eq_true, if_false, cs]
            exact Appends.more (k, s) fs (ih r (by omega) n x _ j _ h0.2.2 m3 hj (by omega)) (Nat.le_succ _)
theorem short_eq (c : UInt8) : shortCode c.toUInt64 = ((short c).map code).getD 0 ∧ ∀ t, short c = some t → Fits t ∧ (code t == 0) = false := by
  refine ⟨allBytes (P := fun c => shortCode c.toUInt64 = ((short c).map code).getD 0) (by decide) c, fun t h => ?_⟩
  have : ∀ c : UInt8, ∀ t, short c = some t → (t.2 = 1 ∨ t.2 = 2) ∧ (t.1 = .chars ∨ t.1 = .names → t.2 = 1) := by
    intro c t h
    unfold short at h
    by_cases a : c = 98
    · rw [if_pos a] at h; cases h; exact ⟨.inl rfl, fun _ => rfl⟩
    rw [if_neg a] at h
    by_cases b : c = 99
    · rw [if_pos b] at h; cases h; exact ⟨.inl rfl, fun _ => rfl⟩
    rw [if_neg b] at h
    by_cases d : c = 100
    · rw [if_pos d] at h; cases h; exact ⟨.inr rfl, fun q => by simp at q⟩
    rw [if_neg d] at h
    by_cases e : c = 111
    · rw [if_pos e] at h; cases h; exact ⟨.inr rfl, fun q => by simp at q⟩
    rw [if_neg e] at h
    by_cases f : c = 115
    · rw [if_pos f] at h; cases h; exact ⟨.inr rfl, fun q => by simp at q⟩
    rw [if_neg f] at h
    by_cases g : c = 120
    · rw [if_pos g] at h; cases h; exact ⟨.inr rfl, fun q => by simp at q⟩
    rw [if_neg g] at h; cases h
  obtain ⟨a, b⟩ := this c t h
  have f : Fits t := ⟨by omega, b⟩
  refine ⟨f, ?_⟩
  exact (code_facts t f).2.2.2
/-- the room the values of the options need -/
def weight (l : List (UInt8 × List UInt8)) : Nat := (l.map fun p => p.2.length + 1).sum
theorem Appends.append {r acc acc' o o' n m k} (h : Appends acc' acc o n) (h' : Appends r acc' o' m) (hk : n + m ≤ k) : Appends r acc (o.bind fun ts => o'.map (ts ++ ·)) k := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨v, k1, k2, k3⟩ := h'
  refine ⟨u ++ v, by rw [k1, h1]; simp, by simp; omega, ?_⟩
  cases o with
  | none => exact List.mem_append_left _ h3
  | some ts =>
    cases o' with
    | none => exact List.mem_append_right _ k3
    | some ts' => exact ⟨by simp [h3.1, k3.1], fun a m => by rcases List.mem_append.1 m with q | q <;> first | exact h3.2 a q | exact k3.2 a q⟩
theorem walk_eq {x F} (hF : (116 : UInt8) ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (g : Buf) (q : UInt64) (t acc : Buf), Listed x F l t → Slice g q (bsize g) t → l.length ≤ n →
    Appends (walk n x g q acc) acc (allTypes l) (weight l) := by
  induction l with
  | nil =>
    intro n g q t acc h hs _
    have : t = [] := h
    subst this
    have e : walk n x g q acc = acc := by cases n with
      | zero => rfl
      | succ n => rw [walk, if_neg (Slice.nil hs).1]
    rw [e]; exact ⟨[], by simp, by simp, rfl, by simp⟩
  | cons o l ih =>
    intro n g q t acc h hs hn
    obtain ⟨c, a⟩ := o
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons hs
      obtain ⟨_, k2, k3⟩ := Slice.cons g3
      have q2 : q + 1 + 1 = q + 2 := by rw [UInt64.add_assoc]; rfl
      rw [q2] at k3
      have next := fun acc => ih n g (q + 2) t' acc h' k3 (by simpa using hn)
      have w : weight ((c, a) :: l) = a.length + 1 + weight l := by simp [weight]
      rw [walk, if_pos g1, allTypes]; simp only [g2, k2, w]
      have e116 : (c.toUInt64 == 116) = decide (c = 116) := allBytes (P := fun c => (c.toUInt64 == 116) = decide (c = 116)) (by decide) c
      simp only [e116, decide_eq_true_eq]
      by_cases ct : c = 116
      · simp only [if_pos ct]
        obtain ⟨_, a0, j, a1, a2⟩ := hp (ct ▸ hF)
        have ty := types_eq a.length a (Nat.le_refl _) (len' x) x p j acc a0 a1 a2 a1.fuel
        exact Appends.append ty (next _) (by omega)
      · simp only [if_neg ct]
        obtain ⟨s1, s2⟩ := short_eq c
        rw [s1]
        cases hs : short c with
        | none =>
          simp only [Option.map_none, Option.getD_none, beq_self_eq_true, if_true]
          exact Appends.append (o := some []) ⟨[], by simp, Nat.le_refl 0, rfl, by simp⟩ (next _) (by omega)
        | some ty =>
          obtain ⟨f1, f2⟩ := s2 ty hs
          simp only [Option.map_some, Option.getD_some, f2, Bool.false_eq_true, if_false]
          exact Appends.append (o := some [ty]) (n := 1) ⟨[code ty], rfl, by simp, rfl, by simpa using f1⟩ (next _) (by omega)
theorem weight_le (F W : List UInt8) (cs : List UInt8) (as : List (List UInt8)) : ∀ l ops, options F W cs as = some (l, ops) → weight l ≤ cs.length + (words as).length := by
  have hadd : ∀ (o : UInt8 × List UInt8) r l ops, add o r = some (l, ops) → ∃ l', r = some (l', ops) ∧ weight l = o.2.length + 1 + weight l' := by
    intro o r l ops h; rcases r with _ | ⟨l', ops'⟩
    · simp [add] at h
    · simp only [add, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨l', by rw [h.2], by rw [← h.1]; simp [weight]⟩
  have hw : ∀ (a : List UInt8) as, (words (a :: as)).length = a.length + 1 + (words as).length := by intro a as; simp [words]; omega
  induction cs, as using options.induct F W with
  | case1 as c cs h ih => intro l ops h'; rw [options_cons, if_pos h] at h'; obtain ⟨l', h1, h2⟩ := hadd _ _ _ _ h'; have := ih _ _ h1; simp at h2 ⊢; omega
  | case2 as c cs h h1 h2 ih => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_pos h2] at h'; obtain ⟨l', h3, h4⟩ := hadd _ _ _ _ h'; have := ih _ _ h3; simp at h4 this ⊢; omega
  | case3 c cs h h1 h2 => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; simp at h'
  | case4 c cs h h1 h2 a as ih => intro l ops h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; obtain ⟨l', h3, h4⟩ := hadd _ _ _ _ h'; have := ih _ _ h3; have c0 : cs = [] := by simpa using h2
                                  rw [hw]; simp [c0] at h4 this ⊢; omega
  | case5 as c cs h h1 => intro l ops h'; rw [options_cons, if_neg h, if_neg h1] at h'; simp at h'
  | case6 => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp [weight]
  | case7 as => intro l ops h'; simp only [options, Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp [weight]
  | case8 c cs as h ih => intro l ops h'; rw [options] at h'; have := ih _ _ h'; rw [hw]; simp at this ⊢; omega; exact h
  | case9 a as h1 h2 => intro l ops h'; rw [options] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; simp [weight]; exact h1; exact h2
theorem lastOf_eq {x F} (c : UInt8) (hc : c ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (g : Buf) (q r : UInt64) (t : Buf), Listed x F l t → Slice g q (bsize g) t → l.length ≤ n →
    match valueOf c l with
    | none => lastOf n x c.toUInt64 g q r = r
    | some a => (lastOf n x c.toUInt64 g q r == 0) = false ∧ 0 ∉ a ∧ ∃ j, Seg x (lastOf n x c.toUInt64 g q r) j a ∧ rd x j = 0 := by
  induction l with
  | nil =>
    intro n g q r t h hs _
    have : t = [] := h
    subst this
    cases n with
    | zero => rfl
    | succ n => simp only [valueOf]; rw [lastOf, if_neg (Slice.nil hs).1]
  | cons o l ih =>
    intro n g q r t h hs hn
    obtain ⟨d, a⟩ := o
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons hs
      obtain ⟨_, k2, k3⟩ := Slice.cons g3
      have q2 : q + 1 + 1 = q + 2 := by rw [UInt64.add_assoc]; rfl
      rw [q2] at k3
      have next := fun r => ih n g (q + 2) r t' h' k3 (by simpa using hn)
      have e : (d.toUInt64 == c.toUInt64) = decide (d = c) := by rw [Bool.eq_iff_iff]; simp [u64_eq]
      rw [lastOf, if_pos g1, valueOf]; simp only [g2, k2, e, decide_eq_true_eq]
      cases hv : valueOf c l with
      | some b =>
        have := next (if d = c then p else r); rw [hv] at this; exact this
      | none =>
        have := next (if d = c then p else r); rw [hv] at this
        by_cases q : d = c
        · simp only [if_pos q] at this ⊢
          obtain ⟨p0, a0, j, a1, a2⟩ := hp (q ▸ hc)
          rw [this]
          exact ⟨by rw [beq_eq_false_iff_ne]; intro z; subst z; simp at p0, a0, j, a1, a2⟩
        · simp only [if_neg q] at this ⊢; exact this
theorem wrong_eq (t : Buf) (ht : t.length < 2 ^ 60) : ∀ (n : Nat) (x : List UInt8) (q : UInt64) (l : List UInt64), Slice t q (bsize t) l → l.length ≤ n → anyWrong n x t q = if 0 ∈ l then 1 else 0 := by
  intro n; induction n with
  | zero => intro x q l _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro x q l h hn
    rw [anyWrong]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; rfl
    | cons a l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      rw [if_pos g1, g2, ih x _ l g3 (by simpa using hn)]
      by_cases z : a = 0
      · subst z; simp
      · simp [z, Ne.symm z]
theorem lineW_eq (x : List UInt8) (t : Ty) (h : Fits t) : lineWidth (code t) = (lineW t).toUInt64 ∧ lineW t ≤ 80 := by
  obtain ⟨k, s⟩ := t
  rcases h.1 with r | r | r | r <;> simp only at r <;> subst r <;> cases k <;> exact ⟨by decide, by decide⟩
theorem widest_le (ts : List Ty) (h : ∀ t ∈ ts, Fits t) : ∀ r, r ≤ 80 → ts.foldl (fun r t => max r (lineW t)) r ≤ 80 ∧ r ≤ ts.foldl (fun r t => max r (lineW t)) r ∧ ∀ t ∈ ts, lineW t ≤ ts.foldl (fun r t => max r (lineW t)) r := by
  induction ts with
  | nil => intro r hr; exact ⟨hr, Nat.le_refl _, by simp⟩
  | cons t ts ih =>
    intro r hr
    have l80 := (lineW_eq [] t (h t (by simp))).2
    obtain ⟨a, b, c⟩ := ih (fun u m => h u (by simp [m])) (max r (lineW t)) (by omega)
    refine ⟨a, by simp only [List.foldl_cons]; omega, fun u m => ?_⟩
    rcases List.mem_cons.1 m with q | q
    · subst q; simp only [List.foldl_cons]; omega
    · exact c u q
theorem widest_eq (ts : List Ty) (h : ∀ t ∈ ts, Fits t) (t : Buf) (ht : t = ts.map code) (hl : t.length < 2 ^ 60) : ∀ (n : Nat) (x : List UInt8) (q : UInt64) (us : List Ty) (r : Nat), Slice t q (bsize t) (us.map code) → (∀ u ∈ us, Fits u) → us.length ≤ n → r ≤ 80 →
    widest n x t q r.toUInt64 = (us.foldl (fun r t => max r (lineW t)) r).toUInt64 := by
  intro n; induction n with
  | zero => intro x q us r _ _ hn _; have : us = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro x q us r hs hu hn hr
    rw [widest]
    cases us with
    | nil => rw [if_neg (Slice.nil hs).1]; rfl
    | cons u us =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons hs
      obtain ⟨w1, w2⟩ := lineW_eq x u (hu u (by simp))
      have m : (if r.toUInt64 < lineWidth (code u) then lineWidth (code u) else r.toUInt64) = (max r (lineW u)).toUInt64 := by
        have e : r.toUInt64 < lineWidth (code u) ↔ r < lineW u := by rw [w1, lt64]; simp; omega
        simp only [e, w1]; by_cases c : r < lineW u
        · rw [if_pos (by rw [← w1, e]; exact c), show max r (lineW u) = lineW u by omega]
        · rw [if_neg (by rw [← w1, e]; exact c), show max r (lineW u) = r by omega]
      rw [if_pos g1, g2, m, ih x _ us _ g3 (fun a m => hu a (by simp [m])) (by simpa using hn) (by omega), List.foldl_cons]
/-! ## One number -/
theorem signed_eq (x : List UInt8) (s : Nat) (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) (v : UInt64) (hv : v.toNat < 2 ^ (8 * s)) (o : List UInt8) :
    signed x s.toUInt64 (widthOf .signed s).toUInt64 v o = o ++ if v.toNat < 2 ^ (8 * s - 1) then padded (widthOf .signed s) v.toNat else
      let d := 45 :: digits (2 ^ (8 * s) - v.toNat)
      List.replicate (widthOf .signed s - d.length) 32 ++ d := by
  have w : (widthOf .signed s) ≤ 20 := by rcases hs with r | r | r | r <;> subst r <;> decide
  have wn : (widthOf .signed s).toUInt64.toNat = widthOf .signed s := by simp; omega
  have sh : (s.toUInt64 * 8 - 1).toNat = 8 * s - 1 := by rcases hs with r | r | r | r <;> subst r <;> rfl
  have c64 : 8 * s - 1 < 64 := by omega
  have hb : v.toNat / 2 ^ (8 * s - 1) < 2 := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, show 8 * s - 1 + 1 = 8 * s by omega]; exact hv
  have test : (v >>> (s.toUInt64 * 8 - 1) &&& (1 : UInt64) == 0) = decide (v.toNat < 2 ^ (8 * s - 1)) := by
    have e : (v >>> (s.toUInt64 * 8 - 1) &&& (1 : UInt64)).toNat = v.toNat / 2 ^ (8 * s - 1) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, sh, Nat.mod_eq_of_lt c64, Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.mod_eq_of_lt hb]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, e, show (0 : UInt64).toNat = 0 from rfl, Nat.div_eq_zero_iff]
    have := Nat.two_pow_pos (8 * s - 1); omega
  rw [signed, test]
  by_cases q : v.toNat < 2 ^ (8 * s - 1)
  · simp only [q, decide_true, if_true]; rw [decPad_eq x v _ o (by omega), wn]
  · simp only [q, decide_false, Bool.false_eq_true, if_false]
    have pos : 0 < v.toNat := by have := Nat.two_pow_pos (8 * s - 1); omega
    have hu : (if s.toUInt64 == 8 then 0 - v else ((1 : UInt64) <<< (s.toUInt64 * 8)) - v).toNat = 2 ^ (8 * s) - v.toNat := by
      rcases hs with r | r | r | r <;> subst r
      all_goals first
        | (rw [if_neg (by decide), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (Nat.le_of_lt (by exact hv)))]; rfl)
        | (rw [if_pos (by decide), UInt64.toNat_sub]; simp only [UInt64.toNat_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) pos))
    generalize (if s.toUInt64 == 8 then 0 - v else ((1 : UInt64) <<< (s.toUInt64 * 8)) - v) = u at hu ⊢
    rw [← hu]
    have hd := digitCount_eq 20 u (Nat.lt_trans (UInt64.toNat_lt u) (by decide)) (by decide) (by decide)
    have dl := digits_len 20 u.toNat (Nat.lt_trans (UInt64.toNat_lt u) (by decide))
    have cn : (digitCount 20 u + 1).toNat = (digits u.toNat).length + 1 := by rw [UInt64.toNat_add, hd]; simp; omega
    generalize digitCount 20 u + 1 = c at cn ⊢
    have pre : (if c < (widthOf .signed s).toUInt64 then fill 64 x ((widthOf .signed s).toUInt64 - c) 32 o else o) = o ++ List.replicate (widthOf .signed s - ((digits u.toNat).length + 1)) 32 := by
      by_cases z : c < (widthOf .signed s).toUInt64
      · rw [if_pos z]; rw [lt64, wn] at z
        have e : ((widthOf .signed s).toUInt64 - c).toNat = widthOf .signed s - c.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [wn]; omega)), wn]
        rw [fill_eq 64 x 32 _ o (by omega), e, cn]; rfl
      · rw [if_neg z]; rw [lt64, wn] at z
        rw [show widthOf .signed s - ((digits u.toNat).length + 1) = 0 by omega]; simp
    rw [pre, dec20]; simp [put]
theorem value_one (g : List UInt8) (h : g.length ≤ 1) (v : UInt64) (hv : v.toNat = valueIn g) : v = (g.getD 0 0).toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [hv]
  match g, h with
  | [], _ => rfl
  | [b], _ => simp [valueIn]
theorem cell_eq (x : List UInt8) (t : Ty) (h : Fits t) (g : List UInt8) (hg : g.length ≤ t.2) (v : UInt64) (hv : v.toNat = valueIn g) (hl : valueIn g < 2 ^ (8 * t.2)) (o : List UInt8) :
    cell x t.1.code.toUInt64 t.2.toUInt64 (widthOf t.1 t.2).toUInt64 v o = o ++ textOf t.1 t.2 g := by
  obtain ⟨k, s⟩ := t
  obtain ⟨sc, one⟩ := h
  simp only at sc one hg hl ⊢
  have w : 0 < widthOf k s ∧ widthOf k s ≤ 22 := by rcases sc with r | r | r | r <;> subst r <;> cases k <;> decide
  have wn : (widthOf k s).toUInt64.toNat = widthOf k s := by simp; omega
  cases k with
  | octal =>
    show based 64 x 8 _ v o = _
    rw [based64 x 8 _ v o (by decide) (by rw [wn]; omega), wn, hv]; rfl
  | hex =>
    show based 64 x 16 _ v o = _
    rw [based64 x 16 _ v o (by decide) (by rw [wn]; omega), wn, hv]; rfl
  | unsigned =>
    show decPad x v _ o = _
    rw [decPad_eq x v _ o (by omega), wn, hv]; rfl
  | signed =>
    show signed x s.toUInt64 _ v o = _
    rw [signed_eq x s sc v (by omega) o, hv]; rfl
  | chars =>
    have s1 := one (.inl rfl)
    show char x v o = _
    rw [value_one g (by omega) v hv, char_eq]; rfl
  | names =>
    have s1 := one (.inr rfl)
    show named v o = _
    rw [value_one g (by omega) v hv, named_eq]; rfl
/-! ## The lines of a block -/
theorem numbers_nil (k : Kind) (s f pad q : Nat) : numbersOf k s f pad q [] = [] := by rw [numbersOf]; simp
theorem fields_eq (t : Ty) (h : Fits t) (pad : Nat) (hp : pad ≤ 80) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (l o : List UInt8) (q : Nat), Seg x i j l → q ≤ 16 / t.2 → l.length ≤ q * t.2 → l.length ≤ n →
    fields n x (code t) i j (16 / t.2).toUInt64 q.toUInt64 pad.toUInt64 o = o ++ numbersOf t.1 t.2 (16 / t.2) pad q l := by
  obtain ⟨c1, c2, c3, _⟩ := code_facts t h
  have sc := h.1
  have s0 : 0 < t.2 ∧ t.2 ≤ 8 := by omega
  have f16 : 16 / t.2 ≤ 16 := Nat.div_le_self ..
  have f1 : 0 < 16 / t.2 := Nat.div_pos (by omega) s0.1
  intro n; induction n with
  | zero =>
    intro x i j l o q _ _ _ hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [numbers_nil]; simp [fields]
  | succ n ih =>
    intro x i j l o q hs hq hl hn
    rw [fields]
    by_cases l0 : l = []
    · subst l0; rw [if_neg (by simp [hs.nil]), numbers_nil]; simp
    have lp := List.length_pos_iff.2 l0
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun z => by subst z; omega
    rw [if_pos (hs.pos l0), numbersOf, dif_neg (by simp [l0]; omega)]
    simp only [c1, c2, c3]
    rw [show width t.1.code.toUInt64 t.2.toUInt64 = (widthOf t.1 t.2).toUInt64 by rw [← c2, ← c1]; exact c3]
    -- the spaces
    have m1 : pad * q ≤ 80 * 16 := Nat.mul_le_mul hp (by omega)
    have m2 : pad * (q - 1) ≤ pad * q := Nat.mul_le_mul_left _ (by omega)
    have d1 : pad * q / (16 / t.2) ≤ 80 := by
      refine Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul hp hq)) ?_
      rw [Nat.mul_div_cancel _ f1]; exact Nat.le_refl 80
    have d2 : pad * (q - 1) / (16 / t.2) ≤ pad * q / (16 / t.2) := Nat.div_le_div_right m2
    have e1 : (pad.toUInt64 * q.toUInt64 / (16 / t.2).toUInt64).toNat = pad * q / (16 / t.2) := by
      rw [UInt64.toNat_div, UInt64.toNat_mul]; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (show pad < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show pad * q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 16 / t.2 < 2 ^ 64 by omega)]
    have qm : (q.toUInt64 - 1) = (q - 1).toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
    have e2 : (pad.toUInt64 * (q - 1).toUInt64 / (16 / t.2).toUInt64).toNat = pad * (q - 1) / (16 / t.2) := by
      rw [UInt64.toNat_div, UInt64.toNat_mul]; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (show pad < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show q - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show pad * (q - 1) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 16 / t.2 < 2 ^ 64 by omega)]
    have cnt : (pad.toUInt64 * q.toUInt64 / (16 / t.2).toUInt64 - pad.toUInt64 * (q.toUInt64 - 1) / (16 / t.2).toUInt64 + 1).toNat = pad * q / (16 / t.2) - pad * (q - 1) / (16 / t.2) + 1 := by
      rw [qm, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e1, e2]; exact d2)), e1, e2, show (1 : UInt64).toNat = 1 from rfl]; omega
    rw [fill_eq 512 x 32 _ o (by omega), cnt, qm]
    -- the number
    obtain ⟨m, a1, a2⟩ := (hs.of_eq (List.take_append_drop t.2 l).symm).append
    have tl : (l.take t.2).length ≤ t.2 := by rw [List.length_take]; exact Nat.min_le_left ..
    have le1 := a1.le; have le2 := hs.le; have hx := hs.size; have hxx := hs.2.2.2
    have x32 := hs.1
    have is : (i + t.2.toUInt64).toNat = i.toNat + t.2 := by rw [UInt64.toNat_add]; simp; omega
    have em : (if i + t.2.toUInt64 < j then i + t.2.toUInt64 else j) = m := by
      apply UInt64.toNat_inj.1
      have := a1.2.2.1; rw [List.length_take] at this
      have := hs.2.2.1
      split <;> rename_i z <;> rw [lt64, is] at z
      · rw [is]; omega
      · omega
    obtain ⟨lv, lb⟩ := load_eq (l.take t.2) 8 x i m a1 (by omega) (by omega)
    rw [em, cell_eq x t h (l.take t.2) tl _ lv (Nat.lt_of_lt_of_le lb (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) tl))]
    -- the rest
    have dl : (l.drop t.2).length = l.length - t.2 := List.length_drop ..
    by_cases long : t.2 ≤ l.length
    · have m_eq : m = i + t.2.toUInt64 := by
        apply UInt64.toNat_inj.1
        have := a1.2.2.1; rw [List.length_take] at this; rw [is]; omega
      rw [m_eq] at a2
      have ql : (l.drop t.2).length ≤ (q - 1) * t.2 := by rw [dl, Nat.sub_mul]; omega
      rw [ih x _ j (l.drop t.2) _ (q - 1) a2 (by omega) ql (by omega)]
      simp [List.replicate_succ', show (32 : UInt64).toUInt8 = 32 from rfl]
    · have d0 : l.drop t.2 = [] := List.drop_eq_nil_of_le (by omega)
      have nl : ¬ i + t.2.toUInt64 < j := by rw [lt64, is]; have := hs.2.2.1; omega
      have stop : ∀ o, fields n x (code t) (i + t.2.toUInt64) j (16 / t.2).toUInt64 (q - 1).toUInt64 pad.toUInt64 o = o := fun o => by cases n <;> simp [fields, nl]
      rw [stop, d0, numbers_nil]; simp [show (32 : UInt64).toUInt8 = 32 from rfl]
/-- the letter `a` of the program stands for `f` -/
def Places (a : UInt64) (f : Front) : Prop := ∀ (x : List UInt8) (p : UInt64) (o : List UInt8), p.toNat < 2 ^ 32 →
  place x a p o = o ++ f.front p.toNat ∧ blank x a o = o ++ f.blank ∧ (if a == 110 then o else put (place x a p o) 10) = o ++ f.last p.toNat
theorem rows_eq (ts0 : Buf) (h0 : ts0.length < 2 ^ 60) (B : Nat) (hB : B ≤ 80) {a f} (ha : Places a f) : ∀ (n : Nat) (x : List UInt8) (q i j p : UInt64) (us : List Ty) (blk o : List UInt8),
    Slice ts0 q (bsize ts0) (us.map code) → (∀ u ∈ us, Fits u ∧ lineW u ≤ B) → us.length ≤ n → Seg x i j blk → blk.length ≤ 16 → p.toNat < 2 ^ 32 →
    lineRows n x ts0 q i j B.toUInt64 a p o = o ++ rows B blk f.blank us (if q == 0 then f.front p.toNat else f.blank) := by
  intro n; induction n with
  | zero => intro x q i j p us blk o _ _ hn _ _ _; have : us = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [lineRows, rows]
  | succ n ih =>
    intro x q i j p us blk o hs hu hn hb h16 hp
    rw [lineRows]
    cases us with
    | nil => rw [if_neg (Slice.nil hs).1]; simp [rows]
    | cons u us =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons hs
      obtain ⟨fu, wu⟩ := hu u (by simp)
      obtain ⟨c1, _, _, _⟩ := code_facts u fu
      have sc := fu.1
      have s0 : 0 < u.2 ∧ u.2 ≤ 8 := by omega
      have f16 : 16 / u.2 ≤ 16 := Nat.div_le_self ..
      have fs : (16 / u.2) * u.2 = 16 := by rcases sc with r | r | r | r <;> rw [r]
      have fn : (16 : UInt64) / u.2.toUInt64 = (16 / u.2).toUInt64 := by rcases sc with r | r | r | r <;> rw [r] <;> rfl
      obtain ⟨lw, l80⟩ := lineW_eq x u fu
      have pad : B.toUInt64 - lineWidth (code u) = (B - lineW u).toUInt64 := by
        apply UInt64.toNat_inj.1
        rw [lw, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
      have lead : (if q == 0 then place x a p o else blank x a o) = o ++ if q == 0 then f.front p.toNat else f.blank := by
        obtain ⟨h1, h2, _⟩ := ha x p o hp
        cases (q == 0) <;> simp [h1, h2]
      rw [if_pos g1]; simp only [g2, c1, pad, lead, fn]
      rw [fields_eq u fu (B - lineW u) (by omega) 16 x i j blk _ (16 / u.2) hb (Nat.le_refl _) (by omega) h16]
      have hq : q.toNat < 2 ^ 60 := by
        have := g1; rw [lt64, bsize_eq _ h0] at this; omega
      have q1 : (q + 1 == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro z
        have := congrArg UInt64.toNat z; rw [UInt64.toNat_add] at this; simp at this; omega
      rw [ih x (q + 1) i j p us blk _ g3 (fun a m => hu a (by simp [m])) (by simpa using hn) hb h16 hp, q1, rows]
      simp [put]
/-! ## The blocks -/
theorem go_eq (all : Bool) {ts : List Ty} {t0 : Buf} (e0 : t0 = ts.map code) (B : Nat) (hB : B ≤ 80) (hu : ∀ u ∈ ts, Fits u ∧ lineW u ≤ B) {a f} (ha : Places a f) (n : Nat) :
    ∀ (x : List UInt8) (d h i e : UInt64) (sk pre l o : List UInt8) (before : Option (List UInt8)) (star : Bool), Seg x d h sk → Seg x h i pre → Seg x i e l → l.length < n → ts.length ≤ len' x →
    pre.length % 16 = 0 → (∀ w, before = some w ↔ 16 ≤ pre.length ∧ w = pre.drop (pre.length - 16)) →
    go n x t0 B.toUInt64 a (if all then 1 else 0) d h i e (if star then 1 else 0) o =
      o ++ dump all (fun block p => rows B block f.blank ts (f.front p)) f.last (sk.length + pre.length) before star l := by
  induction n with
  | zero => intro x d h i e sk pre l o before star _ _ _ hn; omega
  | succ n ih =>
    intro x d h i e sk pre l o before star hk hp hi hn hts mult hb
    have hx := hp.1
    have hpl := hp.le; have hkl := hk.le; have hle := hi.le
    have pos : (i - d).toNat = sk.length + pre.length := by rw [(hk.join hp).size]; simp
    have p32 : (i - d).toNat < 2 ^ 32 := by rw [(hk.join hp).size]; have := (hk.join hp).2.2.1; have := (hk.join hp).2.2.2; have := (hk.join hp).1; omega
    have fin := ha x (i - d) o p32
    rw [go, dump.eq_def]
    by_cases h0 : l = []
    · subst h0
      rw [if_pos (by simp [hi.nil]), dif_pos rfl, fin.2.2, pos]
    · rw [if_neg (by simp [hi.pos h0]), dif_neg h0]
      obtain ⟨j, j1, j2⟩ := (hi.of_eq (List.take_append_drop 16 l).symm).append
      have hs := hi.size
      have hj1 := j1.le; simp only [List.length_take] at hj1
      have hl0 := List.length_pos_iff.2 h0
      have short : (e - i < 16) = (l.length < 16) := by rw [lt64, hs]; rfl
      have hj : (if e - i < 16 then e else i + 16) = j := by
        apply UInt64.toNat_inj.1; simp only [short]; split
        · omega
        · rw [UInt64.toNat_add]; simp; omega
      have hpl' : (pre ++ l.take 16).length = pre.length + (l.take 16).length := List.length_append ..
      have pj := hp.join j1
      have same16 : (if (if all then 1 else 0 : UInt64) == 1 || i == h || e - i < 16 then 0 else same 16 x (i - 16) i i j) = if ¬ all ∧ 16 ≤ l.length ∧ before = some (l.take 16) then 1 else 0 := by
        simp only [bit, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, short]
        by_cases q : all = true
        · simp [q]
        · by_cases q2 : l.length < 16
          · rw [if_pos (.inr q2), if_neg (by omega)]
          · by_cases q3 : i = h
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
        refine (ih x d h j e sk (pre ++ l.take 16) (l.drop 16) _ before true hk pj j2 (by simp; omega) hts (by omega) ?_).trans ?_
        rotate_left
        · rw [hpl', l16, Nat.add_assoc]; cases star <;> simp [put]
        · intro w; rw [q.2.2, hpl', l16]
          rw [show pre.length + 16 - 16 = pre.length by omega, List.drop_left]
          exact ⟨fun r => ⟨by omega, (Option.some.inj r).symm⟩, fun r => by rw [r.2]⟩
      · have tl : t0.length < 2 ^ 60 := by rw [e0]; simp [len'] at hts ⊢; omega
        have lines : lineRows (len' x) x t0 0 i j B.toUInt64 a (i - d) o = o ++ rows B (l.take 16) f.blank ts (f.front (sk.length + pre.length)) := by
          rw [rows_eq t0 tl B hB ha (len' x) x 0 i j (i - d) ts (l.take 16) o (by rw [← e0]; exact Slice.all _ tl) hu hts j1 (by simp; omega) p32, pos]; rfl
        rw [if_neg q, if_pos (show ((0 : UInt64) == 0) = true from rfl), if_neg q, lines]
        by_cases r16 : 16 ≤ l.length
        · have l16 : (l.take 16).length = 16 := by simp; omega
          refine (ih x d h j e sk (pre ++ l.take 16) (l.drop 16) _ (some (l.take 16)) false hk pj j2 (by simp; omega) hts (by omega) ?_).trans ?_
          rotate_left
          · rw [hpl', Nat.add_assoc]; simp
          · intro w; rw [hpl', l16, show pre.length + 16 - 16 = pre.length by omega, List.drop_left]
            exact ⟨fun r => ⟨by omega, (Option.some.inj r).symm⟩, fun r => by rw [r.2]⟩
        · have d0 : l.drop 16 = [] := List.drop_eq_nil_of_le (by omega)
          rw [d0] at j2 ⊢
          have je := j2.nil_eq; subst je
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          have pos' : (j - d).toNat = sk.length + pre.length + (l.take 16).length := by rw [(hk.join pj).size, List.length_append, hpl', Nat.add_assoc]
          have p32' : (j - d).toNat < 2 ^ 32 := by rw [(hk.join pj).size]; have := (hk.join pj).2.2.1; have := (hk.join pj).2.2.2; have := (hk.join pj).1; omega
          have fin' := ha x (j - d) (o ++ rows B (l.take 16) f.blank ts (f.front (sk.length + pre.length))) p32'
          rw [go, if_pos (by simp), dump.eq_def, dif_pos rfl, fin'.2.2, pos', List.append_assoc]
/-! ## SKIP and COUNT -/
theorem digit_eq (c : UInt8) : digit c.toUInt64 = ((digitIn c).map (·.toUInt64)).getD 99 :=
  allBytes (P := fun c => digit c.toUInt64 = ((digitIn c).map (·.toUInt64)).getD 99) (by decide) c
theorem digit_small {c d} (h : digitIn c = some d) : d < 16 := by
  have : (digitIn c).getD 0 < 16 := allBytes (P := fun c => (digitIn c).getD 0 < 16) (by decide) c
  rw [h] at this; exact this
theorem digits_eq (b : Nat) (hb : b = 8 ∨ b = 10 ∨ b = 16) : ∀ (l : List UInt8) (n : Nat) (x : List UInt8) (i j w : UInt64) (V : Nat), Seg x i j l → rd x j = 0 → l.length ≤ n → w.toNat = min V 1099511627776 →
    (digitsAt n x b.toUInt64 i w).v.toNat = min (digitsIn b V l).1 1099511627776 ∧ Seg x (digitsAt n x b.toUInt64 i w).to j (digitsIn b V l).2 ∧ (digitsIn b V l).2.length ≤ l.length ∧ (∀ c ∈ (digitsIn b V l).2, c ∈ l) := by
  have bn : b.toUInt64.toNat = b := by rcases hb with r | r | r <;> subst r <;> rfl
  have zero : ¬ digit 0 < b.toUInt64 := by rcases hb with r | r | r <;> subst r <;> decide
  intro l
  induction l with
  | nil =>
    intro n x i j w V h hj _ hw
    have e : rd x i = 0 := by rw [h.nil_eq, hj]
    have : digitsAt n x b.toUInt64 i w = { v := w, to := i } := by
      cases n with
      | zero => rfl
      | succ n => rw [digitsAt, e, if_neg zero]
    rw [this]; exact ⟨hw, h, Nat.le_refl _, fun _ m => m⟩
  | cons c l ih =>
    intro n x i j w V h hj hn hw
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [digitsAt, g2, digit_eq, digitsIn]
      cases hd : digitIn c with
      | none =>
        have : ¬ (99 : UInt64) < b.toUInt64 := by rw [lt64, bn, show (99 : UInt64).toNat = 99 from rfl]; omega
        simp only [Option.map_none, Option.getD_none]; rw [if_neg this]; exact ⟨hw, h, Nat.le_refl _, fun _ m => m⟩
      | some d =>
        have d16 := digit_small hd
        have dn : d.toUInt64.toNat = d := by simp; omega
        simp only [Option.map_some, Option.getD_some]
        have lt : d.toUInt64 < b.toUInt64 ↔ d < b := by rw [lt64, dn, bn]
        by_cases q : d < b
        · rw [if_pos (lt.2 q), if_pos q]
          have wb : w.toNat * b ≤ 1099511627776 * 16 := Nat.mul_le_mul (by omega) (by omega)
          have uv : (w * b.toUInt64 + d.toUInt64).toNat = w.toNat * b + d := by rw [UInt64.toNat_add, UInt64.toNat_mul, bn, dn]; omega
          have cap : min (w.toNat * b + d) 1099511627776 = min (V * b + d) 1099511627776 := by
            by_cases z : V ≤ 1099511627776
            · rw [hw, Nat.min_eq_left z]
            · have b1 : 1 ≤ b := by omega
              have h1 : V ≤ V * b := Nat.le_mul_of_pos_right V b1
              have h2 : 1099511627776 ≤ w.toNat * b := by rw [hw, Nat.min_eq_right (by omega)]; exact Nat.le_mul_of_pos_right _ b1
              omega
          have nv : (if 1099511627776 < w * b.toUInt64 + d.toUInt64 then 1099511627776 else w * b.toUInt64 + d.toUInt64 : UInt64).toNat = min (V * b + d) 1099511627776 := by
            rw [← cap]
            split <;> rename_i z <;> rw [lt64, uv, show (1099511627776 : UInt64).toNat = 1099511627776 from rfl] at z
            · rw [show (1099511627776 : UInt64).toNat = 1099511627776 from rfl]; omega
            · rw [uv]; omega
          obtain ⟨r1, r2, r3, r4⟩ := ih n x (i + 1) j _ _ g3 hj (by simpa using hn) nv
          exact ⟨r1, r2, Nat.le_succ_of_le r3, fun a m => List.mem_cons_of_mem _ (r4 a m)⟩
        · rw [if_neg (fun z => q (lt.1 z)), if_neg q]; exact ⟨hw, h, Nat.le_refl _, fun _ m => m⟩
/-- what `numberAt` gives for the number `o`: `r` is right as far as an input of the block can tell -/
def Means (r : UInt64) : Option Nat → Prop
  | none => r = 9223372036854775808
  | some n => (r == 9223372036854775808) = false ∧ ∀ L < 1099511627776, (L < r.toNat ↔ L < n) ∧ (r.toNat ≤ L → r.toNat = n)
theorem unit_eq (c : UInt8) : unitOf c.toUInt64 = ((units.lookup [c]).getD 0).toUInt64 ∧ (units.lookup [c] = none ∨ units.lookup [c] = some 512 ∨ units.lookup [c] = some 1024 ∨ units.lookup [c] = some 1048576) :=
  allBytes (P := fun c => unitOf c.toUInt64 = ((units.lookup [c]).getD 0).toUInt64 ∧ (units.lookup [c] = none ∨ units.lookup [c] = some 512 ∨ units.lookup [c] = some 1024 ∨ units.lookup [c] = some 1048576)) (by decide) c
theorem unit_long (a b : UInt8) (l : List UInt8) : units.lookup (a :: b :: l) = none := by
  simp [units, List.lookup]
theorem number_rest {x p i j r} (b : Nat) (hb : b = 8 ∨ b = 10 ∨ b = 16) (hr : Seg x i j r) (h0 : rd x j = 0) (hz : 0 ∉ r)
    (e : numberAt x p = (let d := digitsAt (len' x) x b.toUInt64 i 0
      if d.to == i then 9223372036854775808 else
      let s : UInt64 := rd x d.to
      if s == 0 then d.v else
      if unitOf s == 0 || rd x (d.to + 1) != 0 then 9223372036854775808 else d.v * unitOf s)) :
    Means (numberAt x p) ((numberIn b r).map fun q => q.1 * q.2) := by
  obtain ⟨d1, d2, d3, d4⟩ := digits_eq b hb r (len' x) x i j 0 0 hr h0 hr.fuel rfl
  rw [e]; unfold numberIn; simp only []
  generalize digitsAt (len' x) x b.toUInt64 i 0 = d at d1 d2 ⊢
  generalize digitsIn b 0 r = q at d1 d2 d3 d4 ⊢
  obtain ⟨V, rest⟩ := q
  simp only at d1 d2 d3 d4 ⊢
  have same : (d.to == i) = decide (rest.length = r.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    have a := d2.2.2.1; have c := hr.2.2.1
    exact ⟨fun z => by rw [z] at a; omega, fun z => UInt64.toNat_inj.1 (by omega)⟩
  rw [same]
  by_cases none_ : rest.length = r.length
  · simp only [none_, decide_true, if_true, if_pos, Option.map_none]; rfl
  simp only [none_, decide_false, Bool.false_eq_true, if_false]
  have rz : 0 ∉ rest := fun m => hz (d4 _ m)
  -- the number with the unit u
  have done : ∀ (u : Nat) (R : UInt64), 1 ≤ u → u ≤ 1048576 → R.toNat = min V 1099511627776 * u → Means R (some (V * u)) := by
    intro u R u1 u2 hR
    have m : min V 1099511627776 * u ≤ 1099511627776 * 1048576 := Nat.mul_le_mul (Nat.min_le_right ..) u2
    refine ⟨by rw [beq_eq_false_iff_ne]; intro z; rw [z, show (9223372036854775808 : UInt64).toNat = 9223372036854775808 from rfl] at hR; omega, fun L hL => ?_⟩
    by_cases z : V ≤ 1099511627776
    · rw [Nat.min_eq_left z] at hR; rw [hR]; exact ⟨Iff.rfl, fun _ => rfl⟩
    · rw [Nat.min_eq_right (by omega)] at hR
      have h1 : 1099511627776 ≤ 1099511627776 * u := Nat.le_mul_of_pos_right _ u1
      have h2 : V ≤ V * u := Nat.le_mul_of_pos_right _ u1
      exact ⟨by omega, fun _ => by omega⟩
  cases rest with
  | nil =>
    have s0 : rd x d.to = 0 := by rw [d2.nil_eq, h0]
    simp only [s0, beq_self_eq_true, if_true, show units.lookup ([] : List UInt8) = some 1 from rfl, Option.map_some]
    exact done 1 d.v (Nat.le_refl _) (by decide) (by omega)
  | cons c rest =>
    obtain ⟨_, c2, c3, _⟩ := d2.cons
    simp only [List.mem_cons, not_or] at rz
    have cnz : (rd x d.to == 0) = false := by rw [c2]; simp [zero8, Ne.symm rz.1]
    simp only [cnz, Bool.false_eq_true, if_false]
    cases rest with
    | cons c' rest =>
      have c4 : (rd x (d.to + 1) != 0) = true := by
        rw [c3.cons.2.1]; simp only [List.mem_cons, not_or] at rz; simp [zero8, Ne.symm rz.2.1]
      rw [if_pos (by rw [c4, Bool.or_true]), unit_long]; rfl
    | nil =>
      have c4 : rd x (d.to + 1) = 0 := by rw [c3.nil_eq, h0]
      obtain ⟨u1, u2⟩ := unit_eq c
      rw [c2, c4, u1]
      simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.or_false]
      rcases u2 with u | u | u | u <;> simp only [u, Option.getD_none, Option.getD_some, Option.map_none, Option.map_some]
      · rfl
      all_goals
        rw [if_neg (by decide)]
        refine done _ _ (by decide) (by decide) ?_
        have := Nat.min_le_right V 1099511627776
        rw [UInt64.toNat_mul, d1]; simp; omega
theorem number_eq {x p j a} (h : Seg x p j a) (h0 : rd x j = 0) (hz : 0 ∉ a) : Means (numberAt x p) (numberOf a) := by
  have p1 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  -- the digits start at p
  have plain : ∀ b : Nat, b = 8 ∨ b = 10 → (rd x p == 48 && (rd x (p + 1) == 120 || rd x (p + 1) == 88)) = false → (if rd x p == 48 then 8 else 10 : UInt64) = b.toUInt64 → Means (numberAt x p) ((numberIn b a).map fun q => q.1 * q.2) := by
    intro b hb hx he
    refine number_rest b (by omega) h h0 hz ?_
    rw [numberAt]; simp only [hx, he, Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]
  unfold numberOf
  match a, h, hz, plain with
  | [], h, _, plain =>
    have e : rd x p = 0 := by rw [h.nil_eq, h0]
    exact plain 10 (.inr rfl) (by rw [e]; rfl) (by rw [e]; rfl)
  | c :: l, h, hz, plain =>
    obtain ⟨_, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at hz
    rw [numberParts.eq_def]; simp only []
    have e48 : (rd x p == 48) = decide (c = 48) := by rw [g2]; exact allBytes (P := fun c => (c.toUInt64 == 48) = decide (c = 48)) (by decide) c
    by_cases c0 : c = 48
    case neg =>
      rw [if_neg c0]
      exact plain 10 (.inr rfl) (by rw [e48]; simp [c0]) (by rw [e48]; simp [c0])
    rw [if_pos c0]
    cases l with
    | nil =>
      have e : rd x (p + 1) = 0 := by rw [g3.nil_eq, h0]
      exact plain 8 (.inl rfl) (by rw [e]; simp) (by rw [e48]; simp [c0])
    | cons d r =>
      obtain ⟨_, m2, m3, _⟩ := g3.cons
      rw [p1] at m3
      have ex : (rd x (p + 1) == 120 || rd x (p + 1) == 88) = decide (d = 120 ∨ d = 88) := by
        rw [m2]; exact allBytes (P := fun d => (d.toUInt64 == 120 || d.toUInt64 == 88) = decide (d = 120 ∨ d = 88)) (by decide) d
      by_cases hx : d = 120 ∨ d = 88
      · simp only [if_pos hx]
        simp only [List.mem_cons, not_or] at hz
        refine number_rest 16 (by decide) m3 h0 hz.2.2 ?_
        rw [numberAt]; simp only [e48, ex, c0, hx, decide_true, Bool.and_true, if_true, show ((1 : UInt64) == 1) = true from rfl]; rfl
      · simp only [if_neg hx]
        exact plain 8 (.inl rfl) (by rw [ex]; simp [hx]) (by rw [e48]; simp [c0])
/-! ## The program -/
theorem od_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hb := (block_at h).1
  have hi := stdin_at hf h
  have op := all_eq (f := 0x148801c00000000) (w := 0x10040000004002) (F := [98, 99, 100, 111, 115, 118, 120]) (W := [65, 106, 78, 116]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  have argsSize : (words args).length < 2 ^ 32 ∧ (words args).length ≤ len' (block args fs inp) ∧ inp.length < 1099511627776 := by
    have a := hb.2.2.1; have c := hb.2.2.2; have x32 := hb.1; have il := hi.2.2.1; have ic := hi.2.2.2
    have one : (1 : UInt64).toNat = 1 := rfl
    unfold len'; omega
  generalize block args fs inp = x at *
  have d0 : 0 < (argsEnd x).toNat := by have := hb.2.2.1; have : (1 : UInt64).toNat = 1 := rfl; omega
  have dne : argsEnd x ≠ 0 := fun z => by rw [z] at d0; simp at d0
  rw [m, spec]
  generalize getAll (len' x) x 1 (argsEnd x) 0x148801c00000000 0x10040000004002 0 bnew = g at op
  match ho : options [98, 99, 100, 111, 115, 118, 120] [65, 106, 78, 116] [] args with
  | none =>
    rw [ho] at op; have op : g.ops = 0 := op
    have : (g.ops != argsEnd x) = true := by rw [op]; simp [Ne.symm dne]
    simp only [this, if_true]; rfl
  | some (l, o :: ops) =>
    rw [ho] at op; obtain ⟨_, k1, _⟩ := op
    have : (g.ops != argsEnd x) = true := by
      rw [bne_iff_ne]; intro z; have := (ops_end k1).1 z; simp at this
    simp only [this, if_true]; rfl
  | some (l, []) =>
    rw [ho] at op; obtain ⟨_, k1, _, tl, gb, listed⟩ := op
    have gd : (g.ops != argsEnd x) = false := by rw [(ops_end k1).2 rfl]; simp
    have gb : g.b = tl := by simpa using gb
    have lc : l.length ≤ (words args).length := by simpa using options_count _ _ _ _ _ _ ho
    have wl : weight l ≤ (words args).length := by simpa using weight_le _ _ _ _ _ _ ho
    have tll : tl.length = 2 * l.length := listed_len _ _ listed
    have tl60 : tl.length < 2 ^ 60 := by omega
    have sl : Slice g.b 0 (bsize g.b) tl := by rw [gb]; exact Slice.all _ tl60
    have walked := walk_eq (x := x) (F := [98, 99, 100, 111, 115, 118, 120]) (by decide) l (len' x) g.b 0 tl bnew listed sl (by omega)
    -- the values of -A, -j and -N
    have last := fun c (hc : c ∉ [98, 99, 100, 111, 115, 118, 120]) => lastOf_eq (x := x) c hc l (len' x) g.b 0 0 tl listed sl (by omega)
    have lA := last 65 (by decide); have lj := last 106 (by decide); have lN := last 78 (by decide)
    simp only [show UInt8.toUInt64 65 = 65 from rfl, show UInt8.toUInt64 106 = 106 from rfl, show UInt8.toUInt64 78 = 78 from rfl] at lA lj lN
    have vf : (if flagIn (len' x) 118 0 g.b == 0 then 0 else 1 : UInt64) = if has 118 l then 1 else 0 := by
      have := flagIn_eq (x := x) (F := [98, 99, 100, 111, 115, 118, 120]) 118 l (len' x) 0 [] tl listed rfl (by simpa using tl60) (by
        have := hb.2.2.1; have := hb.2.2.2; have : (1 : UInt64).toNat = 1 := rfl; unfold len'; omega)
      rw [gb, show (118 : UInt64) = (118 : UInt8).toUInt64 from rfl, show tl = [] ++ tl from rfl, this]; cases has 118 l <;> rfl
    simp only [gd, Bool.false_eq_true, if_false, vf]
    -- -A
    have hplace : match places.lookup ((valueOf 65 l).getD [111]) with
        | some f => ∃ a : UInt64, (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0)) = a ∧ Places a f ∧ (a != 100 && a != 111 && a != 120 && a != 110) = false
        | none => ((if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) != 100 &&
            (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) != 111 &&
            (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) != 120 &&
            (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) != 110) = true := by
      have pd : Places 100 (placeOf (zeros 10 7) 7) := fun x p o h => by
        have e : place x 100 p o = o ++ zeros 10 7 p.toNat := based24 x 10 7 p o (by decide) h (by decide)
        exact ⟨e, fill_eq 8 x 32 7 o (by decide), by rw [if_neg (by decide), e]; simp [placeOf, put]⟩
      have po : Places 111 (placeOf (zeros 8 7) 7) := fun x p o h => by
        have e : place x 111 p o = o ++ zeros 8 7 p.toNat := based24 x 8 7 p o (by decide) h (by decide)
        exact ⟨e, fill_eq 8 x 32 7 o (by decide), by rw [if_neg (by decide), e]; simp [placeOf, put]⟩
      have px : Places 120 (placeOf (zeros 16 6) 6) := fun x p o h => by
        have e : place x 120 p o = o ++ zeros 16 6 p.toNat := based24 x 16 6 p o (by decide) h (by decide)
        exact ⟨e, fill_eq 8 x 32 6 o (by decide), by rw [if_neg (by decide), e]; simp [placeOf, put]⟩
      have pn : Places 110 ⟨fun _ => [], [], fun _ => []⟩ := fun x p o _ => by simp [place, blank]
      cases hv : valueOf 65 l with
      | none =>
        rw [hv] at lA
        have e : (lastOf (len' x) x 65 g.b 0 0 == 0) = true := by rw [lA]; rfl
        simp only [Option.getD_none, e, if_true]
        exact ⟨111, rfl, po, by decide⟩
      | some a =>
        rw [hv] at lA; obtain ⟨nz, az, j, a1, a2⟩ := lA
        simp only [Option.getD_some, nz, Bool.false_eq_true, if_false]
        generalize lastOf (len' x) x 65 g.b 0 0 = p at a1 ⊢
        have r := arg_rd a a1 a2
        match a, r, a1, az with
        | [], r, a1, _ =>
          have e0 : rd x p = 0 := by rw [a1.nil_eq, a2]
          rw [show places.lookup ([] : List UInt8) = none from rfl]
          simp only [e0]
          by_cases z : (rd x (p + 1) != 0) = true <;> simp [z]
        | [c], r, a1, _ =>
          have e0 : rd x p = c.toUInt64 := a1.cons.2.1
          have e1 : rd x (p + 1) = 0 := r 1 (by simp)
          simp only [e0, e1, show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, if_false]
          by_cases c1 : c = 100
          · subst c1; exact ⟨100, rfl, pd, by decide⟩
          by_cases c2 : c = 111
          · subst c2; exact ⟨111, rfl, po, by decide⟩
          by_cases c3 : c = 120
          · subst c3; exact ⟨120, rfl, px, by decide⟩
          by_cases c4 : c = 110
          · subst c4; exact ⟨110, rfl, pn, by decide⟩
          rw [no_entry _ _ (by rw [show places.map (·.1) = [[100], [111], [120], [110]] from rfl]; simp [c1, c2, c3, c4])]
          simp [u8c, eqn, c1, c2, c3, c4, ← UInt64.toNat_inj, ← UInt8.toNat_inj]
          have := fun k (q : c ≠ k) => fun z : c.toNat = k.toNat => q (UInt8.toNat_inj.1 z)
          exact ⟨⟨⟨this 100 c1, this 111 c2⟩, this 120 c3⟩, this 110 c4⟩
        | c :: c' :: t, r, a1, az =>
          simp only [List.mem_cons, not_or] at az
          have e1 : (rd x (p + 1) != 0) = true := by rw [show rd x (p + 1) = c'.toUInt64 from r 1 (by simp)]; simp [zero8, Ne.symm az.2.1]
          rw [no_entry _ _ (by rw [show places.map (·.1) = [[100], [111], [120], [110]] from rfl]; simp)]
          simp only [e1, if_true]; decide
    -- -j
    have hskip : Means (if lastOf (len' x) x 106 g.b 0 0 == 0 then 0 else numberAt x (lastOf (len' x) x 106 g.b 0 0)) (numberOf ((valueOf 106 l).getD [48])) := by
      cases hv : valueOf 106 l with
      | none =>
        rw [hv] at lj
        have e : (lastOf (len' x) x 106 g.b 0 0 == 0) = true := by rw [lj]; rfl
        rw [if_pos e, Option.getD_none, show numberOf [48] = some 0 by decide]
        exact ⟨rfl, fun L _ => ⟨by simp, fun _ => rfl⟩⟩
      | some a =>
        rw [hv] at lj; obtain ⟨nz, az, j, a1, a2⟩ := lj
        rw [if_neg (by simp [nz]), Option.getD_some]; exact number_eq a1 a2 az
    -- -N: R is what the program takes, M what the spec takes
    have hmost : match (match valueOf 78 l with | none => some inp.length | some a => numberOf a) with
        | some M => ((if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64) == 9223372036854775808) = false ∧
            ∀ L ≤ inp.length, ((if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64).toNat < L → (if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64).toNat = M) ∧
              (L ≤ (if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64).toNat → L ≤ M)
        | none => (if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64) = 9223372036854775808 := by
      cases hv : valueOf 78 l with
      | none =>
        rw [hv] at lN
        have e : (lastOf (len' x) x 78 g.b 0 0 == 0) = true := by rw [lN]; rfl
        simp only [e, if_true]
        refine ⟨rfl, fun L hL => ⟨fun z => ?_, fun _ => hL⟩⟩
        rw [show (4611686018427387904 : UInt64).toNat = 4611686018427387904 from rfl] at z; omega
      | some a =>
        rw [hv] at lN; obtain ⟨nz, az, j, a1, a2⟩ := lN
        simp only [nz, Bool.false_eq_true, if_false]
        have me := number_eq a1 a2 az
        cases hn : numberOf a with
        | none => rw [hn] at me; exact me
        | some M =>
          rw [hn] at me; obtain ⟨m1, m2⟩ := me
          refine ⟨m1, fun L hL => ?_⟩
          obtain ⟨p1, p2⟩ := m2 L (by omega)
          refine ⟨fun z => p2 (Nat.le_of_lt z), fun z => ?_⟩
          by_cases q : L < (numberAt x (lastOf (len' x) x 78 g.b 0 0)).toNat
          · exact Nat.le_of_lt (p1.1 q)
          · have := p2 (by omega); omega
    generalize (if lastOf (len' x) x 106 g.b 0 0 == 0 then 0 else numberAt x (lastOf (len' x) x 106 g.b 0 0)) = skip at hskip ⊢
    generalize (if lastOf (len' x) x 78 g.b 0 0 == 0 then 4611686018427387904 else numberAt x (lastOf (len' x) x 78 g.b 0 0) : UInt64) = most at hmost ⊢
    generalize (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) = a at hplace ⊢
    have il : len x - argsEnd x = inp.length.toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [hi.size]; simp; omega
    have iln : (len x - argsEnd x).toNat = inp.length := hi.size
    -- the types
    obtain ⟨u, u1, u2, u3⟩ := walked
    have u1 : walk (len' x) x g.b 0 bnew = u := by rw [u1]; rfl
    rw [u1]
    cases hts : allTypes l with
    | none =>
      rw [hts] at u3
      have u0 : (bsize u == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro z
        have := congrArg UInt64.toNat z; rw [bsize_eq _ (by omega)] at this
        have : u = [] := List.eq_nil_of_length_eq_zero this
        rw [this] at u3; simp at u3
      have wr : anyWrong (len' x) x u 0 = 1 := by
        rw [wrong_eq u (by omega) (len' x) x 0 u (Slice.all _ (by omega)) (by omega), if_pos u3]
      simp only [u0, Bool.false_eq_true, if_false, wr, beq_self_eq_true, Bool.true_or, if_true]; rfl
    | some ts =>
      rw [hts] at u3; obtain ⟨u3, fits⟩ := u3
      -- with the default
      have t_eq : (if bsize u == 0 then bpush u 18 else u) = (if ts = [] then [(Kind.octal, 2)] else ts).map code := by
        have z : (bsize u == 0) = decide (ts = []) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, bsize_eq _ (by omega), u3]; simp
        rw [z]
        by_cases e : ts = []
        · subst e; rw [u3]; rfl
        · rw [if_neg (by simpa using e), if_neg e, u3]
      have fits' : ∀ t ∈ (if ts = [] then [(Kind.octal, 2)] else ts), Fits t := by
        split
        · intro t m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m; exact ⟨by decide, by decide⟩
        · exact fits
      have tsl : (if ts = [] then [(Kind.octal, 2)] else ts).length ≤ len' x := by
        have ul : ts.length ≤ (words args).length := by have : u.length = ts.length := by rw [u3]; simp
                                                        omega
        have x1 : 1 ≤ len' x := by have := hb.2.2.1; have := hb.2.2.2; have : (1 : UInt64).toNat = 1 := rfl; unfold len'; omega
        split
        · exact x1
        · omega
      rw [t_eq]
      generalize tsdef : (if ts = [] then [(Kind.octal, 2)] else ts) = ts' at fits' tsl ⊢
      have t60 : (ts'.map code).length < 2 ^ 60 := by
        have := hb.1; have : len' x = x.length := rfl; simp; omega
      have wr : anyWrong (len' x) x (ts'.map code) 0 = 0 := by
        rw [wrong_eq _ t60 (len' x) x 0 _ (Slice.all _ t60) (by simpa using tsl), if_neg]
        intro m; obtain ⟨t, m1, m2⟩ := List.mem_map.1 m
        have := (code_facts t (fits' t m1)).2.2.2; rw [m2] at this; simp at this
      have wf := widest_le ts' fits' 0 (by omega)
      have we : widest (len' x) x (ts'.map code) 0 0 = (widestOf ts').toUInt64 := by
        rw [show (0 : UInt64) = (0 : Nat).toUInt64 from rfl]
        exact widest_eq ts' fits' _ rfl t60 (len' x) x _ ts' 0 (Slice.all _ t60) fits' tsl (by omega)
      cases hp : places.lookup ((valueOf 65 l).getD [111]) with
      | none =>
        rw [hp] at hplace
        simp only [hplace, Bool.or_true, Bool.true_or, Bool.false_or, wr, if_true]
        rfl
      | some f =>
        rw [hp] at hplace; obtain ⟨_, rfl, pf, a4⟩ := hplace
        cases hs : numberOf ((valueOf 106 l).getD [48]) with
        | none =>
          rw [hs] at hskip; have hskip : skip = 9223372036854775808 := hskip
          have : len x - argsEnd x < skip := by rw [lt64, iln, hskip, show (9223372036854775808 : UInt64).toNat = 9223372036854775808 from rfl]; omega
          simp only [this, decide_true, Bool.or_true, Bool.true_or, if_true]; rfl
        | some S =>
          rw [hs] at hskip; obtain ⟨_, s2⟩ := hskip
          obtain ⟨s3, s4⟩ := s2 inp.length argsSize.2.2
          cases hm : (match valueOf 78 l with | none => some inp.length | some a => numberOf a) with
          | none =>
            rw [hm] at hmost
            have : (most == 9223372036854775808) = true := by rw [hmost]; rfl
            simp only [this, Bool.or_true, if_true]; rfl
          | some M =>
            rw [hm] at hmost; obtain ⟨m1, m2⟩ := hmost
            have cond : (len x - argsEnd x < skip) = (inp.length < S) := by rw [lt64, iln]; exact propext s3
            simp only [wr, m1, cond, show ((0 : UInt64) == 1) = false from rfl, Bool.false_or, Bool.or_false]
            have a4' : (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) = (if lastOf (len' x) x 65 g.b 0 0 == 0 then 111 else if rd x (lastOf (len' x) x 65 g.b 0 0 + 1) != 0 then 0 else rd x (lastOf (len' x) x 65 g.b 0 0) : UInt64) := rfl
            simp only [a4, Bool.false_or, decide_eq_true_eq]
            by_cases long : inp.length < S
            · rw [if_pos long, if_pos long]; rfl
            rw [if_neg long, if_neg long]
            have sk : skip.toNat = S := s4 (Nat.le_of_not_lt (fun q => long (s3.1 q)))
            obtain ⟨hh, h1, h2⟩ := (hi.of_eq (List.take_append_drop S inp).symm).append
            have skl : (inp.take S).length = S := by simp; omega
            have he : argsEnd x + skip = hh := by
              apply UInt64.toNat_inj.1
              have := h1.2.2.1; rw [skl] at this; have := h1.2.2.2; have := h1.1
              rw [UInt64.toNat_add, sk]; omega
            rw [he, whole, we]
            have rest := h2.size
            have dl : (inp.drop S).length = inp.length - S := List.length_drop ..
            -- the part that is written ends at e
            have part : ∃ sfx, Seg x hh (if most < len x - hh then hh + most else len x) ((inp.drop S).take M) ∧ sfx = (inp.drop S).length := by
              refine ⟨_, ?_, rfl⟩
              obtain ⟨p1, p2⟩ := m2 (inp.drop S).length (by omega)
              by_cases z : most < len x - hh
              · rw [if_pos z]; rw [lt64, rest] at z
                obtain ⟨k, k1, _⟩ := (h2.of_eq (List.take_append_drop most.toNat (inp.drop S)).symm).append
                have ke : hh + most = k := by
                  apply UInt64.toNat_inj.1
                  have := k1.2.2.1; rw [List.length_take] at this; have := k1.2.2.2; have := k1.1
                  rw [UInt64.toNat_add]; omega
                rw [ke, ← p1 z]; exact k1
              · rw [if_neg z]; rw [lt64, rest] at z
                rw [List.take_of_length_le (p2 (by omega))]; exact h2
            obtain ⟨_, part, _⟩ := part
            have hx := hi.1
            have := go_eq (has 118 l) (ts := ts') (t0 := ts'.map code) rfl (widestOf ts') wf.1 (fun u m => ⟨fits' u m, wf.2.2 u m⟩) pf (len' x) x (argsEnd x) hh hh _ (inp.take S) [] ((inp.drop S).take M) (put [] 0) none false h1
              (Seg.none hx (by have := h1.2.2.2; omega)) part (by
                have := part.2.2.1; have := part.2.2.2; have := h1.2.2.1; rw [skl] at this; have : 0 < x.length := by omega
                unfold len'; omega) tsl rfl (by simp)
            simp only [Bool.false_eq_true, if_false, skl, List.length_nil, Nat.add_zero] at this
            rw [this, ← tsdef]; rfl
