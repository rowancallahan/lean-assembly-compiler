-- uses: Number Text Lit
/-! ## What `printf` means
`[--] FORMAT [ARG ..]`. In the format: bytes; `\a \b \f \n \r \t \v \\ \" \ooo`, `\c` ends the output; another backslash stands for itself; `%%`;
`%[n$][flags][width][.precision]letter` with the flags `- + blank # 0` and the letters `s b c d i u o x X`. No `*`, no floating numbers; width and precision up to 1000000.
The format is used again as long as arguments are left over. Status 1: a wrong conversion (the output ends there), or a number that is wrong or too large (it is printed as far as it goes). -/
structure Conv where
  num : Nat
  flags : List UInt8
  width : Nat
  prec : Option Nat
  letter : UInt8
/-- a piece of the format: a byte, a conversion, `\c`, or a mistake -/
inductive Piece where | byte (b : UInt8) | conv (c : Conv) | stop | bad
def octal? (b : UInt8) : Bool := 48 ≤ b && b ≤ 55
def octByte (ds : List UInt8) : UInt8 := ds.foldl (fun n c => n * 8 + (c - 48)) 0
/-- \a \b \t \n \v \f \r \\ -/
def escapes : List (UInt8 × UInt8) := [(97, 7), (98, 8), (116, 9), (110, 10), (118, 11), (102, 12), (114, 13), (92, 92)]
/-- the number that digits mean; from 2^32 on it counts as 2^32 -/
def value (ds : List UInt8) : Nat := min (ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) 4294967296
/-- `-` `+` blank `#` `0` -/
def isFlag (c : UInt8) : Bool := c == 45 || c == 43 || c == 32 || c == 35 || c == 48
def letters : List UInt8 := text "sbcdiuoxX"
/-- behind a `%` (37): 36 is `$`, 46 is `.` -/
def conversion (l : List UInt8) : Piece × List UInt8 :=
  if l.head? = some 37 then (.byte 37, l.tail) else
  let ds := l.takeWhile digit?
  let r := l.dropWhile digit?
  let named : Bool := !ds.isEmpty && r.head? == some 36
  let l1 := if named then r.tail else l
  let l2 := l1.dropWhile isFlag
  let l3 := l2.dropWhile digit?
  let width := value (l2.takeWhile digit?)
  let prec : Option Nat := if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none
  let l4 := if l3.head? = some 46 then l3.tail.dropWhile digit? else l3
  match l4 with
  | [] => (.bad, [])
  | c :: t =>
    if (named && value ds == 0) || !letters.contains c || 1000000 < width || 1000000 < prec.getD 0 then (.bad, t)
    else (.conv { num := if named then value ds else 0, flags := l1.takeWhile isFlag, width := width, prec := prec, letter := c }, t)
/-- the first piece of the format `b :: l`, and what follows it (92 is the backslash, 99 `c`, 34 `"`) -/
def first (b : UInt8) (l : List UInt8) : Piece × List UInt8 :=
  if b = 37 then conversion l
  else if b = 92 then
    (match (l.take 3).takeWhile octal? with
    | d :: ds => (.byte (octByte (d :: ds)), l.drop (ds.length + 1))
    | [] => match l with
      | [] => (.byte 92, [])
      | c :: t => if c = 99 then (.stop, t) else if c = 34 then (.byte 34, t) else match escapes.lookup c with | some w => (.byte w, t) | none => (.byte 92, c :: t))
  else (.byte b, l)
/-- at most `n` pieces -/
def pieces : Nat → List UInt8 → List Piece
  | n + 1, b :: l => (first b l).1 :: pieces n (first b l).2
  | _, _ => []
/-- the argument of `%b`, and whether it had a `\c` (48 is `0`) -/
def unescape : Nat → List UInt8 → List UInt8 × Bool
  | 0, _ => ([], false)
  | _ + 1, [] => ([], false)
  | n + 1, b :: l =>
    let put := fun (c : UInt8) (rest : List UInt8) => (c :: (unescape n rest).1, (unescape n rest).2)
    if b ≠ 92 then put b l else
    if l.head? = some 99 then ([], true) else
    if l.head? = some 48 then put (octByte ((l.tail.take 3).takeWhile octal?)) (l.tail.drop ((l.tail.take 3).takeWhile octal?).length) else
    match (l.take 3).takeWhile octal? with
    | d :: ds => put (octByte (d :: ds)) (l.drop (ds.length + 1))
    | [] => match l.head?.bind (escapes.lookup ·) with | some w => put w l.tail | none => put 92 l
/-- a number of an argument as written: its sign, its size, and whether something was wrong -/
structure CNum where
  neg : Bool
  mag : Nat
  bad : Bool
def digitVal (c : UInt8) : Nat := if 48 ≤ c ∧ c ≤ 57 then c.toNat - 48 else if 97 ≤ c ∧ c ≤ 102 then c.toNat - 87 else if 65 ≤ c ∧ c ≤ 70 then c.toNat - 55 else 99
def blank (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13)
def fold (base : Nat) (ds : List UInt8) (start : Nat) : Nat := ds.foldl (fun n d => n * base + digitVal d) start
/-- a C constant: blanks, a sign, then `0x` and hexadecimal digits, `0` and octal ones, or decimal ones; or `'c`, `"c`: the code of `c`. The empty word is 0 -/
def cNumber (a : List UInt8) : CNum :=
  if a = [] then ⟨false, 0, false⟩ else
  if a.head? = some 39 ∨ a.head? = some 34 then ⟨false, (a.getD 1 0).toNat, a.length != 2⟩ else
  let s := a.dropWhile blank
  let t := if s.head? = some 45 ∨ s.head? = some 43 then s.tail else s
  let hex : Bool := t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88)
  let base : Nat := if hex then 16 else if t.head? = some 48 then 8 else 10
  let u := if hex then t.drop 2 else t
  let ds := u.takeWhile (digitVal · < base)
  ⟨s.head? = some 45, fold base ds 0, ds.isEmpty || !(u.dropWhile (digitVal · < base)).isEmpty⟩
/-- for `%d %i`: the number of 64 bits with a sign, and whether the argument was farther out -/
def signedOf (n : CNum) : Int × Bool :=
  let limit : Nat := if n.neg then 9223372036854775808 else 9223372036854775807
  let m := if limit < n.mag then limit else n.mag
  (if n.neg then -(m : Int) else m, decide (limit < n.mag))
/-- for `%u %o %x %X`: a `-` counts backwards from 2^64 -/
def unsignedOf (n : CNum) : Nat × Bool :=
  if 18446744073709551616 ≤ n.mag then (18446744073709551615, true) else (if n.neg then (18446744073709551616 - n.mag) % 18446744073709551616 else n.mag, false)
def figure (capital : Bool) (d : Nat) : UInt8 := (if d < 10 then 48 + d else if capital then 55 + d else 87 + d).toUInt8
def inBaseS (b : Nat) (capital : Bool) (n : Nat) : List UInt8 :=
  if h : n < b ∨ b < 2 then [figure capital n] else inBaseS b capital (n / b) ++ [figure capital (n % b)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
/-- `pre`, `z` zeros and `t`, made as wide as the conversion says -/
def padTo (c : Conv) (zero : Bool) (pre : List UInt8) (z : Nat) (t : List UInt8) : List UInt8 :=
  let k := c.width - (pre.length + z + t.length)
  if c.flags.contains 45 then pre ++ List.replicate z 48 ++ t ++ List.replicate k 32
  else if zero then pre ++ List.replicate (z + k) 48 ++ t else List.replicate k 32 ++ pre ++ List.replicate z 48 ++ t
/-- a number conversion: 111 is `o`, 120 `x`, 88 `X`, 100 `d`, 105 `i` -/
def numberS (c : Conv) (negative : Bool) (v : Nat) : List UInt8 :=
  let base : Nat := if c.letter = 111 then 8 else if c.letter = 120 ∨ c.letter = 88 then 16 else 10
  let t := if c.prec = some 0 ∧ v = 0 then [] else inBaseS base (c.letter = 88) v
  let need := c.prec.getD 0 - t.length
  let z := if c.letter = 111 ∧ c.flags.contains 35 ∧ need = 0 ∧ t.head? ≠ some 48 then 1 else need
  let pre : List UInt8 :=
    if c.letter = 100 ∨ c.letter = 105 then (if negative then [45] else if c.flags.contains 43 then [43] else if c.flags.contains 32 then [32] else [])
    else if c.flags.contains 35 ∧ v ≠ 0 ∧ (c.letter = 120 ∨ c.letter = 88) then [48, c.letter] else []
  padTo c (c.flags.contains 48 && c.prec.isNone) pre z t
def cutS (p : Option Nat) (t : List UInt8) : List UInt8 := match p with | some n => t.take n | none => t
/-- one conversion of the argument `a` (a missing one is empty): the text, whether something was wrong, and whether the output ends -/
def convertS (c : Conv) (a : List UInt8) : List UInt8 × Bool × Bool :=
  if c.letter = 115 then (padTo c false [] 0 (cutS c.prec a), false, false) else
  if c.letter = 99 then (padTo c false [] 0 [a.headD 0], false, false) else
  if c.letter = 98 then (padTo c false [] 0 (cutS c.prec (unescape (a.length + 1) a).1), false, (unescape (a.length + 1) a).2) else
  if c.letter = 100 ∨ c.letter = 105 then
    (numberS c (decide ((signedOf (cNumber a)).1 < 0)) (signedOf (cNumber a)).1.natAbs, (signedOf (cNumber a)).2 || (cNumber a).bad, false)
  else (numberS c false (unsignedOf (cNumber a)).1, (unsignedOf (cNumber a)).2 || (cNumber a).bad, false)
structure Res where
  out : List UInt8
  bad : Bool
  stop : Bool
  used : Nat
/-- the format used once; `u`: how many arguments are used so far -/
def run : List Piece → List (List UInt8) → Nat → Res
  | [], _, u => ⟨[], false, false, u⟩
  | .byte b :: ps, as, u => { run ps as u with out := b :: (run ps as u).out }
  | .stop :: _, _, u => ⟨[], false, true, u⟩
  | .bad :: _, _, u => ⟨[], true, true, u⟩
  | .conv c :: ps, as, u =>
    let a := as.getD (if c.num = 0 then u else c.num - 1) []
    let u' := if c.num = 0 then u + 1 else max u c.num
    let r := convertS c a
    if r.2.2 then ⟨r.1, r.2.1, true, u'⟩ else
    ⟨r.1 ++ (run ps as u').out, r.2.1 || (run ps as u').bad, (run ps as u').stop, (run ps as u').used⟩
/-- again until no argument is left over, or none is used -/
def roundsS (p : List Piece) : Nat → List (List UInt8) → List UInt8 × Bool
  | 0, _ => ([], false)
  | n + 1, as =>
    let r := run p as 0
    if r.stop ∨ r.used = 0 ∨ as.length ≤ r.used then (r.out, r.bad)
    else (r.out ++ (roundsS p n (as.drop r.used)).1, r.bad || (roundsS p n (as.drop r.used)).2)
/-- the line on stderr when the status is 1 -/
def complaint : List UInt8 := text "printf: invalid argument or format\n"
/-- status, stdout, stderr -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  match (if args.head? = some (text "--") then args.tail else args) with
  | [] => (1, [], complaint)
  | f :: as =>
    let r := roundsS (pieces f.length f) (as.length + 1) as
    (if r.2 then 1 else 0, r.1, if r.2 then complaint else [])
/-- what follows the output -/
def tailS (b : Bool) : List UInt8 := [0] ++ (if b then complaint else []) ++ [if b then 1 else 0]
/-! ## Loops over bytes -/
def bit01 (b : Bool) : UInt64 := if b then 1 else 0
theorem say_app (n : Nat) (x : List UInt8) : ∀ (s : UInt64) (o : List UInt8), say n x s o = o ++ say n x s [] := by
  induction n with
  | zero => intro s o; simp [say]
  | succ n ih =>
    intro s o
    simp only [say]
    by_cases q : (s == 0) = true
    · simp [q]
    · rw [if_neg q, if_neg q, ih _ (put o _), ih _ (put [] _)]; simp [put]
theorem closing_eq (x o : List UInt8) (b : Bool) : closing x o (bit01 b) = o ++ tailS b := by
  cases b
  · show put (put o 0) 0 = _
    simp only [put, List.append_assoc]; rfl
  · rw [closing]
    simp only [bit01, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false]
    rw [say_app, say_app, say_app, say_app, say_app]
    simp only [put, List.append_assoc]; rfl
theorem isDigit_eq (b : UInt8) : isDigit b.toUInt64 = bit01 (digit? b) := allBytes (P := fun b => isDigit b.toUInt64 = bit01 (digit? b)) (by decide) b
theorem oct_eq (b : UInt8) : oct b.toUInt64 = bit01 (octal? b) := allBytes (P := fun b => oct b.toUInt64 = bit01 (octal? b)) (by decide) b
theorem flag_eq (b : UInt8) : (flagBit b.toUInt64 != 0) = isFlag b := allBytes (P := fun b => (flagBit b.toUInt64 != 0) = isFlag b) (by decide) b
theorem step_value (d : UInt8) (a : UInt64) (h : digit? d = true) (ha : a.toNat ≤ 4294967296) :
    (if a * 10 + (d.toUInt64 - 48) < 4294967296 then a * 10 + (d.toUInt64 - 48) else 4294967296).toNat = min (a.toNat * 10 + (d.toNat - 48)) 4294967296 := by
  have hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [digit?, UInt8.le_iff_toNat_le] using h
  have e : (a * 10 + (d.toUInt64 - 48)).toNat = a.toNat * 10 + (d.toNat - 48) := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
  split <;> rename_i q <;> simp only [UInt64.lt_iff_toNat_lt, e, UInt64.reduceToNat] at q ⊢ <;> omega
theorem cap (ds : List UInt8) : ∀ n, min (ds.foldl (fun n d => n * 10 + (d.toNat - 48)) (min n 4294967296)) 4294967296 = min (ds.foldl (fun n d => n * 10 + (d.toNat - 48)) n) 4294967296 := by
  have grow : ∀ (a : List UInt8) (n : Nat), n ≤ a.foldl (fun n d => n * 10 + (d.toNat - 48)) n := by
    intro a; induction a with
    | nil => intro n; exact Nat.le_refl n
    | cons d a ih => intro n; exact Nat.le_trans (show n ≤ n * 10 + (d.toNat - 48) by omega) (ih _)
  have mono : ∀ (a : List UInt8) (n k : Nat), n ≤ k → a.foldl (fun n d => n * 10 + (d.toNat - 48)) n ≤ a.foldl (fun n d => n * 10 + (d.toNat - 48)) k := by
    intro a; induction a with
    | nil => intro n k h; exact h
    | cons d a ih => intro n k h; exact ih _ _ (show n * 10 + (d.toNat - 48) ≤ k * 10 + (d.toNat - 48) by omega)
  intro n
  by_cases h : n ≤ 4294967296
  · rw [Nat.min_eq_left h]
  · have h1 := grow ds 4294967296
    have h2 := mono ds 4294967296 n (by omega)
    rw [show min n 4294967296 = 4294967296 by omega]; omega
theorem take_all {A : Type} (p : A → Bool) (l : List A) : l = l.takeWhile p ++ l.dropWhile p := List.takeWhile_append_dropWhile.symm
/-- a loop that steps over the bytes with the property `p` stops behind them -/
theorem skip_eq (p : UInt8 → Bool) (go : Nat → UInt64 → UInt64) (x : List UInt8) (j : UInt64) (h0 : rd x j = 0) (p0 : p 0 = false)
    (z : ∀ i, go 0 i = i) (s : ∀ n i (b : UInt8), rd x i = b.toUInt64 → go (n + 1) i = if p b then go n (i + 1) else i) :
    ∀ (l : List UInt8) (n : Nat) (i : UInt64), Seg x i j l → l.length ≤ n → Seg x (go n i) j (l.dropWhile p) := by
  intro l
  induction l with
  | nil =>
    intro n i h _
    cases n with
    | zero => rwa [z]
    | succ n => rw [s n i 0 (by rw [h.nil_eq, h0]; rfl), p0]; exact h
  | cons b l ih =>
    intro n i h hn
    obtain ⟨_, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [s n i b h2]
      cases q : p b
      · rw [List.dropWhile_cons_of_neg (by simp [q])]; exact h
      · rw [List.dropWhile_cons_of_pos q]; exact ih n (i + 1) h3 (by simpa using hn)
theorem digitsEnd_eq {x j l i} (h : Seg x i j l) (h0 : rd x j = 0) : Seg x (digitsEnd (len' x) x i) j (l.dropWhile digit?) := by
  refine skip_eq digit? (fun n i => digitsEnd n x i) x j h0 (by decide) (fun _ => rfl) (fun n i b hb => ?_) l _ i h h.fuel
  rw [digitsEnd, hb, isDigit_eq]; cases digit? b <;> rfl
theorem flagsEnd_eq {x j l i} (h : Seg x i j l) (h0 : rd x j = 0) : Seg x (flagsEnd (len' x) x i) j (l.dropWhile isFlag) := by
  refine skip_eq isFlag (fun n i => flagsEnd n x i) x j h0 (by decide) (fun _ => rfl) (fun n i b hb => ?_) l _ i h h.fuel
  rw [flagsEnd, hb, flag_eq]
theorem digitsValue_eq {x j} (h0 : rd x j = 0) : ∀ (l : List UInt8) (n : Nat) (i a : UInt64), Seg x i j l → l.length ≤ n → a.toNat ≤ 4294967296 →
    (digitsValue n x i a).toNat = min ((l.takeWhile digit?).foldl (fun n d => n * 10 + (d.toNat - 48)) a.toNat) 4294967296 := by
  intro l
  induction l with
  | nil =>
    intro n i a h _ ha
    have : rd x i = (0 : UInt8).toUInt64 := by rw [h.nil_eq, h0]; rfl
    cases n with
    | zero => simp [digitsValue]; omega
    | succ n => rw [digitsValue, this, isDigit_eq, if_pos (by rfl)]; simp; omega
  | cons b l ih =>
    intro n i a h hn ha
    obtain ⟨_, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [digitsValue, h2, isDigit_eq]
      cases q : digit? b
      · rw [if_pos (by rfl), List.takeWhile_cons_of_neg (by simp [q])]; simp; omega
      · rw [if_neg (by decide), List.takeWhile_cons_of_pos q]
        have e := step_value b a q ha
        rw [ih n (i + 1) _ h3 (by simpa using hn) (by rw [e]; omega), e, cap, List.foldl_cons]
theorem value_at {x j l i} (h : Seg x i j l) (h0 : rd x j = 0) : (digitsValue (len' x) x i 0).toNat = value (l.takeWhile digit?) :=
  digitsValue_eq h0 l _ i 0 h h.fuel (by decide)
theorem flagBit_le (b : UInt8) : ∀ m : UInt64, (flagBit b.toUInt64 &&& m != 0) = true → isFlag b = true := by
  intro m h
  rw [← flag_eq]; cases q : flagBit b.toUInt64 != 0
  · simp only [bne_eq_false_iff_eq] at q; rw [q] at h; simp at h
  · rfl
theorem or_and (a b m : UInt64) : ((a ||| b) &&& m != 0) = ((a &&& m != 0) || (b &&& m != 0)) := by
  have e : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := UInt64.toNat_inj.1 (by
    simp only [UInt64.toNat_and, UInt64.toNat_or]; exact Nat.and_or_distrib_right _ _ _)
  have z : ∀ c d : UInt64, (c ||| d = 0) ↔ (c = 0 ∧ d = 0) := fun c d => by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj]; simp only [UInt64.toNat_or, UInt64.toNat_zero]; exact Nat.or_eq_zero_iff
  rw [e, Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, z]
  by_cases p : a &&& m = 0 <;> simp [p]
theorem flagsValue_eq {x j} (h0 : rd x j = 0) (m : UInt64) : ∀ (l : List UInt8) (n : Nat) (i a : UInt64), Seg x i j l → l.length ≤ n →
    (flagsValue n x i a &&& m != 0) = ((a &&& m != 0) || (l.takeWhile isFlag).any (fun c => flagBit c.toUInt64 &&& m != 0)) := by
  intro l
  induction l with
  | nil =>
    intro n i a h _
    have : flagBit (rd x i) = 0 := by rw [h.nil_eq, h0]; rfl
    cases n with
    | zero => simp [flagsValue]
    | succ n => rw [flagsValue, this, if_neg (by decide)]; simp
  | cons b l ih =>
    intro n i a h hn
    obtain ⟨_, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [flagsValue, h2, flag_eq]
      cases q : isFlag b
      · rw [if_neg (by decide), List.takeWhile_cons_of_neg (by simp [q])]; simp
      · rw [if_pos rfl, List.takeWhile_cons_of_pos q, ih n (i + 1) _ h3 (by simpa using hn), or_and, List.any_cons, Bool.or_assoc]
theorem letterOk_eq (b : UInt8) : letterOk b.toUInt64 = bit01 (letters.contains b) := allBytes (P := fun b => letterOk b.toUInt64 = bit01 (letters.contains b)) (by decide) b
/-! ## The format -/
def HasFlag (f : UInt64) (fs : List UInt8) : Prop := ∀ c : UInt8, isFlag c = true → (f &&& flagBit c.toUInt64 != 0) = fs.contains c
def IsPiece (g : P) : Piece → Prop
  | .byte c => g.k = 0 ∧ g.c = c.toUInt64
  | .stop => g.k = 2
  | .bad => g.k = 3
  | .conv c => g.k = 1 ∧ g.c = c.letter.toUInt64 ∧ HasFlag g.f c.flags ∧ g.w.toNat = c.width ∧ c.width ≤ 1000000 ∧
      g.p.toNat = (match c.prec with | none => 0 | some n => n + 1) ∧ c.prec.getD 0 ≤ 1000000 ∧ g.n.toNat = c.num ∧ c.num ≤ 4294967296
theorem flags_have {x j l i} (h : Seg x i j l) (h0 : rd x j = 0) : HasFlag (flagsValue (len' x) x i 0) (l.takeWhile isFlag) := by
  intro c hc
  rw [flagsValue_eq h0 _ l _ i 0 h h.fuel]
  have z : ((0 : UInt64) &&& flagBit c.toUInt64 != 0) = false := by
    have : (0 : UInt64) &&& flagBit c.toUInt64 = 0 := UInt64.toNat_inj.1 (by simp)
    simp [this]
  rw [z, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  have one : ∀ d : UInt8, isFlag d = true → (flagBit d.toUInt64 &&& flagBit c.toUInt64 != 0) = (d == c) := by
    intro d hd
    have key : ∀ d ∈ [(45 : UInt8), 43, 32, 35, 48], ∀ c ∈ [(45 : UInt8), 43, 32, 35, 48], (flagBit d.toUInt64 &&& flagBit c.toUInt64 != 0) = (d == c) := by decide
    have mem : ∀ e : UInt8, isFlag e = true → e ∈ [(45 : UInt8), 43, 32, 35, 48] := fun e he => by
      simp only [isFlag, Bool.or_eq_true, beq_iff_eq] at he; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases he with (((q | q) | q) | q) | q <;> simp [q]
    exact key d (mem d hd) c (mem c hc)
  have flagged : ∀ d ∈ l.takeWhile isFlag, isFlag d = true := fun d hd => List.all_eq_true.1 List.all_takeWhile d hd
  constructor
  · rintro ⟨d, hd, e⟩
    rw [one d (flagged d hd), beq_iff_eq] at e; exact e ▸ hd
  · intro hm; exact ⟨c, hm, by rw [one c hc]; simp⟩
theorem head_rd {x i j l} (h : Seg x i j l) (h0 : rd x j = 0) (hz : 0 ∉ l) (c : UInt8) (hc : c ≠ 0) : (rd x i = c.toUInt64) = (l.head? = some c) := by
  cases l with
  | nil =>
    rw [h.nil_eq, h0]; simp only [List.head?_nil, reduceCtorEq, eq_iff_iff, iff_false]
    intro q; exact hc (UInt8.toUInt64_inj.1 q.symm)
  | cons b l => rw [h.cons.2.1, u8c]; simp
theorem tail_seg {x i j l} (h : Seg x i j l) (b : UInt8) (hb : l.head? = some b) : Seg x (i + 1) j l.tail := by
  cases l with
  | nil => simp at hb
  | cons c l => exact h.cons.2.2.1
theorem mem_drop_zero {p : UInt8 → Bool} {l : List UInt8} (h : 0 ∉ l) : 0 ∉ l.dropWhile p := fun m => h ((List.dropWhile_suffix p).subset m)
theorem tail_zero {l : List UInt8} (h : 0 ∉ l) : 0 ∉ l.tail := fun m => h ((List.tail_suffix l).subset m)
theorem suffix_drop (p : UInt8 → Bool) {l m : List UInt8} (h : l <:+ m) : l.dropWhile p <:+ m := (List.dropWhile_suffix p).trans h
theorem suffix_tail {l m : List UInt8} (h : l <:+ m) : l.tail <:+ m := (List.tail_suffix l).trans h
theorem conv_eq {x i j l} (h : Seg x i j l) (h0 : rd x j = 0) (hz : 0 ∉ l) :
    IsPiece (convAt x i) (conversion l).1 ∧ ((conversion l).1 ≠ .bad → Seg x (convAt x i).to j (conversion l).2) ∧ (conversion l).2 <:+ l := by
  have c37 := head_rd h h0 hz 37 (by decide)
  rw [convAt, conversion]
  have e37 : (rd x i == 37) = decide (l.head? = some 37) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (37 : UInt64) = (37 : UInt8).toUInt64 from rfl, c37]
  simp only [e37, decide_eq_true_eq]
  by_cases q : l.head? = some 37
  · simp only [if_pos q]
    exact ⟨⟨rfl, rfl⟩, fun _ => tail_seg h 37 q, List.tail_suffix l⟩
  · simp only [if_neg q]
    have he := digitsEnd_eq h h0
    have hv := value_at h h0
    have zr : 0 ∉ l.dropWhile digit? := mem_drop_zero hz
    have c36 := head_rd he h0 zr 36 (by decide)
    have lt : i < digitsEnd (len' x) x i ↔ l.takeWhile digit? ≠ [] := by
      obtain ⟨k, k1, k2⟩ := (h.of_eq (take_all digit? l)).append
      have : k = digitsEnd (len' x) x i := by
        have a := k2.le.1; have b := he.le.1; exact UInt64.toNat_inj.1 (by omega)
      rw [← this, lt64]
      have a := k1.le.1
      constructor
      · intro r c; rw [c] at a; simp at a; omega
      · intro r; have := List.length_pos_iff.2 r; omega
    have named : (if i < digitsEnd (len' x) x i && rd x (digitsEnd (len' x) x i) == 36 then 1 else 0 : UInt64) =
        bit01 (!(l.takeWhile digit?).isEmpty && (l.dropWhile digit?).head? == some 36) := by
      have e : (i < digitsEnd (len' x) x i && rd x (digitsEnd (len' x) x i) == 36) =
          (!(l.takeWhile digit?).isEmpty && (l.dropWhile digit?).head? == some 36) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt, Bool.not_eq_true', List.isEmpty_eq_false_iff]
        rw [show (36 : UInt64) = (36 : UInt8).toUInt64 from rfl, c36]
      rw [e]; rfl
    simp only [named]
    generalize hn : (!(l.takeWhile digit?).isEmpty && (l.dropWhile digit?).head? == some 36) = nm
    have b1 : ∀ b : Bool, (bit01 b == 1) = b := fun b => by cases b <;> rfl
    simp only [b1]
    generalize hl1 : (if nm = true then (l.dropWhile digit?).tail else l) = l1
    have h1 : Seg x (if nm = true then digitsEnd (len' x) x i + 1 else i) j l1 ∧ 0 ∉ l1 ∧ l1 <:+ l := by
      subst hl1
      cases nm
      · exact ⟨h, hz, List.suffix_refl l⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hn
        exact ⟨tail_seg he 36 hn.2, tail_zero zr, suffix_tail (List.dropWhile_suffix _)⟩
    obtain ⟨h1, z1, s1⟩ := h1
    generalize (if nm = true then digitsEnd (len' x) x i + 1 else i) = p1 at h1 ⊢
    have h2 := flagsEnd_eq h1 h0
    have fl := flags_have h1 h0
    have z2 : 0 ∉ l1.dropWhile isFlag := mem_drop_zero z1
    have s2 : l1.dropWhile isFlag <:+ l := suffix_drop _ s1
    have wv := value_at h2 h0
    have h3 := digitsEnd_eq h2 h0
    generalize flagsEnd (len' x) x p1 = p2 at h2 h3 wv ⊢
    generalize hl2 : l1.dropWhile isFlag = l2 at h2 h3 wv z2 s2 ⊢
    have z3 : 0 ∉ l2.dropWhile digit? := mem_drop_zero z2
    have s3 : l2.dropWhile digit? <:+ l := suffix_drop _ s2
    generalize digitsEnd (len' x) x p2 = p3 at h3 ⊢
    generalize hl3 : l2.dropWhile digit? = l3 at h3 z3 s3 ⊢
    have c46 := head_rd h3 h0 z3 46 (by decide)
    have dot : (if rd x p3 == 46 then 1 else 0 : UInt64) = bit01 (decide (l3.head? = some 46)) := by
      have e : (rd x p3 == 46) = decide (l3.head? = some 46) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (46 : UInt64) = (46 : UInt8).toUInt64 from rfl, c46]
      rw [e]; rfl
    simp only [dot, b1, decide_eq_true_eq]
    generalize hl4 : (if l3.head? = some 46 then l3.tail.dropWhile digit? else l3) = l4
    have p4 : ∃ p4, p4 = (if l3.head? = some 46 then digitsEnd (len' x) x (p3 + 1) else p3) ∧ Seg x p4 j l4 ∧ 0 ∉ l4 ∧ l4 <:+ l ∧
        (if l3.head? = some 46 then digitsValue (len' x) x (p3 + 1) 0 + 1 else 0 : UInt64).toNat =
          (match (if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none : Option Nat) with | none => 0 | some n => n + 1) ∧
        (if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none : Option Nat).getD 0 ≤ 4294967296 := by
      refine ⟨_, rfl, ?_⟩
      subst hl4
      by_cases d : l3.head? = some 46
      · simp only [if_pos d]
        have t := tail_seg h3 46 d
        have v := value_at t h0
        have vl : value (l3.tail.takeWhile digit?) ≤ 4294967296 := Nat.min_le_right _ _
        refine ⟨digitsEnd_eq t h0, mem_drop_zero (tail_zero z3), suffix_drop _ (suffix_tail s3), ?_, by simpa using vl⟩
        rw [UInt64.toNat_add, v]; simp; omega
      · simp only [if_neg d]
        exact ⟨h3, z3, s3, rfl, by simp⟩
    obtain ⟨p4, ep4, h4, z4, s4, pv, pl⟩ := p4
    rw [← ep4]
    cases l4 with
    | nil =>
      have e0 : rd x p4 = 0 := by rw [h4.nil_eq, h0]
      simp only [e0, beq_self_eq_true, if_true]
      exact ⟨rfl, fun c => absurd rfl c, List.nil_suffix⟩
    | cons c t =>
      have hc : ¬ c = 0 := by simp at z4; exact Ne.symm z4.1
      obtain ⟨_, g2, g3, _⟩ := h4.cons
      have st : t <:+ l := (List.suffix_cons c t).trans s4
      have ne : (rd x p4 == 0) = false := by rw [g2]; simp [zero8, hc]
      simp only [ne, Bool.false_eq_true, if_false]
      have nv : (if nm = true then digitsValue (len' x) x i 0 else 0).toNat = (if nm = true then value (l.takeWhile digit?) else 0) := by
        cases nm
        · rfl
        · exact hv
      have nz : (nm && (if nm = true then digitsValue (len' x) x i 0 else 0) == 0) = (nm && value (l.takeWhile digit?) == 0) := by
        cases nm
        · rfl
        · simp only [if_true, Bool.true_and]
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, hv]; rfl
      have lk : (letterOk (rd x p4) == 0) = !letters.contains c := by rw [g2, letterOk_eq]; cases letters.contains c <;> rfl
      have wlt : (1000000 < digitsValue (len' x) x p2 0) = (1000000 < value (l2.takeWhile digit?)) := by rw [lt64, wv]; rfl
      have plt : (1000001 < (if l3.head? = some 46 then digitsValue (len' x) x (p3 + 1) 0 + 1 else 0 : UInt64)) =
          (1000000 < (if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none : Option Nat).getD 0) := by
        rw [lt64, pv]
        by_cases o : l3.head? = some 46
        · simp only [if_pos o]; exact propext ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩
        · simp only [if_neg o]; exact propext ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      have cond : (nm && (if nm = true then digitsValue (len' x) x i 0 else 0) == 0 || letterOk (rd x p4) == 0 || decide (1000000 < digitsValue (len' x) x p2 0) ||
            decide (1000001 < (if l3.head? = some 46 then digitsValue (len' x) x (p3 + 1) 0 + 1 else 0 : UInt64))) =
          ((nm && value (l.takeWhile digit?) == 0) || !letters.contains c || decide (1000000 < value (l2.takeWhile digit?)) ||
            decide (1000000 < (if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none : Option Nat).getD 0)) := by
        rw [nz, lk]; simp only [wlt, plt]
      simp only [cond]
      generalize hc' : ((nm && value (l.takeWhile digit?) == 0) || !letters.contains c || decide (1000000 < value (l2.takeWhile digit?)) ||
            decide (1000000 < (if l3.head? = some 46 then some (value (l3.tail.takeWhile digit?)) else none : Option Nat).getD 0)) = bad
      cases bad
      · simp only [Bool.false_eq_true, if_false]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hc'
        have nl : value (l.takeWhile digit?) ≤ 4294967296 := Nat.min_le_right _ _
        refine ⟨⟨rfl, g2, fl, wv, hc'.1.2, pv, hc'.2, nv, ?_⟩, fun _ => g3, st⟩
        show (if nm = true then value (l.takeWhile digit?) else 0) ≤ 4294967296
        split <;> omega
      · simp only [if_true]
        exact ⟨rfl, fun c => absurd rfl c, st⟩
/-! ### escapes and octal numbers -/
theorem escape_eq (b : UInt8) : escape b.toUInt64 = ((escapes.lookup b).getD 0).toUInt64 ∧ escapes.lookup b ≠ some 0 :=
  allBytes (P := fun b => escape b.toUInt64 = ((escapes.lookup b).getD 0).toUInt64 ∧ escapes.lookup b ≠ some 0) (by decide) b
theorem octal_val (b : UInt8) : octal? b = true → ∃ k : Fin 8, b = 48 + UInt8.ofNat k.val := allBytes (P := fun b => octal? b = true → ∃ k : Fin 8, b = 48 + UInt8.ofNat k.val) (by decide) b
theorem val1 : ∀ c : Fin 8, (48 + UInt8.ofNat c.val).toUInt64 - 48 = (0 * 8 + (48 + UInt8.ofNat c.val - 48) : UInt8).toUInt64 := by decide
theorem val2 : ∀ c d : Fin 8, ((48 + UInt8.ofNat c.val).toUInt64 - 48) * 8 + ((48 + UInt8.ofNat d.val).toUInt64 - 48) = ((0 * 8 + (48 + UInt8.ofNat c.val - 48)) * 8 + (48 + UInt8.ofNat d.val - 48) : UInt8).toUInt64 := by decide
theorem val3 : ∀ c d e : Fin 8, ((((48 + UInt8.ofNat c.val).toUInt64 - 48) * 8 + ((48 + UInt8.ofNat d.val).toUInt64 - 48)) * 8 + ((48 + UInt8.ofNat e.val).toUInt64 - 48)) &&& 255 =
    (((0 * 8 + (48 + UInt8.ofNat c.val - 48)) * 8 + (48 + UInt8.ofNat d.val - 48)) * 8 + (48 + UInt8.ofNat e.val - 48) : UInt8).toUInt64 := by decide
/-- the octal number of up to three digits at i -/
theorem octs_eq {x i j l} (h : Seg x i j l) (h0 : rd x j = 0) :
    octs x i = ((l.take 3).takeWhile octal?).length.toUInt64 ∧ octValue x i (octs x i) = (octByte ((l.take 3).takeWhile octal?)).toUInt64 := by
  have hl := h.le
  have z : octal? 0 = false := by decide
  have r : ∀ k : UInt64, k.toNat ≤ l.length → rd x (i + k) = (l.getD k.toNat 0).toUInt64 := fun k hk => arg_rd _ h h0 k hk
  have o : ∀ k : UInt64, k.toNat ≤ l.length → oct (rd x (i + k)) = bit01 (octal? (l.getD k.toNat 0)) := fun k hk => by rw [r k hk, oct_eq]
  have r0 : rd x i = (l.getD 0 0).toUInt64 := by have := r 0 (Nat.zero_le _); rwa [UInt64.add_zero] at this
  have o0 : oct (rd x i) = bit01 (octal? (l.getD 0 0)) := by rw [r0, oct_eq]
  have no : ∀ b : Bool, (bit01 b == 0) = !b := fun b => by cases b <;> rfl
  match l, r, o, r0, o0 with
  | [], r, o, r0, o0 =>
    have e : octs x i = 0 := by rw [octs, o0, no]; simp [z]
    rw [e]; exact ⟨rfl, rfl⟩
  | a :: t, r, o, r0, o0 =>
    simp only [List.getD_cons_zero] at r0 o0
    cases qa : octal? a
    · have e : octs x i = 0 := by rw [octs, o0, no, qa]; rfl
      rw [e]; simp [List.takeWhile_cons_of_neg, qa]; rfl
    · obtain ⟨va, ha⟩ := octal_val a qa
      have o1 := o 1 (by simp)
      simp only [show (1 : UInt64).toNat = 1 from rfl, List.getD_cons_succ] at o1
      match t, r, o1 with
      | [], r, o1 =>
        have e : octs x i = 1 := by rw [octs, o0, o1, no, no, qa]; simp [z]
        rw [e]
        refine ⟨by simp [qa], ?_⟩
        rw [octValue]; simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, r0]
        simp only [octByte, List.take_succ_cons, List.take_nil, List.takeWhile_cons_of_pos qa, List.takeWhile_nil, List.foldl_cons, List.foldl_nil]
        rw [ha]; exact val1 va
      | b :: u, r, o1 =>
        simp only [List.getD_cons_zero] at o1
        have r1 := r 1 (by simp)
        simp only [show (1 : UInt64).toNat = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero] at r1
        cases qb : octal? b
        · have e : octs x i = 1 := by rw [octs, o0, o1, no, no, qa, qb]; rfl
          rw [e]
          refine ⟨by simp [qa, qb], ?_⟩
          rw [octValue]; simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, r0]
          simp only [octByte, List.take_succ_cons, List.takeWhile_cons_of_pos qa, List.takeWhile_cons_of_neg (show ¬ octal? b = true by simp [qb]), List.foldl_cons, List.foldl_nil]
          rw [ha]; exact val1 va
        · obtain ⟨vb, hb⟩ := octal_val b qb
          have o2 := o 2 (by simp)
          simp only [show (2 : UInt64).toNat = 2 from rfl, List.getD_cons_succ] at o2
          match u, r, o2 with
          | [], r, o2 =>
            have e : octs x i = 2 := by rw [octs, o0, o1, o2, no, no, no, qa, qb]; simp [z]
            rw [e]
            refine ⟨by simp [qa, qb], ?_⟩
            rw [octValue]; simp only [show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, r0, r1]
            simp only [octByte, List.take_succ_cons, List.take_nil, List.takeWhile_cons_of_pos qa, List.takeWhile_cons_of_pos qb, List.takeWhile_nil, List.foldl_cons, List.foldl_nil]
            rw [ha, hb]; exact val2 va vb
          | c :: w, r, o2 =>
            simp only [List.getD_cons_zero] at o2
            have r2 := r 2 (by simp)
            simp only [show (2 : UInt64).toNat = 2 from rfl, List.getD_cons_succ, List.getD_cons_zero] at r2
            cases qc : octal? c
            · have e : octs x i = 2 := by rw [octs, o0, o1, o2, no, no, no, qa, qb, qc]; rfl
              rw [e]
              refine ⟨by simp [qa, qb, qc], ?_⟩
              rw [octValue]; simp only [show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, r0, r1]
              simp only [octByte, List.take_succ_cons, List.takeWhile_cons_of_pos qa, List.takeWhile_cons_of_pos qb, List.takeWhile_cons_of_neg (show ¬ octal? c = true by simp [qc]), List.foldl_cons, List.foldl_nil]
              rw [ha, hb]; exact val2 va vb
            · obtain ⟨vc, hc⟩ := octal_val c qc
              have e : octs x i = 3 := by rw [octs, o0, o1, o2, no, no, no, qa, qb, qc]; rfl
              rw [e]
              refine ⟨by simp [qa, qb, qc], ?_⟩
              rw [octValue]; simp only [show ((3 : UInt64) == 0) = false from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, r0, r1, r2]
              simp only [octByte, List.take_succ_cons, List.take_zero, List.takeWhile_cons_of_pos qa, List.takeWhile_cons_of_pos qb, List.takeWhile_cons_of_pos qc, List.takeWhile_nil, List.foldl_cons, List.foldl_nil]
              rw [ha, hb, hc]; exact val3 va vb vc
theorem run_len (l : List UInt8) : ((l.take 3).takeWhile octal?).length ≤ 3 ∧ ((l.take 3).takeWhile octal?).length ≤ l.length := by
  have := (List.takeWhile_prefix (l := l.take 3) octal?).length_le; simp at this; omega
theorem first_eq {x i j b l} (h : Seg x i j (b :: l)) (h0 : rd x j = 0) (hz : 0 ∉ b :: l) :
    IsPiece (pieceAt x i) (first b l).1 ∧ ((first b l).1 ≠ .bad → Seg x (pieceAt x i).to j (first b l).2) ∧ (first b l).2 <:+ l := by
  have r0 : rd x i = b.toUInt64 := h.cons.2.1
  have h1 : Seg x (i + 1) j l := h.cons.2.2.1
  simp only [List.mem_cons, not_or] at hz
  have c37 : (rd x i == 37) = decide (b = 37) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, r0, show (37 : UInt64) = (37 : UInt8).toUInt64 from rfl, u8c]
  have c92 : (rd x i != 92) = !decide (b = 92) := by
    have : (rd x i == 92) = decide (b = 92) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, r0, show (92 : UInt64) = (92 : UInt8).toUInt64 from rfl, u8c]
    rw [bne, this]
  unfold pieceAt first
  simp only [c37, c92, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  by_cases q1 : b = 37
  · simp only [if_pos q1]; exact conv_eq h1 h0 hz.2
  · simp only [if_neg q1]
    by_cases q2 : b = 92
    · simp only [if_pos q2]
      obtain ⟨o1, o2⟩ := octs_eq h1 h0
      have bound := run_len l
      have rb := head_rd h1 h0 hz.2
      cases ht : (l.take 3).takeWhile octal? with
      | cons d ds =>
        rw [ht] at o1 o2 bound
        have dl : ds.length + 1 ≤ l.length := by simpa using bound.2
        have kn : (octs x (i + 1)).toNat = ds.length + 1 := by rw [o1]; simp [Nat.toUInt64_eq]; simp at bound; omega
        have kz : (octs x (i + 1) != 0) = true := by
          rw [bne_iff_ne]; intro c; rw [c] at kn; simp at kn
        simp only [kz, if_true]
        refine ⟨⟨rfl, o2⟩, fun _ => ?_, List.drop_suffix _ _⟩
        have := h1.skip (octs x (i + 1)) (by omega)
        rwa [kn] at this
      | nil =>
        rw [ht] at o1
        have kz : (octs x (i + 1) != 0) = false := by rw [o1]; rfl
        simp only [kz, Bool.false_eq_true, if_false]
        cases l with
        | nil =>
          have e : rd x (i + 1) = 0 := by rw [h1.nil_eq, h0]
          simp only [e]
          refine ⟨⟨rfl, rfl⟩, fun _ => h1, List.suffix_refl _⟩
        | cons c t =>
          obtain ⟨_, g2, g3, g4⟩ := h1.cons
          have e99 : (rd x (i + 1) == 99) = decide (c = 99) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, g2, show (99 : UInt64) = (99 : UInt8).toUInt64 from rfl, u8c]
          have e34 : (rd x (i + 1) == 34) = decide (c = 34) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, g2, show (34 : UInt64) = (34 : UInt8).toUInt64 from rfl, u8c]
          have two : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
          simp only [e99, e34, decide_eq_true_eq]
          by_cases p1 : c = 99
          · simp only [if_pos p1]; exact ⟨rfl, fun _ => two ▸ g3, List.suffix_cons _ _⟩
          · simp only [if_neg p1]
            by_cases p2 : c = 34
            · simp only [if_pos p2]; exact ⟨⟨rfl, rfl⟩, fun _ => two ▸ g3, List.suffix_cons _ _⟩
            · simp only [if_neg p2, g2]
              obtain ⟨es, en⟩ := escape_eq c
              cases ec : escapes.lookup c with
              | none =>
                rw [ec] at es
                have : (escape c.toUInt64 != 0) = false := by rw [es]; rfl
                simp only [this, Bool.false_eq_true, if_false]
                exact ⟨⟨rfl, rfl⟩, fun _ => h1, List.suffix_refl _⟩
              | some w =>
                rw [ec] at es en
                have : (escape c.toUInt64 != 0) = true := by
                  rw [es, bne_iff_ne]; simp only [Option.getD_some, ne_eq, zero8]; exact fun c => en (by rw [c])
                simp only [this, if_true]
                exact ⟨⟨rfl, es⟩, fun _ => two ▸ g3, List.suffix_cons _ _⟩
    · simp only [if_neg q2]
      exact ⟨⟨rfl, r0⟩, fun _ => h1, List.suffix_refl _⟩
/-! ## The arguments -/
/-- the argument at `a` is `w`; behind the last one there is an empty one -/
def ArgAt (x : List UInt8) (a e : UInt64) (w : List UInt8) : Prop :=
  0 ∉ w ∧ w.length < 2 ^ 32 ∧ ((a < e ∧ ∃ j, Seg x a j w ∧ rd x j = 0 ∧ j < e) ∨ (¬ a < e ∧ w = []))
theorem argEnd_range (x : List UInt8) : ∀ (n : Nat) (i : UInt64), i.toNat + n < 2 ^ 64 → i.toNat ≤ (argEnd n x i).toNat ∧ (argEnd n x i).toNat ≤ i.toNat + n := by
  intro n
  induction n with
  | zero => intro i _; simp [argEnd]
  | succ n ih =>
    intro i h
    rw [argEnd]; split
    · omega
    · have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := ih (i + 1) (by omega); omega
theorem skip_past {x : List UInt8} (hx : x.length < 2 ^ 32) : ∀ (n : Nat) (k i : UInt64), i.toNat + n * 4294967296 < 2 ^ 63 → i.toNat ≤ (skipArgs n x k i).toNat := by
  intro n
  induction n with
  | zero => intro k i _; exact Nat.le_refl _
  | succ n ih =>
    intro k i h
    rw [skipArgs]; split
    · exact Nat.le_refl _
    · have hl : len' x < 4294967296 := hx
      have r := argEnd_range x (len' x) i (by omega)
      have e : (argEnd (len' x) x i + 1).toNat = (argEnd (len' x) x i).toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := ih (k - 1) (argEnd (len' x) x i + 1) (by omega); omega
theorem arg_here {x b e a as} (h : Seg x b e (words (a :: as))) (ha : 0 ∉ a) : ArgAt x b e a := by
  obtain ⟨g1, g2, g3, g4⟩ := arg_step h ha
  have l1 := g1.le; have l3 := g3.le
  have nx : (argEnd (len' x) x b + 1).toNat = (argEnd (len' x) x b).toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨ha, by omega, .inl ⟨g4, _, g1, g2, by rw [lt64]; omega⟩⟩
theorem skipArgs_at (as : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (k b e : UInt64), (∀ a ∈ as, 0 ∉ a) → Seg x b e (words as) → as.length < n → n ≤ 256 →
    ArgAt x (skipArgs n x k b) e (as.getD k.toNat []) ∧ (if k.toNat ≤ as.length then Seg x (skipArgs n x k b) e (words (as.drop k.toNat)) else ¬ skipArgs n x k b < e) := by
  induction as with
  | nil =>
    intro n x k b e _ h hn hn'
    cases h.nil_eq
    have hl := h.le
    have past := skip_past hl.2.2 n k b (by have := Nat.mul_le_mul_right 4294967296 hn'; omega)
    have nl : ¬ skipArgs n x k b < b := by rw [lt64]; omega
    refine ⟨⟨by simp, by simp, .inr ⟨nl, by simp⟩⟩, ?_⟩
    split
    · rename_i q
      have : k = 0 := UInt64.toNat_inj.1 (by simpa using q)
      cases n with
      | zero => simp at hn
      | succ n => rw [this, skipArgs, if_pos (by rfl)]; simpa using h
    · exact nl
  | cons a as ih =>
    intro n x k b e h0 h hn hn'
    cases n with
    | zero => simp at hn
    | succ n =>
      have ha : 0 ∉ a := h0 a (by simp)
      by_cases q : k = 0
      · subst q
        rw [skipArgs, if_pos (by rfl)]
        exact ⟨arg_here h ha, by simpa using h⟩
      · obtain ⟨_, _, g3, _⟩ := arg_step h ha
        have kp : 0 < k.toNat := Nat.pos_of_ne_zero fun c => q (UInt64.toNat_inj.1 c)
        have k1 : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))
        rw [skipArgs, if_neg (by simpa using q)]
        have := ih n x (k - 1) _ e (fun b hb => h0 b (by simp [hb])) g3 (by simpa using hn) (by omega)
        rw [k1] at this
        have gd : (a :: as).getD k.toNat [] = as.getD (k.toNat - 1) [] := by
          conv => lhs; rw [show k.toNat = (k.toNat - 1) + 1 by omega]
          rfl
        have dr : (a :: as).drop k.toNat = as.drop (k.toNat - 1) := by
          conv => lhs; rw [show k.toNat = (k.toNat - 1) + 1 by omega]
          rfl
        rw [gd, dr]
        refine ⟨this.1, ?_⟩
        have iff : k.toNat ≤ (a :: as).length ↔ k.toNat - 1 ≤ as.length := by simp <;> omega
        simp only [iff]; exact this.2
/-! ## `%b` -/
theorem unescaped_eq {x j} (h0 : rd x j = 0) : ∀ (n m : Nat) (l : List UInt8) (i : UInt64) (t : List UInt8), Seg x i j l → 0 ∉ l → l.length ≤ n → l.length < m →
    (unescaped n x i t).t = t ++ (unescape m l).1 ∧ (unescaped n x i t).stop = bit01 (unescape m l).2 ∧ (unescape m l).1.length ≤ l.length := by
  intro n
  induction n with
  | zero =>
    intro m l i t _ _ hn hm
    cases l with
    | nil => cases m with
      | zero => omega
      | succ m => simp [unescaped, unescape, bit01]
    | cons b l => simp at hn
  | succ n ih =>
    intro m l i t h hz hn hm
    cases m with
    | zero => omega
    | succ m =>
      cases l with
      | nil =>
        have e : rd x i = 0 := by rw [h.nil_eq, h0]
        simp [unescaped, unescape, e, bit01]
      | cons b l =>
        simp only [List.mem_cons, not_or] at hz
        obtain ⟨_, g2, g3, _⟩ := h.cons
        have hb : ¬ b = 0 := Ne.symm hz.1
        simp only [List.length_cons] at hn hm
        have n0 : (rd x i == 0) = false := by rw [g2]; simp [zero8, hb]
        have e92 : (rd x i != 92) = !decide (b = 92) := by
          have : (rd x i == 92) = decide (b = 92) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, g2, show (92 : UInt64) = (92 : UInt8).toUInt64 from rfl, u8c]
          rw [bne, this]
        have step : ∀ (c : UInt8) (w : UInt64) (rest : List UInt8) (p : UInt64), w.toUInt8 = c → Seg x p j rest → 0 ∉ rest → rest.length ≤ l.length →
            (unescaped n x p (put t w)).t = t ++ (c :: (unescape m rest).1) ∧ (unescaped n x p (put t w)).stop = bit01 (unescape m rest).2 ∧
              (c :: (unescape m rest).1).length ≤ (b :: l).length := by
          intro c w rest p hw hs hr hle
          obtain ⟨r1, r2, r3⟩ := ih m rest p (put t w) hs hr (by omega) (by omega)
          refine ⟨by rw [r1, put, hw]; simp, r2, by simp; omega⟩
        rw [unescaped]
        simp only [n0, Bool.false_eq_true, if_false, e92, Bool.not_eq_true', decide_eq_false_iff_not]
        unfold unescape
        simp only [ne_eq]
        by_cases q : b = 92
        · simp only [if_neg (not_not_intro q)]
          have c99 := head_rd g3 h0 hz.2 99 (by decide)
          have c48 := head_rd g3 h0 hz.2 48 (by decide)
          have e99 : (rd x (i + 1) == 99) = decide (l.head? = some 99) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (99 : UInt64) = (99 : UInt8).toUInt64 from rfl, c99]
          have e48 : (rd x (i + 1) == 48) = decide (l.head? = some 48) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, c48]
          simp only [e99, e48, decide_eq_true_eq]
          by_cases p1 : l.head? = some 99
          · simp only [if_pos p1]; exact ⟨by simp, rfl, by simp⟩
          · simp only [if_neg p1]
            by_cases p2 : l.head? = some 48
            · simp only [if_pos p2]
              have tl := tail_seg g3 48 p2
              obtain ⟨o1, o2⟩ := octs_eq tl h0
              have bound := run_len l.tail
              have lt : l.tail.length + 1 = l.length := by cases l <;> simp at p2 ⊢
              have kn : (octs x (i + 2)).toNat = ((l.tail.take 3).takeWhile octal?).length := by
                have : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
                rw [this, o1]; simp [Nat.toUInt64_eq]; omega
              have two : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
              have sk := tl.skip (octs x (i + 2)) (by omega)
              rw [← two, kn] at sk
              refine step _ _ _ _ ?_ sk (fun c => tail_zero hz.2 (List.mem_of_mem_drop c)) (by simp <;> omega)
              rw [two, o2]; simp
            · simp only [if_neg p2]
              have ob : (oct (rd x (i + 1)) == 1) = decide ((l.take 3).takeWhile octal? ≠ []) := by
                cases l with
                | nil =>
                  have e : rd x (i + 1) = 0 := by rw [g3.nil_eq, h0]
                  rw [e]; rfl
                | cons c l =>
                  rw [g3.cons.2.1, oct_eq]
                  cases qc : octal? c
                  · simp [bit01, List.takeWhile_cons_of_neg, qc]
                  · simp [bit01, List.takeWhile_cons_of_pos qc]
              simp only [ob, decide_eq_true_eq]
              obtain ⟨o1, o2⟩ := octs_eq g3 h0
              have bound := run_len l
              cases ht : (l.take 3).takeWhile octal? with
              | cons d ds =>
                rw [ht] at o1 o2 bound
                simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true]
                have kn : (octs x (i + 1)).toNat = ds.length + 1 := by rw [o1]; simp [Nat.toUInt64_eq]; simp at bound; omega
                have sk := g3.skip (octs x (i + 1)) (by simp at bound; omega)
                rw [kn] at sk
                refine step _ _ _ _ ?_ sk (fun c => hz.2 (List.mem_of_mem_drop c)) (by simp)
                rw [o2]; simp
              | nil =>
                simp only [ne_eq, not_true_eq_false, if_false]
                cases l with
                | nil =>
                  have e : rd x (i + 1) = 0 := by rw [g3.nil_eq, h0]
                  simp only [e, show escape 0 = 0 from rfl, bne_self_eq_false, Bool.false_eq_true, if_false, List.head?_nil, Option.bind_none]
                  exact step 92 92 [] _ rfl g3 hz.2 (Nat.le_refl _)
                | cons c l =>
                  obtain ⟨_, f2, f3, _⟩ := g3.cons
                  have two : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
                  obtain ⟨es, en⟩ := escape_eq c
                  simp only [f2, List.head?_cons, Option.bind_some, List.tail_cons]
                  cases ec : escapes.lookup c with
                  | none =>
                    rw [ec] at es
                    have : (escape c.toUInt64 != 0) = false := by rw [es]; rfl
                    simp only [this, Bool.false_eq_true, if_false]
                    exact step 92 92 (c :: l) _ rfl g3 hz.2 (Nat.le_refl _)
                  | some w =>
                    rw [ec] at es en
                    have : (escape c.toUInt64 != 0) = true := by
                      rw [es, bne_iff_ne]; simp only [Option.getD_some, ne_eq, zero8]; exact fun c => en (by rw [c])
                    simp only [this, if_true]
                    refine step w _ l _ (by rw [es]; simp) (two ▸ f3) (fun c => hz.2 (List.mem_cons_of_mem _ c)) (by simp)
        · simp only [if_pos q]
          exact step b _ l _ (by rw [g2]; simp) g3 hz.2 (Nat.le_refl _)
/-! ## Numbers -/
theorem digitValue_eq (b : UInt8) : (digitValue b.toUInt64).toNat = digitVal b :=
  allBytes (P := fun b => (digitValue b.toUInt64).toNat = digitVal b) (by decide) b
theorem digitVal_le (b : UInt8) : digitVal b ≤ 99 := allBytes (P := fun b => digitVal b ≤ 99) (by decide) b
def Holds (a over : UInt64) (t : Nat) : Prop := over = 0 ∧ a.toNat = t ∨ over = 1 ∧ 18446744073709551616 ≤ t
theorem fold_grows (base : Nat) (hb : 1 ≤ base) (ds : List UInt8) : ∀ t, t ≤ fold base ds t := by
  induction ds with
  | nil => intro t; exact Nat.le_refl _
  | cons d ds ih =>
    intro t
    exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right t (by omega)) (Nat.le_add_right _ _)) (ih _)
theorem valueGo_eq {x j} (h0 : rd x j = 0) (base : UInt64) (hb : 8 ≤ base.toNat) (hb' : base.toNat ≤ 16) : ∀ (l : List UInt8) (n : Nat) (i a over : UInt64) (t : Nat),
    Seg x i j l → l.length ≤ n → Holds a over t →
    Holds (valueGo n x i base a over).v (valueGo n x i base a over).over (fold base.toNat (l.takeWhile (digitVal · < base.toNat)) t) := by
  intro l
  have stop : ∀ i : UInt64, rd x i = 0 → ¬ digitValue (rd x i) < base := fun i e => by
    rw [e, lt64, show (digitValue 0).toNat = 99 from rfl]; omega
  induction l with
  | nil =>
    intro n i a over t h _ hh
    have e : rd x i = 0 := by rw [h.nil_eq, h0]
    cases n with
    | zero => exact hh
    | succ n => rw [valueGo]; simp only [if_neg (stop i e)]; exact hh
  | cons b l ih =>
    intro n i a over t h hn hh
    obtain ⟨_, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have dv := digitValue_eq b
      rw [valueGo]; simp only [g2]
      have lt : (digitValue b.toUInt64 < base) = (digitVal b < base.toNat) := by rw [lt64, dv]
      simp only [lt]
      by_cases q : digitVal b < base.toNat
      · rw [if_pos q, List.takeWhile_cons_of_pos (by simpa using q)]
        have fs : ∀ t, fold base.toNat (b :: l.takeWhile (digitVal · < base.toNat)) t = fold base.toNat (l.takeWhile (digitVal · < base.toNat)) (t * base.toNat + digitVal b) := fun _ => rfl
        rw [fs]
        have sub : (18446744073709551615 - digitValue b.toUInt64).toNat = 18446744073709551615 - digitVal b := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [dv]; have := digitVal_le b; simp; omega)), dv]; rfl
        have far : ((18446744073709551615 - digitValue b.toUInt64) / base < a) = (18446744073709551616 ≤ a.toNat * base.toNat + digitVal b) := by
          rw [lt64, UInt64.toNat_div, sub, Nat.div_lt_iff_lt_mul (by omega)]
          have := digitVal_le b
          exact propext ⟨fun h => by omega, fun h => by omega⟩
        simp only [far]
        by_cases f : 18446744073709551616 ≤ a.toNat * base.toNat + digitVal b
        · rw [if_pos f]
          refine ih n _ a 1 _ g3 (by simpa using hn) (.inr ⟨rfl, ?_⟩)
          rcases hh with ⟨_, e⟩ | ⟨_, e⟩
          · rw [← e]; exact f
          · exact Nat.le_trans e (Nat.le_trans (Nat.le_mul_of_pos_right t (by omega)) (Nat.le_add_right _ _))
        · rw [if_neg f]
          refine ih n _ _ over _ g3 (by simpa using hn) ?_
          have v : (a * base + digitValue b.toUInt64).toNat = a.toNat * base.toNat + digitVal b := by
            rw [UInt64.toNat_add, UInt64.toNat_mul, dv]
            have : a.toNat * base.toNat < 18446744073709551616 := by omega
            omega
          rcases hh with ⟨o, e⟩ | ⟨o, e⟩
          · exact .inl ⟨o, by rw [v, e]⟩
          · exact .inr ⟨o, Nat.le_trans e (Nat.le_trans (Nat.le_mul_of_pos_right t (by omega)) (Nat.le_add_right _ _))⟩
      · rw [if_neg q, List.takeWhile_cons_of_neg (by simpa using q)]; exact hh
def IsNum (v : V) (c : CNum) : Prop := v.neg = bit01 c.neg ∧ v.bad = bit01 c.bad ∧ Holds v.v v.over c.mag
theorem constant_eq {x a e w} (h : ArgAt x a e w) : IsNum (constant x a e) (cNumber w) := by
  obtain ⟨hz, _, h⟩ := h
  have zero : IsNum { neg := 0, v := 0, over := 0, bad := 0 } ⟨false, 0, false⟩ := ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  rcases h with ⟨ae, j, h1, h2, je⟩ | ⟨ae, rfl⟩
  case inr => rw [constant, if_pos (by simp [ae])]; exact zero
  cases w with
  | nil =>
    have e0 : rd x a = 0 := by rw [h1.nil_eq, h2]
    rw [constant, if_pos (by simp [e0])]; exact zero
  | cons b l =>
    obtain ⟨_, g2, g3, _⟩ := h1.cons
    have hb : ¬ b = 0 := by simp at hz; exact Ne.symm hz.1
    have n0 : (rd x a == 0) = false := by rw [g2]; simp [zero8, hb]
    rw [constant, cNumber, if_neg (show ¬ (!decide (a < e) || rd x a == 0) = true by simp [ae, n0]), if_neg (List.cons_ne_nil b l)]
    have q : (rd x a == 39 || rd x a == 34) = decide ((b :: l).head? = some 39 ∨ (b :: l).head? = some 34) := by
      have c : ∀ d : UInt8, (rd x a == d.toUInt64) = decide (b = d) := fun d => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, g2, u8c]
      rw [show (39 : UInt64) = (39 : UInt8).toUInt64 from rfl, show (34 : UInt64) = (34 : UInt8).toUInt64 from rfl, c, c]; simp
    simp only [q, decide_eq_true_eq]
    by_cases quote : (b :: l).head? = some 39 ∨ (b :: l).head? = some 34
    · simp only [if_pos quote]
      have z : 0 ∉ l := fun c => hz (List.mem_cons_of_mem _ c)
      cases l with
      | nil =>
        have e : rd x (a + 1) = 0 := by rw [g3.nil_eq, h2]
        refine ⟨rfl, ?_, .inl ⟨rfl, by rw [e]; rfl⟩⟩
        simp [e, bit01]
      | cons c l =>
        obtain ⟨_, f2, f3, _⟩ := g3.cons
        have hc : ¬ c = 0 := by simp at z; exact Ne.symm z.1
        have two : a + 2 = a + 1 + 1 := by rw [UInt64.add_assoc]; rfl
        refine ⟨rfl, ?_, .inl ⟨rfl, by rw [f2]; simp⟩⟩
        have c1 : (rd x (a + 1) != 0) = true := by rw [f2, bne_iff_ne, ne_eq, zero8]; exact hc
        have c2 : (rd x (a + 2) == 0) = l.isEmpty := by
          rw [two]
          cases l with
          | nil => rw [f3.nil_eq, h2]; rfl
          | cons d l =>
            have hd : ¬ d = 0 := by simp at z; exact Ne.symm z.2.1
            rw [f3.cons.2.1]; simp [zero8, hd]
        simp only [c1, c2, Bool.true_and]
        cases l <;> simp [bit01]
    · simp only [if_neg quote]
      have sk := skip_eq blank (fun n i => blankEnd n x i) x j h2 (by decide) (fun _ => rfl) (fun n i c hc => by
        have : (rd x i == 32 || decide (9 ≤ rd x i) && decide (rd x i ≤ 13)) = blank c := by
          rw [hc]; exact allBytes (P := fun c => (c.toUInt64 == 32 || decide (9 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 13)) = blank c) (by decide) c
        show blankEnd (n + 1) x i = _
        rw [blankEnd, this]) (b :: l) (len' x) a h1 h1.fuel
      generalize blankEnd (len' x) x a = i at sk ⊢
      have zs : 0 ∉ (b :: l).dropWhile blank := mem_drop_zero hz
      generalize (b :: l).dropWhile blank = s at sk zs ⊢
      have c45 := head_rd sk h2 zs 45 (by decide)
      have c43 := head_rd sk h2 zs 43 (by decide)
      have e45 : (rd x i == 45) = decide (s.head? = some 45) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl, c45]
      have e43 : (rd x i == 43) = decide (s.head? = some 43) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (43 : UInt64) = (43 : UInt8).toUInt64 from rfl, c43]
      have sign : (rd x i == 45 || rd x i == 43) = decide (s.head? = some 45 ∨ s.head? = some 43) := by rw [e45, e43]; simp
      simp only [sign]
      simp only [e45, decide_eq_true_eq]
      have t1 : ∃ p, p = (if s.head? = some 45 ∨ s.head? = some 43 then i + 1 else i) ∧ Seg x p j (if s.head? = some 45 ∨ s.head? = some 43 then s.tail else s) := by
        refine ⟨_, rfl, ?_⟩
        by_cases sg : s.head? = some 45 ∨ s.head? = some 43
        · simp only [if_pos sg]
          rcases sg with sg | sg
          · exact tail_seg sk 45 sg
          · exact tail_seg sk 43 sg
        · simp only [if_neg sg]; exact sk
      obtain ⟨p, ep, tp⟩ := t1
      rw [← ep]
      have zt : 0 ∉ (if s.head? = some 45 ∨ s.head? = some 43 then s.tail else s) := by
        split
        · exact tail_zero zs
        · exact zs
      generalize (if s.head? = some 45 ∨ s.head? = some 43 then s.tail else s) = t at tp zt ⊢
      have hx : (rd x p == 48 && (rd x (p + 1) == 120 || rd x (p + 1) == 88)) =
          decide (t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88)) := by
        have c48 := head_rd tp h2 zt 48 (by decide)
        have e48 : (rd x p == 48) = decide (t.head? = some 48) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, c48]
        rw [e48]
        by_cases z48 : t.head? = some 48
        · have t2 := tail_seg tp 48 z48
          have zt2 : 0 ∉ t.tail := tail_zero zt
          have c1 := head_rd t2 h2 zt2 120 (by decide)
          have c2 := head_rd t2 h2 zt2 88 (by decide)
          have e1 : (rd x (p + 1) == 120) = decide (t.tail.head? = some 120) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (120 : UInt64) = (120 : UInt8).toUInt64 from rfl, c1]
          have e2 : (rd x (p + 1) == 88) = decide (t.tail.head? = some 88) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (88 : UInt64) = (88 : UInt8).toUInt64 from rfl, c2]
          rw [e1, e2]; simp [z48]
        · simp [z48]
      have e48 : (rd x p == 48) = decide (t.head? = some 48) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, head_rd tp h2 zt 48 (by decide)]
      simp only [hx]
      simp only [e48, decide_eq_true_eq]
      generalize hh : decide (t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88)) = hex
      have b1 : ∀ c : Bool, ((if c = true then 1 else 0 : UInt64) == 1) = c := fun c => by cases c <;> rfl
      have b1' : ∀ c : Bool, ((if c = true then 1 else 0 : UInt64) = 1) = (c = true) := fun c => by cases c <;> simp
      have hb' : (if decide (t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88)) = true then 1 else 0 : UInt64) = if hex = true then 1 else 0 := by rw [hh]
      have hif : (if t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88) then 1 else 0 : UInt64) = if hex = true then 1 else 0 := by
        rw [← hh]; simp only [decide_eq_true_eq]
      simp only [hif, b1, b1']
      generalize hbase : (if hex = true then 16 else if t.head? = some 48 then 8 else 10 : UInt64) = base
      have bn : base.toNat = if hex = true then 16 else if t.head? = some 48 then 8 else 10 := by
        rw [← hbase]; split
        · rfl
        · split <;> rfl
      have bounds : 8 ≤ base.toNat ∧ base.toNat ≤ 16 := by
        rw [bn]; split
        · omega
        · split <;> omega
      have u : ∃ q, q = (if hex = true then p + 2 else p) ∧ Seg x q j (if hex = true then t.drop 2 else t) := by
        refine ⟨_, rfl, ?_⟩
        cases hex
        · exact tp
        · simp only [decide_eq_true_eq] at hh
          have a1 := tail_seg tp 48 hh.1
          have a2 : Seg x (p + 1 + 1) j t.tail.tail := by
            rcases hh.2 with k | k
            · exact tail_seg a1 120 k
            · exact tail_seg a1 88 k
          have two : p + 2 = p + 1 + 1 := by rw [UInt64.add_assoc]; rfl
          simp only [if_true, two]
          have d2 : t.drop 2 = t.tail.tail := by rcases t with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
          rw [d2]; exact a2
      obtain ⟨q, eq', uq⟩ := u
      rw [← eq']
      have zu : 0 ∉ (if hex = true then t.drop 2 else t) := by
        split
        · exact fun c => zt (List.mem_of_mem_drop c)
        · exact zt
      generalize hu : (if hex = true then t.drop 2 else t) = u at uq zu ⊢
      have go := valueGo_eq h2 base bounds.1 bounds.2 u (len' x) q 0 0 0 uq uq.fuel (.inl ⟨rfl, rfl⟩)
      have ve := skip_eq (fun c => decide (digitVal c < base.toNat)) (fun n i => valueEnd n x i base) x j h2
        (by simp only [decide_eq_false_iff_not]; rw [show digitVal 0 = 99 from rfl]; omega) (fun _ => rfl) (fun n i c hc => by
          show valueEnd (n + 1) x i base = _
          have : (digitValue c.toUInt64 < base) = (digitVal c < base.toNat) := by rw [lt64, digitValue_eq]
          rw [valueEnd, hc]; simp only [this, decide_eq_true_eq]) u (len' x) q uq uq.fuel
      have base_eq : base.toNat = (if hex = true then 16 else if t.head? = some 48 then 8 else 10 : Nat) := bn
      have hexS : (decide (t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88))) = hex := hh
      have c' : (t.head? = some 48 ∧ (t.tail.head? = some 120 ∨ t.tail.head? = some 88)) = (hex = true) := by rw [← hexS, decide_eq_true_eq]
      simp only [c', ← base_eq, hu]
      refine ⟨?_, ?_, go⟩
      · show (if s.head? = some 45 then 1 else 0 : UInt64) = bit01 (decide (s.head? = some 45))
        by_cases m : s.head? = some 45 <;> simp [m, bit01]
      · have lt : (q < valueEnd (len' x) x q base) = (u.takeWhile (fun c => decide (digitVal c < base.toNat)) ≠ []) := by
          obtain ⟨k, k1, k2⟩ := (uq.of_eq (take_all (fun c => decide (digitVal c < base.toNat)) u)).append
          have : k = valueEnd (len' x) x q base := by
            have a := k2.le.1; have b := ve.le.1; exact UInt64.toNat_inj.1 (by omega)
          rw [← this, lt64]
          have a := k1.le.1
          refine propext ⟨fun r c => by rw [c] at a; simp at a; omega, fun r => by have := List.length_pos_iff.2 r; omega⟩
        have zr : 0 ∉ u.dropWhile (fun c => decide (digitVal c < base.toNat)) := mem_drop_zero zu
        have en : (rd x (valueEnd (len' x) x q base) == 0) = (u.dropWhile (fun c => decide (digitVal c < base.toNat))).isEmpty := by
          generalize u.dropWhile (fun c => decide (digitVal c < base.toNat)) = r at ve zr ⊢
          cases r with
          | nil => rw [ve.nil_eq, h2]; rfl
          | cons c r =>
            have hc : ¬ c = 0 := by simp at zr; exact Ne.symm zr.1
            rw [ve.cons.2.1]; simp [zero8, hc]
        show (if (decide (q < valueEnd (len' x) x q base) && rd x (valueEnd (len' x) x q base) == 0) = true then 0 else 1 : UInt64) = _
        simp only [lt, en]
        cases h1' : u.takeWhile (fun c => decide (digitVal c < base.toNat)) <;>
          cases h2' : u.dropWhile (fun c => decide (digitVal c < base.toNat)) <;> simp [bit01]
/-! ## Writing -/
theorem inBaseS_len (b : Nat) (capital : Bool) (hb : 2 ≤ b) : ∀ (k n : Nat), n < b ^ k → 0 < k → (inBaseS b capital n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n _ h; omega
  | succ k ih =>
    intro n h _
    rw [inBaseS]; split
    · simp
    · rename_i c
      have : 0 < k := by
        rcases Nat.eq_zero_or_pos k with z | z
        · subst z; simp at h; omega
        · exact z
      have := ih (n / b) (by rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact h) this
      simp; omega
theorem inBase_eq (x : List UInt8) (base u : UInt64) (hb : 8 ≤ base.toNat) (hb' : base.toNat ≤ 16) : ∀ (n : Nat) (v : UInt64) (t : List UInt8), v.toNat < base.toNat ^ n → 0 < n →
    inBase n x base u v t = t ++ inBaseS base.toNat (u == 1) v.toNat := by
  intro n
  induction n with
  | zero => intro v t _ h; omega
  | succ n ih =>
    intro v t h _
    have dm : (v % base).toNat = v.toNat % base.toNat := UInt64.toNat_mod _ _
    have small : (v % base).toNat < 16 := by rw [dm]; have := Nat.mod_lt v.toNat (show 0 < base.toNat by omega); omega
    have fig : ∀ (d : UInt64), d.toNat < 16 → (if d < 10 then 48 + d else if u == 1 then 55 + d else 87 + d).toUInt8 = figure (u == 1) d.toNat := by
      intro d hd
      have key : ∀ (c : Bool) (k : Fin 16), (if UInt64.ofNat k.val < 10 then 48 + UInt64.ofNat k.val else if c then 55 + UInt64.ofNat k.val else 87 + UInt64.ofNat k.val).toUInt8 = figure c k.val := by decide
      have := key (u == 1) ⟨d.toNat, hd⟩; simpa using this
    rw [inBase, inBaseS]; simp only [put]
    rw [fig _ small, dm]
    have lt : (v < base) = (v.toNat < base.toNat) := by rw [lt64]
    simp only [lt]
    by_cases c : v.toNat < base.toNat
    · rw [if_pos c, dif_pos (.inl c), Nat.mod_eq_of_lt c]
    · rw [if_neg c, dif_neg (by omega)]
      have n0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with z | z
        · subst z; simp at h; omega
        · exact z
      have dv : (v / base).toNat = v.toNat / base.toNat := UInt64.toNat_div _ _
      rw [ih (v / base) t (by rw [dv, Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact h) n0, dv, List.append_assoc]
theorem len_small (t : List UInt8) (h : t.length < 2 ^ 64) : (len t).toNat = t.length := len_nat t h
theorem addText_eq (t : List UInt8) (ht : t.length < 2 ^ 63) : ∀ (n : Nat) (i : UInt64) (o : List UInt8), t.length - i.toNat ≤ n → addText n t i o = o ++ t.drop i.toNat := by
  intro n
  induction n with
  | zero => intro i o h; rw [addText, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i o h
    have lt : (i < len t) = (i.toNat < t.length) := by rw [lt64, len_small t (by omega)]
    rw [addText]; simp only [lt]
    by_cases c : i.toNat < t.length
    · have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [if_pos c, ih (i + 1) _ (by omega), e, put, rd_at t i c, u8, List.append_assoc]
      rw [List.drop_eq_getElem_cons c]; rfl
    · rw [if_neg c, List.drop_eq_nil_of_le (by omega)]; simp
theorem addText_all (t : List UInt8) (ht : t.length < 2 ^ 39) (o : List UInt8) : addText 1099511627776 t 0 o = o ++ t := by
  rw [addText_eq t (by omega) _ 0 o (by simp; omega)]; rfl
theorem times_eq (b : UInt64) : ∀ (n : Nat) (k : UInt64) (o : List UInt8), k.toNat ≤ n → times n k b o = o ++ List.replicate k.toNat b.toUInt8 := by
  intro n
  induction n with
  | zero => intro k o h; rw [times, show k.toNat = 0 by omega]; simp
  | succ n ih =>
    intro k o h
    rw [times]
    by_cases q : k = 0
    · subst q; simp
    · have kp : 0 < k.toNat := Nat.pos_of_ne_zero fun c => q (UInt64.toNat_inj.1 c)
      have k1 : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))
      rw [if_neg (by simpa using q), ih _ _ (by omega), k1, put, List.append_assoc]
      congr 1
      conv => rhs; rw [show k.toNat = (k.toNat - 1) + 1 by omega]
      rfl
def prefixOf (q : UInt64) : List UInt8 := if q = 1 then [45] else if q = 2 then [43] else if q = 3 then [32] else if q = 4 then [48, 120] else if q = 5 then [48, 88] else []
theorem addPrefix_eq (q : UInt64) (o : List UInt8) : addPrefix q o = o ++ prefixOf q := by
  simp only [addPrefix, prefixOf, beq_iff_eq, put]
  repeat' split
  all_goals simp
theorem prefixLen_eq (q : UInt64) (h : q.toNat ≤ 5) : (prefixLen q).toNat = (prefixOf q).length := by
  have key : ∀ k : Fin 6, (prefixLen (UInt64.ofNat k.val)).toNat = (prefixOf (UInt64.ofNat k.val)).length := by decide
  have := key ⟨q.toNat, by omega⟩; simpa using this
theorem padded_eq (f w zero q z : UInt64) (t o : List UInt8) (c : Conv) (fl : HasFlag f c.flags) (wd : w.toNat = c.width) (wl : c.width ≤ 1000000)
    (hq : q.toNat ≤ 5) (hz : z.toNat ≤ 4294967296) (ht : t.length ≤ 4294967296) :
    padded f w zero q z t o = o ++ padTo c (zero == 1) (prefixOf q) z.toNat t := by
  have pl := prefixLen_eq q hq
  have p2 : (prefixOf q).length ≤ 2 := by
    unfold prefixOf
    repeat' split
    all_goals simp
  have lt : (len t).toNat = t.length := len_small t (by omega)
  have n : (prefixLen q + z + len t).toNat = (prefixOf q).length + z.toNat + t.length := by
    rw [UInt64.toNat_add, UInt64.toNat_add, pl, lt]; omega
  have k : (if prefixLen q + z + len t < w then w - (prefixLen q + z + len t) else 0).toNat = c.width - ((prefixOf q).length + z.toNat + t.length) := by
    split
    · rename_i h; rw [lt64, n] at h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [n]; omega)), n, wd]
    · rename_i h; rw [lt64, n] at h; simp; omega
  have minus : (f &&& 1 != 0) = c.flags.contains 45 := fl 45 (by decide)
  rw [padded, padTo]
  generalize (if prefixLen q + z + len t < w then w - (prefixLen q + z + len t) else 0) = kk at k ⊢
  rw [← k]
  have kl : kk.toNat ≤ 1000000 := by omega
  have zk : (z + kk).toNat = z.toNat + kk.toNat := by rw [UInt64.toNat_add]; omega
  have t39 : t.length < 2 ^ 39 := by omega
  rw [minus]
  cases c.flags.contains 45
  · simp only [Bool.false_eq_true, if_false]
    cases q1 : zero == 1
    · simp only [Bool.false_eq_true, if_false]
      rw [times_eq _ _ _ _ (by omega), addPrefix_eq, times_eq _ _ _ _ (by omega), addText_all _ t39]
      simp [List.append_assoc]
    · simp only [if_true]
      rw [addPrefix_eq, times_eq _ _ _ _ (by omega), addText_all _ t39, zk]
      simp [List.append_assoc]
  · simp only [if_true]
    rw [addPrefix_eq, times_eq _ _ _ _ (by omega), addText_all _ t39, times_eq _ _ _ _ (by omega)]
    simp [List.append_assoc]
theorem cutArg_eq {x j} (h0 : rd x j = 0) (e : UInt64) : ∀ (w : List UInt8) (n : Nat) (a p : UInt64) (t : List UInt8), Seg x a j w → 0 ∉ w → j.toNat ≤ e.toNat → w.length ≤ n →
    cutArg n x a e p t = t ++ (if p = 0 then w else w.take (p.toNat - 1)) := by
  intro w
  induction w with
  | nil =>
    intro n a p t h _ _ _
    have ea : rd x a = 0 := by rw [h.nil_eq, h0]
    cases n <;> simp [cutArg, ea]
  | cons b w ih =>
    intro n a p t h hz je hn
    obtain ⟨_, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at hz
    have hb : ¬ b = 0 := Ne.symm hz.1
    cases n with
    | zero => simp at hn
    | succ n =>
      have ae : a < e := by
        have := h.le.1; simp only [List.length_cons] at this; rw [lt64]; omega
      have n0 : (rd x a != 0) = true := by rw [g2, bne_iff_ne, ne_eq, zero8]; exact hb
      rw [cutArg]
      simp only [ae, n0, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
      by_cases p1 : p = 1
      · subst p1; simp
      · rw [if_pos p1, ih n (a + 1) _ _ g3 hz.2 je (by simpa using hn), put, g2, u8, List.append_assoc]
        by_cases p0 : p = 0
        · subst p0; simp
        · have pp : 2 ≤ p.toNat := by
            have a0 : p.toNat ≠ 0 := fun c => p0 (UInt64.toNat_inj.1 c)
            have a1 : p.toNat ≠ 1 := fun c => p1 (UInt64.toNat_inj.1 c)
            omega
          have pm : (p - 1).toNat = p.toNat - 1 := UInt64.toNat_sub_of_le p 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))
          have q0 : ¬ p - 1 = 0 := fun c => by have := congrArg UInt64.toNat c; rw [pm] at this; simp at this; omega
          simp only [beq_iff_eq, if_neg p0, if_neg q0, pm]
          congr 1
          conv => rhs; rw [show p.toNat - 1 = (p.toNat - 1 - 1) + 1 by omega]
          rfl
theorem cutText_eq (s : List UInt8) (hs : s.length < 2 ^ 63) : ∀ (n : Nat) (i p : UInt64) (t : List UInt8), s.length - i.toNat ≤ n →
    cutText n s i p t = t ++ (if p = 0 then s.drop i.toNat else (s.drop i.toNat).take (p.toNat - 1)) := by
  intro n
  induction n with
  | zero => intro i p t h; rw [cutText, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i p t h
    have lt : (i < len s) = (i.toNat < s.length) := by rw [lt64, len_small s (by omega)]
    rw [cutText]; simp only [lt, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases c : i.toNat < s.length
    · have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have dr : s.drop i.toNat = s[i.toNat] :: s.drop (i.toNat + 1) := List.drop_eq_getElem_cons c
      have rb : (rd s i).toUInt8 = s[i.toNat] := by rw [rd_at s i c, u8]
      by_cases p1 : p = 1
      · subst p1; rw [if_neg (fun q => q.2 rfl)]; simp
      · rw [if_pos ⟨c, p1⟩, ih (i + 1) _ _ (by omega), put, rb, e, dr, List.append_assoc]
        by_cases p0 : p = 0
        · subst p0; simp
        · have pm : (p - 1).toNat = p.toNat - 1 := by
            have a0 : p.toNat ≠ 0 := fun q => p0 (UInt64.toNat_inj.1 q)
            exact UInt64.toNat_sub_of_le p 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))
          have two : 2 ≤ p.toNat := by
            have a0 : p.toNat ≠ 0 := fun q => p0 (UInt64.toNat_inj.1 q)
            have a1 : p.toNat ≠ 1 := fun q => p1 (UInt64.toNat_inj.1 q)
            omega
          have q0 : ¬ p - 1 = 0 := fun q => by have := congrArg UInt64.toNat q; rw [pm] at this; simp at this; omega
          simp only [beq_iff_eq, if_neg p0, if_neg q0, pm]
          congr 1
          conv => rhs; rw [show p.toNat - 1 = (p.toNat - 1 - 1) + 1 by omega]
          rfl
    · rw [if_neg (fun q => c q.1), List.drop_eq_nil_of_le (by omega)]; simp
/-! ## A conversion -/
theorem flag_test {f fs} (h : HasFlag f fs) :
    (f &&& 2 != 0) = fs.contains 43 ∧ (f &&& 4 != 0) = fs.contains 32 ∧ (f &&& 8 != 0) = fs.contains 35 ∧ (f &&& 16 != 0) = fs.contains 48 :=
  ⟨h 43 (by decide), h 32 (by decide), h 35 (by decide), h 48 (by decide)⟩
theorem letter_test {g : P} {l : UInt8} (h : g.c = l.toUInt64) (d : UInt8) : (g.c == d.toUInt64) = decide (l = d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, h, u8c]
theorem numberOut_eq (x : List UInt8) (g : P) (s v : UInt64) (o : List UInt8) (c : Conv) (neg : Bool) (V : Nat) (hg : IsPiece g (.conv c))
    (hs : s = bit01 neg) (hv : v.toNat = V) : numberOut x g s v o = o ++ numberS c neg V := by
  obtain ⟨_, gc, fl, wd, wl, gp, pl, _, _⟩ := hg
  obtain ⟨f2, f4, f8, f16⟩ := flag_test fl
  have k1 : (g.c == 111) = decide (c.letter = 111) := letter_test gc 111
  have k2 : (g.c == 120) = decide (c.letter = 120) := letter_test gc 120
  have k3 : (g.c == 88) = decide (c.letter = 88) := letter_test gc 88
  have k4 : (g.c == 100) = decide (c.letter = 100) := letter_test gc 100
  have k5 : (g.c == 105) = decide (c.letter = 105) := letter_test gc 105
  have gpn : g.p.toNat ≤ 1000001 := by
    rw [gp]; cases q : c.prec with
    | none => simp
    | some n => rw [q] at pl; simp at pl ⊢; omega
  have p1 : (g.p == 1) = decide (c.prec = some 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, gp]; cases c.prec <;> simp
  have p0 : (g.p == 0) = c.prec.isNone := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, gp]; cases c.prec <;> simp
  have vz : (v == 0) = decide (V = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hv]; rfl
  have vn : (v != 0) = decide (V ≠ 0) := by rw [bne, vz]; simp
  rw [numberOut, numberS]
  simp only [k1, k2, k3, k4, k5, f2, f4, f8, f16, p1, p0, vz, vn, Bool.or_eq_true, decide_eq_true_eq]
  generalize hb : (if c.letter = 111 then 8 else if c.letter = 120 ∨ c.letter = 88 then 16 else 10 : UInt64) = base
  have bn : base.toNat = if c.letter = 111 then 8 else if c.letter = 120 ∨ c.letter = 88 then 16 else 10 := by
    rw [← hb]; repeat' split
    all_goals rfl
  have bounds : 8 ≤ base.toNat ∧ base.toNat ≤ 16 := by
    rw [bn]
    repeat' split
    all_goals omega
  have big : V < base.toNat ^ 22 := by
    have := v.toNat_lt
    have m : 8 ^ 22 ≤ base.toNat ^ 22 := Nat.pow_le_pow_left bounds.1 22
    have : (18446744073709551616 : Nat) ≤ 8 ^ 22 := by decide
    omega
  have cap : ((if c.letter = 88 then 1 else 0 : UInt64) == 1) = decide (c.letter = 88) := by split <;> rename_i q <;> simp [q]
  have digits : inBase 70 x base (if c.letter = 88 then 1 else 0) v [] = inBaseS base.toNat (c.letter = 88) V := by
    rw [inBase_eq x base _ bounds.1 bounds.2 70 v [] (by rw [hv]; exact Nat.lt_of_lt_of_le big (Nat.pow_le_pow_right (by omega) (by omega))) (by omega), cap, hv]; rfl
  have short : (inBaseS base.toNat (c.letter = 88) V).length ≤ 22 := inBaseS_len _ _ (by omega) 22 V big (by omega)
  rw [digits, ← bn]
  have andv : (decide (c.prec = some 0) && decide (V = 0)) = decide (c.prec = some 0 ∧ V = 0) := by simp
  simp only [andv, decide_eq_true_eq]
  generalize ht : (if c.prec = some 0 ∧ V = 0 then ([] : List UInt8) else inBaseS base.toNat (c.letter = 88) V) = t
  have tl : t.length ≤ 22 := by
    rw [← ht]
    split
    · simp
    · exact short
  have ln : (len t).toNat = t.length := len_small t (by omega)
  generalize hneed : (if c.prec.isNone = true then 0 else if len t < g.p - 1 then g.p - 1 - len t else 0 : UInt64) = need
  have nn : need.toNat = c.prec.getD 0 - t.length := by
    rw [← hneed]
    cases q : c.prec with
    | none => simp
    | some n =>
      rw [q] at gp pl; simp only [Option.getD_some] at gp pl ⊢
      have pm : (g.p - 1).toNat = n := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [gp]; simp)), gp]; rfl
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, lt64, ln, pm]
      split
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [ln, pm]; omega)), pm, ln]
      · simp; omega
  have head : (len t == 0 || rd t 0 != 48) = decide (t.head? ≠ some 48) := by
    cases t with
    | nil => rfl
    | cons b t =>
      have l0 : (len (b :: t) == 0) = false := by
        rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, ln]; simp
      have r0 : rd (b :: t) 0 = b.toUInt64 := by rw [rd_at (b :: t) 0 (by simp)]; rfl
      rw [l0, Bool.false_or, r0, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, u8c]
      simp
  have zc : (decide (c.letter = 111) && c.flags.contains 35 && need == 0 && (len t == 0 || rd t 0 != 48)) =
      decide (c.letter = 111 ∧ c.flags.contains 35 = true ∧ c.prec.getD 0 - t.length = 0 ∧ t.head? ≠ some 48) := by
    have e : (need == 0) = decide (c.prec.getD 0 - t.length = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, nn]; rfl
    rw [head, e, Bool.eq_iff_iff]; simp [and_assoc]
  simp only [zc, decide_eq_true_eq]
  generalize hz : (if c.letter = 111 ∧ c.flags.contains 35 = true ∧ c.prec.getD 0 - t.length = 0 ∧ t.head? ≠ some 48 then 1 else need : UInt64) = z
  have zn : z.toNat = if c.letter = 111 ∧ c.flags.contains 35 = true ∧ c.prec.getD 0 - t.length = 0 ∧ t.head? ≠ some 48 then 1 else c.prec.getD 0 - t.length := by
    rw [← hz]; split
    · rfl
    · exact nn
  have zl : z.toNat ≤ 4294967296 := by rw [zn]; split <;> omega
  have zflag : ((if (c.flags.contains 48 && c.prec.isNone) = true then 1 else 0 : UInt64) == 1) = (c.flags.contains 48 && c.prec.isNone) := by
    cases (c.flags.contains 48 && c.prec.isNone) <;> rfl
  have signed : ((if c.letter = 100 ∨ c.letter = 105 then 1 else 0 : UInt64) == 1) = decide (c.letter = 100 ∨ c.letter = 105) := by
    split <;> rename_i q <;> simp [q]
  have sv : (s == 1) = neg := by rw [hs]; cases neg <;> rfl
  simp only [signed, sv, decide_eq_true_eq]
  generalize hq : (if c.letter = 100 ∨ c.letter = 105 then (if neg = true then 1 else if c.flags.contains 43 = true then 2 else if c.flags.contains 32 = true then 3 else 0)
    else if (c.flags.contains 35 && decide (V ≠ 0) && (decide (c.letter = 120) || decide (c.letter = 88))) = true then (if c.letter = 120 then 4 else 5) else 0 : UInt64) = q
  have qq : q.toNat ≤ 5 ∧ prefixOf q = (if c.letter = 100 ∨ c.letter = 105 then (if neg = true then [45] else if c.flags.contains 43 = true then [43] else if c.flags.contains 32 = true then [32] else [])
      else if c.flags.contains 35 = true ∧ V ≠ 0 ∧ (c.letter = 120 ∨ c.letter = 88) then [48, c.letter] else []) := by
    rw [← hq]
    by_cases sg : c.letter = 100 ∨ c.letter = 105
    · simp only [if_pos sg]
      cases neg <;> cases c.flags.contains 43 <;> cases c.flags.contains 32 <;> exact ⟨by decide, rfl⟩
    · simp only [if_neg sg]
      have e : (c.flags.contains 35 && decide (V ≠ 0) && (decide (c.letter = 120) || decide (c.letter = 88))) = true ↔
          (c.flags.contains 35 = true ∧ V ≠ 0 ∧ (c.letter = 120 ∨ c.letter = 88)) := by simp [and_assoc]
      simp only [e]
      by_cases al : c.flags.contains 35 = true ∧ V ≠ 0 ∧ (c.letter = 120 ∨ c.letter = 88)
      · simp only [if_pos al]
        rcases al.2.2 with a | a
        · rw [a]; exact ⟨by decide, rfl⟩
        · rw [a]; exact ⟨by decide, rfl⟩
      · simp only [if_neg al]; exact ⟨by decide, rfl⟩
  rw [padded_eq _ _ _ _ _ _ _ c fl wd wl qq.1 zl (by omega), zflag, qq.2, zn]
theorem unsigned_neg (v : UInt64) : (0 - v).toNat = (18446744073709551616 - v.toNat) % 18446744073709551616 := by
  rw [UInt64.toNat_sub]; simp
theorem convert_eq {x a e w} (hx : x.length < 2 ^ 32) (ha : ArgAt x a e w) (g : P) (c : Conv) (hg : IsPiece g (.conv c)) (o : List UInt8) (u s : UInt64) (b : Bool) :
    convert x g a e { o := o, u := u, bad := bit01 b, stop := s } =
      { o := o ++ (convertS c w).1, u := u, bad := bit01 (b || (convertS c w).2.1), stop := bit01 (convertS c w).2.2 } := by
  have hg' := hg
  obtain ⟨_, gc, fl, wd, wl, gp, pl, _, _⟩ := hg
  have hz := ha.1
  have wlen := ha.2.1
  have gpn : g.p.toNat = (match c.prec with | none => 0 | some n => n + 1) := gp
  have pad : ∀ (t o : List UInt8), t.length < 4294967296 → padded g.f g.w 0 0 0 t o = o ++ padTo c false [] 0 t := fun t o h => by
    have := padded_eq g.f g.w 0 0 0 t o c fl wd wl (by decide) (by decide) (by omega)
    exact this
  have cut : ∀ t : List UInt8, (if g.p = 0 then t else t.take (g.p.toNat - 1)) = cutS c.prec t := fun t => by
    have : (g.p = 0) = (g.p.toNat = 0) := by rw [← UInt64.toNat_inj]; rfl
    simp only [this, gpn, cutS]
    cases c.prec <;> simp
  have cutlen : ∀ t : List UInt8, (cutS c.prec t).length ≤ t.length := fun t => by
    unfold cutS; split
    · simp; omega
    · exact Nat.le_refl _
  have k : ∀ d : UInt8, (g.c == d.toUInt64) = decide (c.letter = d) := letter_test gc
  have bad0 : ∀ b : Bool, bit01 b = bit01 (b || false) := fun b => by rw [Bool.or_false]
  -- the argument of %s
  have str : cutArg (len' x) x a e g.p [] = cutS c.prec w := by
    rcases ha.2.2 with ⟨ae, j, h1, h2, je⟩ | ⟨ae, rfl⟩
    · rw [cutArg_eq h2 e w _ a g.p [] h1 hz (by rw [lt64] at je; omega) h1.fuel, cut]; rfl
    · have : cutS c.prec [] = [] := by unfold cutS; split <;> simp
      rw [this]
      cases len' x with
      | zero => rfl
      | succ n => rw [cutArg]; simp [ae]
  have chr : (put [] (if a < e then rd x a else 0) : List UInt8) = [w.headD 0] := by
    rcases ha.2.2 with ⟨ae, j, h1, h2, je⟩ | ⟨ae, rfl⟩
    · rw [if_pos ae, put]
      cases w with
      | nil =>
        have e0 : rd x a = 0 := by rw [h1.nil_eq, h2]
        rw [e0]; rfl
      | cons d w => rw [h1.cons.2.1, u8]; rfl
    · rw [if_neg ae]; rfl
  have esc : (unescaped (len' x) x (if a < e then a else len x) []).t = (unescape (w.length + 1) w).1 ∧
      (unescaped (len' x) x (if a < e then a else len x) []).stop = bit01 (unescape (w.length + 1) w).2 ∧ (unescape (w.length + 1) w).1.length ≤ w.length := by
    rcases ha.2.2 with ⟨ae, j, h1, h2, je⟩ | ⟨ae, rfl⟩
    · rw [if_pos ae]
      have := unescaped_eq h2 (len' x) (w.length + 1) w a [] h1 hz h1.fuel (by omega)
      simpa using this
    · rw [if_neg ae]
      have zr : rd x (len x) = 0 := by
        unfold rd
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [len_nat x (by omega)]; exact Nat.le_refl _)]; rfl
      cases len' x with
      | zero => exact ⟨rfl, rfl, by simp [unescape]⟩
      | succ n => rw [unescaped]; simp [zr, unescape, bit01]
  have num := constant_eq ha
  obtain ⟨ng, nb, nv⟩ := num
  have k115 : (g.c == 115) = decide (c.letter = 115) := k 115
  have k99 : (g.c == 99) = decide (c.letter = 99) := k 99
  have k98 : (g.c == 98) = decide (c.letter = 98) := k 98
  have k100 : (g.c == 100) = decide (c.letter = 100) := k 100
  have k105 : (g.c == 105) = decide (c.letter = 105) := k 105
  have orbit : ∀ p q : Bool, bit01 p ||| bit01 q = bit01 (p || q) := fun p q => by cases p <;> cases q <;> rfl
  rw [convert, convertS]
  simp only [k115, k99, k98, k100, k105, decide_eq_true_eq, Bool.or_eq_true]
  by_cases q1 : c.letter = 115
  · simp only [if_pos q1]
    rw [str, pad _ _ (Nat.lt_of_le_of_lt (cutlen w) wlen), Bool.or_false]; rfl
  · simp only [if_neg q1]
    by_cases q2 : c.letter = 99
    · simp only [if_pos q2]
      rw [chr, pad _ _ (by simp), Bool.or_false]; rfl
    · simp only [if_neg q2]
      by_cases q3 : c.letter = 98
      · simp only [if_pos q3]
        have ul : (unescape (w.length + 1) w).1.length < 4294967296 := Nat.lt_of_le_of_lt esc.2.2 wlen
        rw [esc.1, esc.2.1, cutText_eq _ (by omega) 1099511627776 0 g.p [] (by simp; omega)]
        simp only [List.nil_append, UInt64.toNat_zero, List.drop_zero, cut]
        rw [pad _ _ (Nat.lt_of_le_of_lt (cutlen _) ul), Bool.or_false]
      · simp only [if_neg q3]
        have neg1 : ((constant x a e).neg == 1) = (cNumber w).neg := by rw [ng]; cases (cNumber w).neg <;> rfl
        have over1 : ((constant x a e).over == 1) = decide (18446744073709551616 ≤ (cNumber w).mag) := by
          rcases nv with ⟨o0, vm⟩ | ⟨o1, big⟩
          · have : ¬ 18446744073709551616 ≤ (cNumber w).mag := by have := (constant x a e).v.toNat_lt; omega
            rw [o0, decide_eq_false this]; rfl
          · rw [o1, decide_eq_true big]; rfl
        have vm : ¬ 18446744073709551616 ≤ (cNumber w).mag → (constant x a e).v.toNat = (cNumber w).mag := fun h => by
          rcases nv with ⟨_, vm⟩ | ⟨_, big⟩
          · exact vm
          · exact absurd big h
        by_cases q4 : c.letter = 100 ∨ c.letter = 105
        · simp only [if_pos q4, neg1, over1]
          generalize hl : (if (cNumber w).neg = true then 9223372036854775808 else 9223372036854775807 : UInt64) = limit
          have ln : limit.toNat = if (cNumber w).neg then 9223372036854775808 else 9223372036854775807 := by
            rw [← hl]; split <;> rfl
          have far : (decide (18446744073709551616 ≤ (cNumber w).mag) || decide (limit < (constant x a e).v)) =
              decide ((if (cNumber w).neg then 9223372036854775808 else 9223372036854775807 : Nat) < (cNumber w).mag) := by
            rw [← ln]
            have := limit.toNat_lt
            by_cases big : 18446744073709551616 ≤ (cNumber w).mag
            · rw [decide_eq_true big, Bool.true_or, decide_eq_true (by omega)]
            · rw [decide_eq_false big, Bool.false_or, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, lt64, vm big]
          have fb : ∀ p : Bool, ((if p = true then 1 else 0 : UInt64) == 1) = p := fun p => by cases p <;> rfl
          have farW : (if decide (18446744073709551616 ≤ (cNumber w).mag) = true ∨ limit < (constant x a e).v then 1 else 0 : UInt64) =
              bit01 (signedOf (cNumber w)).2 := by
            have : (decide (18446744073709551616 ≤ (cNumber w).mag) = true ∨ limit < (constant x a e).v) = ((signedOf (cNumber w)).2 = true) := by
              rw [← decide_eq_true_eq (p := limit < (constant x a e).v), ← Bool.or_eq_true, far]; rfl
            simp only [this, bit01]
          simp only [farW]
          have m1 : (bit01 (signedOf (cNumber w)).2 == 1) = (signedOf (cNumber w)).2 := bit _
          simp only [m1]
          generalize hm : (if (signedOf (cNumber w)).2 = true then limit else (constant x a e).v) = m
          have mn : m.toNat = (signedOf (cNumber w)).1.natAbs := by
            have far2 : (signedOf (cNumber w)).2 = decide (limit.toNat < (cNumber w).mag) := by rw [ln]; rfl
            have val : (signedOf (cNumber w)).1.natAbs = if limit.toNat < (cNumber w).mag then limit.toNat else (cNumber w).mag := by
              rw [ln]
              show (if (cNumber w).neg = true then -(_ : Int) else _).natAbs = _
              split <;> rename_i h <;> simp [h]
            rw [val, ← hm, far2]
            simp only [decide_eq_true_eq]
            split
            · rfl
            · rename_i h
              have := limit.toNat_lt
              exact vm (by omega)
          have sgn : (signedOf (cNumber w)).1.natAbs = m.toNat ∧
              ((cNumber w).neg && m != 0) = decide ((signedOf (cNumber w)).1 < 0) := by
            refine ⟨mn.symm, ?_⟩
            have mz : (m != 0) = decide (m.toNat ≠ 0) := by
              rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← UInt64.toNat_inj]; rfl
            have shape : ∃ k : Nat, (signedOf (cNumber w)).1 = if (cNumber w).neg = true then -(k : Int) else k := ⟨_, rfl⟩
            obtain ⟨k, hk⟩ := shape
            rw [mz, mn, hk]
            cases (cNumber w).neg
            · simp only [Bool.false_eq_true, if_false, Bool.false_and]
              rw [eq_comm, decide_eq_false_iff_not]; omega
            · simp only [if_true, Bool.true_and]
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
          have e1 : (if ((cNumber w).neg && m != 0) = true then 1 else 0 : UInt64) = bit01 (decide ((signedOf (cNumber w)).1 < 0)) := by
            rw [sgn.2]; rfl
          rw [e1, numberOut_eq x g _ m o c _ _ hg' rfl sgn.1.symm]
          have bd : (if (signedOf (cNumber w)).2 = true then 1 else bit01 b ||| (constant x a e).bad) = bit01 (b || ((signedOf (cNumber w)).2 || (cNumber w).bad)) := by
            rw [nb, orbit]
            cases (signedOf (cNumber w)).2 <;> cases b <;> rfl
          rw [bd]; rfl
        · simp only [if_neg q4, neg1, over1, decide_eq_true_eq]
          generalize hm : (if 18446744073709551616 ≤ (cNumber w).mag then 18446744073709551615
              else if (cNumber w).neg = true then 0 - (constant x a e).v else (constant x a e).v : UInt64) = m
          have mn : (unsignedOf (cNumber w)).1 = m.toNat := by
            rw [← hm, unsignedOf]
            split
            · rfl
            · rename_i h
              simp only []
              split
              · rw [unsigned_neg, vm h]
              · rw [vm h]
          rw [numberOut_eq x g 0 m o c false _ hg' rfl mn.symm]
          have bd : (if 18446744073709551616 ≤ (cNumber w).mag then 1 else bit01 b ||| (constant x a e).bad) = bit01 (b || ((unsignedOf (cNumber w)).2 || (cNumber w).bad)) := by
            rw [nb, orbit, unsignedOf]
            split
            · cases b <;> rfl
            · rfl
          rw [bd]; rfl
/-! ## The format, once and again -/
theorem once_eq {x j b e} (hx : x.length < 2 ^ 32) (h0 : rd x j = 0) (as : List (List UInt8)) (ha : ∀ a ∈ as, 0 ∉ a) (hn : as.length ≤ 255) (hb : Seg x b e (words as)) :
    ∀ (n k : Nat) (l : List UInt8) (i u : UInt64) (o : List UInt8) (B : Bool) (U : Nat), Seg x i j l → 0 ∉ l → l.length ≤ n → l.length ≤ k → u.toNat = U → U + l.length ≤ 8589934592 → l.length ≤ 4294967296 →
    (once n x i b e { o := o, u := u, bad := bit01 B, stop := 0 }).o = o ++ (run (pieces k l) as U).out ∧
    (once n x i b e { o := o, u := u, bad := bit01 B, stop := 0 }).u.toNat = (run (pieces k l) as U).used ∧
    (once n x i b e { o := o, u := u, bad := bit01 B, stop := 0 }).bad = bit01 (B || (run (pieces k l) as U).bad) ∧
    (once n x i b e { o := o, u := u, bad := bit01 B, stop := 0 }).stop = bit01 (run (pieces k l) as U).stop ∧
    (run (pieces k l) as U).used ≤ 8589934592 := by
  have done : ∀ (u : UInt64) (o : List UInt8) (B : Bool) (U : Nat), u.toNat = U → U ≤ 8589934592 →
      ({ o := o, u := u, bad := bit01 B, stop := 0 } : S).o = o ++ (run [] as U).out ∧ ({ o := o, u := u, bad := bit01 B, stop := 0 } : S).u.toNat = (run [] as U).used ∧
      ({ o := o, u := u, bad := bit01 B, stop := 0 } : S).bad = bit01 (B || (run [] as U).bad) ∧ ({ o := o, u := u, bad := bit01 B, stop := 0 } : S).stop = bit01 (run [] as U).stop ∧
      (run [] as U).used ≤ 8589934592 := fun u o B U hu hU => ⟨by simp [run], hu, by simp [run], rfl, hU⟩
  have empty : ∀ (k : Nat), pieces k [] = [] := fun k => by cases k <;> rfl
  intro n
  induction n with
  | zero =>
    intro k l i u o B U h _ hl _ hu hU _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [empty, once]; exact done u o B U hu (by simpa using hU)
  | succ n ih =>
    intro k l i u o B U h hz hl hk hu hU hL
    cases l with
    | nil =>
      have e0 : rd x i = 0 := by rw [h.nil_eq, h0]
      rw [empty, once, if_pos (by simp [e0])]; exact done u o B U hu (by simpa using hU)
    | cons c l =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hc : ¬ c = 0 := by simp at hz; exact Ne.symm hz.1
        have n0 : ¬ (rd x i == 0) = true := by rw [h.cons.2.1]; simp [zero8, hc]
        obtain ⟨ip, rest, suf⟩ := first_eq h h0 hz
        have rl : (first c l).2.length ≤ l.length := suf.length_le
        have rz : 0 ∉ (first c l).2 := fun m => hz (List.mem_cons_of_mem _ (suf.subset m))
        simp only [List.length_cons] at hl hk hU hL
        rw [once, if_neg n0]; simp only [pieces]
        cases q : (first c l).1 with
        | byte d =>
          rw [q] at ip rest; obtain ⟨g1, g2⟩ := ip
          have hr := rest (by simp)
          simp only [g1, beq_self_eq_true, if_true]
          have := ih k _ (pieceAt x i).to u (put o (pieceAt x i).c) B U hr rz (by omega) (by omega) hu (by omega) (by omega)
          obtain ⟨r1, r2, r3, r4, r5⟩ := this
          exact ⟨by rw [r1, g2, put, u8]; simp [run], r2, r3, r4, r5⟩
        | stop =>
          rw [q] at ip
          have g1 : (pieceAt x i).k = 2 := ip
          have f1 : ((2 : UInt64) == 0) = false := rfl
          simp only [g1, f1, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          exact ⟨by simp [run], hu, by simp [run], rfl, by show U ≤ _; omega⟩
        | bad =>
          rw [q] at ip
          have g1 : (pieceAt x i).k = 3 := ip
          have f1 : ((3 : UInt64) == 0) = false := rfl
          have f2 : ((3 : UInt64) == 2) = false := rfl
          simp only [g1, f1, f2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          exact ⟨by simp [run], hu, by cases B <;> rfl, rfl, by show U ≤ _; omega⟩
        | conv d =>
          rw [q] at ip rest
          have hr := rest (by simp)
          have ip' := ip
          obtain ⟨g1, _, _, _, _, _, _, gn, gl⟩ := ip
          have f1 : ((1 : UInt64) == 0) = false := rfl
          have f2 : ((1 : UInt64) == 2) = false := rfl
          have f3 : ((1 : UInt64) == 3) = false := rfl
          simp only [g1, f1, f2, f3, Bool.false_eq_true, if_false]
          have zn : ((pieceAt x i).n == 0) = decide (d.num = 0) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, gn]; rfl
          simp only [zn, decide_eq_true_eq]
          generalize hidx : (if d.num = 0 then u else (pieceAt x i).n - 1 : UInt64) = idx
          generalize hu' : (if d.num = 0 then u + 1 else if u < (pieceAt x i).n then (pieceAt x i).n else u : UInt64) = u'
          have idn : idx.toNat = if d.num = 0 then U else d.num - 1 := by
            rw [← hidx]; split
            · exact hu
            · rename_i z; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [gn]; simp; omega)), gn]; rfl
          have un : u'.toNat = if d.num = 0 then U + 1 else max U d.num := by
            rw [← hu']; split
            · rw [UInt64.toNat_add]; simp; omega
            · split <;> rename_i w <;> rw [lt64, hu, gn] at w
              · rw [gn]; omega
              · rw [hu]; omega
          have ulim : (if d.num = 0 then U + 1 else max U d.num) + (first c l).2.length ≤ 8589934592 := by split <;> omega
          have arg := (skipArgs_at as 256 x idx b e ha hb (by omega) (by omega)).1
          rw [idn] at arg
          rw [convert_eq hx arg _ d ip']
          simp only [run]
          generalize convertS d (as.getD (if d.num = 0 then U else d.num - 1) []) = cv
          obtain ⟨t, bad, stop⟩ := cv
          cases stop
          · have f4 : (bit01 false == 1) = false := rfl
            simp only [f4, Bool.false_eq_true, if_false]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih k _ (pieceAt x i).to u' (o ++ t) (B || bad) _ hr rz (by omega) (by omega) un ulim (by omega)
            refine ⟨?_, r2, ?_, r4, r5⟩
            · refine Eq.trans r1 ?_; simp
            · refine Eq.trans r3 ?_; rw [Bool.or_assoc]
          · have f4 : (bit01 true == 1) = true := rfl
            simp only [f4, if_true]
            exact ⟨trivial, un, trivial, trivial, by show _ ≤ _; omega⟩
theorem seg_words {x i e ws} (h : Seg x i e (words ws)) (h0 : ∀ a ∈ ws, 0 ∉ a) : (i < e) = (ws ≠ []) := by
  cases ws with
  | nil => simp [h.nil]
  | cons w t => have := (arg_step h (h0 w (by simp))).2.2.2; simp [this]
theorem rounds_eq {x f j e fm} (hx : x.length < 2 ^ 32) (h0 : rd x j = 0) (hf : Seg x f j fm) (hz : 0 ∉ fm) :
    ∀ (m n : Nat) (as : List (List UInt8)) (b : UInt64) (o : List UInt8) (B : Bool), Seg x b e (words as) → (∀ a ∈ as, 0 ∉ a) → as.length ≤ 255 → as.length < m → as.length < n →
    rounds n x f b e o (bit01 B) = o ++ (roundsS (pieces fm.length fm) m as).1 ++ tailS (B || (roundsS (pieces fm.length fm) m as).2) := by
  intro m
  induction m with
  | zero => intro n as b o B _ _ _ h; omega
  | succ m ih =>
    intro n as b o B hb ha hn hm hnn
    cases n with
    | zero => omega
    | succ n =>
      have fl := hf.le
      obtain ⟨r1, r2, r3, r4, r5⟩ := once_eq hx h0 as ha hn hb (len' x) fm.length fm f 0 o B 0 hf hz hf.fuel (Nat.le_refl _) rfl (by omega) (by omega)
      rw [rounds, roundsS]
      generalize once (len' x) x f b e { o := o, u := 0, bad := bit01 B, stop := 0 } = r at r1 r2 r3 r4 ⊢
      generalize run (pieces fm.length fm) as 0 = R at r1 r2 r3 r4 r5 ⊢
      obtain ⟨ro, ru, rb, rs⟩ := r
      obtain ⟨Ro, Rb, Rs, Ru⟩ := R
      simp only at r1 r2 r3 r4 r5 ⊢
      subst r1; subst r3; subst r4
      have sk := (skipArgs_at as 256 x ru b e ha hb (by omega) (by omega)).2
      rw [r2] at sk
      have less : (skipArgs 256 x ru b < e) = (Ru < as.length) := by
        by_cases c : Ru ≤ as.length
        · rw [if_pos c] at sk
          rw [seg_words sk (fun a m => ha a (List.mem_of_mem_drop m))]
          exact propext ⟨fun h => by have := List.length_pos_iff.2 h; simp at this; omega, fun h d => by
            have := congrArg List.length d; simp at this; omega⟩
        · rw [if_neg c] at sk
          exact propext ⟨fun h => absurd h sk, fun h => by omega⟩
      have uz : (ru == 0) = decide (Ru = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, r2]; rfl
      have st : (bit01 Rs == 1) = Rs := bit _
      have cond : (bit01 Rs == 1 || ru == 0 || !decide (skipArgs 256 x ru b < e)) = decide (Rs = true ∨ Ru = 0 ∨ as.length ≤ Ru) := by
        rw [st, uz]; simp only [less]; rw [Bool.eq_iff_iff]; simp [or_assoc]
      simp only [cond, decide_eq_true_eq]
      by_cases c : Rs = true ∨ Ru = 0 ∨ as.length ≤ Ru
      · simp only [if_pos c]; exact closing_eq x _ _
      · simp only [if_neg c]
        have c1 : ¬ Ru = 0 := fun q => c (.inr (.inl q))
        have c2 : Ru < as.length := by
          rcases Nat.lt_or_ge Ru as.length with q | q
          · exact q
          · exact absurd (.inr (.inr q)) c
        rw [if_pos (by omega : Ru ≤ as.length)] at sk
        rw [ih n (as.drop Ru) _ _ _ sk (fun a m => ha a (List.mem_of_mem_drop m)) (by simp; omega) (by simp; omega) (by simp; omega)]
        simp [Bool.or_assoc]
theorem printf_correct (args fs : List (List UInt8)) (inp : List UInt8) (_ : fs.length = 0) (h : Fine args fs inp) :
    m (block args fs inp) = (spec args fs inp).2.1 ++ [0] ++ (spec args fs inp).2.2 ++ [(spec args fs inp).1] := by
  obtain ⟨h1, _, _⟩ := block_at h
  have h0 := h.zero
  have count := h.count
  have hx := h.size
  generalize block args fs inp = x at *
  have skip1 : ∃ ws, (if args.head? = some (text "--") then args.tail else args) = ws ∧
      (if 1 < argsEnd x && isArg 8 x 1 0x2d2d == 1 then (4 : UInt64) else 1) = (if args.head? = some (text "--") then 4 else 1) ∧
      Seg x (if args.head? = some (text "--") then 4 else 1) (argsEnd x) (words ws) ∧ (∀ a ∈ ws, 0 ∉ a) ∧ ws.length < 256 := by
    cases args with
    | nil =>
      have : ¬ 1 < argsEnd x := h1.nil
      exact ⟨[], rfl, by simp [this], h1, by simp, by simp⟩
    | cons a as =>
      have ha : 0 ∉ a := h0 a (by simp)
      obtain ⟨at1, rest⟩ := atArg h1 ha
      have s := arg_step h1 ha
      have k := at1.word 0x2d2d (text "--") (by decide)
      simp only [s.2.2.2, decide_true, Bool.true_and, k, decide_eq_true_eq, List.head?_cons, Option.some.injEq, List.tail_cons]
      by_cases p : a = text "--"
      · simp only [if_pos p]
        have e4 : argEnd (len' x) x 1 + 1 = 4 := by
          have len2 : a.length = 2 := by rw [p]; rfl
          have := s.1.le
          exact UInt64.toNat_inj.1 (by
            have h1 : (argEnd (len' x) x 1).toNat = 3 := by rw [show (1 : UInt64).toNat = 1 from rfl] at this; omega
            rw [UInt64.toNat_add, h1]; rfl)
        exact ⟨as, rfl, trivial, e4 ▸ rest, fun b hb => h0 b (by simp [hb]), by simp at count; omega⟩
      · simp only [if_neg p]
        exact ⟨a :: as, rfl, trivial, h1, h0, count⟩
  obtain ⟨ws, e1, e2, e3, e4, e5⟩ := skip1
  rw [m]
  simp only [e2]
  unfold spec
  rw [e1]
  generalize (if args.head? = some (text "--") then 4 else 1 : UInt64) = f at e3 ⊢
  cases ws with
  | nil => rw [if_neg e3.nil]; exact closing_eq x [] true
  | cons fm as =>
    have hz : 0 ∉ fm := e4 fm (by simp)
    obtain ⟨g1, g2, g3, g4⟩ := arg_step e3 hz
    simp only [List.length_cons] at e5
    rw [if_pos g4]
    have := rounds_eq hx g2 g1 hz (as.length + 1) 300 as _ [] false g3 (fun a m => e4 a (by simp [m])) (by omega) (by omega) (by omega)
    rw [show (0 : UInt64) = bit01 false from rfl, this]
    simp only [List.nil_append, Bool.false_or, tailS, List.append_assoc]
