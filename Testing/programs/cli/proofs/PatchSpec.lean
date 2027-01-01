-- uses: Collapse Cuts Chars Opts Number Files
/-! ## How a patch is read
First its lines. A line `\ No newline at end of file` takes the newline from the one in front of it -/
def joined : List Line → List Line
  | [] => []
  | [l] => [l]
  | l :: m :: t => if m.head? = some 92 then l.dropLast :: joined t else l :: joined (m :: t)
/-- what is behind the signs `t`, if the text begins with them -/
def after : List UInt8 → List UInt8 → Option (List UInt8)
  | [], l => some l
  | _ :: _, [] => none
  | c :: t, d :: l => if d = c then after t l else none
/-- a number in front, and the rest; from 2^40 on it counts as 2^40 (`number`) -/
def oneNumber (l : List UInt8) : Option (Nat × List UInt8) := (number (l.takeWhile digit?)).map fun n => (n, l.dropWhile digit?)
/-- `7` or `7,9` in front, and the rest -/
def oneOrTwo (l : List UInt8) : Option (Nat × Option Nat × List UInt8) := match oneNumber l with
  | none => none
  | some (a, l) => match after [44] l with
    | none => some (a, none, l)
    | some l => match oneNumber l with
      | none => none
      | some (b, l) => some (a, some b, l)
/-- A piece of a patch: `before` lines of the file stand in front of it, `gone` lines of the file and `come` lines of the result are written in it (both count the lines that stay); `between`: there is a line `---` between them -/
structure Piece where
  before : Nat
  gone : Nat
  come : Nat
  between : Bool
/-- `@@ -3,4 +3,5 @@`: from line 3 on 4 lines, there will be 5 from line 3 on. A missing count is 1. Only the side that is there in the file is looked at: the first, with -R (`back`) the second -/
def unifiedLine (back : Bool) (l : Line) : Option Piece := match (after (text "@@ -") l).bind oneOrTwo with
  | none => none
  | some (a, b, l) => match (after (text " +") l).bind oneOrTwo with
    | none => none
    | some (c, d, l) => if after (text " @@") l = none ∨ l.getLast? ≠ some 10 then none else
      let at_ := if back then c else a
      let gone := if back then d.getD 1 else b.getD 1
      let come := if back then b.getD 1 else d.getD 1
      if gone = 0 then some ⟨at_, 0, come, false⟩ else if at_ = 0 then none else some ⟨at_ - 1, gone, come, false⟩
/-- `3a4,5`, `3,4d2` or `3,4c3,5`; 97 is `a`, 99 `c`, 100 `d`. With -R the right numbers are those of the file -/
def normalLine (back : Bool) (l : Line) : Option Piece := match oneOrTwo l with
  | some (a, b, s :: l) => match oneOrTwo l with
    | some (c, d, 10 :: _) =>
      if s = 97 then if b ≠ none ∨ d.getD c < c then none else
        if !back then some ⟨a, 0, d.getD c - c + 1, false⟩ else if c = 0 then none else some ⟨c - 1, d.getD c - c + 1, 0, false⟩ else
      if a = 0 ∨ b.getD a < a then none else
      if s = 100 then if d ≠ none then none else if !back then some ⟨a - 1, b.getD a - a + 1, 0, false⟩ else some ⟨c, 0, b.getD a - a + 1, false⟩ else
      if s ≠ 99 ∨ d.getD c < c then none else if !back then some ⟨a - 1, b.getD a - a + 1, d.getD c - c + 1, true⟩ else
      if c = 0 then none else some ⟨c - 1, d.getD c - c + 1, b.getD a - a + 1, true⟩
    | _ => none
  | _ => none
def pieceLine (unified back : Bool) (l : Line) : Option Piece := if unified then unifiedLine back l else normalLine back l
/-- with -R what comes goes, and what goes comes -/
def turned (back : Bool) (c : UInt8) : UInt8 := if back ∧ c = 43 then 45 else if back ∧ c = 45 then 43 else c
/-- a line inside a piece: 32, it stays; 45, it goes; 43, it comes -/
def signed (unified back : Bool) (l : Line) : Option (UInt8 × Line) :=
  if unified then match l with
    | [] => none
    | c :: l => if c = 32 ∨ c = 43 ∨ c = 45 then some (turned back c, l) else none
  else match after (text "< ") l with
    | some l => some (turned back 45, l)
    | none => (after (text "> ") l).map fun l => (turned back 43, l)
/-! ## What it does
The answer is the exit status and the output: 0 and the new text; 1 and nothing, if a piece does not fit; 2 and nothing, if the patch is broken -/
def broken : UInt8 × List UInt8 := (2, [])
def unfit : UInt8 × List UInt8 := (1, [])
/-- a last line without a newline: nothing can come behind it -/
def Open (o : List UInt8) : Prop := o ≠ [] ∧ o.getLast? ≠ some 10
instance (o : List UInt8) : Decidable (Open o) := inferInstanceAs (Decidable (_ ∧ _))
/-- what is compared of a line: with -l (`loose`) every run of blanks counts as one -/
def asRead (loose : Bool) (l : Line) : Line := if loose then collapse l else l
/-- Line by line through the patch. `F`: the lines of the file that are still to come, `i`: how many are behind us; `g`, `c`, `s`: what the piece still has to bring, as in `Piece`; `o`: the new text so far -/
def applied (unified loose back : Bool) : List Line → List Line → Nat → Nat → Nat → Bool → List UInt8 → UInt8 × List UInt8
  | [], F, _, g, c, _, o => if g ≠ 0 ∨ c ≠ 0 then broken else if Open o ∧ F ≠ [] then unfit else (0, o ++ F.flatten)
  | l :: t, F, i, g, c, s, o =>
    if g = 0 ∧ c = 0 then match pieceLine unified back l with
      | none => broken
      | some h =>
        if h.before < i ∨ F.length < h.before - i ∨ Open o ∧ i < h.before then unfit else
        applied unified loose back t (F.drop (h.before - i)) h.before h.gone h.come h.between (o ++ (F.take (h.before - i)).flatten)
    else if (if back then c = 0 else g = 0) ∧ s then if after (text "---\n") l = none then broken else applied unified loose back t F i g c false o
    else match signed unified back l with
      | none => broken
      | some (k, b) =>
        if b = [] then broken else  -- an empty line has at least its newline
        if k = 43 then if c = 0 ∨ !unified ∧ !back ∧ g ≠ 0 then broken else if Open o then unfit else applied unified loose back t F i g (c - 1) s (o ++ b) else
        if g = 0 ∨ k = 32 ∧ c = 0 ∨ !unified ∧ back ∧ c ≠ 0 then broken else  -- in the normal form the lines `<` stand first
        if F.head?.map (asRead loose) ≠ some (asRead loose b) ∨ k = 32 ∧ Open o then unfit else
        applied unified loose back t F.tail (i + 1) (g - 1) (if k = 32 then c - 1 else c) s (if k = 32 then o ++ F.headD [] else o)
/-- The lines before the first piece are passed over, but none that looks like a damaged piece: with `@`, `<` or `>` in front. `u`, `n`: the unified and the normal form are allowed -/
def firstPiece (u n back : Bool) : List Line → Option (Bool × List Line)
  | [] => none
  | l :: t => if u ∧ unifiedLine back l ≠ none then some (true, l :: t) else if n ∧ normalLine back l ≠ none then some (false, l :: t) else
    if l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62 then none else firstPiece u n back t
/-- the file `f` as the patch `p` wants it -/
def patched (u n loose back : Bool) (f p : List UInt8) : UInt8 × List UInt8 :=
  if p = [] then (0, f) else if p.getLast? ≠ some 10 then broken else match firstPiece u n back (joined (cuts p)) with
    | none => broken
    | some (unified, t) => applied unified loose back t (cuts f) 0 0 0 false []
/-- the options: 82 `R`, 108 `l`, 110 `n`, 111 `o`, 115 `s`, 117 `u`. `-o -` must be there -/
def spec (args files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 := match options [110, 115, 117, 108, 82] [111] [] args with
  | some (l, [_]) => if valueOf 111 l ≠ some [45] ∨ has 117 l ∧ has 110 l then broken else patched (!has 110 l) (!has 117 l) (has 108 l) (has 82 l) (files.getD 0 []) inp
  | _ => broken
