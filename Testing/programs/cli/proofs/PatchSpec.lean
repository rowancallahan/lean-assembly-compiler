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
/-! ## The context form
A piece is a line of 15 `*` or more, `*** a,b ****`, a block of lines of the old file, `--- c,d ----`, a block of lines of the new one. A line of a block is a sign, a blank and the text. A cBlock whose lines all stay may be left out -/
/-- a line of a block: `w` is `-` (45) in the old block and `+` (43) in the new one; a blank (32) and `!` (33) are in both -/
def marked (w : UInt8) : Line → Option (UInt8 × Line)
  | s :: c :: l => if c = 32 ∧ (s = 32 ∨ s = w ∨ s = 33) then some (s, l) else none
  | _ => none
/-- the block in front, and what is behind it -/
def cBlock (w : UInt8) : List Line → List (UInt8 × Line) × List Line
  | [] => ([], [])
  | l :: t => match marked w l with
    | none => ([], l :: t)
    | some b => (b :: (cBlock w t).1, (cBlock w t).2)
def isStars (l : Line) : Bool := (after (text "***************") l).isSome
/-- `*** 3,5 ****` (`front` = `*** `, `behind` = ` ****` and the newline): the first number, how many lines, and whether there are two numbers (with one there is a line or none) -/
def rangeLine (front behind : List UInt8) (l : Line) : Option (Nat × Nat × Bool) := match (after front l).bind oneOrTwo with
  | none => none
  | some (a, b, r) => if after behind r = none then none else match b with
    | none => some (a, 1, false)
    | some b => if b < a then none else some (a, b - a + 1, true)
def oldRange (l : Line) : Option (Nat × Nat × Bool) := rangeLine (text "*** ") (text " ****\n") l
def newRange (l : Line) : Option (Nat × Nat × Bool) := rangeLine (text "--- ") (text " ----\n") l
/-- `k` lines fit the numbers -/
def Fit (two : Bool) (n k : Nat) : Prop := if two then k = n else k ≤ 1
instance (two n k) : Decidable (Fit two n k) := by unfold Fit; infer_instance
/-- a piece: `before` lines of the file in front of it, `gone` lines of it go or stay, `come` lines come or stay; `own` is the block of the file's side -/
structure CPiece where
  before : Nat
  gone : Nat
  come : Nat
  own : List (UInt8 × Line)
  other : List (UInt8 × Line)
def changed (b : List (UInt8 × Line)) : Bool := b.any fun x => x.1 = 33
def staying (b : List (UInt8 × Line)) : Nat := (b.filter fun x => x.1 = 32).length
/-- a block as the other one has to see it: every line that stays, with whether a `!` stands before it (since the line that stayed last), and at the end whether one stands there -/
def shape : List (UInt8 × Line) → Bool → List (Bool × Option Line)
  | [], f => [(f, none)]
  | (s, l) :: t, f => if s = 32 then (f, some l) :: shape t false else shape t (f || s == 33)
/-- **what is required of the two blocks of a piece**, if both are written: the same lines stay, and every `!` of one has its place in the other -/
def Agree (old new : List (UInt8 × Line)) : Prop := old ≠ [] → new ≠ [] → shape old false = shape new false
instance (old new) : Decidable (Agree old new) := inferInstanceAs (Decidable (_ → _ → _))
/-- the two ranges and blocks put together; with -R the new side is the file's -/
def cPiece (back : Bool) (a n : Nat) (two : Bool) (old : List (UInt8 × Line)) (a' n' : Nat) (two' : Bool) (new : List (UInt8 × Line)) : Option CPiece :=
  let g := if old = [] then staying new else old.length
  let c := if new = [] then staying old else new.length
  if new = [] ∧ changed old ∨ old = [] ∧ changed new ∨ ¬ Agree old new ∨ g = 0 ∧ c = 0 ∨ ¬ Fit two n g ∨ ¬ Fit two' n' c then none else
  let at_ := if back then a' else a
  let gone := if back then c else g
  let come := if back then g else c
  let own := if back then new else old
  let other := if back then old else new
  if gone = 0 then some ⟨at_, 0, come, own, other⟩ else if at_ = 0 then none else some ⟨at_ - 1, gone, come, own, other⟩
/-- the piece at the front, and the lines behind it -/
def readPiece (back : Bool) : List Line → Option (CPiece × List Line)
  | s :: h :: t => if ¬ isStars s ∨ s.getLast? ≠ some 10 then none else match oldRange h with
    | none => none
    | some (a, n, two) => match (cBlock 45 t).2 with
      | [] => none
      | h' :: t' => match newRange h' with
        | none => none
        | some (a', n', two') => (cPiece back a n two (cBlock 45 t).1 a' n' two' (cBlock 43 t').1).map fun p => (p, (cBlock 43 t').2)
  | _ => none
def cSign (b : List (UInt8 × Line)) : UInt8 := (b.head?.map Prod.fst).getD 0
def textOf (b : List (UInt8 × Line)) : Line := (b.head?.map Prod.snd).getD []
/-- through a piece, line by line: `P` is what is left of the block of the file's side, `Q` of the other one. `error` is the end of all; `ok` gives the lines of the file that are left, how many are behind us and the new text -/
def walk (loose : Bool) : Nat → List (UInt8 × Line) → List (UInt8 × Line) → List Line → Nat → Nat → Nat → List UInt8 → Except (UInt8 × List UInt8) (List Line × Nat × List UInt8)
  | 0, _, _, _, _, _, _, _ => .error broken
  | n + 1, P, Q, F, i, g, c, o =>
    if g = 0 ∧ c = 0 then .ok (F, i, o) else
    let s := cSign P  -- `-`, or with -R `+`: the line goes
    let t := cSign Q
    if s = 0 ∧ t = 0 then .error broken else
    if ¬ (t = 0 ∨ t = 32) ∧ (s = 0 ∨ s = 32) then  -- a line comes
      if c = 0 ∨ textOf Q = [] then .error broken else if Open o then .error unfit else walk loose n P Q.tail F i g (c - 1) (o ++ textOf Q)
    else if g = 0 then .error broken else
    let l := textOf (if s = 0 then Q else P)
    if l = [] then .error broken else
    if s = 0 ∨ s = 32 then  -- a line stays
      if c = 0 then .error broken else
      if s = 32 ∧ t = 32 ∧ (textOf Q = [] ∨ textOf Q ≠ l) then .error broken else
      if F.head?.map (asRead loose) ≠ some (asRead loose l) ∨ Open o then .error unfit else
      walk loose n (if s = 0 then P else P.tail) (if t = 0 then Q else Q.tail) F.tail (i + 1) (g - 1) (c - 1) (o ++ F.headD [])
    else  -- a line goes
      if F.head?.map (asRead loose) ≠ some (asRead loose l) then .error unfit else walk loose n P.tail Q F.tail (i + 1) (g - 1) c o
/-- piece by piece -/
def cApplied (loose back : Bool) : Nat → List Line → List Line → Nat → List UInt8 → UInt8 × List UInt8
  | 0, _, _, _, _ => broken
  | n + 1, L, F, i, o =>
    if L = [] then (if Open o ∧ F ≠ [] then unfit else (0, o ++ F.flatten)) else
    match readPiece back L with
    | none => broken
    | some (p, rest) =>
      if p.before < i ∨ F.length < p.before - i ∨ Open o ∧ i < p.before then unfit else
      match walk loose (p.own.length + p.other.length + 1) p.own p.other (F.drop (p.before - i)) p.before p.gone p.come (o ++ (F.take (p.before - i)).flatten) with
      | .error r => r
      | .ok (F', i', o') => cApplied loose back n rest F' i' o'
/-- the first piece of the context form; none, if a piece of another form, a piece without its `*`, or a line that looks damaged stands first -/
def firstContext (back : Bool) : List Line → Option (List Line)
  | [] => none
  | l :: t => if isStars l then some (l :: t) else
    if oldRange l ≠ none ∨ unifiedLine back l ≠ none ∨ normalLine back l ≠ none then none else
    if l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62 then none else firstContext back t
/-- the file `f` as the patch `p` of any form wants it; `c`, `u`, `n`: the options -c, -u, -n, at most one of them -/
def anyForm (c u n loose back : Bool) (f p : List UInt8) : UInt8 × List UInt8 :=
  if p = [] then (0, f) else if p.getLast? ≠ some 10 then broken else
  match if u ∨ n then none else firstContext back (joined (cuts p)) with
  | some t => cApplied loose back (p.length + 1) t (cuts f) 0 []
  | none => if c then broken else patched (!n) (!u) loose back f p
/-- the options: 82 `R`, 99 `c`, 108 `l`, 110 `n`, 111 `o`, 115 `s`, 117 `u`. `-o -` must be there -/
def spec (args files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 := match options [110, 115, 117, 108, 82, 99] [111] [] args with
  | some (l, [_]) => if valueOf 111 l ≠ some [45] ∨ has 117 l ∧ has 110 l ∨ has 117 l ∧ has 99 l ∨ has 110 l ∧ has 99 l then broken else anyForm (has 99 l) (has 117 l) (has 110 l) (has 108 l) (has 82 l) (files.getD 0 []) inp
  | _ => broken
