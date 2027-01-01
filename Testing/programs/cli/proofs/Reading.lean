-- uses: Fits Class
/-! ## How a text is read as a pattern
The bytes: 10 newline, 36 `$`, 40 `(`, 41 `)`, 42 `*`, 43 `+`, 44 `,`, 45 `-`, 46 `.`, 48 to 57 the digits, 58 `:`, 60 `<`, 61 `=`, 62 `>`, 63 `?`, 66 `B`, 83 `S`, 87 `W`, 91 `[`, 92 a backslash, 93 `]`, 94 `^`, 95 `_`, 98 `b`, 115 `s`, 119 `w`, 123 `{`, 124 `|`, 125 `}` -/
inductive Kind where
  | basic
  | extended
  | plain
deriving DecidableEq
abbrev Bytewise := UInt8 → Bool
def wordC (c : UInt8) : Bool := upperC c || lowerC c || digitC c || c == 95
/-- with -i a set also has the other case of its letters -/
def otherC (c : UInt8) : UInt8 := if upperC c then c + 32 else if lowerC c then c - 32 else c
def cased (fold : Bool) (s : Bytewise) : Bytewise := fun c => s c || fold && s (otherC c)
/-- the byte before a place, or the one behind it, is part of a word -/
def inWord (c : Option UInt8) : Bool := c.any wordC
def Pat.atStart : Pat := .place fun a _ => a.isNone
def Pat.atEnd : Pat := .place fun _ b => b.isNone
/-! ### `[ ]` -/
/-- `c`, then the sign `d` again, then `]` -/
def closedBy (d : UInt8) : List UInt8 → Option (UInt8 × List UInt8)
  | c :: d' :: z :: l => if c ≠ 10 ∧ d' = d ∧ z = 93 then some (c, l) else none
  | _ => none
/-- In sed and awk (`esc` is true) these letters behind a backslash stand for another byte -/
def letterC (c : UInt8) : Option UInt8 := if c = 110 then some 10 else if c = 116 then some 9 else if c = 114 then some 13 else if c = 97 then some 7 else if c = 102 then some 12 else if c = 118 then some 11 else none
/-- Behind a backslash in `[ ]`, in sed: a letter as above, or a second backslash; `\c \d \o \x` are refused, GNU has a meaning of its own for them. Else the backslash stands for itself: `[\/]` is a backslash and a slash -/
def slashed : List UInt8 → Option (UInt8 × List UInt8)
  | c :: l => match letterC c with
    | some b => some (b, l)
    | none => if c = 92 then some (92, l) else if c ∈ [99, 100, 111, 120] then none else some (92, c :: l)
  | [] => some (92, [])
/-- one character: itself, or `[.c.]` or `[=c=]`; no newline -/
def oneIn (esc : Bool) : List UInt8 → Option (UInt8 × List UInt8)
  | [] => none
  | c :: l =>
    if c = 10 then none else
    if esc ∧ c = 92 then slashed l else
    if c ≠ 91 then some (c, l) else match l with
    | [] => some (91, [])
    | d :: r => if d = 58 then none else if d = 46 ∨ d = 61 then closedBy d r else some (91, d :: r)
def orSet (s : Bytewise) : Option (Bytewise × List UInt8) → Option (Bytewise × List UInt8) := Option.map fun r => (fun c => s c || r.1 c, r.2)
/-- what stands behind a `-`, if that is not the `]` -/
def rangeEnd : List UInt8 → Option (List UInt8)
  | 45 :: c :: l => if c = 93 then none else some (c :: l)
  | _ => none
/-- what stands in `[ ]`, up to the `]`, which ends it unless it is the first. A `-` that is not part of a range must be the first or the last one. `n` is at least the length of the text -/
def inBrackets (esc fold : Bool) : Nat → Bool → List UInt8 → Option (Bytewise × List UInt8)
  | 0, _, _ => none
  | _, _, [] => none
  | n + 1, first, c :: l =>
    if c = 93 ∧ !first then some (fun _ => false, l) else
    match classes.find? fun k => k.1.isPrefixOf (c :: l) with
    | some k => orSet (cased fold k.2) (inBrackets esc fold n false ((c :: l).drop k.1.length))
    | none =>
      if c = 45 ∧ !first ∧ l.head? ≠ some 93 then none else
      match oneIn esc (c :: l) with
      | none => none
      | some (a, l) => match rangeEnd l with
        | none => orSet (cased fold (· == a)) (inBrackets esc fold n false l)
        | some l => match oneIn esc l with
          | none => none
          | some (z, l) => if z < a then none else orSet (cased fold fun c => a ≤ c && c ≤ z) (inBrackets esc fold n false l)
/-! ### The signs -/
inductive Sign' where
  | stop
  | opens
  | closes
  | bar
  | times (lo : Nat) (hi : Option Nat)
  | one (p : Pat)
  | hat
/-- the digits at the front as a number, 2^40 if it is larger, and what is behind them -/
def leading (a : Nat) : List UInt8 → Nat × List UInt8
  | c :: l => if digitC c then leading (min (a * 10 + (c.toNat - 48)) (2 ^ 40)) l else (a, c :: l)
  | [] => (a, [])
/-- `N`, `N,` or `N,M`; a missing N is 0. The text `l` stands behind the `{`; the last part of the result is true if there was nothing at all -/
def bounds (l : List UInt8) : Nat × Option Nat × List UInt8 × Bool :=
  let (lo, r) := leading 0 l
  match r with
  | 44 :: r => let (hi, s) := leading 0 r; (lo, if s.length = r.length then none else some hi, s, false)
  | _ => (lo, some lo, r, r.length = l.length)
def ordered (lo : Nat) (hi : Option Nat) : Bool := hi.all (lo ≤ ·)
def one' (fold : Bool) (c : UInt8) (l : List UInt8) : Option (Sign' × List UInt8) := some (.one (.set (cased fold (· == c))), l)
/-- what stands behind a `}`, in a basic pattern `\}` -/
def behindBrace : Kind → List UInt8 → Option (List UInt8)
  | .extended, 125 :: r => some r
  | .basic, 92 :: 125 :: r => some r
  | _, _ => none
/-- behind `{`: in an extended pattern it is a plain `{` if no bounds and `}` follow -/
def times' (k : Kind) (fold : Bool) (l : List UInt8) : Option (Sign' × List UInt8) :=
  let (lo, hi, r, nothing) := bounds l
  match behindBrace k r with
  | some r => if nothing || !ordered lo hi then none else some (.times lo hi, r)
  | none => if k = .extended then one' fold 123 l else none
def set' (neg : Bool) (s : Bytewise) (l : List UInt8) : Option (Sign' × List UInt8) := some (.one (.set fun c => s c != neg), l)
/-- behind `[` or `[^` -/
def bracket (esc fold neg : Bool) (l : List UInt8) : Option (Sign' × List UInt8) := match inBrackets esc fold (l.length + 1) true l with
  | some (s, l) => set' neg s l
  | none => none
def behindOpen (esc fold : Bool) : List UInt8 → Option (Sign' × List UInt8)
  | 94 :: l => bracket esc fold true l
  | l => bracket esc fold false l
/-- behind a backslash. `\1` to `\9` are refused, in sed and awk also `\c \d \o \x`, and `\'` and the other quote: GNU has a meaning of its own for them -/
def escape (k : Kind) (esc fold : Bool) (d s : Nat) : List UInt8 → Option (Sign' × List UInt8)
  | [] => none
  | c :: l =>
    if c = 10 ∨ 49 ≤ c ∧ c ≤ 57 then none else
    if esc ∧ (letterC c).isSome then one' fold ((letterC c).getD 0) l else
    if esc ∧ c ∈ [99, 100, 111, 120, 39, 96] then none else
    if c = 119 then set' false wordC l else if c = 87 then set' true wordC l else
    if c = 115 then set' false spaceC l else if c = 83 then set' true spaceC l else
    if c = 60 then some (.one (.place fun a b => !inWord a && inWord b), l) else
    if c = 62 then some (.one (.place fun a b => inWord a && !inWord b), l) else
    if c = 98 then some (.one (.place fun a b => inWord a != inWord b), l) else
    if c = 66 then some (.one (.place fun a b => inWord a == inWord b), l) else
    if k = .extended then one' fold c l else
    if c = 40 then some (.opens, l) else
    if c = 41 then (if d = 0 then none else some (.closes, l)) else
    if c = 124 then some (.bar, l) else
    if s = 0 ∧ c = 123 then times' k fold l else
    if s = 0 ∧ c = 43 then some (.times 1 none, l) else
    if s = 0 ∧ c = 63 then some (.times 0 (some 1), l) else one' fold c l
/-- in a basic pattern `$` is the end only before the end, `\)`, `\|` or a newline -/
def lastSign : List UInt8 → Bool
  | [] => true
  | 10 :: _ => true
  | 92 :: 41 :: _ => true
  | 92 :: 124 :: _ => true
  | _ => false
/-- The next sign of a pattern and the text behind it. `d`: so many `(` are open. `s`: 2 at the start of a pattern, behind `(` and behind `|`; 1 behind a `^` there; in a basic pattern `^` means the start only for 2, and `*` is a plain star unless `s` is 0.
A newline outside of `( )` is `|`: one pattern on each line. -/
def oneSign' (k : Kind) (esc fold : Bool) (d s : Nat) : List UInt8 → Option (Sign' × List UInt8)
  | [] => if d = 0 then some (.stop, []) else none
  | c :: l =>
    if c = 10 then (if d = 0 then some (.bar, l) else none) else
    if k = .plain then one' fold c l else
    if c = 46 then some (.one (.set fun _ => true), l) else
    if c = 91 then behindOpen esc fold l else
    if c = 92 then escape k esc fold d s l else
    if k = .basic then
      if c = 42 ∧ s = 0 then some (.times 0 none, l) else
      if c = 94 ∧ s = 2 then some (.hat, l) else
      if c = 36 ∧ lastSign l then some (.one .atEnd, l) else one' fold c l else
    if c = 42 then some (.times 0 none, l) else
    if c = 94 then some (.hat, l) else
    if c = 36 then some (.one .atEnd, l) else
    if c = 40 then some (.opens, l) else
    if c = 41 ∧ d ≠ 0 then some (.closes, l) else
    if c = 124 then some (.bar, l) else
    if c = 123 then times' k fold l else
    if c = 43 then some (.times 1 none, l) else
    if c = 63 then some (.times 0 (some 1), l) else one' fold c l
/-- in an extended pattern a `?` behind `*`, `+`, `?` or `{ }` asks for the shortest match (POSIX.1-2024) -/
def shortest (k : Kind) : Sign' × List UInt8 → Bool
  | (.times _ _, l) => k = .extended ∧ l.head? = some 63
  | _ => false
/-- as `oneSign'`; a sign that asks for the shortest match is refused, not read as something else -/
def sign' (k : Kind) (esc fold : Bool) (d s : Nat) (l : List UInt8) : Option (Sign' × List UInt8) := (oneSign' k esc fold d s l).filter fun o => !shortest k o
/-- The pattern up to the end, or up to the `)` that closes it, and the text behind it. `a`: what stands before the last `|`; `p`: what stands behind that, without the last character or group `c`. `n` is larger than the length of the text -/
def readPat (k : Kind) (esc fold : Bool) : Nat → Nat → Nat → Pat → Pat → Pat → List UInt8 → Option (Pat × List UInt8)
  | 0, _, _, _, _, _, _ => none
  | n + 1, d, s, a, p, c, l =>
    match sign' k esc fold d s l with
    | none => none
    | some (.stop, l) => some (.alt a (.seq p c), l)
    | some (.closes, l) => some (.alt a (.seq p c), l)
    | some (.bar, l) => readPat k esc fold n d 2 (.alt a (.seq p c)) .empty .empty l
    | some (.times lo hi, l) => readPat k esc fold n d 0 a p (.rep c lo hi) l
    | some (.one q, l) => readPat k esc fold n d 0 a (.seq p c) q l
    | some (.hat, l) => readPat k esc fold n d 1 a (.seq p c) .atStart l
    | some (.opens, l) => match readPat k esc fold n (d + 1) 2 .nothing .empty .empty l with
      | none => none
      | some (g, l') => readPat k esc fold n d 0 a (.seq p c) (if esc then .seq (.mark (l.length + 1)) g else g) l'
/-- the pattern of a text; `none` if it is wrong -/
def patternOf (k : Kind) (fold : Bool) (l : List UInt8) (esc : Bool := false) : Option Pat := (readPat k esc fold (l.length + 1) 0 2 .nothing .empty .empty l).map (·.1)
/-- how much room a pattern takes when its repetitions are written out -/
def room : Pat → Nat
  | .nothing | .empty => 5
  | .set _ | .place _ | .mark _ => 9
  | .seq p q | .alt p q => room p + room q
  | .rep p lo none => lo * room p + room p + 3
  | .rep p _ (some 0) => room p + 10
  | .rep p lo (some hi) => lo * room p + (hi - lo) * (room p + 5)
