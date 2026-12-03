/- Nano/Lexer/LaySpec: Lean's offside (layout) rules on the raw source, REFERENCE ONLY (WIP, LAYOUT job,
Testing/notes/G5_DESIGN.md §16): not yet a conjunct of `LexesD`, not yet checked by C.
* R1' (narrower than Lean's colGt): a token that starts a line (no token before it on that line) at a column ≤ the
  current def's first-token column (the column of the header token that starts its line) is rejected, unless it starts a header (`def`, `private`, `@[`) or a scope line
  (`end`, `namespace`, `section`).
* R2 (Lean's many1Indent of match alternatives): every later `|` of a term-level `match` is at a column ≥ the match's
  first `|`.  A `|` belongs to the innermost open match at its paren depth; `)` closes the matches opened inside;
  a `|` with no open match at its depth (a fuel def's arm) is not checked.  `||` / `|||` are operators, not arms.
Columns count codepoints (Lean's `String.Pos` column), so UTF-8 continuation bytes add nothing.  Comments (`--`,
nested `/- -/`) are trivia. -/
namespace LaySpec

structure LS where
  col : Nat
  bol : Bool
  dcol : Option Nat
  depth : Nat
  ms : List (Nat × Option Nat)
  ok : Bool

def isWordC (c : UInt8) : Bool :=
  (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95 || c == 39 || c == 46
def cw (c : UInt8) : Nat := if c ≥ 128 && c < 192 then 0 else 1

/-- the word at the front and the rest -/
def word : List UInt8 → List UInt8 × List UInt8
  | c :: r => if isWordC c then let (w, r') := word r; (c :: w, r') else ([], c :: r)
  | [] => ([], [])

/-- skip a line comment (up to the newline, kept) -/
def skipLine : List UInt8 → List UInt8
  | 10 :: r => 10 :: r
  | _ :: r => skipLine r
  | [] => []

/-- skip a block comment body at nesting `d` (after its opener): (rest, column, newline seen) -/
def skipBlock : Nat → Nat → List UInt8 → Nat → Bool → List UInt8 × Nat × Bool
  | 0, _, l, col, nl => (l, col, nl)
  | f + 1, d, 45 :: 47 :: r, col, nl => if d == 0 then (r, col + 2, nl) else skipBlock f (d - 1) r (col + 2) nl
  | f + 1, d, 47 :: 45 :: r, col, nl => skipBlock f (d + 1) r (col + 2) nl
  | f + 1, d, 10 :: r, _, _ => skipBlock f d r 0 true
  | f + 1, d, c :: r, col, nl => skipBlock f d r (col + cw c) nl
  | _ + 1, _, [], col, nl => ([], col, nl)

/-- after a doc opener (slash, dash, then dash or bang) Lean first skips whitespace, `--` line comments and plain block comments
(lean_check.py `strip`): (rest, column, newline seen) -/
def skipPre : Nat → List UInt8 → Nat → Bool → List UInt8 × Nat × Bool
  | 0, l, col, nl => (l, col, nl)
  | f + 1, 32 :: r, col, nl => skipPre f r (col + 1) nl
  | f + 1, 10 :: r, _, _ => skipPre f r 0 true
  | f + 1, 45 :: 45 :: r, col, nl => skipPre f (skipLine r) col nl
  | f + 1, 47 :: 45 :: c :: r, col, nl =>
    if c == 45 || c == 33 then (47 :: 45 :: c :: r, col, nl)
    else let (r', col', nl') := skipBlock (r.length + 2) 0 (c :: r) (col + 2) nl; skipPre f r' col' nl'
  | _ + 1, l, col, nl => (l, col, nl)

def headerW (w : List UInt8) : Bool := w == "def".toUTF8.toList || w == "private".toUTF8.toList
def scopeW (w : List UInt8) : Bool :=
  w == "end".toUTF8.toList || w == "namespace".toUTF8.toList || w == "section".toUTF8.toList

/-- a token starts at `s.col`: R1' (and the header / scope resets) -/
def start (s : LS) (hdr scope : Bool) : LS :=
  if hdr then { s with dcol := if s.bol then some s.col else s.dcol, depth := 0, ms := [], bol := false }
  else if scope && s.bol then { s with dcol := none, depth := 0, ms := [], bol := false }
  else
    let bad := s.bol && (match s.dcol with | some d => decide (s.col ≤ d) | none => false)
    { s with bol := false, ok := s.ok && !bad }

/-- an arm `|` at `s.col` (after `start`): R2 -/
def bar (s : LS) : LS :=
  match s.ms with
  | (dp, fb) :: rest =>
    if dp == s.depth then
      match fb with
      | none => { s with ms := (dp, some s.col) :: rest }
      | some c => { s with ok := s.ok && decide (c ≤ s.col) }
    else s
  | [] => s

def go : Nat → List UInt8 → LS → Bool
  | 0, _, _ => false
  | _ + 1, [], s => s.ok
  | f + 1, 10 :: r, s => go f r { s with col := 0, bol := true }
  | f + 1, 32 :: r, s => go f r { s with col := s.col + 1 }
  | f + 1, 45 :: 45 :: r, s => go f (skipLine r) s
  | f + 1, 47 :: 45 :: c :: r, s =>
    if c == 45 || c == 33 then
      -- a doc comment: `/--` belongs to the next def (its header); then the skipped prefix, then the body
      let s1 := if c == 45 then start s true false else s
      let (r1, col1, nl1) := skipPre (r.length + 1) r (s.col + 3) false
      let (r', col', nl) := skipBlock (r1.length + 1) 0 r1 col1 nl1
      go f r' { s1 with col := col', bol := if c == 45 then false else s.bol || nl }
    else
      let (r', col', nl) := skipBlock (r.length + 2) 0 (c :: r) (s.col + 2) false
      go f r' { s with col := col', bol := s.bol || nl }
  | f + 1, [47, 45], s => s.ok
  | f + 1, 124 :: r, s =>
    let n := (r.takeWhile (· == 124)).length + 1
    let s1 := start s false false
    let s2 := if n == 1 then bar s1 else s1
    go f (r.drop (n - 1)) { s2 with col := s.col + n }
  | f + 1, 40 :: r, s => let s1 := start s false false; go f r { s1 with col := s.col + 1, depth := s.depth + 1 }
  | f + 1, 41 :: r, s =>
    let s1 := start s false false
    go f r { s1 with col := s.col + 1, depth := s.depth - 1, ms := s1.ms.filter fun m => m.1 < s.depth }
  | f + 1, 64 :: r, s => let s1 := start s true false; go f r { s1 with col := s.col + 1 }
  | f + 1, c :: r, s =>
    if isWordC c then
      let (w, r') := word (c :: r)
      let s1 := start s (headerW w) (scopeW w)
      let s2 := if w == "match".toUTF8.toList then { s1 with ms := (s.depth, none) :: s1.ms } else s1
      go f r' { s2 with col := s.col + w.length }
    else let s1 := start s false false; go f r { s1 with col := s.col + cw c }

/-- **the layout check** of a source text -/
def layOk (x : List UInt8) : Bool := go (x.length + 1) x ⟨0, true, none, 0, [], true⟩

end LaySpec
