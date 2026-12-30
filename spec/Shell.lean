-- SPDX-License-Identifier: GPL-2.0-only
import Session
/-! # DRAFT, used by nothing yet: a small part of the shell for the prompt
What is accepted here means the same as in bash; everything else is refused, with a reason, before anything runs. `SHELL.md` has the reasons and what is still to be decided. Written from the POSIX standard, chapter 2, and tried against bash (`test/shell.py`). -/
namespace Shell
/-! ## The text -/
/-- a piece of a word: here quotes begin, so that `if''` is not `if`; a letter, and whether it stood in quotes; `"$x"`; `"$?"` -/
inductive Piece where | quote | lit (b : UInt8) (quoted : Bool) | var (x : Text) | status
deriving DecidableEq
abbrev Word := List Piece
inductive Tok where | word (w : Word) | semi | line | pipe | and | or | less
deriving DecidableEq
/-- what comes of reading: something; the text is not at its end, a line more is wanted; or it is refused -/
inductive Res (A : Type) where | ok (a : A) | more | no (why : Text)
instance : Monad Res where
  pure := .ok
  bind r f := match r with | .ok a => f a | .more => .more | .no w => .no w
def lower (b : UInt8) : Bool := 97 ≤ b ∧ b ≤ 122
def digit (b : UInt8) : Bool := 48 ≤ b ∧ b ≤ 57
def letter (b : UInt8) : Bool := lower b ∨ digit b ∨ (65 ≤ b ∧ b ≤ 90) ∨ b = 95
/-- small letters only: bash itself uses names in capitals -/
def isName (x : Text) : Bool := x.head?.any lower && x.all fun b => lower b ∨ digit b ∨ b = 95
/-- what may stand outside of quotes, besides blanks and `; | & < ' "` -/
def plain (b : UInt8) : Bool := letter b ∨ b ∈ txt "*?-./:,+=%@^"
inductive Mode where | plain | single | double
def flush : Option Word → List Tok | none => [] | some w => [.word w]
def said (s : String) : Res A := .no (txt s)
/-- `w`: the word so far; `n`: more than the letters that are left -/
def lex : Nat → Mode → Option Word → Text → Res (List Tok)
  | 0, _, _, _ => said "too long"
  | _, .plain, w, [] => .ok (flush w)
  | _, _, _, [] => .more
  | n + 1, .plain, w, b :: t =>
    let op (o : List Tok) (t : Text) : Res (List Tok) := do let r ← lex n .plain none t; .ok (flush w ++ o ++ r)
    let c := Char.ofNat b.toNat
    if b = 32 then op [] t else if b = 10 then op [.line] t else if c = ';' then op [.semi] t
    else if c = '|' then (if t.head? = some b then op [.or] t.tail else op [.pipe] t)
    else if c = '&' then (if t.head? = some b then op [.and] t.tail else said "& is not known here")
    else if c = '<' then (if t.head? = some b then said "<< is not known here" else if w.any fun w => w.all fun p => match p with | .lit b false => digit b | _ => false then said "a number in front of < is not known here" else op [.less] t)
    else if c = '\'' then lex n .single (some (w.getD [] ++ [.quote])) t else if c = '"' then lex n .double (some (w.getD [] ++ [.quote])) t
    else if plain b then lex n .plain (some (w.getD [] ++ [.lit b false])) t
    else if c = '$' then said "$ only inside of \"..\"" else .no (b :: txt " only inside of '..'")
  | n + 1, .single, w, b :: t => if b = 39 then lex n .plain w t else lex n .single (some (w.getD [] ++ [.lit b true])) t
  | n + 1, .double, w, b :: t =>
    let c := Char.ofNat b.toNat
    if c = '"' then lex n .plain w t
    else if c = '\\' ∨ c = '`' ∨ c = '!' then .no (b :: txt " only inside of '..'")
    else if c = '$' then
      if t.head? = some 63 then lex n .double (some (w.getD [] ++ [.status])) t.tail else
      let brace := t.head? = some 123
      let t := if brace then t.tail else t
      let x := t.takeWhile letter
      let t := t.drop x.length
      if ¬ isName x then said "after $ there must be a name in small letters, or ?"
      else if brace ∧ t.head? ≠ some 125 then said "only ${name}"
      else lex n .double (some (w.getD [] ++ [.var x])) (if brace then t.tail else t)
    else lex n .double (some (w.getD [] ++ [.lit b true])) t

/-! ## The syntax tree -/
/-- a tool with its words, and the file after `<` -/
structure Simple where
  words : List Word
  file : Option Word
inductive Cmd where
  | pipe (l : List Simple)            -- a | b | c
  | set (x : Text) (w : Word)         -- x=word
  | then' (a b : Cmd)                 -- a; b
  | and (a b : Cmd)                   -- a && b
  | or (a b : Cmd)                    -- a || b
  | cond (c a b : Cmd)                -- if c; then a; else b; fi
  | each (x : Text) (l : List Word) (a : Cmd)      -- for x in l; do a; done
  | nothing                           -- the `else` that is not there
  | blank                             -- a line without a command
/-- a word that is typed as it is, without quotes: only so are `if`, `for` .. what they are -/
def bare (w : Word) : Option Text := w.mapM fun | .lit b false => some b | _ => none
/-- no `*` or `?` outside of quotes -/
def noStar (w : Word) : Bool := w.all fun | .lit b q => q ∨ (b ≠ 42 ∧ b ≠ 63) | _ => true
def isWord (s : String) (t : List Tok) : Bool := match t with | .word w :: _ => bare w = some (txt s) | _ => false
def closers : List String := ["then", "elif", "else", "fi", "do", "done"]
def unknown : List String := ["while", "until", "case", "select", "function", "time", "coproc", "in"]
def lines (t : List Tok) : List Tok := t.dropWhile (· = .line)
def simple : Simple → List Tok → Res (Simple × List Tok)
  | c, .word w :: t => simple { c with words := c.words ++ [w] } t
  | c, .less :: .word w :: t => if c.file.isSome ∨ ¬ noStar w then said "one file after <, without * and ?" else simple { c with file := some w } t
  | _, .less :: _ => said "a file is wanted after <"
  | c, t => if c.words = [] then said "a tool is wanted" else .ok (c, t)
/-- `x=word`: the name, and the word -/
def assigns (w : Word) : Option (Text × Word) :=
  let x := (w.takeWhile fun p => match p with | .lit b false => letter b | _ => false).filterMap fun | .lit b _ => some b | _ => none
  if x ≠ [] ∧ w[x.length]? = some (.lit 61 false) then some (x, w.drop (x.length + 1)) else none
def want (s : String) (t : List Tok) : Res (List Tok) := if t = [] then .more else if isWord s t then .ok t.tail else .no (txt s ++ txt " is wanted")
mutual
def pipeline : Nat → List Tok → Res (List Simple × List Tok)
  | 0, _ => said "too long"
  | n + 1, t => do
    let (c, t) ← simple ⟨[], none⟩ t
    if t.head? = some .pipe then
      if lines t.tail = [] then .more
      let (l, t) ← pipeline n (lines t.tail)
      .ok (c :: l, t)
    else .ok ([c], t)
def command : Nat → List Tok → Res (Cmd × List Tok)
  | 0, _ => said "too long"
  | _, [] => .more
  | n + 1, t =>
    if isWord "if" t then branch n t.tail
    else if isWord "for" t then match t.tail with
      | .word x :: t => do
        let some x := bare x | said "a name is wanted after for"
        if ¬ isName x then said "a name in small letters is wanted after for"
        let t ← want "in" t
        let ws := t.takeWhile fun | .word _ => true | _ => false
        let t := t.drop ws.length
        if t = [] then .more
        if t.head? ≠ some .semi ∧ t.head? ≠ some .line then said "; is wanted before do"
        let t ← want "do" (lines t.tail)
        let (a, t) ← list n t
        let t ← want "done" t
        .ok (.each x (ws.filterMap fun | .word w => some w | _ => none) a, t)
      | [] => .more
      | _ => said "a name is wanted after for"
    else if closers.any (isWord · t) then said "then, else, fi, do or done without its beginning"
    else if unknown.any (isWord · t) then said "this word of the shell is not known here"
    else match t with
      | .word w :: r => match assigns w with
        | some (x, v) => if ¬ isName x then said "a name in small letters is wanted before =" else match r with
          | .word _ :: _ | .less :: _ | .pipe :: _ => said "x=.. stands alone"
          | _ => .ok (.set x v, r)
        | none => do let (l, t) ← pipeline n t; .ok (.pipe l, t)
      | _ => do let (l, t) ← pipeline n t; .ok (.pipe l, t)
/-- behind `if` or `elif`, up to `fi` -/
def branch : Nat → List Tok → Res (Cmd × List Tok)
  | 0, _ => said "too long"
  | n + 1, t => do
    let (c, t) ← list n t
    let t ← want "then" t
    let (a, t) ← list n t
    if isWord "elif" t then let (b, t) ← branch n t.tail; .ok (.cond c a b, t)
    else if isWord "else" t then let (b, t) ← list n t.tail; let t ← want "fi" t; .ok (.cond c a b, t)
    else let t ← want "fi" t; .ok (.cond c a .nothing, t)
/-- `&&` and `||`, from the left, both alike -/
def chain : Nat → Cmd → List Tok → Res (Cmd × List Tok)
  | 0, _, _ => said "too long"
  | n + 1, a, .and :: t => do let (b, t) ← command n (lines t); chain n (.and a b) t
  | n + 1, a, .or :: t => do let (b, t) ← command n (lines t); chain n (.or a b) t
  | _, a, t => .ok (a, t)
/-- commands with `;` or a new line between them, up to the end or a word like `fi` -/
def list : Nat → List Tok → Res (Cmd × List Tok)
  | 0, _ => said "too long"
  | n + 1, t => do
    let (a, t) ← command n (lines t)
    let (a, t) ← chain n a t
    let stop (t : List Tok) : Bool := t = [] ∨ closers.any (isWord · t)
    if stop t then .ok (a, t)
    else if t.head? = some .semi ∨ t.head? = some .line then
      let t := lines t.tail
      if stop t then .ok (a, t) else do let (b, t) ← list n t; .ok (.then' a b, t)
    else said "; is wanted between two commands"
end
/-- the tools that are named, and the names that are read and set -/
def Cmd.tools : Cmd → List Word
  | .pipe l => l.filterMap (·.words.head?)
  | .then' a b | .and a b | .or a b => a.tools ++ b.tools
  | .cond c a b => c.tools ++ a.tools ++ b.tools
  | .each _ _ a => a.tools
  | _ => []
def reads (w : Word) : List Text := w.filterMap fun | .var x => some x | _ => none
def Cmd.reads : Cmd → List Text
  | .blank => []
  | .pipe l => l.flatMap fun c => (c.words ++ c.file.toList).flatMap Shell.reads
  | .set _ w => Shell.reads w
  | .then' a b | .and a b | .or a b => a.reads ++ b.reads
  | .cond c a b => c.reads ++ a.reads ++ b.reads
  | .each _ l a => l.flatMap Shell.reads ++ a.reads
  | .nothing => []
def Cmd.sets : Cmd → List Text
  | .set x _ => [x]
  | .then' a b | .and a b | .or a b => a.sets ++ b.sets
  | .cond c a b => c.sets ++ a.sets ++ b.sets
  | .each x _ a => x :: a.sets
  | _ => []
/-- behind a `*` or `?` there is no `/` and no variable, in which one could be -/
def Cmd.starOk : Cmd → Bool
  | .pipe l => l.all fun c => c.words.all ok
  | .then' a b | .and a b | .or a b => a.starOk && b.starOk
  | .cond c a b => c.starOk && a.starOk && b.starOk
  | .each _ l a => l.all ok && a.starOk
  | _ => true
where ok (w : Word) : Bool := (w.dropWhile fun p => noStar [p]).all fun | .lit b _ => b ≠ 47 | .quote => true | _ => false
/-- So deep may commands stand in each other, or behind each other; then the text is too long. -/
def deep : Nat := 4000
/-- **What the lines typed so far mean**, each ended by a newline. `tools`: the names that there are; `old`: the variables that are set already -/
def read (tools old : List Text) (l : Text) : Res Cmd := do
  let t ← lex (l.length + 1) .plain none l
  if lines t = [] then return .blank
  let (c, r) ← list deep t
  if r ≠ [] then said "then, else, fi, do or done without its beginning"
  let named (w : Word) : Bool := tools.any fun n => w.filterMap (fun | .quote => none | .lit b _ => some (some b) | _ => some none) = n.map some
  if ¬ c.tools.all named then said "no such tool; help lists them"
  if ¬ c.reads.all fun x => x ∈ old ++ c.sets then said "a name that nothing sets"
  if ¬ c.starOk then said "no / and no variable behind * or ?"
  .ok c

/-! ## The meaning -/
/-- what is outside: what a tool gives for its words, the first one its name, and its input; the files; the names in a directory, which is `[]` or ends in `/` -/
structure World where
  tool : List Text → Option Text → UInt8 × Text
  file : Text → Option Text
  names : Text → List Text
/-- a pipeline that ran: for each tool its words, as they were in the end; the status and the output of the last one -/
structure Ran where
  words : List (List Text)
  status : UInt8
  output : Text
structure State where
  vars : List (Text × Text)
  status : UInt8
  ran : List Ran
def value (s : State) (w : Word) : List (UInt8 × Bool) := w.flatMap fun
  | .quote => []
  | .lit b q => [(b, q)]
  | .var x => ((s.vars.lookup x).getD []).map (·, true)
  | .status => (digits s.status.toNat).map (·, true)
def flat (s : State) (w : Word) : Text := (value s w).map (·.1)
/-- does the pattern fit? `*` is any bytes, `?` is one -/
def fits : List (UInt8 × Bool) → Text → Bool
  | [], t => t = []
  | (42, false) :: p, t => (List.range (t.length + 1)).any fun k => fits p (t.drop k)
  | (63, false) :: p, t => match t with | [] => false | _ :: t => fits p t
  | (a, _) :: p, t => match t with | [] => false | b :: t => a = b ∧ fits p t
def before : Text → Text → Bool | [], _ => true | _, [] => false | a :: s, b :: t => a < b ∨ (a = b ∧ before s t)
/-- One word becomes the names that fit, in the order of their bytes; if there are none, it stays as it is. A name that begins with a dot is only found by a dot. -/
def expand (W : World) (s : State) (w : Word) : List Text :=
  if noStar w then [flat s w] else
  let v := value s w
  let p := (v.reverse.takeWhile (·.1 ≠ 47)).reverse
  let dir := (v.map (·.1)).take (v.length - p.length)
  let found := (W.names dir).filter fun n => fits p n ∧ (n.head? = some 46 → (p.head?.map (·.1)) = some 46)
  if found = [] then [flat s w] else (found.mergeSort before).map (dir ++ ·)
/-- the tools of a pipeline, one after the other; a file that is not there: status 1, and the tool does not run -/
def pipe (W : World) (s : State) (inp : Option Text) : List Simple → List (List Text) × UInt8 × Text
  | [] => ([], 0, inp.getD [])
  | c :: l =>
    let ws := c.words.flatMap (expand W s)
    let (st, out) := match c.file with
      | none => W.tool ws inp
      | some f => match W.file (flat s f) with | some i => W.tool ws (some i) | none => (1, [])
    if l.isEmpty then ([ws], st, out) else
    let (r, st, out) := pipe W s (some out) l
    (ws :: r, st, out)
/-- **What a command does.** It always ends: there is no `while`. -/
def run (W : World) : Cmd → State → State
  | .pipe l, s => let (ws, st, out) := pipe W s none l; { s with status := st, ran := s.ran ++ [⟨ws, st, out⟩] }
  | .set x w, s => { s with vars := (x, flat s w) :: s.vars, status := 0 }
  | .then' a b, s => run W b (run W a s)
  | .and a b, s => let s := run W a s; if s.status = 0 then run W b s else s
  | .or a b, s => let s := run W a s; if s.status = 0 then s else run W b s
  | .cond c a b, s => let s := run W c s; if s.status = 0 then run W a s else run W b s
  | .each x l a, s => let ws := l.flatMap (expand W s)
    if ws = [] then { s with status := 0 } else ws.foldl (fun s w => run W a { s with vars := (x, w) :: s.vars }) s
  | .nothing, s => { s with status := 0 }
  | .blank, s => s      -- also the status stays
/-- What the lines typed so far do to a session; `none`: a line more is wanted. after a line that is refused the status is 2, as in bash after a line that it cannot read -/
def step (W : World) (tools : List Text) (s : State) (l : Text) : Option State := match read tools (s.vars.map (·.1)) l with
  | .ok c => some (run W c s)
  | .no _ => some { s with status := 2 }
  | .more => none
end Shell
