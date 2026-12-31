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
/-- what a tool gives: what `$?` is then, its output, a message, and how much work it was to read its files -/
structure Gave where
  status : UInt8
  output : Text
  said : Text := []
  work : Nat := 0
/-- what is outside: what a tool gives for its words, the first one its name, and its input; the files, or what is said behind the name of one that cannot be had; the names in a directory, which is `[]` or ends in `/`, and how much work it was to read it, or that it is too large; and which letters are one and the same in a name -/
structure World where
  tool : List Text → Option Text → Gave
  file : Text → Except Text Text
  names : Text → Option (List Text × Nat)
  same : UInt8 → UInt8
  /-- was a disk taken out, or changed, while pipeline number `k` ran, counted from the start, and one of its files or directories had to be read from it? Then the name of that one, and the work so far -/
  gone : Nat → Option (Text × Nat) := fun _ => none
/-- a pipeline that ran: for each tool its words, as they were in the end, and the file after `<`; the status and the output of the last one; the messages of all -/
structure Ran where
  tools : List (List Text × Option Text)
  status : UInt8
  output : Text
  said : Text
/-- `tools`, `work`: how many tools the script ran so far, and how much work that was; `held`: the words of the `for`s that are not at their end; `long`: the length of the script. `stopped`: why the last script did not get to its end, if it did not -/
structure State where
  vars : List (Text × Text)
  status : UInt8
  ran : List Ran
  tools : Nat := 0
  work : Nat := 0
  held : Nat := 0
  long : Nat := 0
  stopped : Option Text := none
/-! ### The limits: all that the shell has, one number each; drafts, for the owner -/
/-- so many tools for one script -/
def mostTools : Nat := 1000
/-- so many bytes, each: a script; the words of one pipeline, or of one `for`, with the names that a `*` finds; the words of all `for`s that are not at their end; all variables with their names -/
def room : Nat := 60000
/-- So much work for one script. It is counted in bytes, and does not depend on the machine: a tool counts `look`, its input and its output; a file or a directory that is read counts `look` and each of its bytes 8, because the firmware is slow; the words of a pipeline or of a `for` count their length; `x=word` counts `small` and all variables, and so does each round of a `for`, which also counts the script and the words that are held: so many bytes the program looks at then. Measured in QEMU without KVM this is 11 to 39 seconds (SHELL.md). -/
def mostWork : Nat := 2 ^ 26
def look : Nat := 65536
def small : Nat := 1000
/-- so many bytes may a file have, and what a tool gives; else a message, status 2 -/
def mostBytes : Nat := 900000
/-- so many words may one run of a tool have -/
def mostWords : Nat := 250
/-- `printf` may have so many bytes of words: it writes its text again for each -/
def mostPrintf : Nat := 1000
def reading (t : Text) : Nat := look + 8 * t.length
def size (l : List Text) : Nat := (l.map (·.length + 1)).sum
def sizeVars (l : List (Text × Text)) : Nat := size (l.map (·.1)) + size (l.map (·.2))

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
/-- a word up to its last `/`, and the pattern behind it -/
def cut (s : State) (w : Word) : Text × List (UInt8 × Bool) :=
  let v := value s w
  let p := (v.reverse.takeWhile (·.1 ≠ 47)).reverse
  ((v.map (·.1)).take (v.length - p.length), p)
/-- The names that a word with `*` or `?` finds among these, in the order of their bytes. A name that begins with a dot is only found by a dot. -/
def found (W : World) (s : State) (w : Word) (names : List Text) : List Text :=
  let (dir, p) := cut s w
  let found := names.filter fun n => fits (p.map fun (b, q) => (W.same b, q)) (n.map W.same) ∧ (n.head? = some 46 → (p.head?.map (·.1)) = some 46)
  (found.mergeSort before).map (dir ++ ·)
/-- the end of a command: it went through; or the script stops, for this reason, and all that it did before stays -/
abbrev End := Except (Text × State) State
def pay (s : State) (n : Nat) : End := if mostWork < s.work + n then .error (txt "too much work for one script", s) else .ok { s with work := s.work + n }
def many : Text := txt "too many words"
/-- One word becomes the names that it finds; if there are none, it stays as it is. `n`: so long are the words before it. Or why the script stops here: a name on a disk must not become an option of a tool. -/
def expand (W : World) (s : State) (n : Nat) (w : Word) : Except (Text × State) (List Text × State) :=
  let t := flat s w
  if room < n + t.length + 1 then .error (many, s) else if noStar w then .ok ([t], s) else
  match W.names (cut s w).1 with
  | none => .error (txt "a directory is too large for * and ?", s)
  | some (names, k) => do
    let s ← pay s k
    let l := found W s w names
    if l = [] then .ok ([t], s)
    else if l.any (·.head? = some 45) then .error (txt "a name that begins with - was found; write /* for *", s)
    else if room < n + size l then .error (many, s) else .ok (l, s)
/-- **The words of a tool, or of a `for`** -/
def words (W : World) (s : State) (n : Nat) : List Word → Except (Text × State) (List Text × State)
  | [] => .ok ([], s)
  | w :: l => do let (a, s) ← expand W s n w; let (b, s) ← words W s (n + size a) l; .ok (a ++ b, s)
/-- so long is the row in which a program keeps the words of a pipeline: one byte more for each word, each tool, each file -/
def sizeAll (l : List (List Text × Option Text)) : Nat := (l.map fun (ws, f) => 1 + size ws + (f.map (·.length + 2)).getD 0).sum
/-- the words of a whole pipeline, before its first tool runs -/
def allWords (W : World) (s : State) (n : Nat) : List Simple → Except (Text × State) (List (List Text × Option Text) × State)
  | [] => .ok ([], s)
  | c :: l => do
    if room < n + 1 then throw (many, s)
    let (ws, s) ← words W s (n + 1) c.words
    let n := n + 1 + size ws
    let f := c.file.map (flat s)
    if f.any fun f => room < n + f.length + 2 then throw (many, s)
    let (r, s) ← allWords W s (n + (f.map (·.length + 2)).getD 0) l
    .ok ((ws, f) :: r, s)
/-- The tools of a pipeline, one after the other: the status and the output of the last one, all messages, and how much work it was. A file that is not there: status 1, and the tool does not run. -/
def pipe (W : World) : Option Text → List (List Text × Option Text) → Gave
  | inp, [] => ⟨0, inp.getD [], [], 0⟩
  | inp, (ws, f) :: l =>
    let (g, i) := match f with      -- and what the file counts. What comes through `|` counts, too, if there is one
      | none => (W.tool ws inp, 0)
      | some f => match W.file f with
        | .ok i => (W.tool ws (some i), reading i + i.length)
        | .error why => (⟨1, [], f ++ why ++ [10], 0⟩, look)
    let k := look + (inp.getD []).length + i + g.work + g.output.length
    if l.isEmpty then { g with work := k } else let r := pipe W (some g.output) l; ⟨r.status, r.output, g.said ++ r.said, k + r.work⟩
def takenOut : Text := txt ": this disk was taken out or changed; restart to read it"
/-- **What pipeline number `k` gives.** If a disk went away under it, then nothing but this message, so that no output is made of two disks, or of a part of one -/
def result (W : World) (k : Nat) (l : List (List Text × Option Text)) : Gave := match W.gone k with
  | some (n, work) => ⟨2, [], n ++ takenOut ++ [10], work⟩
  | none => pipe W none l
/-- `more`: what it counts besides the variables -/
def set (s : State) (x w : Text) (more : Nat) : End :=
  let vars := (x, w) :: s.vars.filter (·.1 ≠ x)
  if room < sizeVars vars then .error (txt "too much in the variables", s) else do let s ← pay s (small + sizeVars vars + more); .ok { s with vars := vars }
/-- **What a command does.** It always ends: there is no `while`. -/
def run (W : World) : Cmd → State → End
  | .pipe l, s => if mostTools < s.tools + l.length then .error (txt "more than 1000 tools for one script", s) else do
    let (l, s) ← allWords W s 0 l
    let s ← pay s (sizeAll l)
    let g := result W s.ran.length l
    let s ← pay s g.work
    .ok { s with status := g.status, ran := s.ran ++ [⟨l, g.status, g.output, g.said⟩], tools := s.tools + l.length }
  | .set x w, s => do let s ← set s x (flat s w) 0; .ok { s with status := 0 }
  | .then' a b, s => do let s ← run W a s; run W b s
  | .and a b, s => do let s ← run W a s; if s.status = 0 then run W b s else .ok s
  | .or a b, s => do let s ← run W a s; if s.status = 0 then .ok s else run W b s
  | .cond c a b, s => do let s ← run W c s; if s.status = 0 then run W a s else run W b s
  | .each x l a, s => do
    let (ws, s) ← words W s 0 l
    let s ← pay s (small + size ws)
    if ws = [] then .ok { s with status := 0 } else
    let held := s.held + size ws + 9      -- 9 for the numbers that the program keeps with them
    if room < held then .error (many, s) else do
    let r ← ws.foldlM (fun s w => do let s ← set s x w (s.long + s.held); run W a s) { s with held := held }
    .ok { r with held := s.held }
  | .nothing, s => .ok { s with status := 0 }
  | .blank, s => .ok s      -- also the status stays
/-- What the lines typed so far do to a session; `none`: a line more is wanted. After a line that is refused, and after a script that was stopped, the status is 2, as in bash after a line that it cannot read. -/
def step (W : World) (tools : List Text) (s : State) (l : Text) : Option State :=
  let s := { s with tools := 0, work := 0, held := 0, long := l.length, stopped := none }
  if room < l.length then some { s with status := 2, stopped := some (txt "too long") } else
  match read tools (s.vars.map (·.1)) l with
  | .ok c => match run W c s with
    | .ok s => some s
    | .error (why, s) => some { s with status := 2, stopped := some why }
  | .no why => some { s with status := 2, stopped := some why }
  | .more => none
end Shell
