-- SPDX-License-Identifier: GPL-2.0-only
import Tools
import Hex
import Sha256
import Du
/-! # The specification: what must be on the screen after any keys, for any disk
Read top to bottom: keys -> a command -> its output -> lines -> cells -> pixels. Definitions only, no theorem.
Not in this file: what the tools do. `hex`, `sha256sum`, `cmp`, `du` are in Hex.lean, Sha256.lean, Cmp.lean, Du.lean; the others are `Tool.cat.spec`, .. in nano's `Testing/programs/cli/proofs/cat.lean`, .., 6 to 20 lines each, with the theorems that the programs do that. -/

abbrev Text := List UInt8
/-- the character of a pressed key: 13 is Enter, 8 is Backspace, 6 and 2 are Ctrl-F and Ctrl-B -/
abbrev Event := UInt8
/-- the bytes of the file with this path, or none: not there, damaged, or too slow to read -/
abbrev Disk := Text → Option Text
def txt (s : String) : Text := s.toList.map Char.toUInt8

/-- What is on the screen, line by line. -/
inductive Line where
  | typing (t : Text)                -- the line that is being typed
  | typed (t : Text)                 -- a line that was ended with Enter
  | output (t : Text) (ended : Bool) -- a line that came from a tool; ended: with a newline
  | message (t : Text)               -- the screen program itself says something
  | more (lines bytes : Nat)         -- so much of the output is behind this page
  | before (lines bytes : Nat)       -- so much of it is before this page

/-- The screen: `cols` cells for text in a row, `rows` rows, cells of `w` x `h` pixels; the font: how much of a pixel its letter covers, 0 to 255. -/
structure Screen where
  (cols rows w h : Nat)
  font : UInt8 → Nat → Nat → Nat
/-- How much of a display with `wide` x `high` pixels is used: two more columns are for the bar, and there are no more rows than have room in 60000 bytes, two for each cell. The rest of it stays black. -/
def Screen.colsOf (wide w : Nat) : Nat := min (wide / w - 2) 253
def Screen.rowsOf (wide high w h : Nat) : Nat := min (min (high / h) 255) (30000 / (colsOf wide w + 2))

/-! ## Typing -/
/-- One key: Backspace takes the last character away, a visible character or a space is added, up to 200; every other key does nothing. -/
def edit (l : Text) (k : Event) : Text :=
  if k = 8 then l.dropLast else if 32 ≤ k ∧ k < 127 ∧ l.length < 200 then l ++ [k] else l

/-! ## Reading a command: `TOOL WORDS < FILE | TOOL WORDS | ..`; between two `'` everything stands for itself -/
inductive Token where
  | word (t : Text)
  | less      -- <
  | pipe      -- |
deriving DecidableEq
/-- `q`: inside quotes; `w`: the word so far, none between words. No result: a quote is open at the end. -/
def tokens (q : Bool) (w : Option Text) : Text → Option (List Token)
  | [] => if q then none else some (w.toList.map .word)
  | b :: t =>
    if b = '\''.toUInt8 then tokens (!q) (some (w.getD [])) t
    else if q then tokens q (some (w.getD [] ++ [b])) t
    else if b = ' '.toUInt8 then (tokens q none t).map (w.toList.map .word ++ ·)
    else if b = '<'.toUInt8 then (tokens q none t).map (w.toList.map .word ++ .less :: ·)
    else if b = '|'.toUInt8 then (tokens q none t).map (w.toList.map .word ++ .pipe :: ·)
    else tokens q (some (w.getD [] ++ [b])) t
structure Command where
  tool : Text
  args : List Text
  file : Option Text  -- behind `<`
/-- one command: a tool, its words, at most one `< FILE` anywhere behind the tool; only the first command of a line may have one -/
def command : List Token → Option Command
  | .word t :: l => go l ⟨t, [], none⟩
  | _ => none
where go : List Token → Command → Option Command
  | [], c => some c
  | .word a :: l, c => go l { c with args := c.args ++ [a] }
  | .less :: .word f :: l, c => if c.file.isNone then go l { c with file := some f } else none
  | _, _ => none
/-- The commands of a line; none: it cannot be read. An empty line has no commands. -/
def parse (l : Text) : Option (List Command) :=
  (tokens false none l).bind fun t => if t = [] then some [] else
    ((t.splitOnP (· == .pipe)).mapM command).filter fun cs => cs.tail.all (·.file.isNone)

/-! ## Running it -/
/-- What a tool is given: its words, files, and a text; and what it answers: a status and its output. -/
abbrev Tool := List Text → List Text → Text → UInt8 × Text
/-- What can be typed, how, and what it is for. Without a tool: `ls` and `find`, see `Lists`. `h` is what `help` shows: this list. -/
def table (h : Text) : List (Text × Text × Option Tool) := [
  (txt "asa", txt " FILE: as a printer would, which reads the first character of each line as a command", some Tool.asa.spec),
  (txt "basename", txt " PATH: its last name; a second word is taken off its end", some Tool.basename.spec),
  (txt "cal", txt " 12 2026: a month", some Tool.cal.spec),
  (txt "cat", txt " FILE ..: the files, one after the other", some Tool.cat.spec),
  (txt "cksum", txt " FILE: the checksum of POSIX and the number of bytes", some Tool.cksum.spec),
  (txt "cmp", txt " FILE FILE: the first place where two files differ", some Cmp.spec),
  (txt "cut", txt " -f 2 FILE: the second field of each line; -d C between them is C, -b 1-9 bytes", some Tool.cut.spec),
  (txt "dd", txt " bs=16 skip=2 count=1 FILE: blocks of 16 bytes, from the third on, one", some Tool.dd.spec),
  (txt "dirname", txt " PATH: the path without its last name", some Tool.dirname.spec),
  (txt "du", txt " DIR ..: how many bytes are in the files below", some Du.spec),
  (txt "echo", txt " WORD ..: the words", some fun args _ _ => (0, Tool.echo.join args ++ [10])),
  (txt "expand", txt " FILE: spaces for tabs; -t 4 up to every fourth column", some Tool.expand.spec),
  (txt "expr", txt " A + B: a number; - '*' / %, = != '<' compare", some Tool.expr.spec),
  (txt "false", txt ": status 1", some Tool.false.spec),
  (txt "find", txt " DIR ..: all that is below", none),
  (txt "fold", txt " FILE: lines cut at column 80; -w 40, -s behind a space", some Tool.fold.spec),
  (txt "grep", txt " WORD FILE: the lines with WORD; -v without it, -i also aBc, -n numbers", some Tool.grep.spec),
  (txt "head", txt " FILE: the first 10 lines; -n 5 lines, -c 5 bytes", some Tool.head.spec),
  (txt "help", txt ": this list", some fun args _ _ => if args = [] then (0, h) else (1, [])),
  (txt "hex", txt " FILE: every byte as a number", some Hex.spec),
  (txt "iconv", txt " -f LATIN1 -t UTF-8 FILE: only these two", some Tool.iconv.spec),
  (txt "ls", txt " DIR ..: the files and directories there", none),
  (txt "nl", txt " FILE: with a number before each line; -b a also before empty ones", some Tool.nl.spec),
  (txt "od", txt " FILE: 16 bytes to a line as numbers; -t x1, -c as letters", some Tool.od.spec),
  (txt "sha256sum", txt " FILE: the hash SHA-256", some Fips.spec),
  (txt "sort", txt " FILE: the lines in order; -r backwards, -u each only once", some Tool.sort.spec),
  (txt "strings", txt " FILE: the pieces of 4 or more letters; -n 9 or more", some Tool.strings.spec),
  (txt "tail", txt " FILE: the last 10 lines; -n 5 lines, -n +5 from line 5 on, -c 5 bytes", some Tool.tail.spec),
  (txt "test", txt " A = B: status 0 if it is so, 1 if not; -lt -gt -eq for numbers", some Tool.test.spec),
  (txt "true", txt ": status 0", some Tool.true.spec),
  (txt "unexpand", txt " FILE: tabs for spaces at the beginning of a line; -a everywhere", some Tool.unexpand.spec),
  (txt "uniq", txt " FILE: equal lines in a row only once; -c how many", some Tool.uniq.spec),
  (txt "uuencode", txt " NAME FILE: a file as text; -m base64", some Tool.uuencode.spec),
  (txt "wc", txt " FILE: how many lines, words, bytes; -l -w -c only one of them", some Tool.wc.spec)]
def helpText : Text := (table []).flatMap (fun (n, s, _) => n ++ s ++ [10]) ++
  txt "TOOL .. | TOOL ..: what the first one gives is the input of the second one\nTOOL .. < FILE: the file is the input\n'A B': one word\nCtrl-F, Ctrl-B: the next page of a long output, the one before\n"
def tools : List (Text × Tool) := (table helpText).filterMap fun (n, _, t) => t.map (n, ·)
def sayUsage : Text := txt "write: TOOL WORDS [< FILE] [| TOOL WORDS ..]"
def sayTools : Text := txt ": no such tool; help lists them"
def sayFile : Text := txt ": not there, there twice, damaged or slow; several disks: 1:/PATH"
def sayInput : Text := txt ": needs < FILE, or a | before it"
def sayBig : Text := txt ": more than 900000 bytes, or for sort 100000 lines"
def limit : Nat := 900000
/-- An output is not too long; and `sort` got no more than 100000 lines: it cannot hold many more. -/
abbrev fits (tool : Text) (inp : Option Text) (out : Text) : Prop := out.length ≤ limit ∧ ¬(tool = txt "sort" ∧ 100000 < (inp.getD []).count 10)
def read (D : Disk) (room : Nat) (path : Text) : Except Text Text := match D path with
  | none => .error (path ++ sayFile)
  | some f => if f.length ≤ room then .ok f else .error (path ++ sayBig)
/-- the files of `cat` or `cmp`; each takes 4 bytes more than its length -/
def files (D : Disk) (room : Nat) : List Text → Except Text (List Text)
  | [] => .ok []
  | a :: l => do let f ← read D room a; .ok (f :: (← files D (room - (f.length + 4)) l))
abbrev OfFiles (tool : Text) : Prop := tool = txt "cat" ∨ tool = txt "cmp"
/-- One command; `before`: the output in front of the `|`. The words of `cat` and `cmp` are files, without one it takes the input; `echo` takes only its words. -/
def run1 (D : Disk) (before : Option Text) (c : Command) : Except Text (UInt8 × Text) := do
  let some tool := tools.lookup c.tool | .error (c.tool ++ sayTools)
  let inp ← match c.file with | some f => (read D limit f).map some | none => .ok before
  let need : Except Text Text := match inp with | some i => .ok i | none => .error (c.tool ++ sayInput)
  let (s, out) ←
    if OfFiles c.tool then (if c.args = [] then need.map ([·]) else files D limit c.args).map (tool [] · [])
    else if c.tool = txt "echo" then .ok (tool c.args [] [])
    else need.map (tool c.args [])
  if fits c.tool inp out then .ok (s, out) else .error (c.tool ++ sayBig)
/-- Two names that are no tools: `ls DIR ..` stands for `cat DIR/ ..`, `find DIR ..` for `cat DIR// ..`; without a word, for `cat /` and `cat //`. What the disk has at a path that ends in `/` is the directory as text; in `//`, all that is below it. -/
abbrev Lists (tool : Text) : Prop := tool = txt "ls" ∨ tool = txt "find"
def listed (c : Command) : Command :=
  { c with tool := txt "cat", args := (if c.args = [] then [[]] else c.args).map fun a => (if a.getLast? = some 47 then a else a ++ [47]) ++ (if c.tool = txt "find" then [47] else []) }
/-- What a command means. `first`: there is no `|` before it. Then a tool that needs an input, and has no `<`, takes its last word as the file: `grep rent notes.txt`. -/
def meant (first : Bool) (c : Command) : Command :=
  if Lists c.tool then listed c
  else if first ∧ c.file = none ∧ ¬ OfFiles c.tool ∧ c.tool ≠ txt "echo" ∧ c.args ≠ [] then { c with args := c.args.dropLast, file := c.args.getLast? }
  else c
/-- The commands one after the other: the last output, and ` TOOL STATUS` for each status that is not 0. -/
def run (D : Disk) (before : Option Text) : List Command → Except Text (Text × Text)
  | [] => .ok (before.getD [], [])
  | c0 :: l => do
    let c := meant before.isNone c0
    let (s, out) ← run1 D before c
    let (last, said) ← run D (some out) l
    .ok (last, (if s = 0 then [] else [32] ++ c.tool ++ [32] ++ digits s.toNat) ++ said)

/-- the tools that look only at their words -/
def alone : List Text := [txt "help", txt "basename", txt "cal", txt "dirname", txt "expr", txt "false", txt "test", txt "true"]
/-- `du DIR ..` stands for `find DIR .. | du` if it comes first and has no input; and a tool that looks only at its words gets one that says nothing: `cal 12 2026` for `echo | cal 12 2026`. -/
def begin : List Command → List Command
  | [] => []
  | c :: l => if c.file = none ∧ c.tool = txt "du" then { c with tool := txt "find" } :: { c with args := [] } :: l
    else if c.file = none ∧ c.tool ∈ alone then ⟨txt "echo", [], none⟩ :: c :: l else c :: l

/-! ## A line as cells: every byte has a look of its own. `dim` is a colour that only the screen program uses. -/
structure Cell where
  letter : UInt8
  dim : Bool
deriving DecidableEq
def hex (n : Nat) : UInt8 := (txt "0123456789abcdef").getD n 0
/-- A byte that is not a visible character, at cell `p` of its line: a dim `--->` up to the next multiple of 8, `.` for a space at the end of a line, `\r`, `\x1b`. -/
def marks (p : Nat) (b : UInt8) : Text :=
  if b = 9 then List.replicate (7 - p % 8) '-'.toUInt8 ++ txt ">" else if b = 32 then txt "." else if b = 13 then txt "\\r"
  else txt "\\x" ++ [hex (b.toNat / 16), hex (b.toNat % 16)]
/-- The bytes `t` from cell `p` on. -/
def draw (p : Nat) : Text → List Cell
  | [] => []
  | b :: t =>
    let c := if 32 < b ∧ b < 127 ∨ b = 32 ∧ t.any (· ≠ 32) then [⟨b, false⟩] else (marks p b).map (⟨·, true⟩)
    c ++ draw (p + c.length) t
def Line.cells : Line → List Cell
  | .typing t => (draw 0 (t ++ txt "_")).dropLast ++ [⟨'_'.toUInt8, true⟩]  -- the cursor; a space in front of it is none at the end
  | .typed t | .message t | .output t true => draw 0 t
  | .output t false => draw 0 t ++ [⟨'%'.toUInt8, true⟩]  -- no newline at the end
  | .more l b => draw 0 (digits l ++ txt " more lines, " ++ digits b ++ txt " bytes: Ctrl-F")
  | .before l b => draw 0 (digits l ++ txt " lines before, " ++ digits b ++ txt " bytes: Ctrl-B")
/-- The bar at the left edge. -/
inductive Bar where | typed | output | message | more
  | ran | goesOn      -- only in Prompt.lean: a line that says what ran; a typed line behind which the script goes on
deriving DecidableEq
def Line.bar : Line → Bar
  | .typing _ | .typed _ => .typed | .output _ _ => .output | .message _ => .message | .more _ _ | .before _ _ => .more
/-- A row of the screen; `broken`: its line goes on in the next row. -/
structure Row where
  bar : Bar
  cells : List Cell
  broken : Bool
def fold (n : Nat) (bar : Bar) (c : List Cell) : List Row :=
  if _h : 0 < n ∧ n < c.length then ⟨bar, c.take n, true⟩ :: fold n bar (c.drop n) else [⟨bar, c, false⟩]
termination_by c.length
decreasing_by simp; omega
def Line.rows (s : Screen) (l : Line) : List Row := fold s.cols l.bar l.cells

/-! ## The session -/
def outputLines (l : Text) : Text → List Line      -- `l`: the line so far
  | [] => if l = [] then [] else [.output l false]
  | b :: t => if b = 10 then .output l true :: outputLines [] t else outputLines (l ++ [b]) t
def Line.size : Line → Nat | .output t ended => t.length + ended.toNat | _ => 0
/-- The first lines that have room in `n` rows, and how much is left out. -/
def fit (s : Screen) (n : Nat) : List Line → List Line
  | [] => []
  | l :: t => if (l.rows s).length ≤ n then l :: fit s (n - (l.rows s).length) t else [.more (t.length + 1) ((l :: t).map Line.size).sum]
/-- the last line of an answer, if a status was not 0 -/
def status (said : Text) : List Line := if said = [] then [] else [.message (txt "status:" ++ said)]
/-- How many rows an output has for itself: everything fits on the screen below the typed line, with a row for `more` and one for the next command. -/
def room (s : Screen) (l said : Text) : Nat := s.rows - (((.typed l :: status said).flatMap (Line.rows s)).length + 2)
/-- What a typed line is answered with. -/
def answer (s : Screen) (D : Disk) (l : Text) : List Line :=
  match parse l with
  | none => [.message sayUsage]
  | some cs => match run D none (begin cs) with
    | .error e => [.message e]
    | .ok (out, said) => fit s (room s l said) (outputLines [] out) ++ status said

/-! ## The pages of the last output: Ctrl-F, 6, shows the next one, Ctrl-B, 2, the one before; below all that is there -/
/-- how many of the lines `fit` shows -/
def fitting (s : Screen) (n : Nat) : List Line → Nat
  | [] => 0
  | l :: t => if (l.rows s).length ≤ n then fitting s (n - (l.rows s).length) t + 1 else 0
/-- For each page, what is left of the lines where it begins. A line that is higher than a page is counted, not shown: the next page begins behind it. -/
def pages (s : Screen) (n : Nat) (ls : List Line) : List (List Line) :=
  if _h : ls = [] then [] else ls :: pages s n (ls.drop (max 1 (fitting s n ls)))
termination_by ls.length
decreasing_by have := List.length_pos_iff.2 _h; simp; omega
/-- the last output, how many rows a page of it has, and the page that was shown last, from 0 on -/
structure Paper where
  output : Text
  rows : Nat
  page : Nat
/-- The pages of an answer; without an output there are none. -/
def paper (s : Screen) (D : Disk) (l : Text) : Paper := match parse l with
  | none => ⟨[], 0, 0⟩
  | some cs => match run D none (begin cs) with
    | .error _ => ⟨[], 0, 0⟩
    | .ok (out, said) => ⟨out, room s l said, 0⟩
def Paper.pages (s : Screen) (p : Paper) : List (List Line) := _root_.pages s p.rows (outputLines [] p.output)
/-- Page `k` when it is shown with a key: how much is before it, also if that is nothing (its lines would seem to go on from those above); its lines; how much is behind it. -/
def Paper.sheet (s : Screen) (p : Paper) (k : Nat) : List Line :=
  let rest := (p.pages s).getD k []
  let gone := (outputLines [] p.output).take ((outputLines [] p.output).length - rest.length)
  .before gone.length (gone.map Line.size).sum :: fit s p.rows rest

/-- The lines that stay, the line being typed, the last output. -/
def press (s : Screen) (D : Disk) (a : List Line × Text × Paper) (k : Event) : List Line × Text × Paper :=
  let (above, line, p) := a
  if k = 13 then (above ++ .typed line :: answer s D line, [], paper s D line)
  else if k = 6 ∨ k = 2 then
    let next := if k = 6 then p.page + 1 else p.page - 1
    if next ≠ p.page ∧ next < (p.pages s).length then (above ++ p.sheet s next, line, { p with page := next }) else a
  else (above, edit line k, p)
def session (s : Screen) (D : Disk) (ks : List Event) : List Line × Text × Paper := ks.foldl (press s D) ([], [], ⟨[], 0, 0⟩)
/-- All lines on the screen. -/
def shown (s : Screen) (D : Disk) (ks : List Event) : List Line := (session s D ks).1 ++ [.typing (session s D ks).2.1]

/-! ## The picture: a column with the bar, `cols` columns of text, a column with a dim `+` where a line is broken -/
abbrev Colour := Nat × Nat × Nat
def back : Colour := (0, 0, 0)
def plain : Colour := (255, 255, 255)
def dim : Colour := (90, 140, 200)
/-- `a` of 255 parts of `c`, the rest is `back` -/
def mix (c : Colour) (a : Nat) : Colour := let f (x y : Nat) := (x * (255 - a) + y * a) / 255; (f back.1 c.1, f back.2.1 c.2.1, f back.2.2 c.2.2)
/-- Pixel (x, y) of the bar's cell. The bars differ in shape too: broad; thin; broad with fine gaps; broad with large gaps. `ran` is broad and blue, `goesOn` broad and green with fine gaps. -/
def Bar.pixel (x y : Nat) : Bar → Colour
  | .typed => if x < 5 then (0, 220, 0) else back
  | .output => if x < 2 then (150, 150, 150) else back
  | .message => if x < 5 ∧ y % 4 < 2 then (255, 60, 60) else back
  | .more => if x < 5 ∧ y % 12 < 6 then (240, 200, 0) else back
  | .ran => if x < 5 then (80, 150, 255) else back
  | .goesOn => if x < 5 ∧ y % 4 < 2 then (0, 220, 0) else back
/-- Pixel (x, y) of the screen: the last rows of all lines; the last one, at the bottom, is what is being typed. -/
def picture (s : Screen) (ls : List Line) (x y : Nat) : Colour :=
  let all := ls.flatMap (Line.rows s)
  match (List.replicate s.rows none ++ all.map some)[all.length + y / s.h]? with
  | some (some r) =>
    let letter (c : Cell) := mix (if c.dim then dim else plain) (s.font c.letter (x % s.w) (y % s.h))
    if x / s.w = 0 then r.bar.pixel x (y % s.h)
    else if x / s.w = s.cols + 1 ∧ r.broken then letter ⟨'+'.toUInt8, true⟩
    else match r.cells[x / s.w - 1]? with | some c => letter c | none => back
  | _ => back
