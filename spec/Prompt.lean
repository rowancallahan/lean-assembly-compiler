-- SPDX-License-Identifier: GPL-2.0-only
import Operands
/-! # DRAFT: what is on the screen when the prompt is the shell
It takes the place of the middle of `Session.lean`: reading a command, running it, the session. What a line looks like, the pages and the picture stay as they are there. -/
namespace Prompt
open Shell (State Gave World Ran)
/-! ## A tool on the disk -/
/-- `printf` may have so many bytes of words: it writes its text again for each -/
def printfRoom : Nat := 1000
def file (D : Disk) (p : Text) : Except Text Text := match D p with
  | none => .error sayFile
  | some t => if t.length ≤ Operands.limit then .ok t else .error Operands.sayBig
/-- The name in a line of `ls`, `1234 NAME.TXT` or `dir NAME/`, perhaps with ` long '..'` behind it: the second word. None in a line that says something else, nor for `.` and `..`. -/
def nameOf (l : Text) : Option Text :=
  let a := l.takeWhile (· ≠ 32)
  let r := (l.drop a.length).tail
  let n := r.takeWhile (· ≠ 32)
  let rest := r.drop n.length
  let n := if a = txt "dir" then n.dropLast else n
  if (a = txt "dir" ∨ (a ≠ [] ∧ a.all Shell.digit)) ∧ (rest = [] ∨ txt " long " <+: rest) ∧ n ≠ [] ∧ n ≠ txt "\\x2e" ∧ n ≠ txt "\\x2e\\x2e" then some n else none
/-- the names in a directory, for `*`: the short ones, as `ls` shows them -/
def namesIn (t : Text) : List Text := (t.splitOn 10).filterMap nameOf
def names (D : Disk) (dir : Text) : Option (List Text × Nat) := match D (if dir = [] then [47] else dir) with
  | none => some ([], Shell.look)
  | some t => if t.length ≤ Operands.limit then some (namesIn t, Shell.reading t) else none
/-- `ls` and `find`: the text that the disk has at the directory with `/`, or with `//`; without a word, at the first one -/
def lists (D : Disk) (more : Text) (args : List Text) : Gave :=
  let got := (if args = [] then [[]] else args).map fun a => (a, file D ((if a.getLast? = some 47 then a else a ++ [47]) ++ more))
  let there := got.filterMap fun (_, r) => match r with | .ok t => some t | .error _ => none
  let missing := got.filterMap fun (a, r) => match r with | .ok _ => none | .error why => some (a ++ why ++ [10])
  ⟨if missing = [] then 0 else 2, there.flatten, missing.flatten, (there.map Shell.reading).sum + missing.length * Shell.look⟩
/-- the tools that read what comes through `|` or `<`, but take no file -/
def onlyInput : List Text := [txt "dd", txt "tr", txt "tsort"]
def all (help : Text) : List (Text × Tool) := Operands.more ++ (table help).filterMap fun (n, _, t) => t.map (n, ·)
/-- **A tool with its words.** `ws`: first its name; `inp`: what comes through `|` or `<` -/
def tool (D : Disk) (help : Text) (ws : List Text) (inp : Option Text) : Gave :=
  let n := ws.headD []
  let args := ws.tail
  let g : Gave :=
    if n = txt "ls" then lists D [] args else if n = txt "find" then lists D [47] args else
    if n = txt "du" then      -- of the directories that are named, or of a list that comes in; else of all
      if args = [] ∧ inp.isSome then Operands.ofPair (Du.spec [] [] (inp.getD [])) 0 else
      let g := lists D [47] args
      if g.status ≠ 0 then { g with output := [] } else if Operands.limit < g.output.length then g else ⟨0, (Du.spec [] [] g.output).2, [], g.work⟩
    else match (all help).lookup n with
    | none => Operands.no "no such tool; help lists them"      -- `Shell.read` has refused it already
    | some t =>
      if n = txt "printf" ∧ args.length ≤ Operands.mostWords ∧ printfRoom < Shell.size args then Operands.no "printf: more than 1000 bytes of words" else
      match Operands.takes.lookup n with
      | some k => Operands.gave n t k (file D) args inp
      | none => if n ∈ onlyInput then (match inp with | some i => Operands.gets args (t args [] i) | none => Operands.no "an input is wanted: < FILE, or |") else Operands.gets args (t args [] [])
  if g.output.length ≤ Operands.limit then g else Operands.big n g.work
/-- FAT does not tell small letters from capitals, and a path is found with both; so `*.txt` finds `A.TXT` -/
def capital (b : UInt8) : UInt8 := if Shell.lower b then b - 32 else b
def world (D : Disk) (help : Text) : World := ⟨tool D help, file D, names D, capital⟩
def toolNames (help : Text) : List Text := txt "ls" :: txt "find" :: (all help).map (·.1)

/-! ## The lines on the screen -/
/-- A line as today, or one of two new kinds, each with a bar of its own, that no file can draw:
`ran`: above each output, the command that gave it, with the words as they were in the end; `open'`: a typed line behind which the script goes on -/
inductive Line where
  | old (l : _root_.Line)
  | ran (t : Text)
  | open' (t : Text)
/-- a word so that it could be typed: in quotes, if a letter of it would mean something -/
def quoted (w : Text) : Text := if w ≠ [] ∧ w.all (fun b => Shell.letter b ∨ b ∈ txt "-./:,+=%@^") then w else let q : Text := if 39 ∈ w then [34] else [39]; q ++ w ++ q
def ranText (r : Ran) : Text := (txt " | ").intercalate (r.tools.map fun (ws, f) => [32].intercalate (ws.map quoted) ++ (f.map fun f => txt " < " ++ quoted f).getD []) ++ if r.status = 0 then [] else txt "   status " ++ digits r.status.toNat
def messages (t : Text) : List Line := ((t.splitOn 10).filter (· ≠ [])).map (.old ∘ .message)
def Line.rows (s : Screen) : Line → List Row
  | .old l => l.rows s
  | .ran t | .open' t => fold s.cols .typed (draw 0 t)      -- the bars are drawn when the screen's program has them
/-- How many rows of an output are shown: all that there is, a page of it otherwise. The line above it, its messages, a line `more` and the next command have room too. -/
def room (s : Screen) (r : Ran) : Nat := s.rows - (((.ran (ranText r) :: messages r.said).flatMap (Line.rows s)).length + 2)
def answer (s : Screen) (r : Ran) : List Line := .ran (ranText r) :: (fit s (room s r) (outputLines [] r.output)).map .old ++ messages r.said

/-! ## The session -/
structure Session where
  above : List Line := []
  line : Text := []            -- what is being typed
  begun : Text := []           -- the lines of a script that is not at its end
  shell : State := { vars := [], status := 0, ran := [] }
  paper : Paper := ⟨[], 0, 0⟩      -- the output that Ctrl-F and Ctrl-B turn: the last one
/-- One key. Enter ends a line: the script goes on, or it runs, or it is refused. Ctrl-C, 3, forgets a script that is not at its end, and the line. -/
def press (s : Screen) (D : Disk) (help : Text) (a : Session) (k : Event) : Session :=
  if k = 13 then
    let text := a.begun ++ a.line ++ [10]
    match Shell.step (world D help) (toolNames help) a.shell text with
    | none => { a with above := a.above ++ [.open' a.line], line := [], begun := text }
    | some sh =>
      let new := sh.ran.drop a.shell.ran.length
      { above := a.above ++ .old (.typed a.line) :: new.flatMap (answer s) ++ (sh.stopped.map fun why => .old (.message why)).toList
        line := [], begun := [], shell := sh
        paper := match new.getLast? with | none => a.paper | some r => ⟨r.output, room s r, 0⟩ }
  else if k = 3 then { a with above := if a.line = [] ∧ a.begun = [] then a.above else a.above ++ [.old (.typed a.line), .old (.message (txt "forgotten"))], line := [], begun := [] }
  else if k = 6 ∨ k = 2 then
    let next := if k = 6 then a.paper.page + 1 else a.paper.page - 1
    if next ≠ a.paper.page ∧ next < (a.paper.pages s).length then { a with above := a.above ++ (a.paper.sheet s next).map .old, paper := { a.paper with page := next } } else a
  else { a with line := edit a.line k }
def session (s : Screen) (D : Disk) (help : Text) (ks : List Event) : Session := ks.foldl (press s D help) {}
end Prompt
