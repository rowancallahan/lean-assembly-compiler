-- SPDX-License-Identifier: GPL-2.0-only
import Shell
import MoreGrep
import MoreSed
import MoreDiff
import MorePatch
import MoreComm
import MoreJoin
import MorePaste
import MoreTr
import MorePrintf
import MoreTsort
/-! # DRAFT, for the shell: which words of a tool are files, and what it does with several
nano's tools read one input; the real ones read as many files as are named. What is accepted here gives what the real tool gives (`test/operands.py` tries it against them). -/
namespace Operands
/-- what a tool does with the files that are named -/
inductive How where
  | behind       -- all are one input, one behind the other
  | lines        -- the same, but a last line without a newline gets one
  | each         -- the tool runs for each, and the outputs stand one behind the other
  | titled       -- so do `head` and `tail`, with the name above each output if there are several
  | named (gap : Text) (dash : Bool)      -- so do the sums, with the name behind each, in the same line; `dash`: `-` for an input without a name
  | counted      -- `wc`: a line for each, with its name, and one for all
  | one          -- it takes only one
  | given (names : Bool)    -- the tool gets them as they are, any number; `names`: also their names. In front of them stands a pattern, or `-e PATTERN`
  | two (names : Bool)      -- the same with exactly two, and no pattern
  | patch        -- one, and the patch is the input
  | before       -- `uuencode`: one, in front of the name
deriving DecidableEq
/-- the letters of the options without and with a value; the status if a file is not there; `all`: then nothing is shown -/
structure Takes where
  flags : Text := []
  values : Text := []
  how : How
  bad : UInt8 := 1
  all : Bool := false
/-- **the table**. What is not in it takes no files: only words, or only what comes through `|` or `<` -/
def takes : List (Text × Takes) := [
  (txt "asa", { how := .each }),
  (txt "cat", { how := .behind }),
  (txt "cksum", { how := .named [32] false }),
  (txt "cmp", { how := .two false, bad := 2 }),
  (txt "comm", { flags := txt "123", how := .two false }),
  (txt "cut", { flags := txt "s", values := txt "bcfd", how := .each }),
  (txt "diff", { flags := txt "aduq", values := txt "U", how := .two true, bad := 2 }),
  (txt "expand", { values := txt "t", how := .behind }),
  (txt "fold", { flags := txt "bs", values := txt "w", how := .each }),
  (txt "grep", { flags := txt "EFGHchilnqsvwx", values := txt "e", how := .given true, bad := 2 }),
  (txt "head", { values := txt "nc", how := .titled }),
  (txt "hex", { how := .each }),
  (txt "iconv", { values := txt "ft", how := .each }),
  (txt "join", { values := txt "tav", how := .two false }),
  (txt "nl", { values := txt "bwsvi", how := .lines }),
  (txt "od", { flags := txt "bcv", values := txt "At", how := .behind }),
  (txt "paste", { flags := txt "s", values := txt "d", how := .two false }),
  (txt "patch", { flags := txt "nsu", values := txt "o", how := .patch, bad := 2 }),
  (txt "sed", { flags := txt "nErs", values := txt "e", how := .given false, bad := 2 }),
  (txt "sha256sum", { how := .named [32, 32] true }),
  (txt "sort", { flags := txt "ru", how := .lines, bad := 2, all := true }),
  (txt "strings", { flags := txt "a", values := txt "n", how := .each }),
  (txt "tail", { values := txt "nc", how := .titled }),
  (txt "unexpand", { flags := txt "a", values := txt "t", how := .behind }),
  (txt "uniq", { flags := txt "cdu", how := .one }),
  (txt "uuencode", { flags := txt "m", how := .before }),
  (txt "wc", { flags := txt "lwcm", how := .counted })]
def whole (t : Text) : Text := if t = [] ∨ t.getLast? = some 10 then t else t ++ [10]
def title (several : Bool) : List (Text × Text) → Bool → Text
  | [], _ => []
  | (n, o) :: l, first => (if several then (if first then [] else [10]) ++ txt "==> " ++ n ++ txt " <==\n" else []) ++ o ++ title several l false
/-- the lines of `wc`: as wide as the number of all bytes; one number for one file stands at the edge -/
def counts (opts : List Text) (several : Bool) (there : List (Text × Text)) : Text :=
  let given := ((options (txt "lwcm") [] [] opts).map (·.1)).getD []
  let asked := (txt "lwmc").filter fun c => (valueOf c given).isSome
  let asked := if asked = [] then txt "lwc" else asked
  let wide := if ¬ several ∧ asked.length = 1 then 1 else (digits (there.map (·.2.length)).sum).length
  let row (l : List Nat) (n : Text) := [32].intercalate (l.map fun k => List.replicate (wide - (digits k).length) 32 ++ digits k) ++ [32] ++ n ++ [10]
  (there.flatMap fun (n, i) => row (asked.map (Tool.wc.countOf i)) n) ++
    if several then row (asked.map fun c => (there.map fun (_, i) => Tool.wc.countOf i c).sum) (txt "total") else []
/-- nano's tools for the shell, as they were proved. `diff` and `tsort` have a theorem that says what holds for the output, not which one it is; so what they give is taken from the program itself -/
def fromEnd (o : Text) : UInt8 × Text := (o.getLast?.getD 0, o.dropLast)
def fromHead (o : Text) : UInt8 × Text := (o.head?.getD 0, o.tail)
def more : List (Text × Tool) := [
  (txt "cat", fun args _ inp => if (options [] [] [] args).isNone then (1, []) else Tool.cat.spec args [inp] []),      -- nano's takes only files, and no option
  (txt "comm", More.comm.spec),
  (txt "diff", fun args files inp => fromEnd (More.diff.m (More.diff.block args files inp))),
  (txt "grep", More.grep.spec),
  (txt "join", More.join.spec),
  (txt "paste", More.paste.spec),
  (txt "patch", More.patch.spec),
  (txt "printf", More.printf.spec),
  (txt "sed", More.sed.spec),
  (txt "tr", More.tr.spec),
  (txt "tsort", fun args files inp => fromHead (More.tsort.m (More.tsort.block args files inp)))]
/-- the most that a tool gets or gives -/
def limit : Nat := Shell.mostBytes
def sayBig : Text := txt ": more than 900000 bytes"
/-- the most words that a tool gets, files among them; one byte of its input says how many there are -/
def mostWords : Nat := Shell.mostWords
def no (said : String) : Shell.Gave := ⟨2, [], txt said ++ [10], 0⟩
def big (n : Text) (work : Nat) : Shell.Gave := ⟨2, [], n ++ sayBig ++ [10], work⟩
def ofPair (r : UInt8 × Text) (work : Nat) : Shell.Gave := ⟨r.1, r.2, [], work⟩
def tooMany : Shell.Gave := no "more than 250 words for one tool"
/-- one run of a tool, on words alone or on an input -/
def gets (args : List Text) (r : UInt8 × Text) : Shell.Gave := if mostWords < args.length then tooMany else ofPair r 0
/-- Does one of the files begin with `-`? The real tools take such a word for an option even behind a file, and `grep` and `sed` would do so here, too, if the files before it are not there. So it is refused; with a `/` in front it is the file -/
def dashed (names : List Text) : Prop := ∃ n ∈ names, n.head? = some 45
instance (names : List Text) : Decidable (dashed names) := inferInstanceAs (Decidable (∃ n ∈ names, n.head? = some 45))
/-- are all its words counted, also those that are files? Where exactly two files are wanted, another number is said first -/
def How.gets : How → Bool | .given _ | .patch | .before => true | _ => false
/-- **A tool with the words behind its name.** `n` is its name, `t` is nano's tool, `file` what is in the files, `inp` what comes through `|` or `<`. All that goes into one run of a tool together has at most `limit` bytes. A message for each file that is not there; the screen gives a message a red bar, and no byte of a file or of a name can ask for that. -/
def gave (n : Text) (t : Tool) (k : Takes) (file : Text → Except Text Text) (args : List Text) (inp : Option Text) : Shell.Gave :=
  match options k.flags k.values [] args with
  | none => gets args (t args [] [])      -- the tool says no to its options
  | some (l, ops) =>
    let names := match k.how with | .given _ => if (valueOf 101 l).isSome then ops else ops.drop 1 | .before => if ops.length < 2 then [] else ops.take (ops.length - 1) | _ => ops
    let there := names.filterMap fun n => match file n with | .ok i => some (n, i) | .error _ => none
    let missing := names.filterMap fun n => match file n with | .ok _ => none | .error why => some (n ++ why ++ [10])
    let said := missing.flatten
    let work := (there.map fun (_, i) => Shell.reading i + i.length).sum + missing.length * Shell.look
    let wanted := no "an input is wanted: a file, or |"
    let opts := if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)      -- with no options a `--` is all that could be there
    let several : Bool := names.length > 1
    let all := (there.map (·.2.length)).sum
    if mostWords < (if k.how.gets then args else opts).length then tooMany else
    if dashed names then no "no name may begin with - here: write /NAME, or < FILE for the input" else
    match k.how with
    | .given _ =>
      if ops = [] ∧ (valueOf 101 l).isNone then ofPair (t args [] []) 0 else      -- not even a pattern: the tool says so itself
      if names = [] then match inp with | some i => ofPair (t args [i] []) 0 | none => wanted
      else
        -- a name whose file is not there goes; and that there were several, `grep` still has to know
        let args := (if k.how = .given true ∧ several then [txt "-H"] else []) ++ args.take (args.length - names.length) ++ there.map (·.1)
        if limit < all then big n work else
        let r := if there = [] then t args [[]] [] else t args (there.map (·.2)) []
        if missing = [] then ofPair r work else
        if r.1 > 1 ∨ (r.1 = 0 ∧ k.how = .given true ∧ (valueOf 113 l).isSome) then ⟨r.1, r.2, said, work⟩ else      -- `grep -q` with a line that fits
        ⟨k.bad, if there = [] then [] else r.2, said, work⟩
    | .two names' =>
      if names.length ≠ 2 then no "two files are wanted" else
      if missing ≠ [] then ⟨k.bad, [], said, work⟩ else if limit < all then big n work else ofPair (t (if names' then args else opts) (there.map (·.2)) []) work
    | .patch =>
      if names.length ≠ 1 then no "one file is wanted, and the patch as the input" else
      if missing ≠ [] then ⟨k.bad, [], said, work⟩ else match inp with | none => { wanted with work := work } | some i => if limit < all + i.length then big n work else ofPair (t args (there.map (·.2)) i) work
    | .before =>
      if several then no "only one file" else
      if names = [] then match inp with | some i => ofPair (t args [] i) 0 | none => wanted
      else if missing ≠ [] then ⟨k.bad, [], said, work⟩ else ofPair (t (opts ++ ops.drop 1) [] (there.flatMap (·.2))) work
    | _ =>
      let run (i : Text) : UInt8 × Text := t opts [] i
      if names = [] then match inp with
        | some i => let r := run i; if k.how matches .named _ true && r.1 = 0 then ⟨r.1, r.2.dropLast ++ txt "  -\n", [], 0⟩ else ofPair r 0
        | none => wanted
      else if (run []).1 ≠ 0 ∨ limit < (run []).2.length then ofPair (run []) 0      -- its options are wrong; that is said before a file is read
      else if k.how = .one ∧ several then no "only one file"
      else if k.all ∧ missing ≠ [] then ⟨k.bad, [], said, work⟩ else
      let outs := there.map fun (n, i) => (n, (run i).2)
      let status : UInt8 := if missing = [] then 0 else k.bad
      let one (i : Text) : Shell.Gave := if limit < i.length then big n work else ⟨status, if there = [] then [] else (run i).2, said, work⟩
      let more (o : Text) : Shell.Gave := ⟨status, o, said, work⟩
      match k.how with
        | .lines => one (there.flatMap (whole ·.2))
        | .each => more (outs.flatMap (·.2))
        | .titled => more (title several outs true)
        | .named gap _ => more (outs.flatMap fun (n, o) => o.dropLast ++ gap ++ n ++ [10])
        | .counted => more (counts opts several there)
        | _ => one (there.flatMap (·.2))
end Operands
