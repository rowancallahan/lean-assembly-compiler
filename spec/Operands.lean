-- SPDX-License-Identifier: GPL-2.0-only
import Shell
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
  (txt "cut", { flags := txt "s", values := txt "bcfd", how := .each }),
  (txt "expand", { values := txt "t", how := .behind }),
  (txt "fold", { flags := txt "bs", values := txt "w", how := .each }),
  (txt "head", { values := txt "nc", how := .titled }),
  (txt "hex", { how := .each }),
  (txt "iconv", { values := txt "ft", how := .each }),
  (txt "nl", { values := txt "bwsvi", how := .lines }),
  (txt "od", { flags := txt "bcv", values := txt "At", how := .behind }),
  (txt "sha256sum", { how := .named [32, 32] true }),
  (txt "sort", { flags := txt "ru", how := .lines, bad := 2, all := true }),
  (txt "strings", { flags := txt "a", values := txt "n", how := .each }),
  (txt "tail", { values := txt "nc", how := .titled }),
  (txt "unexpand", { flags := txt "a", values := txt "t", how := .behind }),
  (txt "uniq", { flags := txt "cdu", how := .one }),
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
/-- **A tool with the words behind its name.** `t` is nano's tool, `file` what is in the files, `inp` what comes through `|` or `<`. A message for each file that is not there; the screen gives a message a red bar, and no byte of a file or of a name can ask for that. -/
def gave (t : Tool) (k : Takes) (file : Text → Option Text) (args : List Text) (inp : Option Text) : Shell.Gave :=
  let run (args : List Text) (i : Text) : Shell.Gave := let r := t args [] i; ⟨r.1, r.2, [], 0⟩
  match options k.flags k.values [] args with
  | none => run args []      -- the tool says no to its options
  | some (_, names) =>
    let opts := if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - names.length)      -- a `--` is all that could be there
    let empty := run opts []
    if names = [] then match inp with
      | some i => let r := run opts i; if k.how matches .named _ true && r.status = 0 then { r with output := r.output.dropLast ++ txt "  -\n" } else r
      | none => ⟨2, [], txt "an input is wanted: a file, or |", 0⟩
    else if empty.status ≠ 0 then empty
    else if [45] ∈ names ∨ (k.how = .one ∧ names.length > 1) then ⟨2, [], if [45] ∈ names then txt "- for the input is not known here" else txt "only one file", 0⟩
    else
      let there := names.filterMap fun n => (file n).map (n, ·)
      let missing := names.filter fun n => (file n).isNone
      let said := missing.flatMap fun n => n ++ txt ": there is no such file\n"
      let work := (there.map (·.2.length)).sum
      if k.all ∧ missing ≠ [] then ⟨k.bad, [], said, work⟩ else
      let several : Bool := names.length > 1
      let outs := there.map fun (n, i) => (n, (run opts i).output)
      let out := match k.how with
        | .behind | .one => if there = [] then [] else (run opts (there.flatMap (·.2))).output
        | .lines => (run opts (there.flatMap (whole ·.2))).output
        | .each => outs.flatMap (·.2)
        | .titled => title several outs true
        | .named gap _ => outs.flatMap fun (n, o) => o.dropLast ++ gap ++ n ++ [10]
        | .counted => counts opts several there
      ⟨if missing = [] then 0 else k.bad, out, said, work⟩
end Operands
