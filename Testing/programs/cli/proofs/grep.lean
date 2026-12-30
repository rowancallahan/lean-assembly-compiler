-- uses: Reading Text AllOpts Print Say Files
/-! 45 is `-`, 58 is `:`. The options: 69 `E`, 70 `F`, 71 `G`, 72 `H`, 99 `c`, 101 `e`, 104 `h`, 105 `i`, 108 `l`, 110 `n`, 113 `q`, 115 `s`, 118 `v`, 119 `w`, 120 `x` -/
/-- one of several patterns -/
def anyOf (k : Kind) (fold : Bool) (texts : List (List UInt8)) : Option Pat := texts.foldlM (fun p l => (patternOf k fold l).map (.alt p)) .nothing
/-- -x: the match is the whole line; -w: no part of a word stands on either side of it -/
def framed (whole word : Bool) (p : Pat) : Pat :=
  if whole then .seq .atStart (.seq p .atEnd) else
  if word then .seq (.place fun a _ => !inWord a) (.seq p (.place fun _ b => !inWord b)) else p
/-- the lines of a file that contain the pattern (`inv`: that don't), with their numbers -/
def found (p : Pat) (inv : Bool) (file : List UInt8) : List (List UInt8 × Nat) := ((lines file).zipIdx 1).filter fun q => decide (Contains p q.1) != inv
def shownName (name : List UInt8) : List UInt8 := if name = [45] then text "(standard input)" else name
/-- what is printed for one file with the lines `f` -/
def report (l : List (UInt8 × List UInt8)) (named : Bool) (name : List UInt8) (f : List (List UInt8 × Nat)) : List UInt8 :=
  let front := if named then shownName name ++ [58] else []
  if has 113 l then [] else
  if has 108 l then (if f = [] then [] else shownName name ++ [10]) else
  if has 99 l then front ++ digits f.length ++ [10] else
  f.flatMap fun q => front ++ (if has 110 l then digits q.2 ++ [58] else []) ++ q.1 ++ [10]
/-- the texts of the patterns and the names of the files; `-` if there is none -/
def asked (l : List (UInt8 × List UInt8)) (ops : List (List UInt8)) : Option (List (List UInt8) × List (List UInt8)) :=
  let names := fun (n : List (List UInt8)) => if n = [] then [[45]] else n
  if has 101 l then some ((l.filter (·.1 = 101)).map (·.2), names ops) else match ops with
    | p :: ops => some ([p], names ops)
    | [] => none
def grepOptions (args : List (List UInt8)) := options [69, 70, 71, 72, 99, 104, 105, 108, 110, 113, 115, 118, 119, 120] [101] [] args
/-- Status 2: a wrong option or pattern, or none, or one that takes too much room; 0: a line was found; 1: none -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match grepOptions args with
  | none => (2, [])
  | some (l, ops) => match asked l ops with
    | none => (2, [])
    | some (texts, names) => match anyOf (if has 70 l then .plain else if has 69 l then .extended else .basic) (has 105 l) texts with
      | none => (2, [])
      | some p =>
        let p := framed (has 120 l) (has 119 l) p
        if 65536 < room p then (2, []) else
        let f := files.map (found p (has 118 l))
        (if f.all (· = []) then 1 else 0, (List.zipWith (report l (!has 104 l && (has 72 l || 1 < names.length))) names f).flatten)
