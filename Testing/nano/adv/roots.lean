import Lean
/- The names without a dot that a file without imports has already (Init), and the first parts of the dotted ones: `name` or `first` and the word -/
open Lean Elab Command
run_cmd do
  let e ← importModules #[{module := `Init}] {}
  let mut A : Array String := #[]
  let mut F : NameSet := {}
  for (n, _) in e.constants.toList do
    if n.isAtomic then A := A.push n.toString
    let r := n.getRoot
    if !n.isAtomic && !F.contains r then F := F.insert r
  for a in A.qsort (· < ·) do IO.println s!"name {a}"
  for a in F.toList do IO.println s!"first {a}"
