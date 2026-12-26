import Lean
/- roots.lean : prints the capitalised root names of `import Init` (first component of every constant), one line.
`EnumSpec.leanRoots` = this list + `Type Sort Prop StateRefT Buf`; enum_probe.py compares them.  Test glue. -/
open Lean in
#eval show CoreM Unit from do
  let env ← importModules #[{module := `Init}] {}
  let mut s : Std.HashSet String := {}
  for (n, _) in env.constants.toList do
    if let .str .anonymous a := n.getRoot then
      if a.length > 0 && a.front.isUpper && a.all (fun c => c.isAlphanum || c == '_' || c == '\'') then s := s.insert a
  IO.println (" ".intercalate (s.toList.toArray.qsort (· < ·)).toList)
