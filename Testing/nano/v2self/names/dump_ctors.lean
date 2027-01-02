/- dump_ctors.lean: prints, sorted, the one-word names that a pattern of a Lean file without imports reads as a constant
and not as a new variable: constructors and `@[match_pattern]` defs named by one component, or by an `export` alias.
`fun_probe.py` compares the list with FunSpec.ctors and the reserved word `rfl` (Testing/notes/FE_FUN.md). -/
import Lean
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let pat (n : Name) : Bool := hasMatchPatternAttribute env n || (env.find? n matches some (.ctorInfo _))
  let mut out : Std.HashSet String := {}
  for (n, _) in env.constants.toList do
    if n.isAtomic && !n.isInternal && pat n then out := out.insert n.toString
  for (n, ds) in (aliasExtension.getState env).toList do
    if n.isAtomic && ds.any pat then out := out.insert n.toString
  for s in out.toArray.qsort (· < ·) do IO.println s
