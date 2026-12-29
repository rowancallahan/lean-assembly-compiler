import Lean
open Lean Parser
/- `lean tokens_init.lean > tokens_init.txt`: the token table of a file without imports.  Redo it with a new Lean version -/
unsafe def f : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  IO.println (String.intercalate "\n" (getTokenTable env).values.toList)
#eval f
