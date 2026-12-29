import Lean
/- Lean's token table: `Init` is what a file without imports has; `Lean` has some more.  One token to a line -/
open Lean Parser Elab Command
run_cmd IO.println (String.intercalate "\n" (getTokenTable (← getEnv)).values.toList)
