-- SPDX-License-Identifier: GPL-2.0-only
import End
/-! that the text and the code of End.lean are the bytes of the two files, compared by the kernel -/
open Lean Elab Command in
run_cmd do
  let some t ← (IO.getEnv "TEXT" : IO _) | throwError "TEXT is not set"
  let some c ← (IO.getEnv "CODE" : IO _) | throwError "CODE is not set"
  elabCommand (← `(text_is $(mkIdent `Made.src) $(Syntax.mkStrLit t)))
  elabCommand (← `(text_is $(mkIdent `Made.code) $(Syntax.mkStrLit c)))
#print axioms Made.made
#print axioms Made.src.file
#print axioms Made.code.file
