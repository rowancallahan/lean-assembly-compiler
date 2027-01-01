/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Writes Link/Ts.lean. Run: grep -v "^import" Box/Program.lean > F; lake -f lakefile-link.toml env lean --run Link/gen_ts.lean F > Link/Ts.lean -/
import Nano.Parser.ParSpec
import Nano.Lexer.Lay
import Nano.Lexer.Typ
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let ts := C.t10 (C.s10 src.toList)
  if ts.isEmpty then throw (IO.userError "no tokens")
  IO.println s!"/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/\n/- GENERATED: Link/Mirror.lean after the compiler's own desugaring -/\nnamespace Link\ndef ts : List UInt64 := {ts}\nend Link"
