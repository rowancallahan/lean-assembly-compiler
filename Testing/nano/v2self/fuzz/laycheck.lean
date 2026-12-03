/- laycheck.lean FILES… : `LaySpec.layOk` on each file (REFERENCE, LAYOUT job WIP): prints "ok" / "REJ" per file. -/
import Nano.Lexer.LaySpec
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    IO.println s!"{if LaySpec.layOk b.toList then "ok " else "REJ"} {f}"
