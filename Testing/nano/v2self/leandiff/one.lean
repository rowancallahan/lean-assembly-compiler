/- one.lean: what THIS Lean makes of each program.  `lean --run one.lean PRELUDE LISTFILE`, run with two toolchains by two.py.  The prelude is elaborated from its text, so that
both versions start from the same source.  Per file one line: `error`, or the outputs of `m` on INS.  UNPROVEN test glue. -/
import Lean
open Lean
def INS := "[[], [0], [1, 200, 3, 1, 8, 5, 255, 254, 253, 7]]"
unsafe def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot); enableInitializersExecution
  let env0 ← importModules #[{ module := `Init }] {} (loadExts := true)
  let (env, ms) ← Elab.process (← IO.FS.readFile a[0]!) env0 {}
  if ms.hasErrors then throw (IO.userError "the prelude does not elaborate")
  for f in (← IO.FS.lines a[1]!) do
    let s ← IO.FS.readFile f
    let (e, ms) ← Elab.process s env {}
    if ms.hasErrors || !e.contains `m then IO.println "error" else
      let (_, ms) ← Elab.process s!"#eval ({INS} : List (List UInt8)).map m" e {}
      if ms.hasErrors then IO.println "no value" else
        IO.println <| "".intercalate <| ((← ms.toList.mapM fun x => x.data.toString).map fun t => t.replace "\n" "")
