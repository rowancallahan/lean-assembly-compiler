/- CLOSE-B: con-leche (--verified, natOpPinSets) on tinyg.ndjson ++ Close.preludeX, by #eval (NOT a proof). Run from bridge/:
`lake env lean ../Testing/denotes_real/AccPreludeX.lean` (about 2.5 min interpreted). Result 2026-11-30: accepted 2836 (with deceq_bool; 2835 before).
A false variant of nrec_succ (rhs at succ n) is rejected. -/
import Bridge.Close.PreludeX
open ConLeche ConLeche.Frontend Bridge.Close
def run : IO Unit := do
  let .ok pp := builtinPreludeE | throw (IO.userError "pre")
  let bytes ← IO.FS.readBinFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok r := parseChunks [bytes] | throw (IO.userError "parse")
  let ds := preparePrelude pp (r.decls ++ preludeX.toArray)
  match Cached.checkDecls .verified natOpPinSets ds with
  | .ok env => IO.println s!"accepted {env.consts.length}"
  | .error e => IO.println s!"rejected: {repr e}"
#eval run
