/- Writer round trip (run from bridge/: `lake env lean ../Testing/denotes_real/GenRoundTrip.lean`):
drop `m`/`m_eq` from tinyt.ndjson, re-append the parsed records with Bridge.Gen.writeAll, re-parse: the same records,
and con-leche accepts. -/
import Bridge.Gen.Write
open ConLeche ConLeche.Frontend Bridge.Gen

def parseDs (s : String) : IO (Array Declaration) := do
  let .ok r := parseChunks [s.toUTF8] | throw (IO.userError "parse failed")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude failed")
  return preparePrelude pre r.decls

def isName (s : String) : Declaration → Bool
  | .defnDecl cv _ _ | .thmDecl cv _ => cv.name == .str .anonymous s
  | _ => false

def rt : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyt.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ds ← parseDs txt
  let mine := ds.toList.filter fun d => isName "m" d || isName "m_eq" d
  assert! mine.length == 2
  let .ok ids := nameIds lines ["m", "m_eq"] | throw (IO.userError "nameIds")
  let .ok pre := dropDecls lines ids | throw (IO.userError "dropDecls")
  let out ← match writeAll pre mine with | .ok o => pure o | .error e => throw (IO.userError e)
  let ds2 ← parseDs out
  IO.println s!"sizes {ds.size} {ds2.size}; same records: {ds.size == ds2.size && ds2.all (ds.contains ·)}"
  match Cached.checkDecls .verified natOpPinSets ds2 with
  | .ok _ => IO.println "accepted"
  | .error _ => IO.println "REJECTED"
#eval rt
