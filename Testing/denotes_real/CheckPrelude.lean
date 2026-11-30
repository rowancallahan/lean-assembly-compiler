/- The ONE con-leche acceptance: `pre` = tinyg.ndjson minus `m`/`m_eq`, plus `Close.preludeX` (what `accPre` in Main/Joint.lean
refers to), checked with `--verified` + `natOpPinSets`, by #eval. Run via check_prelude.sh (from Main/). -/
import Bridge.Close.Gen
import Bridge.Close.PreludeX
import Bridge.Gen.Write
open ConLeche ConLeche.Frontend Bridge.Close Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm Bridge.Real.VType

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def run : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let preL ← ioE "dropDecls" (dropDecls lines ids)
  let .ok r := parseChunks [("\n".intercalate preL.toList).toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "prelude")
  let pre := preparePrelude pp (r.decls ++ preludeX.toArray)
  match Cached.checkDecls .verified natOpPinSets pre with
  | .ok env => IO.println s!"ACCEPTED: {env.consts.length} constants in the checked env ({pre.size} input declarations after the builtin prelude)"
  | .error e => throw (IO.userError s!"REJECTED: {repr e}")
#eval run
