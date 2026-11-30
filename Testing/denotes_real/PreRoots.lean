/- CLOSE-B: generates Close/PreNames.preRoots (the prelude names' root components). #eval, writes _tmp_preroots.txt. -/
import Bridge.Close.Final
import Bridge.Gen.Write
open ConLeche ConLeche.Frontend Bridge.Close Bridge.Gen
def nameRoot : Name → Option String
  | .str .anonymous s => some s
  | .str p _ => nameRoot p
  | .num p _ => nameRoot p
  | .anonymous => none
#eval show IO Unit from do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let .ok ids := nameIds lines ["m", "m_eq"] | throw (IO.userError "ids")
  let .ok preL := dropDecls lines ids | throw (IO.userError "drop")
  let .ok r := parseChunks [("\n".intercalate preL.toList).toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "prelude")
  let pre := preparePrelude pp (r.decls ++ preludeX.toArray)
  let names := (ConLeche.Cached.streamSkels pre.toList).map ConLeche.Cached.skelName
  let roots := (names.filterMap nameRoot).eraseDups
  IO.println s!"names {names.length} roots {roots.length} noRoot {(names.filter (nameRoot · |>.isNone)).length}"
  let body := ", ".intercalate (roots.map fun r => "\"" ++ r ++ "\"")
  IO.FS.writeFile "_tmp_preroots.txt" body
  IO.println s!"has k: {roots.contains "k"} kb: {roots.contains "kb"} m: {roots.contains "m"} g: {roots.contains "g"}"
