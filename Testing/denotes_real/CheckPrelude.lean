/- THE ONE CHECK (prelude half, (P)×(C)): `pre := Close.closePre tinyg` (exactly what `accPre` in Main/Joint.lean names),
con-leche `.verified` with `closePins`, and `PreOk pre`, by #eval on the same bytes. Run via check_prelude.sh (from Main/). -/
import Bridge.Close.Prelude
import Bridge.Close.Gen
open ConLeche ConLeche.Frontend Bridge.Close

def run : IO Unit := do
  let tinyg ← IO.FS.readBinFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok pre := closePre tinyg | throw (IO.userError "closePre failed")
  IO.println s!"PreOk: {PreOk pre}"
  match Cached.checkDecls .verified closePins pre with
  | .ok env => IO.println s!"ACCEPTED: {env.consts.length} constants in the checked env ({pre.size} input declarations)"
  | .error e => throw (IO.userError s!"REJECTED: {repr e}")
#eval run
