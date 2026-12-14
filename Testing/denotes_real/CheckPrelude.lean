/- THE ONE CHECK, (P)x(C): the two fields of `Close.PreludeOk pre envPre` (Bridge/Close/Final.lean) for `pre := closePre tinyg`,
by #eval on the bytes of tinyg.ndjson: acc (con-leche `.verified`, `closePins`, gives `envPre`) and ok (`PreOk pre = true`).
THROWS (nonzero exit) on parse failure, rejection, `PreOk = false`, or a constant count other than EXPECTED (env var). -/
import Bridge.Close.Final
open ConLeche ConLeche.Frontend Bridge.Close

def run : IO Unit := do
  let tinyg ← IO.FS.readBinFile (← IO.getEnv "TINYG").get!
  let expected := (← IO.getEnv "EXPECTED_CONSTS").get!.toNat!
  let .ok pre := closePre tinyg | throw (IO.userError "FAIL: closePre parse")
  unless PreOk pre = true do throw (IO.userError "FAIL: PreOk pre = false")
  match Cached.checkDecls .verified closePins pre with
  | .ok env =>
    unless env.consts.length = expected do throw (IO.userError s!"FAIL: {env.consts.length} constants, expected {expected}")
    IO.println s!"PreludeOk: acc ACCEPTED ({env.consts.length} constants, {pre.size} declarations), ok PreOk = true"
  | .error e => throw (IO.userError s!"FAIL: REJECTED {repr e}")
#eval run
