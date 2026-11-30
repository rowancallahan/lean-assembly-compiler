import H3
open Lean ConLeche
/-- interpreted PURE step time of one div-class pin record (env before it from the cached run of the full stream) -/
def t9 (op : String) : CoreM Unit := do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let some k := ds.findIdx? (fun d => d.names.contains (nmOf op)) | throwError "no record"
  let ds := ds.extract 0 (k + 1)
  let .ok envF := Cached.checkDecls .verified natOpPinSets ds | throwError "cached reject"
  let blocks := slice ds envF
  let env : Env := ⟨(blocks.extract 0 k).foldl (fun acc b => b ++ acc) []⟩
  let h ← IO.FS.Handle.mk s!"/tmp/t9_{op}.out" .write
  h.putStrLn s!"{op} = record {k}, env {env.consts.length}; cached prefix done"; h.flush
  let t0 ← IO.monoMsNow
  let r := step env ds[k]!
  h.putStrLn s!"{op}: pure step (interp) {match r with | .ok _ => "ok" | .error _ => "reject"} in {(← IO.monoMsNow) - t0} ms"
