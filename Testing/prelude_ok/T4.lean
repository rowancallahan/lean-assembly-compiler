import H2
open Lean ConLeche
/-- interpreted pure fold, per-record time (no kernel) -/
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let h ← IO.FS.Handle.mk "/tmp/t4.out" .write
  let mut env : Env := Env.empty
  for i in [0:ds.size] do
    let t0 ← IO.monoMsNow
    let .ok env' := step env ds[i]! | throwError "native reject at {i}"
    h.putStrLn s!"{i}\t{(← IO.monoMsNow) - t0}\t{env.consts.length}\t{dname ds[i]!}"; h.flush
    env := env'
