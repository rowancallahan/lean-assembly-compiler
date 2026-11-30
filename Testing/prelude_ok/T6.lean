import H2
open Lean ConLeche
-- which pin variant accepts Nat.div / Nat.mod, and the interpreted time with that variant alone
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let h ← IO.FS.Handle.mk "/tmp/t6.out" .write
  let mut env : Env := Env.empty
  for i in [0:251] do
    let d := ds[i]!
    if i == 238 || i == 250 then
      let mut j := 0
      for pv in natOpPinSets do
        let t0 ← IO.monoMsNow
        let r := checkDecl .verified (fueledOps .verified F) [pv] env d
        h.putStrLn s!"{i} {dname d} variant {j} alone: {match r with | .ok _ => "ok" | .error _ => "reject"} in {(← IO.monoMsNow) - t0} ms"; h.flush
        j := j + 1
    let .ok env' := step env d | throwError "native reject at {i}"
    env := env'
