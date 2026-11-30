import H2
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  run2 (ds.extract 0 239) (fun i _ => i == 238) "/tmp/t5_238.out"
