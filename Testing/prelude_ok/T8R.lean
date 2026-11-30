import H4
import T8
open Lean ConLeche
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let idx := ((← IO.FS.readFile "/tmp/shr.idx").splitOn "\n").filterMap String.toNat?
  let mut keep : Std.HashSet ConLeche.Name := idx.foldl (fun s i => ds[i]!.names.foldl (·.insert ·) s) {}
  let mut changed := true
  while changed do
    changed := false
    for i in idx do
      let d := ds[i]!
      if isThm d && d.names.all keep.contains && !(used (declValue d)).all keep.contains then
        keep := d.names.foldl (·.erase ·) keep
        changed := true
  let out := (idx.filter (fun i => ds[i]!.names.all keep.contains)).toArray.map (ds[·]!)
  let rem (i : Nat) : Bool := i > 979 && ((i % 3 == 0) || (i % 3 == 1) || (i % 3 == 2 && i > 1016) || i == 1016)
  run4 out (fun i d => rem i && !(d.names.any natDivModNames.contains)) 150000 "/tmp/t8_R2.out"
