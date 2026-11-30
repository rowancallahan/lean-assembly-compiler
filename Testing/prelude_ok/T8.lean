import H3
open Lean ConLeche
/-- kernel-check stream D' (closure of the roots without the root proofs that need more; those 35 theorems dropped),
every record but the six div-class pin records; this process takes the records with `i % M == K` -/
def t8 (M K : Nat) : CoreM Unit := do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let idx := ((← IO.FS.readFile "/tmp/shr.idx").splitOn "\n").filterMap String.toNat?
  let inD : Std.HashSet ConLeche.Name := idx.foldl (fun s i => ds[i]!.names.foldl (·.insert ·) s) {}
  -- drop (to a fixpoint) the theorems whose proof uses a constant that is not kept
  let mut keep : Std.HashSet ConLeche.Name := inD
  let mut changed := true
  while changed do
    changed := false
    for i in idx do
      let d := ds[i]!
      if isThm d && d.names.all keep.contains && !(used (declValue d)).all keep.contains then
        keep := d.names.foldl (·.erase ·) keep
        changed := true
  let out := (idx.filter (fun i => ds[i]!.names.all keep.contains)).toArray.map (ds[·]!)
  let dropped := idx.length - out.size
  IO.println s!"D' = {out.size} records ({dropped} root theorems dropped)"
  let heavy := natDivModNames
  run3 out (fun i d => i % M == K && !(d.names.any heavy.contains)) s!"/tmp/t8_{K}.out"

/-- same stream, an explicit pick -/
def t8pick (tag : String) (pick : Nat → Bool) : CoreM Unit := do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let idx := ((← IO.FS.readFile "/tmp/shr.idx").splitOn "\n").filterMap String.toNat?
  let inD : Std.HashSet ConLeche.Name := idx.foldl (fun s i => ds[i]!.names.foldl (·.insert ·) s) {}
  let mut keep : Std.HashSet ConLeche.Name := inD
  let mut changed := true
  while changed do
    changed := false
    for i in idx do
      let d := ds[i]!
      if isThm d && d.names.all keep.contains && !(used (declValue d)).all keep.contains then
        keep := d.names.foldl (·.erase ·) keep
        changed := true
  let out := (idx.filter (fun i => ds[i]!.names.all keep.contains)).toArray.map (ds[·]!)
  IO.FS.writeFile "/tmp/dprime.names" (String.intercalate "\n" ((List.range out.size).map fun i => s!"{i} {dname out[i]!}"))
  run3 out (fun i d => pick i && !(d.names.any natDivModNames.contains)) s!"/tmp/t8_{tag}.out"
