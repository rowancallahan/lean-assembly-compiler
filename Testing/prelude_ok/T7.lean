import H3
open Lean ConLeche
-- closure sizes of TinyG's export roots over the prepared stream
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let src ← IO.FS.readFile "/home/user/lean-assembly-compiler/Testing/denotes_real/TinyG.lean"
  let line := (src.splitOn "\n").find? (fun l => (l.splitOn "lean4export TinyG -- ").length > 1) |>.get!
  let roots := ((line.splitOn "lean4export TinyG -- ")[1]!.splitOn " ").filter (· ≠ "") |>.map nmOf
  let mut owner : Std.HashMap ConLeche.Name Nat := {}
  for i in [0:ds.size] do
    for n in ds[i]!.names do owner := owner.insert n i
  let rootIdx := roots.filterMap (owner[·]?)
  let isRoot (d : ConLeche.Declaration) := d.names.any roots.contains
  let cnt (c : Array Bool) := (c.toList.filter id).length
  let kinds (c : Array Bool) : String := Id.run do
    let mut t := 0; let mut df := 0; let mut ind := 0; let mut o := 0
    for i in [0:ds.size] do
      if c[i]! then match ds[i]! with
        | .thmDecl .. => t := t + 1 | .defnDecl .. => df := df + 1 | .indDecl .. => ind := ind + 1 | _ => o := o + 1
    return s!"{cnt c} records ({t} thm, {df} def, {ind} ind blocks, {o} other)"
  IO.println s!"stream {ds.size} records; roots {roots.length}, found {rootIdx.length}"
  let full := closure ds roots (fun _ => true)
  IO.println s!"A full (all values followed): {kinds full}"
  let tyOnly := closure ds roots (fun _ => false)
  IO.println s!"B types only: {kinds tyOnly}"
  let defVals := closure ds roots (fun d => !isThm d)
  IO.println s!"C types + def values, no theorem proof followed: {kinds defVals}"
  let shr := closure ds roots (fun d => !(isThm d && isRoot d))
  IO.println s!"D all values but the ROOT theorems' proofs (= stream if every root proof were closure-free): {kinds shr}"
  -- marginal cost of each root theorem's proof over D
  let mut rows : Array (Nat × String) := #[]
  for r in roots do
    let some i := owner[r]? | continue
    unless isThm ds[i]! do continue
    let c := closure ds (r :: roots) (fun d => !(isThm d && isRoot d) || d.names.contains r)
    rows := rows.push (cnt c - cnt shr, toString r)
  rows := rows.qsort (fun a b => a.1 > b.1)
  IO.println s!"root theorems whose proof adds records over D: {(rows.filter (·.1 > 0)).size} of {rows.size}"
  for (k, n) in rows.toList.take 45 do IO.println s!"  +{k} {n}"
  -- heavy pinned ops present in D
  let pinned := (natOpNames ++ natDivModNames)
  IO.println s!"pinned Nat ops in D: {(pinned.filter (fun n => (owner[n]?.map (shr[·]!)).getD false)).map toString}"
  IO.FS.writeFile "/tmp/shr.idx" (String.intercalate "\n" ((List.range ds.size).filter (shr[·]!) |>.map toString))
