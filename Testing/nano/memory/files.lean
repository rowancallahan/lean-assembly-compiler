/-- files FILE..: each rule set on programs given as text -/
def sws : List (String × Sw) := [("today", {}), ("1", {ren := true}), ("2", {arg := true}), ("12", {ren := true, arg := true}),
  ("now", {ren := true, arg := true, val := true, idc := true, spec := true}), ("12+if", {ren := true, arg := true, ifs := true}), ("12+id", {ren := true, arg := true, idc := true}),
  ("12+frz", {ren := true, arg := true, frz := true}), ("123", {ren := true, arg := true, val := true}), ("all", {ren := true, arg := true, val := true, ifs := true, idc := true, frz := true}), ("bad1", {ren := true, arg := true, val := true, idc := true, bad := 1}), ("bad2", {ren := true, arg := true, val := true, idc := true, bad := 2}), ("bad3", {ren := true, arg := true, val := true, idc := true, bad := 3}), ("bad4", {ren := true, arg := true, val := true, idc := true, bad := 4}), ("bad5", {ren := true, arg := true, val := true, idc := true, bad := 5}), ("off", {ren := true, arg := true, val := true, ifs := true, idc := true, off := true})]
def main (a : List String) : IO UInt32 := do
  IO.println s!"{" ".intercalate (sws.map (·.1))}"
  for f in a do
    let b ← IO.FS.readBinFile f; let n := (f.splitOn "/").getLast!
    let ts := C.t10 (C.s10 b.toList)
    if (C.u10 (C.y16 ts)).isEmpty then IO.println s!"{n}\tparser refuses"; continue   -- refused before the ownership check: an attack must not be
    match refParse ts, (tokens ts).bind fun t => pDefs (8 * t.length + 8) (t.length + 1) [] t with
    | some p, some (ds, _) =>
      let T := ds.map fun d => d.params.flatMap psB
      let r := sws.map fun (_, w) => search w T [] [] [] [] [] p
      if let some K := search {ren := true, arg := true, val := true, idc := true} T [] [] [] [] [] p then assert! OwnSpec.progOk [] [] K p
      let inp : List UInt8 := [3, 5]
      let pu := match NanoMain.Sem 1000 p inp with | .ok l => toString l | .error _ => "stop"
      let hp := match H.main p inp with | .ok l => toString (l.map (·.toUInt8)) | .error e => e
      IO.println s!"{n}\t{" ".intercalate (r.map fun o => if o.isSome then "yes" else "-")}\t{pu}\tin place: {if hp == pu then "same" else hp}"
    | _, _ => IO.println s!"{n}\tparser refuses"
  return 0
