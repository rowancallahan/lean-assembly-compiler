def sws2 : List (String × Sw) := [("today", {}), ("1+2", {ren := true, arg := true}), ("now", {ren := true, arg := true, val := true, idc := true, spec := true}), ("+ifs", {ren := true, arg := true, ifs := true}),
  ("1+2+3", {ren := true, arg := true, val := true}), ("+frz", {ren := true, arg := true, frz := true}), ("all", {ren := true, arg := true, val := true, ifs := true, idc := true, frz := true}), ("BAD1", {ren := true, arg := true, val := true, idc := true, bad := 1}), ("BAD2", {ren := true, arg := true, val := true, idc := true, bad := 2}), ("BAD3", {ren := true, arg := true, val := true, idc := true, bad := 3}),
  ("OFF", {ren := true, arg := true, val := true, ifs := true, idc := true, off := true})]
/-- the rule sets with a planted mistake -/
def planted (nm : String) : Bool := nm == "OFF" || nm.startsWith "BAD"
/-- fuzz SEED N: random programs; a rule set that accepts one on which writing in place differs from Lean's meaning is wrong -/
def main (a : List String) : IO UInt32 := do
  let n := a[1]!.toNat!
  let mut ac := Array.replicate sws2.length 0
  let mut bad := Array.replicate sws2.length 0
  let mut shown := Array.replicate sws2.length 0
  let mut dif := 0
  let mut tot := 0
  for i in List.range n do
    let (p, T) := (G.prog.run { g := mkStdGen (a[0]!.toNat! * 1000003 + i) }).1
    if p.any (·.nslots > 22) then continue
    tot := tot + 1
    let res (x : List UInt8) : String × String := (match NanoMain.Sem 1000 p x with | .ok l => toString l | .error .cap => "cap" | .error .big => "big" | .error .stuck => "stuck", match H.main p x with | .ok l => toString (l.map (·.toUInt8)) | .error e => e)
    let rr := [[3, 5], [0]].map res
    if rr.any (·.1 == "stuck") then throw <| IO.userError s!"generator: ill-typed program {i}"
    let differs := rr.any fun (x, y) => x != y
    if differs then dif := dif + 1
    for ((nm, w), j) in sws2.zipIdx do
      if (search w T [] [] [] [] [] p).isSome then
        ac := ac.modify j (· + 1)
        if differs then
          bad := bad.modify j (· + 1)
          if !planted nm && shown[j]! < 2 then
            shown := shown.modify j (· + 1); IO.println s!"WRONG {nm} program {i}: {rr}"
            for d in p do IO.println s!"   f{d.id} npw={d.npw} slots={d.nslots}: {reprStr d.body}"
  IO.println s!"seed {a[0]!}: {tot} programs, in place differs from Lean's meaning on {dif}"
  for ((nm, _), j) in sws2.zipIdx do IO.println s!"  {nm}: accepts {ac[j]!}, wrong {bad[j]!}"
  -- a random program shows BAD1 or BAD2 once in about 10,000, BAD3 once in about 200,000: share.py finds these with attacks.py
  let wrong := sws2.zipIdx.filter fun ((nm, _), j) => if nm == "OFF" then bad[j]! == 0 else !planted nm && bad[j]! != 0
  if wrong ≠ [] then throw <| IO.userError s!"wrong rules accepted, or a planted mistake not found: {wrong.map (·.1.1)}"
  return 0
