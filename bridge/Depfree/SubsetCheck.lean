import Nano.Expr.ExprSpec
/-! DEPFREE: the `nk` sources are accepted by nano's front end (`emitXs`), by #eval (NOT a proof).
The text checked is read from Depfree/LevelArena.lean (the `-- nk:begin` … `-- nk:end` regions, in order), so it is
exactly the code the refinement lemmas are about; a `m` calling the last def is appended.
Run from bridge/: `lake env lean Depfree/SubsetCheck.lean`. -/

def nkRegions (src : String) : String := Id.run do
  let mut out := ""; let mut on := false
  for ln in src.splitOn "\n" do
    if ln == "-- nk:end" then on := false
    if on then out := out ++ ln ++ "\n"
    if ln == "-- nk:begin" then on := true
  out

#eval show IO String from do
  let src ← IO.FS.readFile "Depfree/LevelArena.lean"
  let prog := nkRegions src ++
    "def m (x : List UInt8) : List UInt8 := put (put [] (bget (z1 (len' x) bnew bnew 0) 0)) (bget (z2 (len' x) bnew bnew bnew 0) 0)"
  pure <| match ExprSpec.emitXs prog.toUTF8.toList with
    | .ok o => s!"ACCEPTED: {o.map Prod.fst}"
    | .error e => s!"REJECTED: {e}"
