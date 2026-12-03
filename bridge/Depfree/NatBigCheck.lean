import Nano.Expr.ExprSpec
/-! DEPFREE M4: the bignum sources of NatBig.lean and NatBigShift.lean are accepted by nano's front end (`emitXs`), by #eval (NOT a
proof; same pattern as SubsetCheck.lean). This covers the Expr side only; C's ownership stage (o41, B2) is NOT run
here. Run from bridge/: `lake env lean Depfree/NatBigCheck.lean`. -/

def nbRegions (src : String) : String := Id.run do
  let mut out := ""; let mut on := false
  for ln in src.splitOn "\n" do
    if ln == "-- nk:end" then on := false
    if on then out := out ++ ln ++ "\n"
    if ln == "-- nk:begin" then on := true
  out

#eval show IO String from do
  let src := (← IO.FS.readFile "Depfree/NatBig.lean") ++ (← IO.FS.readFile "Depfree/NatBigShift.lean")
  let prog := nbRegions src ++
    "def m (x : List UInt8) : List UInt8 := let (a, f) := n51 bnew bnew; let (b, g) := n53 bnew bnew; let (c, h) := n58 (len' x) bnew bnew 0; let (d, w) := n59 (len' x) bnew bnew 0; let (e, k) := w; let (u, v) := n66 bnew bnew 0; let (y, z) := n69 bnew 0; let (s, t) := n70 bnew 0; put (put (put (put (put (put (put (put (put [] f) g) h) (n55 bnew bnew)) (n56 bnew bnew)) k) v) z) t"
  pure <| match ExprSpec.emitXs prog.toUTF8.toList with
    | .ok o => s!"ACCEPTED: {o.map Prod.fst}"
    | .error e => s!"REJECTED: {e}"
