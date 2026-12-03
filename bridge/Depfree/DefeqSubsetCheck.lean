import Nano.Expr.ExprSpec
/-! DEPFREE defeq pilot (FABLE): SubsetCheck.lean plus Depfree/DefeqB.lean (`e60`), run: `lake env lean Depfree/DefeqSubsetCheck.lean`.
DEPFREE: the `nk` sources are accepted by nano's front end (`emitXs`), by #eval (NOT a proof).
The text checked is read from Depfree/LevelArena.lean and LevelSubst.lean (the `-- nk:begin` … `-- nk:end` regions, in order), so it is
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
  let mut src := ""
  for f in ["Depfree/LevelArena.lean", "Depfree/LevelSubst.lean", "Depfree/LevelSimp.lean", "Depfree/LevelLeq.lean", "Depfree/LevelEq.lean", "Depfree/LevelSS.lean", "Depfree/LevelLeqFull.lean", "Depfree/LevelEquiv.lean", "Depfree/ExprArena.lean", "Depfree/ExprILP.lean", "Depfree/ExprPred.lean", "Depfree/HTab.lean", "Depfree/Intern.lean", "Depfree/ExprIntern.lean", "Depfree/ILPIntern.lean", "Depfree/EnvTab.lean", "Depfree/KnotB.lean", "Depfree/DefeqB.lean"] do
    src := src ++ (← IO.FS.readFile f)
  let prog := nkRegions src ++
    "def m (x : List UInt8) : List UInt8 := let (o, d) := z3 (len' x) bnew bnew bnew bnew bnew 0 0; let (q, f) := z6 (len' x) bnew bnew bnew 0 0; put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put [] (bget (z1 (len' x) bnew bnew 0) 0)) (bget (z2 (len' x) bnew bnew bnew 0) 0)) (bget o 0)) (bget q 0)) (y8 (len' x) bnew bnew 0 0 0 0 9223372036854775808 10000 0)) (y9 (len' x) bnew bnew 0 0 0)) (let (b, q) := s11 bnew 0 0 0 0; let (u, y) := q; y)) (y12 (len' x) bnew 0 bnew 0 0 0 0 9223372036854775808 10000 0)) (q17 bnew 0 0 0)) (let (b, q) := x21 bnew bnew 0 0 0 0 0 0; let (u, y) := q; y)) (bget (x25 bnew bnew bnew 0 0) 0)) (bget (z26 (len' x) bnew bnew 0) 0)) (bget (z27 (len' x) bnew bnew 0) 0)) (bget (z28 (len' x) bnew bnew 0) 0)) (bget (z29 (len' x) bnew bnew bnew 0) 0)) (bget (z30 (len' x) bnew bnew bnew 0) 0)) (y31 (len' x) bnew 0 0 0 (h31 8 0 0 0))) (bget (w31 bnew 0 0 0 0 0) 0)) (let (a, q) := m32 bnew bnew 0 8 0 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := x37 bnew bnew bnew bnew 0 8 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := x34 bnew bnew bnew 0 8 0 0 0 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c39 bnew bnew 0 bnew bnew 0 8 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c40 bnew bnew 0 bnew bnew 0 8 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c41 bnew bnew 0 bnew bnew 0 8 0 0 0; let (b, y) := q; let (u, v) := y; v)) (n43 bnew bnew 0 0)) (p42 bnew bnew 0 0 0)) (t44 bnew bnew 0 0 0)) (bget (a45 (len' x) bnew 0 bnew) 0)) (i46 bnew bnew 0 bnew 0)) (k46 bnew bnew 0 bnew 0)) (u46 bnew bnew 0 bnew 0)) (e46 bnew bnew 0 bnew 0)) (g47 (len' x) bnew 0 0)) (n47 (len' x) bnew 0 0)) (l47 (len' x) bnew 0 0)) (bget (v47 (len' x) bnew 0 0 0 bnew) 0)) (let (a, q) := b47 (len' x) (bnew, bnew, 0, 0) 8 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := k48 (len' x) bnew bnew 0 bnew 0 0 0 0 0 0 0 0 0 0 (bnew, bnew, bnew, 0, 0); let (b, r) := q; let (c, y) := r; let (u, v) := y; v)) (let (a, q) := e60 (len' x) bnew bnew 0 bnew 0 0 0 0 0 0 0 (bnew, bnew, bnew, 0, 0); let (b, r) := q; let (c, y) := r; let (u, v) := y; v)"
  pure <| match ExprSpec.emitXs prog.toUTF8.toList with
    | .ok o => s!"ACCEPTED: {o.map Prod.fst}"
    | .error e => s!"REJECTED: {e}"
