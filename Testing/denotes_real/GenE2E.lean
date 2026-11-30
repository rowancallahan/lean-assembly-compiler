/- Generator end to end (run from bridge/: `lake env lean ../Testing/denotes_real/GenE2E.lean`).
For each nano source: emitXs → genProg → gen → writeAll after the general prelude (tinys.ndjson minus the
growth steps' test-program records) → con-leche's parse → GenOkS/GenOkP/GenOkC. Writes gen_<name>.ndjson to
bridge/_tmp/gen/; then run accept_gen.sh (the con-leche binary). NOT proofs. -/
import Bridge.Gen.Write
import Bridge.Gen.Prog
import Bridge.Gen.Check
import Bridge.Gen.LiftRef
import Bridge.Main
open ConLeche ConLeche.Frontend Bridge.Gen Bridge.Real Bridge.Real.Engine

def parseDs (s : String) : IO (Array Declaration) := do
  let .ok r := parseChunks [s.toUTF8] | throw (IO.userError "parse failed")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude failed")
  return preparePrelude pre r.decls

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def preludeLines : IO (Array String) := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinys.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq", "f", "f_eq", "lp", "lp_zero", "lp_succ"])
  ioE "dropDecls" (dropDecls lines ids)

def K : Nat := 100000

def runOne (pre : Array String) (tag : String) (o : List (String × ExprSpec.X × ExprSpec.X)) (N : Norm) : IO Unit := do
  let some (defs, eqns) := genProg N o | IO.println s!"[{tag}] genProg: unsupported"; return
  let out ← ioE "writeAll" (writeAll pre (gen 1000 defs eqns))
  IO.FS.createDirAll "_tmp/gen"
  IO.FS.writeFile s!"_tmp/gen/gen_{tag}.ndjson" out
  let ds ← parseDs out
  let ok := GenOkC K (defs.map Defn.head) (eqns.map Eqn.thm) ds
  -- acceptance: the con-leche binary (accept_gen.sh); `checkDecls` by #eval takes ~1 min per export
  IO.println s!"[{tag}] {defs.length} defs, {eqns.length} eqns; GenOkS = {GenOkS (defs.map Defn.head) (eqns.map Eqn.thm) ds}, GenOkP = {GenOkP K (defs.map Defn.head) (eqns.map Eqn.thm)}, GenOkC = {ok}"
  if !ok then
    IO.println s!"  preOk {preOk ds}; heads {(defs.map Defn.head).map fun p => (hasDefn ds p, headSc p.2)}"
    IO.println s!"  thms {(eqns.map Eqn.thm).map fun t => (hasThm ds t, t.ok (genTab (defs.map Defn.head)) NanoLDen.eqs K)}"

def srcs : List (String × String) :=
  [("tiny", "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n"),
   ("arith", "def m (x : List UInt8) : List UInt8 :=\n  put [] (rd x 0 * 3 + 7)\n"),
   ("ite", "def m (x : List UInt8) : List UInt8 :=\n  put [] (if rd x 0 < 5 then 1 else 2)\n"),
   ("len", "def m (x : List UInt8) : List UInt8 :=\n  put [] (len x)\n"),
   ("sub", "def m (x : List UInt8) : List UInt8 :=\n  put [] (rd x 0 - 3)\n"),
   ("let", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; put [] (y * 3 + y)\n"),
   ("let2", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; let z := y * y; put (put [] z) (z + y)\n"),
   ("pairret", "def g (a : UInt64) : UInt64 × UInt64 := (a + 1, a * 2)\ndef m (x : List UInt8) : List UInt8 := let (u, v) := g (rd x 0); put [] (u + v)\n"),
   ("loopl", "def lp : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lp n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lp 3 x (rd x 1))\n"),
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n")]

def main' : IO Unit := do
  let pre ← preludeLines
  for (tag, s) in srcs do
    match ExprSpec.emitXs s.toUTF8.toList with
    | .ok o => runOne pre tag o (liftRef o)
    | .error _ => IO.println s!"[{tag}] emit failed"
  runOne pre "calls" NanoC.oC liftId
  runOne pre "loop" NanoF.oF liftId
#eval main'
