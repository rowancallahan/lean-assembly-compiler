/- MathE2E: the headline's hypothesis `ExprSpec.emitXs src = .ok o` holds for the math-library programs (calc.lean and
examples/*.lean, each with Nano/Lib/Math.lean prepended and the `--` lines dropped), and the bridge's Bool checks
`ProgCkN` / `ProgCkE` evaluate to true on them, as CloseE2E.lean does for its fragments. By #eval, NOT a proof.
Run from bridge/: `lake env lean --load-dynlib=.lake/packages/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so ../Testing/nano/lib/MathE2E.lean` (the code of con-leche's `natHash`). Fails (throws) on the first rejection or false. -/
import Bridge.Close.Final
import Bridge.Close.ProgCkEmit
open Bridge.Close

def K : Nat := 100000
def kf : Nat := 1000

def nanoSrc (lib prog : String) : String :=
  "\n".intercalate (((lib ++ prog).splitOn "\n").filter fun l => !l.startsWith "--")

#eval show IO Unit from do
  let lib ← IO.FS.readFile "../Nano/Lib/Math.lean"
  let ex ← System.FilePath.readDir "../Testing/nano/lib/examples"
  let files := #["../Testing/nano/lib/calc.lean"] ++
    ((ex.map (·.path.toString)).filter (·.endsWith ".lean")).qsort (· < ·)
  for f in files do
    let src := nanoSrc lib (← IO.FS.readFile f)
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => throw (IO.userError s!"MathE2E: emitXs rejects {f}")
    | .ok o =>
      let n := ProgCkN K kf o
      let e := ProgCkE K kf o
      IO.println s!"{f}: emitXs ok, {o.length} defs; ProgCkN {n}; ProgCkE {e}"
      if !(n && e) then throw (IO.userError s!"MathE2E: ProgCk false on {f}")
  IO.println s!"MathE2E: {files.size} programs, emitXs ok, ProgCkN and ProgCkE true"
