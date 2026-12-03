/- G5 probe (G5_DESIGN.md §3): non-tail self-calls in a fuel loop through the Close checks and con-leche.
First run (before the front end): the X of the tail loop was patched by hand (`patch`): v1 `lr n x a + 1`, v2
`lr n x a + lr n x 1` (v2 = Lean's own `eq_def` term for that source, checked with lean_side.sh).
Re-run (HALT-2, after emitSelf): the X now comes from `emitXs` on the G5 SOURCES themselves: v1, v2 (and checked equal
to the patched terms), v3 a buffer-result recursion, v4 a pair-result recursion. Prints the CloseE2E conjuncts and
GenFragE2E's `GenOkF`, and writes _tmp/g5/v{1..4}.ndjson for `con-leche --verified`.
Run from bridge/: `lake env lean ../Testing/denotes_real/G5Probe.lean`. NOT a proof. -/
import Bridge.Close.LoopDemo
import Bridge.Close.Final
import Bridge.Close.ProgCkEmit
import Bridge.Close.Prelude
import Bridge.Close.PreludeX
import Bridge.Gen.Frag
import Bridge.Gen.Write
import Bridge.Gen.BufPrelude
open ConLeche ConLeche.Frontend Bridge.Close Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm Bridge.Real.VType ExprSpec
open Bridge.Real.NanoDen (nm)

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")
def parseDs (s : String) : IO (Array Declaration) := do
  let .ok r := parseChunks [s.toUTF8] | throw (IO.userError "parse failed")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude failed")
  return preparePrelude pre r.decls
def K : Nat := 100000
def kf : Nat := 1000

def src : String := "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"

/-- variant 1: `lr n x a + 1`; variant 2: `lr n x a + lr n x 1` (two non-tail self-calls) -/
def patch (vr : Nat) : X → Option X
  | .lam t1 (.lam t2 (.lam t3 (.app (.app (.app (.app co mot) f) z) (.lam tn
      (.app (.app (.app self n') x') (.app (.app hadd a') one)))))) =>
    let body := if vr = 1 then .app (.app hadd (.app (.app (.app self n') x') a')) one
      else .app (.app hadd (.app (.app (.app self n') x') a')) (.app (.app (.app self n') x') one)
    some (.lam t1 (.lam t2 (.lam t3 (.app (.app (.app (.app co mot) f) z) (.lam tn body)))))
  | _ => none

def oP (vr : Nat) : Option (List (String × X × X)) := do
  let o ← (emitXs src.toUTF8.toList).toOption
  match o with
  | [(n, ty, v), mm] => let v' ← patch vr v; pure [(n, ty, v'), mm]
  | _ => none

/-- the G5 sources (emitXs on them, no patching) -/
def srcG (vr : Nat) : String :=
  let m := "def m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"
  if vr = 1 then "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x a + 1\n" ++ m
  else if vr = 2 then "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x a + lr n x 1\n" ++ m
  else if vr = 3 then "def lr : Nat → List UInt8 → Buf → UInt64 → Buf\n  | 0, x, b, a => b\n  | n + 1, x, b, a => bpush (lr n x b (a + 1)) (rd x a)\n" ++
    "def m (x : List UInt8) : List UInt8 := put [] (bsize (lr 3 x bnew 0))\n"
  else "def lr : Nat → List UInt8 → UInt64 → UInt64 × UInt64\n  | 0, x, a => (a, 1)\n  | n + 1, x, a => let (u, v) := lr n x (a + 1); (v, u + v)\n" ++
    "def m (x : List UInt8) : List UInt8 := let (u, v) := lr 3 x 0; put [] (u + v)\n"

def oG (vr : Nat) : Option (List (String × X × X)) := (emitXs (srcG vr).toUTF8.toList).toOption

def main' : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let preL ← ioE "dropDecls" (dropDecls lines ids)
  let preDs ← parseDs ("\n".intercalate preL.toList)
  let preNames := preDs.toList.filterMap fun d => match d with
    | .defnDecl cv _ _ | .thmDecl cv _ | .axiomDecl cv | .opaqueDecl cv _ => some cv.name | _ => none
  IO.FS.createDirAll "_tmp/g5"
  for vr in [1, 2, 3, 4] do
    let some o0 := oG vr | IO.println s!"[v{vr}] emitXs failed"
    let tag := s!"v{vr}"
    if vr ≤ 2 then IO.println s!"[{tag}] emitXs = patched (Lean's eq_def for v2): {(oP vr).map (fun p => p.map (·.2.2) == o0.map (·.2.2))}"
    -- CloseE2E conjuncts
    let o := renameProg o0
    let R := groupsOf kf o
    let tabF := closeTab (progHeadsF kf o)
    let L := genClose kf o
    IO.println s!"[{tag}] loopCkB {loopCkB 1000 o0 "lr"}; groups {L.length}; deqB {deqB tabF fragEqs K}; orig {o.all (fun e => defIn R (trName e.1) (Bridge.Real.tr (genDef e.1 e.2.1 e.2.2).1.ty) (Bridge.Real.tr (genDef e.1 e.2.1 e.2.2).1.val))}; hd {R.all (fun g => g.all (hdB tabF))}; allSuf {allSuf tabF fragEqs K (sigOf o) kf R L}; thmOk {(fragThms kf o).all (fun t => t.ok tabF fragEqs K)}; kb {kbOkB tabF (fragThms kf o)}; ProgCkN {ProgCkN K kf o0}; ProgCkE {ProgCkE K kf o0}"
    -- con-leche input (GenFragE2E route)
    let recs := genFrag preNames kf o0
    let out ← ioE "writeAll" (writeAll preL recs)
    IO.FS.writeFile s!"_tmp/g5/{tag}.ndjson" out
    let ds ← parseDs out
    IO.println s!"  GenOkF {GenOkF K kf o0 ds}; progOkB {progOkB kf o0}"
#eval main'
