/- `Gen.genFrag` end to end (run from bridge/: `lake env lean ../Testing/denotes_real/GenFragE2E.lean`, then the
con-leche binary on _tmp/genf/*.ndjson). Prelude: tiny{g,s}.ndjson minus `m`/`m_eq` (+ the written buffer defs
when tinyg.ndjson is absent). Prints each part of `GenOkF`. NOT proofs. -/
import Bridge.Gen.Frag
import Bridge.Gen.Write
import Bridge.Gen.BufPrelude
open ConLeche ConLeche.Frontend Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm Bridge.Real.VType

def parseDs (s : String) : IO (Array Declaration) := do
  let .ok r := parseChunks [s.toUTF8] | throw (IO.userError "parse failed")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude failed")
  return preparePrelude pre r.decls

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def K : Nat := 100000
def kf : Nat := 1000

def srcs : List (String × String) :=
  [("frag0", "def m (x : List UInt8) : List UInt8 := []\n"),
   ("frag1", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []\n"),
   ("frag2", "def lq : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => let b := a + 1; lq n (b * 2)\ndef m (x : List UInt8) : List UInt8 := let r := lq 5 7; []\n"),
   ("rdite", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then rd x 1 + 1 else len x - 3)\n"),
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"),
   ("pairs", "def g (a : UInt64) : UInt64 × UInt64 := (a + 1, a * 2)\ndef m (x : List UInt8) : List UInt8 := let (u, v) := g (rd x 0); put [] (u + v)\n"),
   ("tiny", "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n"),
   ("arith", "def m (x : List UInt8) : List UInt8 :=\n  put [] (rd x 0 * 3 + 7)\n"),
   ("let", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; put [] (y * 3 + y)\n"),
   ("let2", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; let z := y * y; put (put [] z) (z + y)\n"),
   ("calls", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) + g 2)\n"),
   ("loop", "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"),
   ("loopl", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n")]

def main' : IO Unit := do
  let haveG ← System.FilePath.pathExists "../Testing/denotes_real/tinyg.ndjson"
  let txt ← IO.FS.readFile (if haveG then "../Testing/denotes_real/tinyg.ndjson" else "../Testing/denotes_real/tinys.ndjson")
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let pre ← ioE "dropDecls" (dropDecls lines ids)
  IO.println s!"prelude: {if haveG then "tinyg" else "tinys + written buffer defs"}"
  IO.FS.createDirAll "_tmp/genf"
  let preDs ← parseDs ("\n".intercalate pre.toList)
  let preNames := preDs.toList.filterMap fun d => match d with
    | .defnDecl cv _ _ | .thmDecl cv _ | .axiomDecl cv | .opaqueDecl cv _ => some cv.name | _ => none
  for (tag, src) in srcs do
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => IO.println s!"[{tag}] emit failed"
    | .ok o =>
      let recs := (if haveG then [] else bufDecls) ++ genFrag preNames kf o
      let out ← ioE "writeAll" (writeAll pre recs)
      IO.FS.writeFile s!"_tmp/genf/{tag}.ndjson" out
      let ds ← parseDs out
      let ph := progHeadsF kf o
      IO.println s!"[{tag}] {(allEqs kf o).length} eqs; preOkF {preOkF ds} (defs {(NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).all (hasDefn ds)}, eqPin {eqPin ds}, eqHeadOk {eqHeadOk}, missing defs {((NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).filter (!hasDefn ds ·)).map (·.1)}, thms {(NanoRDen.opEqT :: bufEqT :: Bridge.GenTabs.thmsAll).all (hasThm ds)}, pin {Bridge.natPin ds}, blocks {IndHeads.blocksOk ds fragBlocks}); heads {ph.all fun p => hasDefn ds p && headSc p.2 && p.2.ps.isEmpty}; eqs in {(allEqs kf o).all (hasThm ds)}; Thm.ok {(fragThms kf o).all fun t => t.ok (fragTab ph) fragEqs K}; sigFlat {Bridge.GenMain.sigFlatB o}; progOkB {progOkB kf o} (entries {o.all (entryOkB (sigOf o) kf)}, prim {o.all (fun e => VType.primSig e.1 == none)}, res {VType.resNames.all (fun n => (o.lookup n).isNone)}, main {VType.xsh (sigOf o) kf [.ls] NanoTiny.mainX == some .ls}); kb {kbOkB (fragTab ph) (fragThms kf o)}; GenOkF {GenOkF K kf o ds}"
      IO.println s!"  missing prelude thms: {((NanoRDen.opEqT :: bufEqT :: Bridge.GenTabs.thmsAll).filter (!hasThm ds ·)).map (·.n)}"
#eval main'
