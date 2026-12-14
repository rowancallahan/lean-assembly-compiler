/- GenOkF on the (b′) exports Testing/denotes_real/genl/<tag>.ndjson (lean4export of the Gen.LeanSrc output; see genl/
RESULTS.txt for con-leche). Run from bridge/: `lake env lean ../Testing/denotes_real/GenOkGenl.lean`. NOT proofs. -/
import Bridge.Gen.Frag
open ConLeche ConLeche.Frontend Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm Bridge.Real.VType

def kf : Nat := 1000
def K : Nat := 100000

def srcs : List (String × String) :=
  [("frag1", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []\n"),
   ("rdite", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then rd x 1 + 1 else len x - 3)\n"),
   ("loopl", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"),
   ("beq", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 == 7 then 1 else 2)\n")]

def main' : IO Unit := do
  let .ok pp := builtinPreludeE | throw (IO.userError "pre")
  for (tag, s) in srcs do
    let .ok o := ExprSpec.emitXs s.toUTF8.toList | IO.println s!"[{tag}] emit failed"
    let bytes ← IO.FS.readBinFile s!"../Testing/denotes_real/genl/{tag}.ndjson"
    let .ok r := parseChunks [bytes] | throw (IO.userError "parse")
    let ds := preparePrelude pp r.decls
    let ph := progHeadsF kf o
    let missing := (allEqs kf o).filter (!hasThm ds ·)
    IO.println s!"[{tag}] preOkF {preOkF ds}; heads {ph.all fun p => hasDefn ds p && headSc p.2 && p.2.ps.isEmpty} (missing {(ph.filter (!hasDefn ds ·)).map (·.1)}); eqs in {(allEqs kf o).all (hasThm ds)} (missing {missing.map (·.n) |>.take 5}); Thm.ok {(fragThms kf o).all fun t => t.ok (fragTab ph) fragEqs K}; progOkB {progOkB kf o}; sigFlat {Bridge.GenMain.sigFlatB o}; kb {kbOkB (fragTab ph) (fragThms kf o)}; GenOkF = {GenOkF K kf o ds}"
#eval main'
