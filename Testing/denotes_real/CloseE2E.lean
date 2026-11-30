/- CLOSE-B: `Close.CloseOk` on the GenFragE2E programs, by #eval (NOT a proof). Prelude: tinyg.ndjson minus `m`/`m_eq`,
plus `Close.preludeX`. Run from bridge/: `lake env lean ../Testing/denotes_real/CloseE2E.lean`. Prints each conjunct. -/
import Bridge.Close.Gen
import Bridge.Close.PreludeX
import Bridge.Gen.Write
open ConLeche ConLeche.Frontend Bridge.Close Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm Bridge.Real.VType

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def K : Nat := 100000
def kf : Nat := 1000

def srcs : List (String × String) :=
  [("frag0", "def m (x : List UInt8) : List UInt8 := []\n"),
   ("frag1", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []\n"),
   ("rdite", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then rd x 1 + 1 else len x - 3)\n"),
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"),
   ("pairs", "def g (a : UInt64) : UInt64 × UInt64 := (a + 1, a * 2)\ndef m (x : List UInt8) : List UInt8 := let (u, v) := g (rd x 0); put [] (u + v)\n"),
   ("tiny", "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n"),
   ("let2", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; let z := y * y; put (put [] z) (z + y)\n"),
   ("calls", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) + g 2)\n")]

def main' : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let preL ← ioE "dropDecls" (dropDecls lines ids)
  let .ok r := parseChunks [("\n".intercalate preL.toList).toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "prelude")
  let pre := preparePrelude pp (r.decls ++ preludeX.toArray)
  IO.println s!"pre: {pre.size} decls; preOkM {preOkM pre}; preCasesB {preCasesB pre}"
  for (tag, src) in srcs do
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => IO.println s!"[{tag}] emit failed"
    | .ok o =>
      let R := recsOf kf o
      let tabF := fragTab (progHeadsF kf o)
      let L := genClose kf o
      let bad := (List.range L.length).filter fun i =>
        !kindB (tabB tabF ((L.drop i).map RK.toRec)) fragEqs K (sigOf o) kf R (L.getD i (.aux ⟨.anonymous, [], .zero, .bvar 0, .bvar 0, .bvar 0⟩ .anonymous .abbrev))
      IO.println s!"[{tag}] recs {L.length}; fresh {freshB pre (recNames R)}; nodup {decide (recNames R).Nodup}; hd {R.all (hdB tabF)}; allSuf {allSuf tabF fragEqs K (sigOf o) kf R L} (bad {bad.map fun i => (L.getD i (.aux ⟨.anonymous, [], .zero, .bvar 0, .bvar 0, .bvar 0⟩ .anonymous .abbrev)).toRec.k}); heads {(progHeadsF kf o).all (fun p => (recNames R).contains p.1)}; eqs {(allEqs kf o).all (fun t => hasThm pre t || R.any fun r => r.n == t.n && r.stmt == t.stmt)} (missing {((allEqs kf o).filter (fun t => !(hasThm pre t || R.any fun r => r.n == t.n && r.stmt == t.stmt))).map (·.n)}); orig {o.all (fun e => R.any fun r => r.k == trName e.1 && r.T == Bridge.Real.tr e.2.1 && r.v == Bridge.Real.tr e.2.2)}; thmOk {(fragThms kf o).all (fun t => t.ok tabF fragEqs K)}; prog {progOkB kf o}; flat {Bridge.GenMain.sigFlatB o}; kb {kbOkB tabF (fragThms kf o)}; CloseOk {CloseOk K kf o pre}"
#eval main'
