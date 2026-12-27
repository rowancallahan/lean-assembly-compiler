/- `Close.PreOk` and the conjuncts of the program check on the GenFragE2E programs, by #eval (NOT a proof). Prelude:
tinyg.ndjson minus `m`/`m_eq`, plus `Close.preludeX`. From bridge/: `lake env lean ../Testing/denotes_real/CloseE2E.lean`. -/
import Bridge.Close.Final
import Bridge.Close.ProgCkEmit
import Bridge.Close.Prelude
import Bridge.Close.PreludeX
import Bridge.Gen.Write
open Bridge.Real.NanoDen (nm)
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
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, rd x 1 + 3); put [] (u * v + u)\n"),
   ("pairs", "def g (a : UInt64) : UInt64 × UInt64 := (a + 1, a * 2)\ndef m (x : List UInt8) : List UInt8 := let (u, v) := g (rd x 0); put [] (u + v)\n"),
   ("tiny", "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n"),
   ("let2", "def m (x : List UInt8) : List UInt8 := let y := rd x 0; let z := y * y; put (put [] z) (z + y)\n"),
   ("calls", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) + g 2)\n"),
   ("pite", "def m (x : List UInt8) : List UInt8 := let (u, v) := (if rd x 0 < 5 then (rd x 1, rd x 3 + 2) else (rd x 4 + 3, rd x 2)); put [] (u + v)\n"),
   ("loop", "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"),
   ("loopl", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
   ("loopi", "def li : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => li n (if a < 100 then a + 7 else a)\ndef m (x : List UInt8) : List UInt8 := put [] (li 5 (rd x 0))\n"),
   ("clash", "def f (a : UInt64) : UInt64 := a * 3\ndef idn (a : UInt64) : UInt64 := f a + 1\ndef m (x : List UInt8) : List UInt8 := put [] (idn (rd x 0))\n"),
   ("ddite", "def m (x : List UInt8) : List UInt8 := put [] (if (if rd x 0 < 3 then 1 else rd x 1) < 5 then 1 else 2)\n"),
   ("ddbeq", "def m (x : List UInt8) : List UInt8 := put [] (if (if rd x 0 < 3 then 1 else rd x 1) == (if rd x 2 == 4 then 9 else 5) then rd x 2 else 7)\n"),
   ("beq", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 == 5 then rd x 1 else 7)\n"),
   ("asc", "def m (x : List UInt8) : List UInt8 := let s : UInt64 := if rd x 0 == 5 then 0 else 1; put [] (rd x 1 + s)\n")]

def main' : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let preL ← ioE "dropDecls" (dropDecls lines ids)
  let .ok r := parseChunks [("\n".intercalate preL.toList).toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "prelude")
  let pre := preparePrelude pp (r.decls ++ preludeX.toArray)
  let decN := nm "Decidable"
  IO.println s!"pre: {pre.size} decls; PreOk {PreOk pre}; preOkM {preOkM pre}; preCasesB {preCasesB pre}; deq stored {deqThms.all (hasThm pre)}; Decidable block {IndHeads.blocksOk pre [((decN, decHead), [])]}"
  for (tag, src) in srcs do
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => IO.println s!"[{tag}] emit failed"
    | .ok o0 =>
      let o := renameProg o0
      let R := groupsOf kf o
      let tabF := closeTab (progHeadsF kf o)
      let L := genClose kf o
      IO.println s!"[{tag}] groups {L.length}; deqB {deqB tabF fragEqs K}; orig {o.all (fun e => defIn R (trName e.1) (Bridge.Real.tr (genDef e.1 e.2.1 e.2.2).1.ty) (Bridge.Real.tr (genDef e.1 e.2.1 e.2.2).1.val))}; fresh {(recNames R).all (fun n => !preName n)}; nodup {decide (recNames R).Nodup}; hd {R.all (fun g => g.all (hdB tabF))}; allSuf {allSuf tabF fragEqs K (sigOf o) kf R L}; thmOk {(fragThms kf o).all (fun t => t.ok tabF fragEqs K)}; kb {kbOkB tabF (fragThms kf o)}; ProgCkN {ProgCkN K kf o0}; ProgCkE {ProgCkE K kf o0}"
#eval main'

-- the prelude as `Close.closePre` defines it: the same stream as above, and PreOk holds on it
#eval show IO Unit from do
  let bytes ← IO.FS.readBinFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok pre := closePre bytes | throw (IO.userError "closePre failed")
  unless PreOk pre do throw (IO.userError "PreOk (closePre tinyg) = false")
  IO.println s!"closePre: {pre.size} decls; PreOk true"
