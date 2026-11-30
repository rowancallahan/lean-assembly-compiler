/- (b′) generator: emit `_tmp/genl/<tag>.lean` = `import Lean` + TinyG.lean + `Gen.genLean` for each program, and
`<tag>.names` (the lean4export list). Then: `lean <tag>.lean -o <tag>.olean`, lean4export, con-leche, GenOkF.
Run from bridge/: `lake env lean ../Testing/denotes_real/GenLean.lean`. NOT proofs. -/
import Bridge.Gen.LeanSrc
import Nano.Expr.CExpr
open ConLeche ConLeche.Frontend Bridge.Gen

def kf : Nat := 1000

def srcs : List (String × String) :=
  [("frag1", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []\n"),
   ("rdite", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then rd x 1 + 1 else len x - 3)\n"),
   ("loopl", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
   ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"),
   ("beq", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 == 7 then 1 else 2)\n")]

def main' : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok r := parseChunks [txt.toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "pre")
  let preNames := (preparePrelude pp r.decls).toList.filterMap fun d => match d with
    | .defnDecl cv _ _ | .thmDecl cv _ | .axiomDecl cv | .opaqueDecl cv _ => some cv.name | _ => none
  let tg ← IO.FS.readFile "../Testing/denotes_real/TinyG.lean"
  let tgNames := ((tg.splitOn "\n").find? (·.startsWith "--   lean4export TinyG -- ")).map (fun l => (l.drop 26).toString) |>.getD ""
  IO.FS.createDirAll "_tmp/genl"
  let progs := (srcs.filterMap fun (t, s) => (ExprSpec.emitXs s.toUTF8.toList).toOption.map (t, ·)) ++ [("C", ExprSpec.oC), ("C10", ExprSpec.oC.take 10)]
  for (tag, o) in progs do
    let (src, names) := genLean preNames kf o
    IO.FS.writeFile s!"_tmp/genl/{tag}.lean" ("import Lean\n" ++ tg ++ "\n" ++ src)
    IO.FS.writeFile s!"_tmp/genl/{tag}.names" (tgNames ++ " " ++ " ".intercalate names)
    IO.println s!"[{tag}] {names.length} generated names, {src.length} chars"
#eval main'
