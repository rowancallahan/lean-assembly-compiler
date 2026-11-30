/- (b′) the compiler C as chunk modules (Lean ran out of memory on the single 9 MB file): `_tmp/genc/GenC_0.lean` =
`import Lean` + TinyG.lean + `gen_vdef`; `GenC_<i>.lean` = `import GenC_<i-1>` + the blocks of 20 emitted defs (each def,
its new aux defs and equations); `GenC.names` the lean4export list. Build: `build_genc.sh`. Run from bridge/:
`lake env lean ../Testing/denotes_real/GenLeanC.lean`. NOT proofs. -/
import Bridge.Gen.LeanSrc
import Nano.Expr.CExpr
open ConLeche ConLeche.Frontend Bridge.Gen

def kf : Nat := 1000
def chunk : Nat := 20

def main' : IO Unit := do
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok r := parseChunks [txt.toUTF8] | throw (IO.userError "parse")
  let .ok pp := builtinPreludeE | throw (IO.userError "pre")
  let preNames := (preparePrelude pp r.decls).toList.filterMap fun d => match d with
    | .defnDecl cv _ _ | .thmDecl cv _ | .axiomDecl cv | .opaqueDecl cv _ => some cv.name | _ => none
  let tg ← IO.FS.readFile "../Testing/denotes_real/TinyG.lean"
  let tgNames := ((tg.splitOn "\n").find? (·.startsWith "--   lean4export TinyG -- ")).map (fun l => (l.drop 26).toString) |>.getD ""
  IO.FS.createDirAll "_tmp/genc"
  let hdr := "set_option linter.all false\nset_option maxHeartbeats 0\n"
  IO.FS.writeFile "_tmp/genc/GenC_0.lean" ("import Lean\n" ++ hdr ++ tg ++ "\n" ++ gen_vdefSrc)
  let bs := genLeanBlocks preNames kf ExprSpec.oC
  let n := (bs.length + chunk - 1) / chunk
  for i in List.range n do
    let part := (bs.drop (i * chunk)).take chunk
    IO.FS.writeFile s!"_tmp/genc/GenC_{i + 1}.lean" (s!"import GenC_{i}\n" ++ hdr ++ String.join (part.map (·.1)))
  IO.FS.writeFile "_tmp/genc/GenC.names" (tgNames ++ " " ++ " ".intercalate (bs.flatMap (·.2)))
  IO.FS.writeFile "_tmp/genc/LAST" s!"GenC_{n}"
  IO.println s!"C: {bs.length} defs in {n} chunks, {(bs.flatMap (·.2)).length} generated names"
#eval main'
