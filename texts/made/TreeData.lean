-- SPDX-License-Identifier: GPL-2.0-only
import Nano.Expr.ExprSpec
import Nano.Ownership.OwnSpec
import SparseX86
import X86K.JX86Top
import Lean
/-! The results of the stages on the tree of the text in `$TEXT`, as constants: its words `a`, slot kinds `ks` (found by trying), nano's RISC-V words `es`, the x86-64 words `ws`. Nothing here is trusted: each is proved in a file of its own (tree.sh). -/
namespace Made
open Lean Elab Command ParSpec ExprSpec OwnSpec
def cands : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (cands n).flatMap fun k => [0 :: k, 1 :: k, 2 :: k]
partial def kinds (ids : List Bool) (ps rs : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some []
  | d :: ds => (cands d.nslots).reverse.findSome? fun K => (defOk ids ps rs K d).bind fun R => (kinds (ids ++ [isId d]) (ps ++ [K.take d.npw]) (rs ++ [R]) ds).map (K :: ·)
unsafe def valuesImpl (x : List UInt8) : List (List UInt64) × List (List Nat) :=
  let p := (refParse ((DsSpec.ds ((lexN x).getD [])).getD [])).getD []
  let a := serialize p
  let es := C.e70 a C.g_999
  ([a, es, CS.abs (CS.e124 (CS.ofList es))], (kinds [] [] [] p).getD [])
@[implemented_by valuesImpl] opaque values (x : List UInt8) : List (List UInt64) × List (List Nat)
def add (n : Name) (t v : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl { name := `Made ++ n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
run_cmd do
  let some f ← (IO.getEnv "TEXT" : IO _) | throwError "TEXT is not set"
  let (vs, ks) := values (← IO.FS.readBinFile f).toList
  for (n, v) in [`a, `es, `ws].zip vs do
    add n (toTypeExpr (List UInt64)) (toExpr v)
    logInfo m!"{n}: {v.length}"
  add `ks (toTypeExpr (List (List Nat))) (toExpr ks)
end Made
