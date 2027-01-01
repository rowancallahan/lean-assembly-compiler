-- SPDX-License-Identifier: GPL-2.0-only
import SparseParser
import SparseX86
import X86K.XTop
import Lean
/-! The results of the stages of nano's x86-64 compiler on the text in the file `$TEXT`, as constants. Nothing here is trusted: each is proved equal to its stage in a file of its own (run.sh). Run by the elaborator, not by the kernel. -/
namespace Made
open Lean Elab Command
unsafe def valuesImpl (x : List UInt8) : List (Name × List UInt64) :=
  let ts := C.s10 x
  let tt := C.t10 ts
  let ps := CS.abs (CS.v99 (CS.ofList tt) 1)
  let us := C.u10 ps
  let os := C.o41 us
  let es := C.e70 os C.g_999
  [(`ts, ts), (`tt, tt), (`ps, ps), (`us, us), (`os, os), (`es, es), (`ws, CS.abs (CS.e124 (CS.ofList es)))]
@[implemented_by valuesImpl] opaque values (x : List UInt8) : List (Name × List UInt64)
def add (n : Name) (t : Expr) (v : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl { name := `Made ++ n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
run_cmd do
  let some f ← (IO.getEnv "TEXT" : IO _) | throwError "TEXT is not set"
  let x := (← IO.FS.readBinFile f).toList
  add `src (toTypeExpr (List UInt8)) (toExpr x)
  for (n, v) in values x do
    add n (toTypeExpr (List UInt64)) (toExpr v)
    logInfo m!"{n}: {v.length}"
end Made
