/- CLOSE-B-ITE: the six `*_gen` statements of `Bridge.Close.Ite` against the export (tinyg.ndjson), up to binder
data (`resetMeta`), by #eval (NOT a proof). Run from bridge/: `lake env lean ../Testing/denotes_real/CheckIteGen.lean`.
Fails (throws) on any mismatch. -/
import Bridge.Close.Ite
open ConLeche ConLeche.Frontend Bridge.Close
open Bridge.Real.NanoDen (nm)

def gens : List (String × Expr) :=
  [("ite_lt_gen", iteLtGen), ("ite_ltN_gen", iteLtNGen), ("ite_beq_gen", iteBeqGen), ("ite_beqN_gen", iteBeqNGen),
   ("cond_t_gen", condTGen), ("cond_f_gen", condFGen)]

def chkGens : IO Unit := do
  let bytes ← IO.FS.readBinFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok r := parseChunks [bytes] | throw (IO.userError "parse")
  for (n, e) in gens do
    let hit := r.decls.any fun
      | .thmDecl cv _ => cv.name == nm n && cv.levelParams.isEmpty && cv.type.resetMeta == e
      | _ => false
    unless hit do throw (IO.userError s!"MISMATCH {n}")
  IO.println s!"ok {gens.length}"
#eval chkGens
