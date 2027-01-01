/- Bridge.Close.Prelude (CLOSE-B): **the fixed prelude, in one place.**

The prelude stream `pre` of the checker-free theorem (`Close.close_frag`, `Joint.nano_close`) is
`closePre tinyg`, where `tinyg` is the bytes of Testing/denotes_real/tinyg.ndjson (8 133 799 bytes, sha256
b3d8d7fac49d10b0…; before Nat step 4 f5f477aa0732be0b…, keep_round1_rc3: tinyg-v4 @840de28 + the A3/A4 `^^^` `/` `%` lemmas + the rc3 UInt64 `==` instance; the lean4export of Testing/denotes_real/TinyG.lean, test heads in
`NanoTest`):
* parsed by con-leche's `parseChunks`;
* with the records of `m` and `m_eq` dropped (the program supplies its own `m`);
* followed by `Close.preludeX` (pcases_mk, nrec_zero, nrec_succ, deq_u64_eq, deq_nat_eq, deceq_bool, bool_sep);
* prepared by con-leche's `preparePrelude` with its built-in prelude index.
It is checked once, with pins `closePins` in mode `.verified`. That single check is the hypothesis `PreludeOk.acc`, and the
prelude-only Bool `PreOk` is computed on the same stream. -/
import Bridge.Close.PreludeX
import ConLeche.Frontend.ExportC
import ConLeche.Frontend.Prelude
import ConLeche.Frontend.Prepare

namespace Bridge.Close
open ConLeche ConLeche.Frontend

def closePins : List NatOpPinSet := natOpPinSets

/-- the names whose records the prelude drops -/
def dropNames : List Name := [.str .anonymous "m", .str .anonymous "m_eq"]

def declName? : Declaration → Option Name
  | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv => some cv.name
  | _ => none

/-- **the prelude stream** from the bytes of tinyg.ndjson -/
def closePre (tinyg : ByteArray) : Except String (Array Declaration) :=
  match parseChunks [tinyg], builtinPreludeE with
  | .ok r, .ok pp =>
    .ok (preparePrelude pp (r.decls.filter (fun d => !((declName? d).map dropNames.contains).getD false) ++
      preludeX.toArray))
  | _, _ => .error "closePre: parse or prelude index failed"

end Bridge.Close
