/- Bridge.Close.PreNames (CLOSE-B): `closeName`, which names a program's records may have. -/
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche

def nameRoot : Name → Option String
  | .str .anonymous s => some s
  | .str p _ => nameRoot p
  | .num p _ => nameRoot p
  | .anonymous => none

def iteRoots : List String := ["ite_lt", "ite_ltN", "ite_beq", "ite_beqN", "cond_t", "cond_f"]

/-- **a name the program's records may have**: under `nanoProg` (the renamed defs, `Close.renameProg`), the
entry `m`, the aux names `k.…`/`kb.…`, or an `ite` instance at a pair shape (`ite_lt.p_…`). The prelude has no such
name (`PreOk`), so the records are fresh by construction. -/
def closeName (n : Name) : Bool :=
  match nameRoot n with
  | some r => ["nanoProg", "m", "k", "kb"].contains r || (iteRoots.contains r && match n with
      | .str (.str .anonymous _) suf => suf.startsWith "p_"
      | _ => false)
  | none => false

end Bridge.Close
