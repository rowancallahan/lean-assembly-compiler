import Nano.Expr.ExprSpec
/-! DEPFREE: the `nk` sources are accepted by nano's front end (`emitXs`), by #eval (NOT a proof).
Each source is copied VERBATIM from Depfree/*.lean, plus a `m` that calls it. -/
def z1Src : String := "def z1 : Nat \u2192 Buf \u2192 Buf \u2192 UInt64 \u2192 Buf\n  | 0, s, o, p => o\n  | n + 1, s, o, p =>\n    if p < bsize s then\n      let t := bget s p;\n      let v := (if t == 1 then 1 else\n        if t == 2 then (if bget o (bget s (p + 1)) == 1 then 1 else bget o (bget s (p + 2))) else\n        if t == 3 then bget o (bget s (p + 2)) else 0);\n      z1 n s (bpush o v) (p + 3)\n    else o\ndef m (x : List UInt8) : List UInt8 := put [] (bget (z1 (len' x) bnew bnew 0) 0)"
#eval match ExprSpec.emitXs z1Src.toUTF8.toList with
  | .ok o => s!"ACCEPTED: {o.map Prod.fst}"
  | .error e => s!"REJECTED: {e}"
