/- Bridge.Gen.MainSig: every source the front end accepts has the main `m : List UInt8 → List UInt8` in its table
(emitXs checks the main's signature; `ExprSpec.emitXs_lookup_m`), so `progOnly_all`'s `hmain` is discharged. -/
import Bridge.GenNorm
import Nano.Expr.EmitInv

namespace Bridge.Gen.MainSig
open ExprSpec ParSpec Bridge.GenNorm

theorem emitXs_mainSig {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    sigOf o "m" = some ([.ls], .ls) := by
  obtain ⟨v, hl⟩ := emitXs_lookup_m h
  unfold sigOf
  rw [hl]
  rfl

end Bridge.Gen.MainSig
