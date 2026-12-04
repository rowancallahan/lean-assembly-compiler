/- Bridge.Close.LoopParser (GEN-FACTS): `emitXs_loop_selfOk` without hypotheses (G5: `nsc` is vacuous, so the old `ParserEarlier` fact is no longer needed). -/
import Bridge.Close.LoopNsc
import Bridge.Gen.Calls

namespace Bridge.Close
open ExprSpec ParSpec Bridge.Gen.Calls


/-- **`selfOk` of every renamed loop succ body**, for every `emitXs`-accepted program, no hypothesis -/
theorem emitXs_loop_selfOk' {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ (ds : List DefI) (ns : List (List Nat)) (as : List DefA) (st : Sd), emitAllL ds 0 ns as st = some o ∧ ds.length = as.length ∧
      ∀ j, j < as.length → ∃ di ty v nat b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
        emitDef ds nat di b = some (ty, v) ∧
        ∀ z s, b = .loop z s → ∃ zx sx k, v = lamX di.params (ExprSpec.apps (.c "Nat.casesOn" [1])
          [.lam (.c "Nat" []) (shTy di.res), .bv k, zx, .lam (.c "Nat" []) sx]) ∧
          selfOk (renN (renDom o) (nameS di.name)) (renX (renDom o) sx) 0 = true :=
  emitXs_loop_selfOk h

end Bridge.Close
