/- Bridge.Close.FullPEv (CLOSE-PORT): the `.aux` and `.cs` slices of FullOk in `FullOkEv`'s `Ev2` form, for every
program the front end accepts: `P.aux_full` / `P.cs_full` at the fuels of `emitXs_progCk_facts_ev`. -/
import Bridge.Close.FullPCs
import Bridge.Close.FullOkEv
import Bridge.Gen.ProgCkFacts

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.GenNorm

/-- **the `.aux` slice** -/
theorem aux_slice {src : List UInt8} {o : List (String × X × X)} (h : ExprSpec.emitXs src = .ok o) :
    Ev2 fun K kf => KindOk K kf (renameProg o) RK.isAux := by
  obtain ⟨kf0, hev⟩ := Gen.ProgCkFacts.emitXs_progCk_facts_ev h
  refine ⟨kf0, fun kf hkf => ?_⟩
  obtain ⟨K0, hK0⟩ := hev kf hkf
  refine ⟨max K0 (P.fuelCs (allEqs kf (renameProg o))), fun K hK x hx hsel => ?_⟩
  have hok := (hK0 K (by omega)).2.2.2
  have hf : P.fuelOf (allEqs kf (renameProg o)) ≤ K := Nat.le_trans (P.fuelOf_le_cs _) (by omega)
  cases x with
  | aux t k hint => exact P.aux_full hf hok hx
  | _ => cases hsel

/-- **the `.cs` slice** -/
theorem cs_slice {src : List UInt8} {o : List (String × X × X)} (h : ExprSpec.emitXs src = .ok o) :
    Ev2 fun K kf => KindOk K kf (renameProg o) RK.isCs := by
  obtain ⟨kf0, hev⟩ := Gen.ProgCkFacts.emitXs_progCk_facts_ev h
  refine ⟨kf0, fun kf hkf => ?_⟩
  obtain ⟨K0, hK0⟩ := hev kf hkf
  refine ⟨max K0 (P.fuelCs (allEqs kf (renameProg o))), fun K hK x hx hsel => ?_⟩
  have hok := (hK0 K (by omega)).2.2.2
  cases x with
  | cs envTs A B S rhs a0 b0 k n hint => exact P.cs_full (by omega) hok hx
  | _ => cases hsel

end Bridge.Close
