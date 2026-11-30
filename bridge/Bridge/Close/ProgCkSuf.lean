/- Bridge.Close.ProgCkSuf: `ProgCkE` reduced to its `allSuf` conjunct. For an `emitXs`-accepted program the other four
conjuncts hold at all large fuels (`ProgCkFacts.emitXs_progCk_facts_ev`), so `allSuf` at arbitrarily large fuels
(`SufOften`) gives `ProgCkE` at some `K kf`. -/
import Bridge.Close.ProgCkEmit
import Bridge.Gen.ProgCkFacts

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- `ProgCkE`'s `allSuf` conjunct -/
def SufE (K kf : Nat) (o : List (String × X × X)) : Bool :=
  allSuf (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
    (groupsOf kf (renameProg o)) (genClose kf (renameProg o))

/-- `SufE` holds at arbitrarily large fuels: above every `kf1` some `kf`, and for it above every `K1` some `K`
(implied by "from some `kf0` on, for each `kf` from some `K0` on") -/
def SufOften (o : List (String × X × X)) : Prop :=
  ∀ kf1, ∃ kf, kf1 ≤ kf ∧ ∀ K1, ∃ K, K1 ≤ K ∧ SufE K kf o = true

/-- **`ProgCkE` from `allSuf` alone**, for every `emitXs`-accepted program -/
theorem progCkE_of_suf {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hs : SufOften o) : ∃ K kf, ProgCkE K kf o = true := by
  obtain ⟨kf0, hev⟩ := Gen.ProgCkFacts.emitXs_progCk_facts_ev h
  obtain ⟨kf, hkf, hK⟩ := hs kf0
  obtain ⟨K0, hf⟩ := hev kf hkf
  obtain ⟨K, hK0, hsuf⟩ := hK K0
  obtain ⟨h1, h2, h3, h4⟩ := hf K hK0
  refine ⟨K, kf, ?_⟩
  simp only [ProgCkE, Bool.and_eq_true]
  exact ⟨⟨⟨⟨hsuf, h4⟩, h1⟩, h2⟩, h3⟩

end Bridge.Close
