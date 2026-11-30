/- Bridge.Close.FullMono (EXPR-1): `Thm.ok` is monotone in the fuel, so the program-eq facts hold at all large `K`. -/
import Bridge.Close.ItTab
import Bridge.Close.FullAux

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec Bridge.GenNorm

theorem thmOk_mono {tab : Tab} {eqs : List (Expr × Expr)} {t : Thm} {k k' : Nat} (h : t.ok tab eqs k = true)
    (hk : k ≤ k') : t.ok tab eqs k' = true := by
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨h1, tyOk_mono h2 hk⟩, tyOk_mono h3 hk⟩, tyOk_mono h4 hk⟩

/-- **every program-only fact at all large `K`**: from one `progOnlyB K0 kf o`, the fragThms are `ok` at closeTab for
every `K ≥ K0` -/
theorem fragThms_ok_ge {K0 kf : Nat} {o : List (String × X × X)} (h : Gen.progOnlyB K0 kf o = true)
    (hD : ∀ e ∈ o, deqHeads.lookup (trName e.1) = none) :
    ∀ K, K0 ≤ K → (Gen.fragThms kf o).all (fun t => t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K) = true := by
  intro K hK
  have := (Gen.progOnly_mid (D := deqHeads) h hD deqHeads_aux).2
  rw [closeTab_mid]
  exact List.all_eq_true.2 fun t ht => thmOk_mono (List.all_eq_true.1 this t ht) hK

end Bridge.Close
