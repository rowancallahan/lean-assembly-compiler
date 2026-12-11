/- Bridge.GenLen: the primitive `len` in the general theorem (`len x = x.length.toUInt64`): the library's `conv_len`
(stored `len_nil` / `len_cons`) and the wrap `conv_wrap` (stored `u64_mod`); no new stored equation. -/
import Bridge.GenPrims

namespace Bridge.GenLen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-- **`len` on an encoded list** converts to the encoding of its value -/
theorem conv_lenG (l : List UInt8) :
    Conv NanoLDen.tab NanoLDen.eqs thmsG2 [] (lenC (encL l)) (u64ofC (litC (l.length % big))) u64C :=
  Conv.mono (fun _ ht => List.mem_cons_of_mem _ ht)
    (.trans (Conv.mono (fun _ ht => List.mem_cons_of_mem _ ht) (conv_len l)) (conv_wrap l.length))

theorem trName_len : trName "len" = nm "len" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (hG : ∀ t ∈ thmsG2, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
include acc hP hnat htab heqs hthms hps htabE hG heqsE

/-- **the primitive `len`** -/
theorem case_len {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs') (hp : ExprSpec.prim "len" vs' = some r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "len" []) as) r := by
  obtain ⟨ob, rfl, rfl⟩ : ∃ ob, vs' = [.l ob] ∧ r = .w ob.length.toUInt64 := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "len" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "len" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1,
          t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "len") (by decide) as (.c "len" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "len" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabE heqsE (Conv.mono hG (conv_lenG ob)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_len]
        have d1' : Denotes M.cval env φ ρ (Engine.apps (.const (nm "len") []) [encL ob]) X := d1
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1'
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · show Denotes M.cval env φ ρ (u64ofC (litC ob.length.toUInt64.toNat)) X
        simpa [big] using d2
end sem

end Bridge.GenLen
