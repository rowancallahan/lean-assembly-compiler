/- Bridge.GenPrims: the primitive `put` in the general theorem (`put o v = o ++ [v.toUInt8]`), by induction on the
output list with the stored `put_cons` and the library's `put_nil` + `u8_mod`. -/
import Bridge.GenOps
import Bridge.Real.NanoADen

namespace Bridge.GenPrims
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-- the stored `put_cons : ∀ a o v, put (a :: o) v = a :: put o v` (generator's prelude, by `rfl`) -/
def putCons : Thm := ⟨nm "put_cons", [u8C, LU8c, u64C], AddOne.L1, LU8c,
  putC (consC (.bvar 2) (.bvar 1)) (.bvar 0), consC (.bvar 2) (putC (.bvar 1) (.bvar 0))⟩

def thmsG2 : List Thm := putCons :: thmsG

theorem conv_put : ∀ (o : List UInt8) (n : Nat), Conv NanoLDen.tab NanoLDen.eqs thmsG2 []
    (putC (encL o) (u64ofC (litC n))) (encL (o ++ [UInt8.ofNat n])) LU8c
  | [], n => by
    have c : Conv NanoLDen.tab NanoLDen.eqs thmsG2 [] (putC nilC (u64ofC (litC n))) (consC (u8ofC (litC (n % 256))) nilC) LU8c :=
      Conv.mono (fun t ht => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)) (Bridge.Real.NanoADen.conv_out n)
    have e : encL ([] ++ [UInt8.ofNat n]) = consC (u8ofC (litC (n % 256))) nilC := by
      simp [encL, byteC, u8ofC, litC]
    rw [e]; exact c
  | b :: o, n => by
    have c1 : Conv NanoLDen.tab NanoLDen.eqs thmsG2 [] (putC (encL (b :: o)) (u64ofC (litC n)))
        (consC (byteC b.toNat) (putC (encL o) (u64ofC (litC n)))) LU8c :=
      .inst (t := putCons) (as := [byteC b.toNat, encL o, u64ofC (litC n)]) List.mem_cons_self
        (.cons (hty_u8of .lit) (.cons (hty_encL o) (.cons (hty_u64of .lit) .nil)))
    have c2 : Conv NanoLDen.tab NanoLDen.eqs thmsG2 [] (consC (byteC b.toNat) (putC (encL o) (u64ofC (litC n))))
        (consC (byteC b.toNat) (encL (o ++ [UInt8.ofNat n]))) LU8c :=
      .cong (h := .const (nm2 "List" "cons") [.zero]) (Ts := [.sort AddOne.L1, u8C, LU8c])
        (hty_cons (hty_u8of .lit) (hty_put (hty_encL o) (hty_u64of .lit)))
        (.cons (.refl hty_u8C) (.cons (.refl (hty_u8of .lit)) (.cons (conv_put o n) .nil)))
    exact .trans c1 c2

theorem trName_put : trName "put" = nm "put" := by decide +kernel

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

/-- **the primitive `put`** -/
theorem case_put {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs') (hp : ExprSpec.prim "put" vs' = some r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "put" []) as) r := by
  obtain ⟨ob, v, rfl, rfl⟩ : ∃ ob v, vs' = [.l ob, .w v] ∧ r = .l (ob ++ [v.toUInt8]) := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, _, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "put" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "put" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1,
          t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "put") (by decide) as (.c "put" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "put" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabE heqsE (Conv.mono hG (conv_put ob v.toNat)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_put]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · have e : (v.toUInt8 : UInt8) = UInt8.ofNat v.toNat := rfl
        show Denotes M.cval env φ ρ (encL (ob ++ [v.toUInt8])) X
        rw [e]; exact d2
end sem

end Bridge.GenPrims
