/- Bridge.GenLenN: the primitive `len'` in the general theorem (`len' x = x.length`, a Nat), by induction on the
input list, with two stored equations about nano's prelude `len'`, each TRUE in Lean
(Testing/denotes_real/LenNFacts.lean proves them):
* `lenN_nil  : len' [] = 0`
* `lenN_cons : ∀ a l, len' (a :: l) = len' l + 1`
`len'` is not a head of `NanoLDen.tab`; the conversions run in `tabN`, which adds `len' : List UInt8 → Nat`. -/
import Bridge.GenRd

namespace Bridge.GenLenN
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-- `len' x` -/
def lenNC (x : Expr) : Expr := apps (.const (nm "len'") []) [x]

/-- the prelude table plus `len'` -/
def tabN : Tab := fun n => if n = nm "len'" then some ⟨[], [LU8c], natC⟩ else NanoLDen.tab n

theorem tabN_ext : ∀ n hd, NanoLDen.tab n = some hd → tabN n = some hd := by
  intro n hd h
  unfold tabN
  split
  · subst_vars
    have h0 : NanoLDen.tab (nm "len'") = none := by decide +kernel
    simp [h0] at h
  · exact h

def lenNNil : Thm := ⟨nm "lenN_nil", [], L1, natC, lenNC nilC, ofNatNatC (litC 0)⟩
def lenNCons : Thm := ⟨nm "lenN_cons", [u8C, LU8c], L1, natC, lenNC (consC (.bvar 1) (.bvar 0)),
  natAddC (lenNC (.bvar 0)) (ofNatNatC (litC 1))⟩

def thmsN : List Thm := lenNNil :: lenNCons :: thmsP

abbrev CN (a b T : Expr) : Prop := Conv tabN NanoLDen.eqs thmsN [] a b T
abbrev HN (e T : Expr) : Prop := HasTy tabN NanoLDen.eqs [] e T

theorem hN {e T : Expr} (h : HasTy NanoLDen.tab NanoLDen.eqs [] e T) : HN e T := TabMono.hasTy_mono tabN_ext h

theorem liftN {a b T : Expr} (c : C a b T) : CN a b T :=
  TabMono.conv_mono tabN_ext (Conv.mono (fun _ ht => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)) c)

theorem hty_lenN {x : Expr} (hx : HN x LU8c) : HN (lenNC x) natC :=
  HasTy.head (n := nm "len'") (us := []) (h := ⟨[], [LU8c], natC⟩) (as := [x]) (by decide +kernel) rfl (.cons hx .nil)

theorem hty_natAddN {a b : Expr} (ha : HN a natC) (hb : HN b natC) : HN (natAddC a b) natC :=
  HasTy.head (n := AddOne.hAddN) (us := [.zero, .zero, .zero]) (h := ⟨[AddOne.lu, AddOne.lv, AddOne.lw], AddOne.hAddTs, .bvar 3⟩)
    (as := [natC, natC, natC, instAddE, a, b]) (by decide +kernel) rfl
    (.cons (hN hty_natC) (.cons (hN hty_natC) (.cons (.conv (hN hty_natC) (by simp [eqs, EngineAdd.opEq]; decide))
      (.cons (hN (ty0 (by decide +kernel))) (.cons ha (.cons hb .nil))))))

theorem congN_natAdd {a b a' b' : Expr} (ha : HN a natC) (hb : HN b natC)
    (c1 : CN a a' natC) (c2 : CN b b' natC) : CN (natAddC a b) (natAddC a' b') natC :=
  .cong (h := .const AddOne.hAddN [.zero, .zero, .zero])
    (Ts := [.sort L1, .sort L1, .sort L1, apps (.const (nm "HAdd") [.zero, .zero, .zero]) [natC, natC, natC], natC, natC])
    (hty_natAddN ha hb)
    (.cons (.refl (hN hty_natC)) (.cons (.refl (hN hty_natC)) (.cons (.refl (hN hty_natC))
      (.cons (.refl (hN (ty0 (by decide +kernel)))) (.cons c1 (.cons c2 .nil))))))

/-- **`len'` on an encoded list** converts to the literal of its length -/
theorem conv_lenN : ∀ l : List UInt8, CN (lenNC (encL l)) (litC l.length) natC
  | [] => by
    have c1 : CN (lenNC nilC) (ofNatNatC (litC 0)) natC := .inst (t := lenNNil) (as := []) (by simp [thmsN]) .nil
    simpa [encL] using Conv.trans c1 (liftN (GenRd.conv_ofNat 0))
  | b :: o => by
    have ho := hN (hty_encL o)
    have c1 : CN (lenNC (encL (b :: o))) (natAddC (lenNC (encL o)) (ofNatNatC (litC 1))) natC :=
      .inst (t := lenNCons) (as := [byteC b.toNat, encL o]) (by simp [thmsN])
        (.cons (hN (hty_u8of .lit)) (.cons ho .nil))
    have c2 := congN_natAdd (hty_lenN ho) (hN (hty_ofNatNat .lit)) (conv_lenN o) (liftN (GenRd.conv_ofNat 1))
    simpa using Conv.trans c1 (Conv.trans c2 (liftN (conv_add o.length 1)))

theorem trName_lenN : trName "len'" = nm "len'" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabN : ∀ n hd, tabN n = some hd → tab n = some hd) (hG : ∀ t ∈ thmsN, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
include acc hP hnat htab heqs hthms hps htabN hG heqsE

/-- **the primitive `len'`** -/
theorem case_lenN {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs') (hp : ExprSpec.prim "len'" vs' = some r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "len'" []) as) r := by
  obtain ⟨ob, rfl, rfl⟩ : ∃ ob, vs' = [.l ob] ∧ r = .n ob.length := by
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
    · exact absurd (hps.noPrim "len'" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "len'" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1,
          t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "len'") (by decide) as (.c "len'" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "len'" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabN heqsE (Conv.mono hG (conv_lenN ob)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_lenN]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · simpa [encV] using d2
end sem

end Bridge.GenLenN
