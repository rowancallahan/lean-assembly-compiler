/- Bridge.GenRd: the primitive `rd` in the general theorem (`rd x i = (x.getD i.toNat 0).toUInt64`), by induction on
the input list and the index, with three stored equations about nano's prelude `rd`, each TRUE in Lean
(Testing/denotes_real/RdFacts.lean proves them):
* `rd_nil    : ∀ n, rd [] (UInt64.ofNat n) = UInt64.ofNat 0`
* `rd_cons_z : ∀ a l, rd (a :: l) (UInt64.ofNat 0) = a.toUInt64`
* `rd_cons_s : ∀ a l n, rd (a :: l) (UInt64.ofNat (n % K + 1)) = rd l (UInt64.ofNat (n % K))`, K = 2^64 − 1
  (the index `n % K + 1` is below 2^64, so the step never wraps; on literals `m < K`, `m % K = m`). -/
import Bridge.GenPrims

namespace Bridge.GenRd
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoRDen (u8ofC)
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

/-- `rd x i` -/
def rdA (x i : Expr) : Expr := apps (.const (nm "rd") []) [x, i]

/-- 2^64 − 1 -/
def kOne : Nat := 18446744073709551615

def rdNil : Thm := ⟨nm "rd_nil", [natC], AddOne.L1, u64C, rdA nilC (u64ofC (.bvar 0)), u64ofC (ofNatNatC (litC 0))⟩
def rdConsZ : Thm := ⟨nm "rd_cons_z", [u8C, LU8c], AddOne.L1, u64C,
  rdA (consC (.bvar 1) (.bvar 0)) (u64ofC (ofNatNatC (litC 0))), toU64C (.bvar 1)⟩
def rdConsS : Thm := ⟨nm "rd_cons_s", [u8C, LU8c, natC], AddOne.L1, u64C,
  rdA (consC (.bvar 2) (.bvar 1)) (u64ofC (natAddC (natModC (.bvar 0) (ofNatNatC (litC kOne))) (ofNatNatC (litC 1)))),
  rdA (.bvar 1) (u64ofC (natModC (.bvar 0) (ofNatNatC (litC kOne))))⟩

def thmsG3 : List Thm := rdNil :: rdConsZ :: rdConsS :: thmsG2

abbrev C3 (a b T : Expr) : Prop := Conv NanoLDen.tab NanoLDen.eqs thmsG3 [] a b T

theorem sub3 : ∀ t ∈ thmsP, t ∈ thmsG3 := fun t ht => by
  simp only [thmsG3, thmsG2, thmsG, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))

theorem lift3 {a b T : Expr} (c : C a b T) : C3 a b T := Conv.mono sub3 c

theorem hty_rdA {x i : Expr} (hx : HasTy NanoLDen.tab NanoLDen.eqs [] x LU8c)
    (hi : HasTy NanoLDen.tab NanoLDen.eqs [] i u64C) : HasTy NanoLDen.tab NanoLDen.eqs [] (rdA x i) u64C :=
  HasTy.head (n := nm "rd") (us := []) (h := ⟨[], [LU8c, u64C], u64C⟩) (as := [x, i]) (by decide +kernel) rfl
    (.cons hx (.cons hi .nil))

theorem cong_rdA {x i i' : Expr} (hx : HasTy NanoLDen.tab NanoLDen.eqs [] x LU8c)
    (hi : HasTy NanoLDen.tab NanoLDen.eqs [] i u64C) (k : C3 i i' u64C) : C3 (rdA x i) (rdA x i') u64C :=
  .cong (h := .const (nm "rd") []) (Ts := [LU8c, u64C]) (hty_rdA hx hi) (.cons (.refl hx) (.cons k .nil))

/-- `OfNat.ofNat Nat k` is the literal `k` -/
theorem conv_ofNat (k : Nat) : C (ofNatNatC (litC k)) (litC k) natC :=
  .inst (t := NanoDen.brLitN) (as := [litC k]) (by simp [thmsP]) (.cons .lit .nil)

/-- the step index: `m % K + 1` is the literal `m + 1` for `m < K` -/
theorem conv_step (m : Nat) (hm : m < kOne) :
    C (natAddC (natModC (litC m) (ofNatNatC (litC kOne))) (ofNatNatC (litC 1))) (litC (m + 1)) natC := by
  have c1 := cong_natAdd (hty_natMod .lit (hty_ofNatNat .lit)) (hty_ofNatNat .lit)
    (conv_modM kOne (by decide) m) (conv_ofNat 1)
  rw [Nat.mod_eq_of_lt hm] at c1
  exact .trans c1 (conv_add m 1)

/-- **`rd` on encoded arguments**: `rd (encL l) (UInt64.ofNat i)` converts to the encoding of its value -/
theorem conv_rdG : ∀ (l : List UInt8) (i : Nat), i < big →
    C3 (rdA (encL l) (u64ofC (litC i))) (u64ofC (litC (l.getD i 0).toNat)) u64C
  | [], i, _ => by
    have c1 : C3 (rdA nilC (u64ofC (litC i))) (u64ofC (ofNatNatC (litC 0))) u64C :=
      .inst (t := rdNil) (as := [litC i]) (by simp [thmsG3]) (.cons .lit .nil)
    have c2 : C3 (u64ofC (ofNatNatC (litC 0))) (u64ofC (litC 0)) u64C :=
      lift3 (cong_u64of (hty_ofNatNat .lit) (conv_ofNat 0))
    simpa [encL] using Conv.trans c1 c2
  | b :: o, 0, _ => by
    have hx := hty_encL (b :: o)
    have c0 : C3 (rdA (encL (b :: o)) (u64ofC (litC 0))) (rdA (encL (b :: o)) (u64ofC (ofNatNatC (litC 0)))) u64C :=
      cong_rdA hx (hty_u64of .lit) (lift3 (cong_u64of .lit (.symm (conv_ofNat 0))))
    have c1 : C3 (rdA (encL (b :: o)) (u64ofC (ofNatNatC (litC 0)))) (toU64C (byteC b.toNat)) u64C :=
      .inst (t := rdConsZ) (as := [byteC b.toNat, encL o]) (by simp [thmsG3])
        (.cons (hty_u8of .lit) (.cons (hty_encL o) .nil))
    have c2 : C3 (toU64C (byteC b.toNat)) (u64ofC (natModC (litC b.toNat) (ofNatNatC (litC 256)))) u64C :=
      lift3 (.inst (t := u8u64) (as := [litC b.toNat]) (by simp [thmsP]) (.cons .lit .nil))
    have c3 := lift3 (cong_u64of (hty_natMod .lit (hty_ofNatNat .lit)) (conv_modM 256 (by decide) b.toNat))
    rw [Nat.mod_eq_of_lt b.toNat_lt] at c3
    simpa using Conv.trans c0 (Conv.trans c1 (Conv.trans c2 c3))
  | b :: o, m + 1, h => by
    have hx := hty_encL (b :: o)
    have hm : m < kOne := by simp [big, kOne] at h ⊢; omega
    have hidx : HasTy NanoLDen.tab NanoLDen.eqs []
        (natAddC (natModC (litC m) (ofNatNatC (litC kOne))) (ofNatNatC (litC 1))) natC :=
      hty_natAdd (hty_natMod .lit (hty_ofNatNat .lit)) (hty_ofNatNat .lit)
    have c0 : C3 (rdA (encL (b :: o)) (u64ofC (litC (m + 1))))
        (rdA (encL (b :: o)) (u64ofC (natAddC (natModC (litC m) (ofNatNatC (litC kOne))) (ofNatNatC (litC 1))))) u64C :=
      cong_rdA hx (hty_u64of .lit) (lift3 (cong_u64of .lit (.symm (conv_step m hm))))
    have c1 : C3 (rdA (encL (b :: o)) (u64ofC (natAddC (natModC (litC m) (ofNatNatC (litC kOne))) (ofNatNatC (litC 1)))))
        (rdA (encL o) (u64ofC (natModC (litC m) (ofNatNatC (litC kOne))))) u64C :=
      .inst (t := rdConsS) (as := [byteC b.toNat, encL o, litC m]) (by simp [thmsG3])
        (.cons (hty_u8of .lit) (.cons (hty_encL o) (.cons .lit .nil)))
    have c2 := cong_rdA (hty_encL o) (hty_u64of (hty_natMod .lit (hty_ofNatNat .lit)))
      (lift3 (cong_u64of (hty_natMod .lit (hty_ofNatNat .lit)) (conv_modM kOne (by decide) m)))
    rw [Nat.mod_eq_of_lt hm] at c2
    have c3 := conv_rdG o m (by simp [big] at h ⊢; omega)
    simpa using Conv.trans c0 (Conv.trans c1 (Conv.trans c2 c3))

theorem trName_rd : trName "rd" = nm "rd" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (hG : ∀ t ∈ thmsG3, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
include acc hP hnat htab heqs hthms hps htabE hG heqsE

/-- **the primitive `rd`** -/
theorem case_rd {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs') (hp : ExprSpec.prim "rd" vs' = some r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "rd" []) as) r := by
  obtain ⟨ob, i, rfl, rfl⟩ : ∃ ob i, vs' = [.l ob, .w i] ∧ r = .w (ob.getD i.toNat 0).toUInt64 := by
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
    · exact absurd (hps.noPrim "rd" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "rd" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1,
          t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "rd") (by decide) as (.c "rd" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "rd" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabE heqsE (Conv.mono hG (conv_rdG ob i.toNat i.toNat_lt)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_rd]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · show Denotes M.cval env φ ρ (u64ofC (litC (ob.getD i.toNat 0).toUInt64.toNat)) X
        simpa using d2
end sem

end Bridge.GenRd
