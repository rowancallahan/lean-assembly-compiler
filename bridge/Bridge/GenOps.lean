/- Bridge.GenOps: the arithmetic fields of `GenR.Cases` (UInt64 `+`, `*`), on closed encodings with the library's
literal lemmas, lifted to the program's table. -/
import Bridge.GenCases
import Bridge.Real.TabMono

namespace Bridge.GenOps
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Real.NanoDen
open Bridge.Real.Tiny (natC)

open Bridge.Real.NanoLDen

universe w
variable {V : Type w} [SetTheory V]

/-- `n % m` on literals, any modulus -/
theorem conv_modM (m : Nat) (hm : 0 < m) : ∀ k : Nat, C (natModC (litC k) (ofNatNatC (litC m))) (litC (k % m)) natC
  | k => by
    by_cases h : k < m
    · rw [Nat.mod_eq_of_lt h]; exact conv_mod k m h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
      have cb : C (ofNatNatC (litC m)) (litC m) natC :=
        .inst (t := NanoDen.brLitN) (as := [litC m]) (by simp [thmsP]) (.cons .lit .nil)
      have c1 : C (natModC (litC (j + m)) (ofNatNatC (litC m))) (natModC (natAddC (litC j) (litC m)) (litC m)) natC :=
        cong_natMod .lit (hty_ofNatNat .lit) (.symm (conv_add j m)) cb
      have c2 : C (natModC (natAddC (litC j) (litC m)) (litC m)) (natModC (litC j) (litC m)) natC :=
        .inst (t := addModRight) (as := [litC j, litC m]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil))
      have c3 : C (natModC (litC j) (litC m)) (natModC (litC j) (ofNatNatC (litC m))) natC :=
        cong_natMod .lit .lit (refl' .lit) (.symm cb)
      rw [show (j + m) % m = j % m from Nat.add_mod_right j m]
      exact .trans c1 (.trans c2 (.trans c3 (conv_modM m hm j)))
termination_by k => k
decreasing_by omega

/-- the stored `u64_mod : ∀ n, UInt64.ofNat n = UInt64.ofNat (n % 2^64)` (generator's prelude) -/
def u64Mod : Thm := ⟨nm "u64_mod", [natC], AddOne.L1, u64C, u64ofC (.bvar 0), u64ofC (natModC (.bvar 0) (ofNatNatC (litC big)))⟩

def thmsG : List Thm := u64Mod :: thmsP

theorem liftP {a b T : Expr} (c : C a b T) : Conv NanoLDen.tab NanoLDen.eqs thmsG [] a b T :=
  Conv.mono (fun _ ht => List.mem_cons_of_mem _ ht) c

/-- `UInt64.ofNat n ≡ UInt64.ofNat (n % 2^64)` on literals -/
theorem conv_wrap (n : Nat) : Conv NanoLDen.tab NanoLDen.eqs thmsG [] (u64ofC (litC n)) (u64ofC (litC (n % big))) u64C :=
  .trans (.inst (t := u64Mod) (as := [litC n]) List.mem_cons_self (.cons .lit .nil))
    (liftP (cong_u64of (hty_natMod .lit (hty_ofNatNat .lit)) (conv_modM big (by decide) n)))

theorem conv_add64 (x y : Nat) : Conv NanoLDen.tab NanoLDen.eqs thmsG []
    (add64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC ((x + y) % big))) u64C :=
  .trans (liftP (.trans (.inst (t := brAdd64) (as := [litC x, litC y]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
    (cong_u64of (hty_natAdd .lit .lit) (conv_add x y)))) (conv_wrap (x + y))

theorem conv_mul64 (x y : Nat) : Conv NanoLDen.tab NanoLDen.eqs thmsG []
    (mul64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC ((x * y) % big))) u64C :=
  .trans (liftP (.trans (.inst (t := brMul64) (as := [litC x, litC y]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
    (cong_u64of (hty_natMul .lit .lit) (conv_mul x y)))) (conv_wrap (x * y))

theorem conv_sub64 (x y : Nat) : Conv NanoLDen.tab NanoLDen.eqs thmsG []
    (sub64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC ((x + (big - y % big)) % big))) u64C := by
  have cb : C (ofNatNatC (litC big)) (litC big) natC :=
    .inst (t := NanoDen.brLitN) (as := [litC big]) (by simp [thmsP]) (.cons .lit .nil)
  have hm : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC y) (ofNatNatC (litC big))) natC :=
    hty_natMod .lit (hty_ofNatNat .lit)
  have hsub : HasTy NanoLDen.tab NanoLDen.eqs [] (natSubC (ofNatNatC (litC big)) (natModC (litC y) (ofNatNatC (litC big)))) natC :=
    hty_natSub (hty_ofNatNat .lit) hm
  have cs : C (natSubC (ofNatNatC (litC big)) (natModC (litC y) (ofNatNatC (litC big)))) (litC (big - y % big)) natC :=
    .trans (cong_natSub (hty_ofNatNat .lit) hm cb (conv_modM big (by decide) y)) (conv_nsub (y % big) big)
  exact .trans (liftP (.trans (.inst (t := brSub64) (as := [litC x, litC y]) (by simp [thmsP]) (.cons .lit (.cons .lit .nil)))
    (cong_u64of (hty_natAdd .lit hsub) (.trans (cong_natAdd .lit hsub (refl' .lit) cs) (conv_add x (big - y % big))))))
    (conv_wrap _)

/-- replacing the last two arguments by terms with the same denotations -/
theorem den_apps_last2 {env : Env} {M : Model V env} {φ ρ} {h e1 e2 f1 f2 : Expr} {L : List Expr} {X Y1 Y2 : V}
    (hd : Denotes M.cval env φ ρ (Engine.apps h (L ++ [e1, e2])) X)
    (h1 : Denotes M.cval env φ ρ e1 Y1) (h1' : Denotes M.cval env φ ρ f1 Y1)
    (h2 : Denotes M.cval env φ ρ e2 Y2) (h2' : Denotes M.cval env φ ρ f2 Y2) :
    Denotes M.cval env φ ρ (Engine.apps h (L ++ [f1, f2])) X := by
  obtain ⟨F, zs, dF, dz, rfl⟩ := apps_inv hd
  obtain ⟨xs, ys, rfl, d1, d2⟩ := DenL.split dz
  cases d2 with
  | cons da dr =>
    cases dr with
    | cons db dn =>
      cases dn
      obtain rfl := Denotes_functional da h1
      obtain rfl := Denotes_functional db h2
      exact den_apps dF (d1.append (.cons h1' (.cons h2' .nil)))

theorem trName_hadd : trName "HAdd.hAdd" = AddOne.hAddN := by decide +kernel
theorem trName_hmul : trName "HMul.hMul" = nm2 "HMul" "hMul" := by decide +kernel
theorem trName_iadd : trName "instHAdd" = nm "instHAdd" := by decide +kernel
theorem trName_imul : trName "instHMul" = nm "instHMul" := by decide +kernel
theorem trName_aadd : trName "instAddUInt64" = nm "instAddUInt64" := by decide +kernel
theorem trName_amul : trName "instMulUInt64" = nm "instMulUInt64" := by decide +kernel
theorem trName_hsub : trName "HSub.hSub" = nm2 "HSub" "hSub" := by decide +kernel
theorem trName_isub : trName "instHSub" = nm "instHSub" := by decide +kernel
theorem trName_asub : trName "instSubUInt64" = nm "instSubUInt64" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (hG : ∀ t ∈ thmsG, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
include acc hP hnat htab heqs hthms hps htabE hG heqsE

omit [SetTheory V] acc hP hnat htab heqs hthms hps in
/-- a closed conversion of the library, in the program's tables -/
theorem lift {a b T : Expr} (c : Conv NanoLDen.tab NanoLDen.eqs thmsG [] a b T) : Conv tab eqs thms [] a b T :=
  TabMono.conv_mono2 htabE heqsE (Conv.mono hG c)

theorem bin_add {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y))
    (hw : ∀ k s, xsh (sigOf o) k (vs.map valSh) a = some s → s = .uw) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HAdd.hAdd" ls) [t1, t2, t3, i, a, b]) (.w (x + y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx d j haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    obtain ⟨i1, j1, hij, e1, e2, e3, e4, e5, hax, hbx⟩ := xsh_binU (by decide) hx (hw k)
    simp only [binInst, Option.some.injEq, Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij; subst e1 e2 e3 e4 e5
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    obtain ⟨q1, q2, q3, q4, pa, pb, hsp⟩ : ∃ q1 q2 q3 q4 pa pb, spArgs j (.c "HAdd.hAdd" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHAdd" [0]) [U, .c "instAddUInt64" []], a, b] =
        [(U, q1), (U, q2), (U, q3), (ExprSpec.apps (.c "instHAdd" [0]) [U, .c "instAddUInt64" []], q4), (a, pa), (b, pb)] := ⟨_, _, _, _, _, _, rfl⟩
    have hA : ∀ p ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) d p.2 (vs.map valSh) p.1, t ∈ thms := by
      intro p hp t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HAdd.hAdd") (by decide) _ _ rfl, hsp]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, ?_, ht⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) d pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) d pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (lift htabE hG heqsE (conv_add64 x.toNat y.toNat))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N d j (vs.map valSh)
          (ExprSpec.apps (.c "HAdd.hAdd" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHAdd" [0]) [U, .c "instAddUInt64" []], a, b])) =
          Engine.apps (.const AddOne.hAddN [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHAdd") [.zero]) [u64C, .const (nm "instAddUInt64") []]] ++
            [substB (vs.map (encV encB)) (N d pa (vs.map valSh) a), substB (vs.map (encV encB)) (N d pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHAdd") (by decide) _ _ rfl]
        simp [N, spArgs, U, trName_hadd, trName_iadd, trName_aadd, trName_u64, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHAdd") [.zero]) [u64C, .const (nm "instAddUInt64") []]])
        (by simpa [add64C, Engine.apps] using d1) ea da eb db
    · have hz : (x + y).toNat = (x.toNat + y.toNat) % big := by
        simp [big, UInt64.toNat_add]
      simpa [encV, hz] using d2

theorem bin_mul {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y))
    (hw : ∀ k s, xsh (sigOf o) k (vs.map valSh) a = some s → s = .uw) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HMul.hMul" ls) [t1, t2, t3, i, a, b]) (.w (x * y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx d j haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    obtain ⟨i1, j1, hij, e1, e2, e3, e4, e5, hax, hbx⟩ := xsh_binU (by decide) hx (hw k)
    simp only [binInst, Option.some.injEq, Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij; subst e1 e2 e3 e4 e5
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    obtain ⟨q1, q2, q3, q4, pa, pb, hsp⟩ : ∃ q1 q2 q3 q4 pa pb, spArgs j (.c "HMul.hMul" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHMul" [0]) [U, .c "instMulUInt64" []], a, b] =
        [(U, q1), (U, q2), (U, q3), (ExprSpec.apps (.c "instHMul" [0]) [U, .c "instMulUInt64" []], q4), (a, pa), (b, pb)] := ⟨_, _, _, _, _, _, rfl⟩
    have hA : ∀ p ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) d p.2 (vs.map valSh) p.1, t ∈ thms := by
      intro p hp t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HMul.hMul") (by decide) _ _ rfl, hsp]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, ?_, ht⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) d pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) d pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (lift htabE hG heqsE (conv_mul64 x.toNat y.toNat))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N d j (vs.map valSh)
          (ExprSpec.apps (.c "HMul.hMul" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHMul" [0]) [U, .c "instMulUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HMul" "hMul") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHMul") [.zero]) [u64C, .const (nm "instMulUInt64") []]] ++
            [substB (vs.map (encV encB)) (N d pa (vs.map valSh) a), substB (vs.map (encV encB)) (N d pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHMul") (by decide) _ _ rfl]
        simp [N, spArgs, U, trName_hmul, trName_imul, trName_amul, trName_u64, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHMul") [.zero]) [u64C, .const (nm "instMulUInt64") []]])
        (by simpa [mul64C, Engine.apps] using d1) ea da eb db
    · have hz : (x * y).toNat = (x.toNat * y.toNat) % big := by
        simp [big, UInt64.toNat_mul]
      simpa [encV, hz] using d2

theorem bin_sub {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y))
    (hw : ∀ k s, xsh (sigOf o) k (vs.map valSh) a = some s → s = .uw) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HSub.hSub" ls) [t1, t2, t3, i, a, b]) (.w (x - y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx d j haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    obtain ⟨i1, j1, hij, e1, e2, e3, e4, e5, hax, hbx⟩ := xsh_binU (by decide) hx (hw k)
    simp only [binInst, Option.some.injEq, Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij; subst e1 e2 e3 e4 e5
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    obtain ⟨q1, q2, q3, q4, pa, pb, hsp⟩ : ∃ q1 q2 q3 q4 pa pb, spArgs j (.c "HSub.hSub" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHSub" [0]) [U, .c "instSubUInt64" []], a, b] =
        [(U, q1), (U, q2), (U, q3), (ExprSpec.apps (.c "instHSub" [0]) [U, .c "instSubUInt64" []], q4), (a, pa), (b, pb)] := ⟨_, _, _, _, _, _, rfl⟩
    have hA : ∀ p ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) d p.2 (vs.map valSh) p.1, t ∈ thms := by
      intro p hp t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HSub.hSub") (by decide) _ _ rfl, hsp]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, ?_, ht⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) d pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) d pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (lift htabE hG heqsE (conv_sub64 x.toNat y.toNat))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N d j (vs.map valSh)
          (ExprSpec.apps (.c "HSub.hSub" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHSub" [0]) [U, .c "instSubUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HSub" "hSub") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHSub") [.zero]) [u64C, .const (nm "instSubUInt64") []]] ++
            [substB (vs.map (encV encB)) (N d pa (vs.map valSh) a), substB (vs.map (encV encB)) (N d pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHSub") (by decide) _ _ rfl]
        simp [N, spArgs, U, trName_hsub, trName_isub, trName_asub, trName_u64, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHSub") [.zero]) [u64C, .const (nm "instSubUInt64") []]])
        (by simpa [sub64C, Engine.apps] using d1) ea da eb db
    · have hz : (x - y).toNat = (x.toNat + (big - y.toNat % big)) % big := by
        have := y.toNat_lt; rw [UInt64.toNat_sub]; simp only [big]; omega
      simpa [encV, hz] using d2

end sem

end Bridge.GenOps
