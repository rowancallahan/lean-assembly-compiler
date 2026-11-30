/- Bridge.GenIte: `ite` on a UInt64 `<` in the general theorem.

The normal form lifts each branch into an aux def (`GenNorm.kbname`, `kb_eq : kb env = N branch`), so the closed
instance `ite T (a < b) (decLt a b) (kb_t env) (kb_e env)` is typed whichever branch runs: the aux heads are in the
program's table (`KbHeads`). Stored equations, per result shape (`ite_lt.<s>`, `cond_t.<s>`, `cond_f.<s>`), are the
monomorphic instances of DENOTES-4's `ite_lt_gen`/`cond_t_gen`/`cond_f_gen` (Testing/denotes_real/TinyG.lean). -/
import Bridge.GenMain

namespace Bridge.GenIte
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

universe w
variable {V : Type w} [SetTheory V]

def iteTC (T c d t e : Expr) : Expr := Engine.apps (.const (nm "ite") [AddOne.L1]) [T, c, d, t, e]
def condTC (T c t e : Expr) : Expr := Engine.apps (.const (nm "cond") [AddOne.L1]) [T, c, t, e]

/-- the suffix of a flat shape's stored equations -/
def shN : Sh → String
  | .uw => "u64" | .nt => "nat" | .ls => "lu8" | _ => "x"

def iteLtT (s : Sh) : Thm := ⟨(nm "ite_lt").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (ltC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (decC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0),
  condTC (trS s) (bleC (natModC (.bvar 2) (ofNatNatC (litC big))) (natModC (.bvar 3) (ofNatNatC (litC big)))) (.bvar 0) (.bvar 1)⟩
def condTT (s : Sh) : Thm := ⟨(nm "cond_t").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC true) (.bvar 1) (.bvar 0), .bvar 1⟩
def condFT (s : Sh) : Thm := ⟨(nm "cond_f").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC false) (.bvar 1) (.bvar 0), .bvar 0⟩

/-- the stored equations `ite` needs (on top of `GenRd.thmsG3`) -/
def thmsIte : List Thm := [Sh.uw, .nt, .ls].flatMap fun s => [iteLtT s, condTT s, condFT s]
def thmsI : List Thm := thmsIte ++ GenRd.thmsG3

theorem flat_cases {s : Sh} (h : flatSh s = true) : s = .uw ∨ s = .nt ∨ s = .ls := by
  cases s <;> simp_all [flatSh]

theorem iteT_mem {s : Sh} (h : flatSh s = true) : iteLtT s ∈ thmsI ∧ condTT s ∈ thmsI ∧ condFT s ∈ thmsI := by
  rcases flat_cases h with rfl | rfl | rfl <;> simp [thmsI, thmsIte]

/-! ## typing (any table extending the prelude's) -/
section ty
variable {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd)
include htabE

theorem hty_trS {s : Sh} (h : flatSh s = true) : HasTy tab NanoLDen.eqs [] (trS s) (.sort AddOne.L1) := by
  rcases flat_cases h with rfl | rfl | rfl
  · exact TabMono.hasTy_mono htabE hty_u64C
  · exact TabMono.hasTy_mono htabE hty_natC
  · exact TabMono.hasTy_mono htabE (ty0 (by decide +kernel))

theorem trS_fix {s : Sh} (h : flatSh s = true) (done : List Expr) : substB done (inst [] [] (trS s)) = trS s := by
  rcases flat_cases h with rfl | rfl | rfl <;> rw [inst_nil (k := 0) (by decide)] <;> rfl

theorem hty_iteT {s : Sh} (hs : flatSh s = true) {c d t e : Expr} (hc : HasTy tab NanoLDen.eqs [] c (.sort .zero))
    (hd : HasTy tab NanoLDen.eqs [] d (.app (.const (nm "Decidable") []) c))
    (ht : HasTy tab NanoLDen.eqs [] t (trS s)) (he : HasTy tab NanoLDen.eqs [] e (trS s)) :
    HasTy tab NanoLDen.eqs [] (iteTC (trS s) c d t e) (trS s) := by
  rcases flat_cases hs with rfl | rfl | rfl <;>
  exact HasTy.head (n := nm "ite") (us := [AddOne.L1])
    (h := ⟨[lu], [.sort pu, .sort .zero, .app (.const (nm "Decidable") []) (.bvar 0), .bvar 2, .bvar 3], .bvar 4⟩)
    (as := [_, c, d, t, e]) (htabE _ _ (by decide +kernel)) rfl
    (.cons (hty_trS htabE (by rfl)) (.cons hc (.cons hd (.cons ht (.cons he .nil)))))

theorem hty_condT {s : Sh} (hs : flatSh s = true) {c t e : Expr} (hc : HasTy tab NanoLDen.eqs [] c boolTy)
    (ht : HasTy tab NanoLDen.eqs [] t (trS s)) (he : HasTy tab NanoLDen.eqs [] e (trS s)) :
    HasTy tab NanoLDen.eqs [] (condTC (trS s) c t e) (trS s) := by
  rcases flat_cases hs with rfl | rfl | rfl <;>
  exact HasTy.head (n := nm "cond") (us := [AddOne.L1]) (h := ⟨[lu], [.sort pu, boolTy, .bvar 1, .bvar 2], .bvar 3⟩)
    (as := [_, c, t, e]) (htabE _ _ (by decide +kernel)) rfl
    (.cons (hty_trS htabE (by rfl)) (.cons hc (.cons ht (.cons he .nil))))
end ty

/-! ## the closed conversion -/
theorem trS_sub {s : Sh} (hs : flatSh s = true) (done : List Expr) : substB done (trS s) = trS s := by
  rcases flat_cases hs with rfl | rfl | rfl <;> rfl

section conv
variable {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) {thms : List Thm}
  (hG : ∀ t ∈ thmsI, t ∈ thms)
include htabE hG

theorem libC {a b T : Expr} (c : C a b T) : Conv tab NanoLDen.eqs thms [] a b T :=
  TabMono.conv_mono htabE (Conv.mono (fun t ht => hG t (by
    simp only [thmsI, List.mem_append]; exact .inr (GenMain.hG2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))) c)

/-- `ite (x < y) (decLt x y) t e` on encoded operands is `t` if `x < y`, else `e` -/
theorem conv_iteLt {s : Sh} (hs : flatSh s = true) (x y : Nat) (hx : x < big) (hy : y < big) {t e : Expr}
    (ht : HasTy tab NanoLDen.eqs [] t (trS s)) (he : HasTy tab NanoLDen.eqs [] e (trS s)) :
    Conv tab NanoLDen.eqs thms [] (iteTC (trS s) (ltC (u64ofC (litC x)) (u64ofC (litC y))) (decC (u64ofC (litC x)) (u64ofC (litC y))) t e)
      (if x < y then t else e) (trS s) := by
  have hm := iteT_mem hs
  have c1 := Conv.inst (tab := tab) (eqs := NanoLDen.eqs) (Γ := []) (t := iteLtT s) (as := [litC x, litC y, t, e]) (hG _ hm.1)
    (.cons .lit (.cons .lit (.cons ht (.cons he .nil))))
  simp only [iteLtT, iteTC, condTC, ltC, decC, bleC, natModC, ofNatNatC, u64ofC, litC, substB_apps, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, substB, List.getD_cons_succ,
    List.getD_cons_zero, trS_sub hs, NanoDen.u64C, Tiny.natC, substB_const, ofNatC] at c1
  have hy' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC y) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have hx' : HasTy NanoLDen.tab NanoLDen.eqs [] (natModC (litC x) (ofNatNatC (litC big))) natC := hty_natMod .lit (hty_ofNatNat .lit)
  have cb : C (bleC (natModC (litC y) (ofNatNatC (litC big))) (natModC (litC x) (ofNatNatC (litC big)))) (boolC (decide (y ≤ x))) boolTy :=
    .trans (cong_ble hy' hx' (conv_mod y big hy) (conv_mod x big hx)) (conv_ble y x)
  have hT := hty_trS htabE hs
  have c2 : Conv tab NanoLDen.eqs thms [] (condTC (trS s) (bleC (natModC (litC y) (ofNatNatC (litC big))) (natModC (litC x) (ofNatNatC (litC big)))) e t)
      (condTC (trS s) (boolC (decide (y ≤ x))) e t) (trS s) :=
    .cong (h := .const (nm "cond") [AddOne.L1]) (Ts := [.sort AddOne.L1, boolTy, trS s, trS s])
      (hty_condT htabE hs (TabMono.hasTy_mono htabE (hty_ble hy' hx')) he ht)
      (.cons (.refl hT) (.cons (libC htabE hG cb) (.cons (.refl he) (.cons (.refl ht) .nil))))
  refine .trans ?_ (.trans c2 ?_)
  · simpa [iteTC, condTC, ltC, decC, bleC, natModC, ofNatNatC, u64ofC, litC, NanoDen.u64C, Tiny.natC, ofNatC] using c1
  by_cases h : x < y
  · rw [if_pos h, show decide (y ≤ x) = false by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := NanoLDen.eqs) (Γ := []) (t := condFT s) (as := [e, t]) (hG _ hm.2.2)
      (.cons he (.cons ht .nil))
    simpa [condFT, condTC, substB_apps, substB, trS_sub hs, boolC] using c3
  · rw [if_neg h, show decide (y ≤ x) = true by simp; omega]
    have c3 := Conv.inst (tab := tab) (eqs := NanoLDen.eqs) (Γ := []) (t := condTT s) (as := [e, t]) (hG _ hm.2.1)
      (.cons he (.cons ht .nil))
    simpa [condTT, condTC, substB_apps, substB, trS_sub hs, boolC] using c3
end conv

end Bridge.GenIte
