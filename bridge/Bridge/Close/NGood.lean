/- Bridge.Close.NGood (T6, syntactic half): `tr`, `trS`, the normalizer `N` and the aux equations satisfy the
syntactic Bool conditions (`ecl`, `lf`, `letFree`, `wfk`) the CLOSE-B checks ask of them, for all inputs. -/
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- the three syntactic conditions together -/
def GP (e : Expr) : Prop := ecl e = true ∧ lf e = true ∧ letFree e = true

theorem GP_app {f a : Expr} : GP (.app f a) ↔ GP f ∧ GP a := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; tauto
theorem GP_bvar (i : Nat) : GP (.bvar i) := by simp [GP, ecl, lf, letFree]
theorem GP_lit (k : Nat) : GP (.lit (.natVal k)) := by simp [GP, ecl, lf, letFree]
theorem GP_const {n : Name} {us : List Level} : GP (.const n us) ↔ us.all lcl = true := by
  simp [GP, ecl, lf, letFree]
theorem GP_lam {t b : Expr} : GP (.lam t b ⟨.never⟩) ↔ GP t ∧ GP b := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; simp; tauto
theorem GP_pi {t b : Expr} : GP (.forallE t b ⟨.never⟩) ↔ GP t ∧ GP b := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; simp; tauto

theorem lcl_trLevel : ∀ k, lcl (trLevel k) = true
  | 0 => rfl
  | k + 1 => by simp [trLevel, lcl, lcl_trLevel k]

theorem GP_tr : ∀ x, GP (tr x)
  | .bv i => GP_bvar i
  | .c n ls => by
    simp only [tr, GP_const, List.all_eq_true, List.mem_map]
    rintro _ ⟨k, _, rfl⟩; exact lcl_trLevel k
  | .app f a => by simp only [tr, GP_app]; exact ⟨GP_tr f, GP_tr a⟩
  | .lam t b => by simp only [tr, GP_lam]; exact ⟨GP_tr t, GP_tr b⟩
  | .pi t b => by simp only [tr, GP_pi]; exact ⟨GP_tr t, GP_tr b⟩
  | .lt _ t v b => by simp only [tr, GP_app, GP_lam]; exact ⟨⟨GP_tr t, GP_tr b⟩, GP_tr v⟩
  | .nat k => GP_lit k

theorem ecl_tr (x : X) : ecl (tr x) = true := (GP_tr x).1
theorem lf_tr (x : X) : lf (tr x) = true := (GP_tr x).2.1
theorem letFree_tr (x : X) : letFree (tr x) = true := (GP_tr x).2.2

theorem GP_trS (s : Sh) : GP (trS s) := GP_tr _
theorem ecl_trS (s : Sh) : ecl (trS s) = true := (GP_trS s).1
theorem lf_trS (s : Sh) : lf (trS s) = true := (GP_trS s).2.1
theorem letFree_trS (s : Sh) : letFree (trS s) = true := (GP_trS s).2.2

theorem wfk_trS : ∀ (k : Nat) (s : Sh), EngineLam.wfk k (trS s) = true
  | k, .uw => by simp [trS, shTy, tr, trName, splitDots, EngineLam.wfk, ExprSpec.U]
  | k, .bf => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .ls => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .nt => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .p a b => by
    have := wfk_trS k a; have := wfk_trS k b
    simp_all [trS, shTy, tr, EngineLam.wfk, ExprSpec.apps]

/-! ### closure lemmas -/

theorem GP_apps : ∀ (as : List Expr) (f : Expr), GP (Engine.apps f as) ↔ GP f ∧ ∀ a ∈ as, GP a
  | [], f => by simp [Engine.apps]
  | a :: as, f => by
    rw [show Engine.apps f (a :: as) = Engine.apps (.app f a) as from rfl, GP_apps as, GP_app]
    simp; tauto

theorem GP_piV : ∀ (Ts : List Expr) (B : Expr), GP (piV Ts B) ↔ (∀ T ∈ Ts, GP T) ∧ GP B
  | [], B => by simp [piV, piN, nev]
  | T :: Ts, B => by
    have := GP_piV Ts B
    have e : piV (T :: Ts) B = .forallE T (piV Ts B) ⟨.never⟩ := rfl
    rw [e, GP_pi, this]; simp; tauto

theorem GP_lamV : ∀ (Ts : List Expr) (B : Expr), GP (Gen.lamV Ts B) ↔ (∀ T ∈ Ts, GP T) ∧ GP B
  | [], B => by simp [Gen.lamV]
  | T :: Ts, B => by
    have := GP_lamV Ts B
    rw [show Gen.lamV (T :: Ts) B = .lam T (Gen.lamV Ts B) ⟨.never⟩ from rfl, GP_lam, this]; simp; tauto

theorem GP_bvarsE : ∀ n, ∀ e ∈ bvarsE n, GP e
  | 0, e, h => by simp [bvarsE] at h
  | n + 1, e, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · exact GP_bvar _
    · exact GP_bvarsE n e h

theorem GP_bvarsE2 : ∀ n, ∀ e ∈ bvarsE2 n, GP e
  | 0, e, h => by simp [bvarsE2] at h
  | n + 1, e, h => by
    simp only [bvarsE2, List.mem_cons] at h
    rcases h with rfl | h
    · exact GP_bvar _
    · exact GP_bvarsE2 n e h

end Bridge.Close
