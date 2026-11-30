/- Bridge.Gen.InferN.Let: the bvar, `let` and `Prod.casesOn` nodes (both become a call of their aux def on the env
and the scrutinee / let value). -/
import Bridge.Gen.InferN

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases
open Bridge.Real.NanoDen (nm nm2)

theorem substB_sc0 (d : List Expr) : ∀ {e : Expr}, sc 0 e = true → substB d e = e
  | .bvar _, h => by simp [sc] at h
  | .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, substB_sc0 d h.1, substB_sc0 d h.2]
  | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _
  | .letE _ _ _, _ | .proj _ _ _, _ => rfl

theorem closed_trS (d : List Expr) (s : Sh) : substB d (inst [] [] (trS s)) = trS s := by
  rw [inst_nil (GenIte.sc_trS s), substB_sc0 d (GenIte.sc_trS s)]

section
variable {tab : Tab} {eqs : List (Expr × Expr)}

theorem inf_env {Γ : List Sh} {i : Nat} {s : Sh} (h : Γ[i]? = some s) :
    Inf tab eqs (Γ.map trS) (.bvar i) (trS s) := inf_bvar (by simp [h])

/-- the env arguments `bvarsE m` against the first `m` env types (outermost first), then the rest -/
theorem chk_env {Γ : List Sh} {Ts as : List Expr} (hr : ∀ done, Chk tab eqs (Γ.map trS) [] [] Ts as done) :
    ∀ m, m ≤ Γ.length → ∀ done,
      Chk tab eqs (Γ.map trS) [] [] (((Γ.take m).map trS).reverse ++ Ts) (bvarsE m ++ as) done
  | 0, _, done => by simpa [bvarsE] using hr done
  | m + 1, hm, done => by
    have hg : Γ[m]? = some Γ[m] := List.getElem?_eq_getElem (by omega)
    have e : ((Γ.take (m + 1)).map trS).reverse = trS Γ[m] :: ((Γ.take m).map trS).reverse := by
      rw [List.take_add_one, hg]; simp only [List.map_append, List.reverse_append, Option.toList_some, List.map_cons, List.map_nil]; rfl
    rw [e]
    exact chk_consB (inf_env hg) (by rw [closed_trS]; simp) (chk_env hr m (by omega) _)

theorem chk_envAll {Γ : List Sh} {Ts as : List Expr} (hr : ∀ done, Chk tab eqs (Γ.map trS) [] [] Ts as done)
    (done : List Expr) : Chk tab eqs (Γ.map trS) [] [] ((Γ.map trS).reverse ++ Ts) (bvarsE Γ.length ++ as) done := by
  simpa using chk_env hr Γ.length (Nat.le_refl _) done

/-- a call of an aux def on the env and one more argument -/
theorem inf_aux {Γ : List Sh} {k : Name} {A S : Expr} {a : Expr}
    (hk : tab k = some ⟨[], (Γ.map trS).reverse ++ [A], S⟩) (hA : sc 0 A = true) (hS : sc 0 S = true)
    (ha : Inf tab eqs (Γ.map trS) a A) : Inf tab eqs (Γ.map trS) (Engine.apps (.const k []) (bvarsE Γ.length ++ [a])) S :=
  inf_apps hk rfl (chk_envAll (fun done => chk_consB ha (by rw [inst_nil hA, substB_sc0 _ hA]; simp) chk_nil) [])
    (by rw [inst_nil hS, substB_sc0 _ hS])
end

theorem case_bvar {ph : List (Name × Head)} {d : Name} {p : Nat} {Γ : List Sh} {i : Nat} {s : Sh} (h : Γ[i]? = some s) :
    IH ph d p Γ (.bv i) s := inf_env h

theorem case_let {ph : List (Name × Head)} {d : Name} {i : Nat} {Γ : List Sh} {nd : Bool} {t v b : X} {sv sb : Sh}
    (hk : fragTab ph (kname d i) = some ⟨[], ((sv :: Γ).map trS).reverse, trS sb⟩)
    (hv : IH ph d (i + 1 + size t) Γ v sv) : IH ph d i Γ (.lt nd t v b) sb := by
  unfold IH
  show Inf _ _ _ (Engine.apps (.const (kname d i) []) (bvarsE Γ.length ++ [N d (i + 1 + size t) Γ v])) _
  exact inf_aux (by simpa using hk) (GenIte.sc_trS sv) (GenIte.sc_trS sb) hv

theorem case_cases {ph : List (Name × Head)} {d : Name} {i : Nat} {Γ : List Sh} {ls : List Nat} {A B Mo v T1 T2 body : X}
    {l r sb : Sh}
    (hk : fragTab ph (kname d i)
      = some ⟨[], (Γ.map trS).reverse ++ [Engine.apps (.const (nm "Prod") [.zero, .zero]) [trS l, trS r]], trS sb⟩)
    (hv : IH ph d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v (.p l r)) :
    IH ph d i Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body))) sb := by
  unfold IH
  show Inf _ _ _ (Engine.apps (.const (kname d i) [])
    (bvarsE Γ.length ++ [N d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v])) _
  exact inf_aux hk (GenIte.sc_trS (.p l r)) (GenIte.sc_trS sb) hv

end Bridge.Gen.InferN
