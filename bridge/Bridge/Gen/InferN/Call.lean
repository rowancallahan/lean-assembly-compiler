import Bridge.Gen.InferN
import Bridge.EvSkeleton
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

theorem inst_trS (s : Sh) : inst [] [] (trS s) = trS s := inst_nil (k := 0) (GenIte.sc_trS s)

theorem substB_inst_trS (done : List Expr) (s : Sh) : substB done (inst [] [] (trS s)) = trS s := by
  rw [inst_trS, GenIte.trS_sub]

theorem chk_closed {ph Γ} : ∀ (as : List X) (ps : List Sh) (done : List Expr),
    Bridge.Skel.Fa2 (fun a p => IH ph Γ a p) as ps →
    Chk (fragTab ph) fragEqs (Γ.map trS) [] [] (ps.map trS) (as.map (N Γ)) done
  | _, _, _, .nil => chk_nil
  | _, _, done, .cons ha hr => by
    refine chk_consB (Ta := trS _) ha ?_ (chk_closed _ _ _ hr)
    rw [substB_inst_trS]; simp

theorem case_call {ph Γ} {n : String} {as : List X} {ps : List Sh} {res : Sh}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (ht : fragTab ph (trName n) = some ⟨[], ps.map trS, trS res⟩)
    (hargs : Bridge.Skel.Fa2 (fun a p => IH ph Γ a p) as ps) :
    IH ph Γ (ExprSpec.apps (.c n []) as) res := by
  unfold IH
  rw [N_call hn]
  exact inf_apps (h := ⟨[], ps.map trS, trS res⟩) ht rfl (chk_closed as ps [] hargs)
    (substB_inst_trS _ _)

theorem prim_tab {ph : List (Name × Head)} {n : String} {ps : List Sh} {res : Sh}
    (h : VType.primSig n = some (ps, res)) : fragTab ph (trName n) = some ⟨[], ps.map trS, trS res⟩ := by
  have := VType.primSig_names h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [VType.primSig, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)
end Bridge.Gen.InferN
