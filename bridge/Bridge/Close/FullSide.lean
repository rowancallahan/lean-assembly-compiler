/- Bridge.Close.FullSide (EXPR-1, FullOk assembly): the decide-level side conditions of the kinds at the full table:
`fragEqs` mention no close name, and the table's `Eq` / `Prod` / `Prod.mk` heads. -/
import Bridge.Close.Gen
import Bridge.Close.Mono

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)

/-- every constant satisfies `P` (`noC`'s shape) -/
def cOk (P : Name → Bool) : Expr → Bool
  | .const m _ => P m
  | .app f a => cOk P f && cOk P a
  | .lam t b _ => cOk P t && cOk P b
  | .forallE t b _ => cOk P t && cOk P b
  | .proj _ _ e => cOk P e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

theorem noC_of_cOk {n : Name} (hn : closeName n = true) : ∀ e, cOk (fun m => !closeName m) e = true → noC n e = true
  | .const m _, h => by
    simp only [cOk, Bool.not_eq_true'] at h; simp only [noC, bne_iff_ne, ne_eq]
    rintro rfl; rw [hn] at h; cases h
  | .app f a, h => by
    simp only [cOk, Bool.and_eq_true] at h; simp only [noC, Bool.and_eq_true]
    exact ⟨noC_of_cOk hn f h.1, noC_of_cOk hn a h.2⟩
  | .lam t b _, h => by
    simp only [cOk, Bool.and_eq_true] at h; simp only [noC, Bool.and_eq_true]
    exact ⟨noC_of_cOk hn t h.1, noC_of_cOk hn b h.2⟩
  | .forallE t b _, h => by
    simp only [cOk, Bool.and_eq_true] at h; simp only [noC, Bool.and_eq_true]
    exact ⟨noC_of_cOk hn t h.1, noC_of_cOk hn b h.2⟩
  | .proj _ _ e, h => by simp only [cOk] at h; simp only [noC]; exact noC_of_cOk hn e h
  | .lit (.strVal _), h => by simp [cOk] at h
  | .lit (.natVal _), _ => rfl
  | .letE _ _ _, h => by simp [cOk] at h
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .fvar _ _, _ => rfl

theorem fragEqs_cOk : Gen.fragEqs.all (fun p => cOk (fun m => !closeName m) p.1) = true := by decide +kernel

/-- **the `eqs.all (noC …)` conjuncts**: `fragEqs` mention no record name -/
theorem fragEqs_noCN {n : Name} (hn : closeName n = true) : Gen.fragEqs.all (fun p => noC n p.1) = true :=
  List.all_eq_true.2 fun p hp => noC_of_cOk hn _ (List.all_eq_true.1 fragEqs_cOk p hp)

/-- the prelude heads `closeTab` reads before the program's -/
theorem closeTab_pre {ph : List (Name × Head)} {n : Name} {h : Head} (hl : (Gen.fragPre ++ deqHeads).lookup n = some h) :
    closeTab ph n = some h := by
  show (Gen.fragPre ++ deqHeads ++ ph).lookup n = some h
  exact Gen.lookup_append_some _ hl

theorem pre_eq : ((Gen.fragPre ++ deqHeads).lookup eqName).map (fun h => h.ps.length) = some 1 := by decide +kernel
theorem pre_prod : (Gen.fragPre ++ deqHeads).lookup (nm "Prod") = some GenIte.prodHead := by decide +kernel
theorem pre_prodMk : (Gen.fragPre ++ deqHeads).lookup (nm2 "Prod" "mk") = some GenIte.prodMkHead := by decide +kernel

theorem closeTab_eqName (ph : List (Name × Head)) :
    (match closeTab ph eqName with | some h => h.ps.length == 1 | none => false) = true := by
  have e := pre_eq
  cases hl : (Gen.fragPre ++ deqHeads).lookup eqName with
  | none => rw [hl] at e; cases e
  | some h =>
    rw [hl] at e; simp only [Option.map_some, Option.some.injEq] at e
    rw [closeTab_pre hl]; simp [e]

theorem closeTab_prod (ph : List (Name × Head)) :
    (closeTab ph (nm "Prod") == some GenIte.prodHead) = true ∧
      (closeTab ph (nm2 "Prod" "mk") == some GenIte.prodMkHead) = true := by
  rw [closeTab_pre pre_prod, closeTab_pre pre_prodMk]; simp

/-- record names are never `False` / `Eq` -/
theorem closeName_ne {k : Name} (hk : closeName k = true) : (k != falseName) = true ∧ (k != eqName) = true := by
  constructor <;> (simp only [bne_iff_ne, ne_eq]; rintro rfl; revert hk; decide)

/-- an equation name `k.eq` is not `k` -/
theorem eq_ne_self (k : Name) : (k.str "eq" != k) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

end Bridge.Close
