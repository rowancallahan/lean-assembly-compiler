import Bridge.GenNorm
namespace Bridge.GenNorm
open ParSpec

private theorem shN_toList_p (a b : Sh) :
    (shN (.p a b)).toList = 'p' :: '_' :: ((shN a).toList ++ '_' :: (shN b).toList) := by
  simp [shN, String.toList_append]

private theorem shN_prefix : ∀ (a a' : Sh) (r r' : List Char),
    (shN a).toList ++ r = (shN a').toList ++ r' → ExprSpec.wSh a = ExprSpec.wSh a' ∧ r = r' := by
  intro a
  induction a with
  | uw => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | b8 => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | big => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | w32 => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | huge => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | any => intro a' r r' h; cases a' <;> simp_all [shN, ExprSpec.wSh]
  | bf => intro a' r r' h; cases a' <;> simp_all [shN]
  | ls => intro a' r r' h; cases a' <;> simp_all [shN]
  | nt => intro a' r r' h; cases a' <;> simp_all [shN]
  | p a b iha ihb =>
    intro a' r r' h
    cases a' with
    | p a1 b1 =>
      simp only [shN_toList_p, List.cons_append, List.cons.injEq, List.append_assoc, true_and] at h
      obtain ⟨h1, h2⟩ := iha a1 _ _ h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨h3, h4⟩ := ihb b1 _ _ h2
      exact ⟨by simp only [ExprSpec.wSh, h1, h3], h4⟩
    | _ => clear iha ihb; simp_all [shN]

theorem shN_inj : ∀ {a b : Sh}, shN a = shN b → ExprSpec.wSh a = ExprSpec.wSh b := by
  intro a b h
  exact (shN_prefix a b [] [] (by simp [h])).1
end Bridge.GenNorm
