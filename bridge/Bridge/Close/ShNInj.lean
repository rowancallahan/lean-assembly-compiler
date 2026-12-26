import Bridge.GenNorm
namespace Bridge.GenNorm
open ParSpec

private theorem shN_toList_p (a b : Sh) :
    (shN (.p a b)).toList = 'p' :: '_' :: ((shN a).toList ++ '_' :: (shN b).toList) := by
  simp [shN, String.toList_append]

private theorem shN_prefix : ∀ (a a' : Sh) (r r' : List Char),
    (shN a).toList ++ r = (shN a').toList ++ r' → a = a' ∧ r = r' := by
  intro a
  induction a with
  | uw => intro a' r r' h; rcases a' with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp_all [shN]
  | bf => intro a' r r' h; rcases a' with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp_all [shN]
  | ls => intro a' r r' h; rcases a' with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp_all [shN]
  | nt => intro a' r r' h; rcases a' with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp_all [shN]
  | un w => intro a' r r' h; cases w; rcases a' with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp_all [shN]
  | p a b iha ihb =>
    intro a' r r' h
    cases a' with
    | p a1 b1 =>
      simp only [shN_toList_p, List.cons_append, List.cons.injEq, List.append_assoc, true_and] at h
      obtain ⟨h1, h2⟩ := iha a1 _ _ h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨h3, h4⟩ := ihb b1 _ _ h2
      subst h1; subst h3; exact ⟨rfl, h4⟩
    | un w => clear iha ihb; cases w; simp_all [shN]
    | _ => clear iha ihb; simp_all [shN]

theorem shN_inj : ∀ {a b : Sh}, shN a = shN b → a = b := by
  intro a b h
  exact (shN_prefix a b [] [] (by simp [h])).1
end Bridge.GenNorm
