/- Bridge.Close.Nodup (PROGCK-ALT-A, WIP): toward `recNames (groupsOf kf (renameProg o))` Nodup. -/
import Bridge.Close.Names

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-! ## `shN` is injective (a prefix code) -/

theorem shN_toList_p (a b : Sh) : (shN (.p a b)).toList = 'p' :: '_' :: ((shN a).toList ++ '_' :: (shN b).toList) := by
  simp [shN, String.toList_append]

theorem shN_code (s1 : Sh) : ∀ (s2 : Sh) (r1 r2 : List Char), (shN s1).toList ++ r1 = (shN s2).toList ++ r2 →
    s1 = s2 ∧ r1 = r2 := by
  induction s1 with
  | p a1 b1 iha ihb =>
    intro s2 r1 r2 h
    cases s2 with
    | p a2 b2 =>
      rw [shN_toList_p, shN_toList_p] at h
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := iha a2 _ _ h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := ihb b2 _ _ h2
      exact ⟨rfl, rfl⟩
    | _ => rw [shN_toList_p] at h; simp [shN] at h
  | _ =>
    intro s2 r1 r2 h
    cases s2 with
    | p a2 b2 => rw [shN_toList_p] at h; simp [shN] at h
    | _ => first | (simp [shN] at h; exact ⟨rfl, h⟩) | simp [shN] at h

theorem shN_inj {s1 s2 : Sh} (h : shN s1 = shN s2) : s1 = s2 :=
  (shN_code s1 s2 [] [] (by rw [h])).1

/-! ## the dedup keeps pairwise different groups -/

theorem dfold_pw : ∀ (xs acc : List RK), acc.Pairwise (fun a b => a.toG ≠ b.toG) →
    (xs.foldl dstep acc).Pairwise (fun a b => a.toG ≠ b.toG)
  | [], _, h => h
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply dfold_pw xs
    unfold dstep; split
    · exact h
    · rename_i hn
      rw [List.pairwise_append]
      refine ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      intro e
      exact hn (List.any_eq_true.mpr ⟨a, ha, decide_eq_true e⟩)

theorem dedup_pw (xs : List RK) : (dedupRK xs).Pairwise (fun a b => a.toG ≠ b.toG) :=
  dfold_pw xs [] List.Pairwise.nil

end Bridge.Close
