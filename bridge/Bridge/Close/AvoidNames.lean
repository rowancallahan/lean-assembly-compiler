/- Bridge.Close.AvoidNames (PROGCK-ALT-C): `avoidP_prog`'s `hD` and `hI` for the renamed program, from distinct,
dot-free def names: each renamed def name is `m` or `nanoProg.<s>`, so it has a program root, and distinct ones are
prefix-incomparable. -/
import Bridge.Close.AvoidCalls
import Bridge.Gen.NamesOk

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

/-- a renamed def name's shape -/
def PShape (N : Name) : Prop := N = .str .anonymous "m" ∨ ∃ a, N = .str (.str .anonymous "nanoProg") a

theorem pshape_root {N : Name} (h : PShape N) : ProgRoot N := by
  rcases h with rfl | ⟨a, rfl⟩
  · exact ⟨"m", rfl, by decide⟩
  · exact ⟨"nanoProg", rfl, by decide⟩

theorem pshape_incomp {A B : Name} (hA : PShape A) (hB : PShape B) (hne : A ≠ B) : Incomp A B := by
  have key : ∀ {A B : Name}, PShape A → PShape B → A ≠ B → ¬ IsPre A B := by
    intro A B hA hB hne h
    rcases hB with rfl | ⟨b, rfl⟩
    · rcases h with h | h
      · exact hne h
      · simp only [IsPre] at h; rcases hA with rfl | ⟨a, rfl⟩ <;> cases h
    · rcases h with h | h
      · exact hne h
      · rcases h with h | h
        · rcases hA with rfl | ⟨a, rfl⟩ <;> simp at h
        · simp only [IsPre] at h; rcases hA with rfl | ⟨a, rfl⟩ <;> cases h
  exact ⟨key hA hB hne, key hB hA (Ne.symm hne)⟩

theorem renN_renS {o : List (String × X × X)} {n : String} (hn : n ∈ o.map (·.1)) :
    renN (renDom o) n = renS n := by
  unfold renN renS renDom
  by_cases hm : n = "m"
  · subst hm; simp
  · have : (List.filter (fun x => x != "m") (List.map (fun x => x.1) o)).contains n = true := by
      simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hn, hm⟩
    rw [if_pos this, if_neg hm]

theorem pshape_ren {s : String} (h : '.' ∉ s.toList) : PShape (trName (renS s)) := by
  rw [trName_renS h]; split
  · rename_i e; subst e; exact .inl rfl
  · exact .inr ⟨s, rfl⟩

/-- **`hD` for the renamed program** -/
theorem hD_ren {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, ProgRoot (trName e.1) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  rw [renN_renS (List.mem_map_of_mem he0)]
  exact pshape_root (pshape_ren (hdot e0 he0))

/-- **`hI` (with the def itself) for the renamed program** -/
theorem hInc_ren {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ o1 e o2, renameProg o = o1 ++ e :: o2 → ∀ e1 ∈ o1 ++ [e], ∀ e' ∈ o2, Incomp (trName e1.1) (trName e'.1) := by
  intro o1 e o2 ho e1 he1 e' he'
  have hsh : ∀ x ∈ renameProg o, PShape (trName x.1) ∧ ∃ x0 ∈ o, x.1 = renS x0.1 := fun x hx => by
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    rw [renN_renS (List.mem_map_of_mem hx0)]
    exact ⟨pshape_ren (hdot x0 hx0), x0, hx0, rfl⟩
  have hm1 : e1 ∈ renameProg o := by
    rw [ho]; rcases List.mem_append.mp he1 with h | h
    · exact List.mem_append_left _ h
    · simp only [List.mem_singleton] at h; subst h; exact List.mem_append_right _ List.mem_cons_self
  have hm2 : e' ∈ renameProg o := by rw [ho]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he')
  obtain ⟨s1, x1, hx1, e1n⟩ := hsh e1 hm1
  obtain ⟨s2, x2, hx2, e2n⟩ := hsh e' hm2
  refine pshape_incomp s1 s2 fun h => ?_
  -- the renamed names are distinct by position
  have hnd' : ((renameProg o).map (·.1)).Nodup := by
    have : (renameProg o).map (·.1) = (o.map (·.1)).map renS := by
      simp only [renameProg, List.map_map]
      exact List.map_congr_left fun x hx => renN_renS (List.mem_map_of_mem hx)
    rw [this]; exact List.pairwise_map.2 (hnd.imp fun hne e => hne (renS_inj e))
  rw [ho, List.map_append, List.map_cons] at hnd'
  have hne : e1.1 ≠ e'.1 := by
    rcases List.mem_append.mp he1 with h1 | h1
    · exact fun e => (List.nodup_append.mp hnd').2.2 _ (List.mem_map_of_mem h1) _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem he')) e
    · simp only [List.mem_singleton] at h1; subst h1
      exact fun e => (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (e ▸ List.mem_map_of_mem he')
  apply hne
  rw [e1n, e2n] at h ⊢
  rw [trName_renS (hdot x1 hx1), trName_renS (hdot x2 hx2)] at h
  congr 1
  split at h <;> split at h <;> rename_i h1 h2
  · rw [h1, h2]
  · cases h
  · cases h
  · injection h with _ h

end Bridge.Close
