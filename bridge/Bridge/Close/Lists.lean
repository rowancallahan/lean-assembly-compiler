/- Bridge.Close.Lists (CLOSE-B): list facts for the assembly: suffixes of a mapped list, `allSuf` at a suffix,
key uniqueness from `Nodup (recNames L)`, membership in `recDs`, freshness from the prelude's install skeletons. -/
import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ParSpec

theorem suffix_map {α β : Type} (f : α → β) {l : List β} :
    ∀ {L : List α}, l <:+ L.map f → ∃ S, S <:+ L ∧ S.map f = l
  | [], h => ⟨[], List.nil_suffix, by simpa using h⟩
  | a :: L, h => by
    rcases List.suffix_cons_iff.mp h with h | h
    · exact ⟨a :: L, List.suffix_refl _, h.symm⟩
    · obtain ⟨S, hS, e⟩ := suffix_map f h
      exact ⟨S, hS.trans (List.suffix_cons a L), e⟩

theorem allSuf_at {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} : ∀ {L : List RK}, allSuf tabF eqs K sig kf R L = true →
    ∀ {x xs}, (x :: xs) <:+ L → (match x with
      | .lp nS rest res z s iz isu sAux hint => lpB (tabB tabF (xs.map RK.toG)) eqs K sig kf R nS rest res z s iz isu sAux hint
      | _ => kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x) = true
  | [], _, _, _, h => by simp at h
  | y :: L, hA, x, xs, h => by
    simp only [allSuf, Bool.and_eq_true] at hA
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h; exact hA.1
    · exact allSuf_at hA.2 h

theorem tabB_cons (tabF : Tab) (g : List Ent) (gs : List (List Ent)) :
    tabB tabF (g :: gs) = tabOff (tabB tabF gs) fun m => (gNames g).contains m := by
  funext m
  show (if (recNames (g :: gs)).contains m = true then none else tabF m) =
    (if (gNames g).contains m = true then none else (if (recNames gs).contains m = true then none else tabF m))
  have e : (recNames (g :: gs)).contains m = ((gNames g).contains m || (recNames gs).contains m) := by
    simp [recNames, List.contains_append]
  rw [e]
  cases (gNames g).contains m <;> cases (recNames gs).contains m <;> rfl

theorem recDs_mem_ds {d : Declaration} : ∀ {L : List (List Ent)} {ds : Array Declaration}, d ∈ ds → d ∈ recDs ds L
  | [], _, h => h
  | g :: L, ds, h => by
    show d ∈ recDs (pushG ds g) L
    exact recDs_mem_ds (mem_pushG_ds h)

theorem recDs_mem : ∀ {L : List (List Ent)} {ds : Array Declaration} {g : List Ent} {e : Ent}, g ∈ L → e ∈ g →
    e.decl ∈ recDs ds L
  | [], _, _, _, h, _ => by simp at h
  | g' :: L, ds, g, e, h, he => by
    show e.decl ∈ recDs (pushG ds g') L
    rcases List.mem_cons.mp h with rfl | h
    · exact recDs_mem_ds (mem_pushG he)
    · exact recDs_mem h he

/-- a name the prelude does not install is not found in the accepted env -/
theorem find_none_of_skel {pins : List NatOpPinSet} {pre : Array Declaration} {env : Env}
    (acc : Cached.checkDecls .verified pins pre = .ok env) {n : Name}
    (h : ((Cached.streamSkels pre.toList).map Cached.skelName).contains n = false) : env.find? n = none := by
  have hs := Cached.checkDecls_skels acc
  cases hf : env.find? n with
  | none => rfl
  | some c =>
    exfalso
    have hc := List.mem_of_find?_eq_some hf
    have hn : c.name = n := by simpa using List.find?_some hf
    have : n ∈ (Cached.envSkels env).map Cached.skelName :=
      List.mem_map.mpr ⟨Cached.ciSkel c, List.mem_map.mpr ⟨c, hc, rfl⟩, by simp [hn]⟩
    rw [hs] at this
    simp [this] at h

end Bridge.Close
