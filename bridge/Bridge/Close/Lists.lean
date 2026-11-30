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
    ∀ {x xs}, (x :: xs) <:+ L → kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x = true
  | [], _, _, _, h => by simp at h
  | y :: L, hA, x, xs, h => by
    simp only [allSuf, Bool.and_eq_true] at hA
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h; exact hA.1
    · exact allSuf_at hA.2 h

theorem recNames_eq (L : List (List Ent)) : recNames L = L.flatten.map Ent.name := by
  induction L with
  | nil => rfl
  | cons g gs ih => simp [recNames, gNames] at ih ⊢; rw [ih]

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, hnd, x, y, hx, hy, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · rw [ex, ey]
    · subst ex; exact absurd e.symm (hnd.1 y hy')
    · subst ey; exact absurd e (hnd.1 x hx')
    · exact inj_of_nodup_map hnd.2 hx' hy' e

theorem keyUniq_of {L : List (List Ent)} (hnd : (recNames L).Nodup) : KeyUniq L := by
  intro g hg p hp g' hg' e he hen
  obtain ⟨e1, he1, hep⟩ := List.mem_filterMap.mp hp
  cases e1 with
  | t n s pf => simp at hep
  | d k T v hint =>
    simp only [Option.some.injEq] at hep
    subst hep
    rw [recNames_eq] at hnd
    have : e = .d k T v hint := inj_of_nodup_map hnd (List.mem_flatten.mpr ⟨g', hg', he⟩)
      (List.mem_flatten.mpr ⟨g, hg, he1⟩) (by simpa [Ent.name] using hen)
    subst this
    exact List.mem_filterMap.mpr ⟨_, he, rfl⟩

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
