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
    {kf : Nat} {R : List Rec} : ∀ {L : List RK}, allSuf tabF eqs K sig kf R L = true →
    ∀ {x xs}, (x :: xs) <:+ L → kindB (tabB tabF ((x :: xs).map RK.toRec)) eqs K sig kf R x = true
  | [], _, _, _, h => by simp at h
  | y :: L, hA, x, xs, h => by
    simp only [allSuf, Bool.and_eq_true] at hA
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h; exact hA.1
    · exact allSuf_at hA.2 h

theorem key_uniq : ∀ {L : List Rec}, (recNames L).Nodup →
    (∀ r1 ∈ L, ∀ r2 ∈ L, r1.k = r2.k → r1 = r2) ∧ (∀ r1 ∈ L, ∀ r2 ∈ L, r1.k ≠ r2.n)
  | [], _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | r :: L, hnd => by
    have hn : recNames (r :: L) = r.k :: r.n :: recNames L := by simp [recNames]
    rw [hn] at hnd
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn', hnd''⟩ := List.nodup_cons.mp hnd'
    obtain ⟨ih1, ih2⟩ := key_uniq hnd''
    have kin : ∀ r' ∈ L, r'.k ∈ recNames L := fun r' h => List.mem_flatMap.mpr ⟨r', h, by simp⟩
    have nin : ∀ r' ∈ L, r'.n ∈ recNames L := fun r' h => List.mem_flatMap.mpr ⟨r', h, by simp⟩
    refine ⟨fun r1 h1 r2 h2 e => ?_, fun r1 h1 r2 h2 e => ?_⟩
    · rcases List.mem_cons.mp h1 with e1 | h1' <;> rcases List.mem_cons.mp h2 with e2 | h2'
      · rw [e1, e2]
      · subst e1; exact absurd (e ▸ kin r2 h2') (fun h => hk (List.mem_cons_of_mem _ h))
      · subst e2; exact absurd (e.symm ▸ kin r1 h1') (fun h => hk (List.mem_cons_of_mem _ h))
      · exact ih1 r1 h1' r2 h2' e
    · rcases List.mem_cons.mp h1 with e1 | h1' <;> rcases List.mem_cons.mp h2 with e2 | h2'
      · subst e1 e2; exact hk (e ▸ List.mem_cons_self)
      · subst e1; exact hk (List.mem_cons_of_mem _ (e ▸ nin r2 h2'))
      · subst e2; exact hn' (e ▸ kin r1 h1')
      · exact ih2 r1 h1' r2 h2' e

theorem recDs_mem_ds {d : Declaration} : ∀ {L : List Rec} {ds : Array Declaration}, d ∈ ds → d ∈ recDs ds L
  | [], _, h => h
  | r :: L, ds, h => by
    show d ∈ recDs ((ds.push r.dD).push r.tD) L
    exact recDs_mem_ds (Array.mem_push_of_mem _ (Array.mem_push_of_mem _ h))

theorem recDs_mem_t : ∀ {L : List Rec} {ds : Array Declaration} {r : Rec}, r ∈ L → r.tD ∈ recDs ds L
  | [], _, _, h => by simp at h
  | r' :: L, ds, r, h => by
    show r.tD ∈ recDs ((ds.push r'.dD).push r'.tD) L
    rcases List.mem_cons.mp h with e | h
    · subst e; exact recDs_mem_ds (Array.mem_push_self)
    · exact recDs_mem_t h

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
