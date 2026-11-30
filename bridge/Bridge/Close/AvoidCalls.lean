/- Bridge.Close.AvoidCalls (PROGCK-ALT-C): `avoidP_prog`'s `hcall` on the renamed program, from `emitXs_calls`
(no forward calls; a def names itself only in its loop's succ arm). -/
import Bridge.Close.AvoidX
import Bridge.Close.Rename
import Bridge.Gen.Calls

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

theorem xcsA_eq : ∀ x : X, xcsA x = consts x
  | .bv _ | .nat _ => rfl
  | .c _ _ => rfl
  | .app f a | .lam f a | .pi f a => by simp [xcsA, consts, xcsA_eq f, xcsA_eq a]
  | .lt _ t v b => by simp [xcsA, consts, xcsA_eq t, xcsA_eq v, xcsA_eq b]

theorem consts_strip : ∀ (k : Nat) (v b : X), strip k v = some b → ∀ m ∈ consts b, m ∈ consts v
  | 0, v, b, h, m, hm => by simp [strip] at h; subst h; exact hm
  | k + 1, .lam t v, b, h, m, hm => by
    simp only [strip] at h
    simp only [consts, List.mem_append]; exact .inr (consts_strip k v b h m hm)
  | k + 1, .bv _, _, h, _, _ | k + 1, .c _ _, _, h, _, _ | k + 1, .app _ _, _, h, _, _
  | k + 1, .pi _ _, _, h, _, _ | k + 1, .lt _ _ _ _, _, h, _, _ | k + 1, .nat _, _, h, _, _ => by simp [strip] at h

theorem consts_renX (D : List String) : ∀ (v : X), ∀ m ∈ consts (renX D v), ∃ m0 ∈ consts v, m = renN D m0
  | .bv _, m, h | .nat _, m, h => by simp [renX, consts] at h
  | .c n _, m, h => by simp [renX, consts] at h; exact ⟨n, by simp [consts], h⟩
  | .app f a, m, h | .lam f a, m, h | .pi f a, m, h => by
    simp only [renX, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m0, h0, e⟩ := consts_renX D f m h; exact ⟨m0, by simp [consts, h0], e⟩
    · obtain ⟨m0, h0, e⟩ := consts_renX D a m h; exact ⟨m0, by simp [consts, h0], e⟩
  | .lt nd t w b, m, h => by
    simp only [renX, consts, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨m0, h0, e⟩ := consts_renX D t m h; exact ⟨m0, by simp [consts, h0], e⟩
    · obtain ⟨m0, h0, e⟩ := consts_renX D w m h; exact ⟨m0, by simp [consts, h0], e⟩
    · obtain ⟨m0, h0, e⟩ := consts_renX D b m h; exact ⟨m0, by simp [consts, h0], e⟩

theorem map_split {α β : Type} (f : α → β) : ∀ (o : List α) (o1 : List β) (e : β) (o2 : List β),
    o.map f = o1 ++ e :: o2 → ∃ e0, o[o1.length]? = some e0 ∧ e = f e0 ∧
      ∀ j < o1.length, ∀ e1, o[j]? = some e1 → f e1 ∈ o1
  | [], o1, e, o2, h => by cases o1 <;> simp at h
  | a :: o, [], e, o2, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨a, rfl, h.1.symm, fun j hj => by simp at hj⟩
  | a :: o, b :: o1, e, o2, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨e0, h0, he, hl⟩ := map_split f o o1 e o2 h.2
    refine ⟨e0, by simpa using h0, he, fun j hj e1 h1 => ?_⟩
    cases j with
    | zero => simp at h1; subst h1; rw [h.1]; exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (hl j (by simp at hj; omega) e1 (by simpa using h1))

/-- **`hcall`'s callee fact on the renamed program**: a program-named constant of a renamed body is the renamed
name of an earlier def or of the def itself. From `emitXs_calls` (weakened: an earlier def, or the def itself) and
the fragment's own constants not being program names after renaming (`hfrag`) -/
theorem callee_ren {o : List (String × X × X)}
    (hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n)
    (hfrag : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → closeName (trName (renN (renDom o) m)) = false) :
    ∀ o1 e o2, renameProg o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true →
      ∃ e1 ∈ o1 ++ [e], trName c = trName e1.1 := by
  intro o1 e o2 ho ps res b _ hb c hc hcn
  obtain ⟨⟨n, ty, v⟩, h0, rfl, hl⟩ := map_split _ o o1 e o2 ho
  simp only at hb
  rw [strip_renX] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [xcsA_eq] at hc
  obtain ⟨m, hm, rfl⟩ := consts_renX _ b0 c hc
  have hmv := consts_strip _ v b0 hb0 m hm
  cases hf : fragC m
  · rcases hcalls _ n ty v h0 m (mem_callNames.mpr ⟨hmv, hf⟩) with ⟨j', hj', hj⟩ | rfl
    · cases h1 : o[j']? with
      | none => simp [h1] at hj
      | some e1 =>
        simp only [h1, Option.map_some, Option.some.injEq] at hj
        exact ⟨_, List.mem_append_left _ (hl j' hj' e1 h1), by rw [← hj]⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
  · rw [hfrag _ (List.mem_of_getElem? h0) m hmv hf] at hcn; cases hcn

/-- `hcall_of` allowing the def itself (its loop's self-call) -/
theorem hcall_of' {kf : Nat} {o : List (String × X × X)}
    (hD : ∀ e ∈ o, ProgRoot (trName e.1))
    (hInc : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ e1 ∈ o1 ++ [e], ∀ e' ∈ o2, Incomp (trName e1.1) (trName e'.1))
    (hc : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true →
      ∃ e1 ∈ o1 ++ [e], trName c = trName e1.1) :
    ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true →
      ∀ e' ∈ o2, trName c ∉ recNames ((defRecs (sigOf o) kf e').map RK.toG) := by
  intro o1 e o2 ho ps res b hs hb c hc' hcn e' he'
  obtain ⟨e1, he1, hce⟩ := hc o1 e o2 ho ps res b hs hb c hc' hcn
  rw [hce]
  have he1o : e1 ∈ o := by
    rw [ho]; rcases List.mem_append.mp he1 with h | h
    · exact List.mem_append_left _ h
    · simp only [List.mem_singleton] at h; subst h; exact List.mem_append_right _ List.mem_cons_self
  exact notMem_defRecs (sigOf o) kf (hD e1 he1o) (hInc o1 e o2 ho e1 he1 e' he') (IsPre.refl _)

end Bridge.Close
