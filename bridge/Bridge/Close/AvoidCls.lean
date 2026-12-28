/- Bridge.Close.AvoidCls (PROGCK-ALT-C): every record name of a def's records is its def name's extension, or an
`ite` record name. -/
import Bridge.Close.AvoidDef

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- `D` is a prefix of `n` (`n` is `D` extended by string/number components) -/
def IsPre (D : Name) : Name → Prop
  | .anonymous => D = .anonymous
  | n@(.str p _) => D = n ∨ IsPre D p
  | n@(.num p _) => D = n ∨ IsPre D p

theorem IsPre.refl (D : Name) : IsPre D D := by
  cases D <;> simp [IsPre] <;> rfl

theorem IsPre.str {D n : Name} (h : IsPre D n) (s : String) : IsPre D (n.str s) := by
  simp [IsPre, h]

theorem isPre_kname (d : Name) (j : Nat) : IsPre d (kname d j) :=
  IsPre.str (IsPre.str (IsPre.refl d) _) _

theorem isPre_kbname (d : Name) (j : Nat) (b : Bool) : IsPre d (kbname d j b) :=
  IsPre.str (IsPre.str (IsPre.refl d) _) _

theorem isPre_isAt {d : Name} {j : Nat} {n : Name} (h : IsAt d j n) : IsPre d n := by
  rcases h with rfl | rfl | rfl
  · exact isPre_kname d j
  · exact isPre_kbname d j _
  · exact isPre_kbname d j _

theorem thmRK_pre (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X)
    {t : Thm} {r : RK} (ht : t ∈ auxEqs sig kf d i Γ x) (h : thmRK t = some r) :
    ∀ n ∈ gNames r.toG, IsPre d n := by
  obtain ⟨k, hk, -, hg⟩ := thmRK_form h
  obtain ⟨hn, -⟩ := auxNameOf_eq hk
  have hkm : k ∈ AN (auxEqs sig kf d i Γ x) := List.mem_filterMap.mpr ⟨t, ht, hk⟩
  obtain ⟨j, -, -, hj⟩ := (auxNames_spec sig kf d i Γ x).2 k hkm
  have hp : IsPre d k := isPre_isAt hj
  intro n hn'
  rw [hg] at hn'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'
  rcases hn' with rfl | rfl
  · exact hp
  · rw [hn]; exact hp.str _

theorem it_names_cls (s : Sh) : ∀ n ∈ gNames (RK.it s).toG, ∃ r, nameRoot n = some r ∧ iteRoots.contains r = true := by
  intro n hn
  simp only [RK.toG, gNames, iteRecs, iteThms, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨"ite_lt", rfl, by decide⟩
    | exact ⟨"cond_t", rfl, by decide⟩
    | exact ⟨"cond_f", rfl, by decide⟩
    | exact ⟨"ite_ltN", rfl, by decide⟩
    | exact ⟨"ite_beq", rfl, by decide⟩
    | exact ⟨"ite_beqN", rfl, by decide⟩

/-- **the record names of a def**: its def name's extensions (the def, `.eq`/`.zero`/`.succ`, its aux defs and their
equations), or `ite` record names -/
theorem defRecs_names (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) :
    ∀ n ∈ recNames ((defRecs sig kf e).map RK.toG),
      IsPre (trName e.1) n ∨ ∃ r, nameRoot n = some r ∧ iteRoots.contains r = true := by
  intro n hn
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hn
  have itc : ∀ a, itRK a = some y → ∃ r, nameRoot n = some r ∧ iteRoots.contains r = true := by
    intro a ht
    obtain ⟨s, rfl⟩ := itRK_it ht
    exact it_names_cls s n hny
  have thc : ∀ i Γ x a, a ∈ auxEqs sig kf (trName e.1) i Γ x → thmRK a = some y → IsPre (trName e.1) n :=
    fun i Γ x a ha hr => thmRK_pre sig kf _ i Γ x ha hr n hny
  have lpc : ∀ (sA : List RK) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (h : ReducibilityHint),
      (∀ r ∈ sA, ∀ m ∈ gNames r.toG, IsPre (trName e.1) m) →
      y = RK.lp e.1 cj rest res z s iz isu sA h → IsPre (trName e.1) n := by
    intro sA cj rest res z s iz isu h hsA hy
    subst hy
    simp only [RK.toG, gNames, List.map_cons, Ent.name, List.mem_cons, List.map_append, List.mem_append,
      List.mem_flatten, List.mem_map] at hny
    rcases hny with rfl | ⟨a, ⟨l, ⟨r, hr, rfl⟩, ha⟩, hn⟩ | rfl | rfl | ⟨a, ha, -⟩
    · exact IsPre.refl _
    · exact hsA r hr n (List.mem_map.mpr ⟨a, ha, hn⟩)
    · exact (IsPre.refl _).str _
    · exact (IsPre.refl _).str _
    · exact absurd ha (List.not_mem_nil)
  unfold defRecs at hy
  split at hy
  all_goals first | (exfalso; simp at hy; done) | skip
  all_goals
    split at hy
    all_goals first | (exfalso; simp at hy; done) | skip
  all_goals
    split at hy
    all_goals first | (exfalso; simp at hy; done) | skip
  · -- loop
    split at hy
    · simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with (⟨a, ha, hr⟩ | ⟨a, ha, hr⟩) | rfl
      · exact Or.inr (itc a hr)
      · exact Or.inl (thc _ _ _ a ha hr)
      · refine Or.inl (lpc _ _ _ _ _ _ _ _ _ ?_ rfl)
        intro r hr m hm
        obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp hr
        exact thmRK_pre sig kf _ _ _ _ (List.mem_reverse.mp ha) hr m hm
    · simp at hy
  · simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with (⟨a, ha, hr⟩ | ⟨a, ha, hr⟩) | rfl
    · exact Or.inr (itc a hr)
    · exact Or.inl (thc _ _ _ a ha hr)
    · left
      simp only [RK.toG, gNames, List.map_cons, List.map_nil, Ent.name, List.mem_cons, List.not_mem_nil, or_false] at hny
      rcases hny with rfl | rfl
      · exact IsPre.refl _
      · exact (IsPre.refl _).str _

end Bridge.Close
