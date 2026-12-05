/- Bridge.Close.LoopAvoid (PROGCK-ALT-B): the within-def avoidance of a LOOP def (`hloop` of
`AvoidDef.within_defRecs`). A loop def's records are its `ite` records, the aux records of its zero arm `z` in
reversed `auxEqs` order, then the loop group `.lp` (def, the succ arm's aux records, `n.zero`, `n.succ`). This is
`within_core` with `last := .lp …`: an aux right side of `z` sits at positions inside `z`'s range
(`auxEqs_rhs`, `N_cnsts`), so it names no aux record of the succ arm (positions after `z`), and by the body
hypothesis not the loop's own `n` / `n.zero` / `n.succ`. -/
import Bridge.Close.AvoidDef
import Bridge.Close.Prefix

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- a loop def's own names -/
def lpL (d : Name) (n : Name) : Bool := n == d || n == d.str "zero" || n == d.str "succ"

theorem strNe : ∀ (k : Name) (s : String), Name.str k s ≠ k
  | .anonymous, _, h => by cases h
  | .str k' s', s, h => by injection h with h1 _; exact strNe k' s' h1
  | .num k' i, s, h => by cases h

theorem strNe2 : ∀ (k : Name) (X j : String), Name.str (Name.str k X) j ≠ k
  | .anonymous, _, _, h => by cases h
  | .str k' s', X, j, h => by injection h with h1 _; exact strNe2 k' s' X h1
  | .num k' i, _, _, h => by cases h

theorem avoidX_xcs {L : Name → Bool} : ∀ {x : X}, avoidX L x = true → ∀ c ∈ xcs x, L (trName c) = false
  | .c n _, h, c, hc => by
    simp only [xcs, List.mem_singleton] at hc; subst hc
    simpa [avoidX] using h
  | .app f a, h, c, hc | .lam f a, h, c, hc | .pi f a, h, c, hc => by
    simp only [avoidX, Bool.and_eq_true] at h
    simp only [xcs, List.mem_append] at hc
    exact hc.elim (avoidX_xcs h.1 c) (avoidX_xcs h.2 c)
  | .lt _ t v b, h, c, hc => by
    simp only [avoidX, Bool.and_eq_true] at h
    simp only [xcs, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact avoidX_xcs h.1.1 c hc
    · exact avoidX_xcs h.1.2 c hc
    · exact avoidX_xcs h.2 c hc
  | .bv _, _, c, hc | .nat _, _, c, hc => by simp [xcs] at hc

theorem lp_flat_names : ∀ l : List RK, (l.map RK.toG).flatten.map Ent.name = l.flatMap fun x => gNames x.toG
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons, lp_flat_names l]; rfl

theorem lp_thm_names : ∀ (l : List Thm), ∀ n ∈ (l.filterMap thmRK).flatMap (fun x => gNames x.toG),
    ∃ t ∈ l, ∃ k, auxNameOf? t.n = some k ∧ (n = k ∨ n = k.str "eq") := by
  intro l n hn
  obtain ⟨x, hx, hnx⟩ := List.mem_flatMap.mp hn
  obtain ⟨t, ht, hxt⟩ := List.mem_filterMap.mp hx
  obtain ⟨k, hk, -, hg⟩ := thmRK_form hxt
  rw [hg] at hnx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnx
  refine ⟨t, ht, k, hk, ?_⟩
  rcases hnx with rfl | rfl
  · exact .inl rfl
  · exact .inr (auxNameOf_some hk).1

theorem isAtForm {d : Name} {j : Nat} {k : Name} (h : IsAt d j k) :
    ∃ X, k = .str (.str d X) (toString j) ∧ (X = "k" ∨ X = "kbt" ∨ X = "kbe") := by
  rcases h with rfl | rfl | rfl
  · exact ⟨"k", rfl, .inl rfl⟩
  · exact ⟨"kbt", rfl, .inr (.inl rfl)⟩
  · exact ⟨"kbe", rfl, .inr (.inr rfl)⟩

theorem fixedN_not_close : fixedN.all (fun n => !closeName n) = true := by decide +kernel

/-- **`hloop`**: a loop def's records avoid the names of themselves and their def's later records, given the zero
arm mentions no aux-shaped name and not the loop's own names, and the def's record names are `closeName`s -/
theorem hloop_of (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X)
    (hcl : ∀ n ∈ recNames ((defRecs sig kf e).map RK.toG), closeName n = true)
    (hz : ∀ ps res ls Mo fi z T0 s, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) →
      avoidX auxLike z = true ∧ avoidX (lpL (trName e.1)) z = true) :
    ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → IsLoopB b →
      ∀ Aj x Bj, defRecs sig kf e = Aj ++ x :: Bj →
        AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x := by
  intro ps res b hs hb hl Aj x Bj h
  obtain ⟨ls, Mo, fi, z, T0, s, rfl⟩ := hl
  obtain ⟨hzA, hzL⟩ := hz ps res ls Mo fi z T0 s hs hb
  have hrecs := h
  unfold defRecs at h
  rw [hs] at h; simp only at h; rw [hb] at h; simp only at h
  split at h
  · rename_i hc
    have hsub : ∀ y ∈ (auxEqs sig kf (trName e.1) (loopZPos ls Mo fi) ps.reverse z).reverse.filterMap thmRK ++ [(RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1))], y ∈ defRecs sig kf e := by
      intro y hy
      rw [hrecs]
      have : y ∈ Aj ++ x :: Bj := by
        rw [← h]
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (List.mem_append_right _ hy)
        · exact List.mem_append_right _ hy
      exact this
    refine within_core sig kf (trName e.1) (loopZPos ls Mo fi) ps.reverse z (((auxEqs sig kf (trName e.1) (loopZPos ls Mo fi) ps.reverse z) ++ (auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s)).filterMap itRK) (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1))
      (fun y hy => by obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hy; exact itRK_it ht) hzA
      (fun n hn => hcl n (by
        obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hn
        exact mem_recNames_map.mpr ⟨y, hsub y hy, hny⟩)) ?_ trivial Aj x Bj (by rw [← h]; simp [List.append_assoc])
    -- the aux right sides of `z` avoid the loop group's names
    intro t ht hn
    obtain ⟨q, Γ', y, hr, h1, h2, hx⟩ := auxEqs_rhs sig kf (trName e.1) (loopZPos ls Mo fi) ps.reverse z t ht hn
    rw [hr]
    have hyA := hx auxLike hzA
    have hyL := hx (lpL (trName e.1)) hzL
    have hlpcl : ∀ m ∈ gNames (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1)).toG, closeName m = true := fun m hm =>
      hcl m (mem_recNames_map.mpr ⟨(RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1)), hsub (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1)) (by simp), hm⟩)
    refine avoidC_of_cnsts fun m hm => ?_
    cases hc : (gNames (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) ((auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap thmRK) (.regular 1)).toG).contains m with
    | false => rfl
    | true =>
      exfalso
      have hm' := List.contains_iff_mem.mp hc
      have hmc := hlpcl m hm'
      -- the shape of the loop group's names
      have hgn : m = (trName e.1) ∨ (∃ t' ∈ (auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse, ∃ k, auxNameOf? t'.n = some k ∧ (m = k ∨ m = k.str "eq")) ∨
          m = (trName e.1).str "zero" ∨ m = (trName e.1).str "succ" := by
        simp only [RK.toG, gNames, List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, Ent.name] at hm'
        rcases hm' with h0 | h0 | h0 | h0
        · exact .inl h0
        · rw [lp_flat_names] at h0; exact .inr (.inl (lp_thm_names _ m h0))
        · exact .inr (.inr (.inl h0))
        · exact .inr (.inr (.inr h0))
      rcases N_cnsts (trName e.1) q Γ' y m hm with hu | hf | ⟨j, hj1, hj2, hj⟩
      · -- a user constant of `z`
        obtain ⟨c, hcy, rfl⟩ := List.mem_map.mp hu
        have a1 := avoidX_xcs hyA c hcy
        have a2 := avoidX_xcs hyL c hcy
        simp only [lpL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at a2
        rcases hgn with h0 | ⟨t', -, k, hk, hk'⟩ | h0 | h0
        · exact a2.1.1 h0
        · have : auxLike (trName c) = true := by
            rcases hk' with h0 | h0
            · rw [h0]; simp [auxLike, (auxNameOf_some hk).2]
            · rw [h0]; simp [auxLike, auxNameOf?, (auxNameOf_some hk).2]
          rw [a1] at this; cases this
        · exact a2.1.2 h0
        · exact a2.2 h0
      · -- a fixed prelude name is no `closeName`
        have := List.all_eq_true.mp fixedN_not_close m hf
        rw [hmc] at this; cases this
      · -- an aux name inside `z`'s range
        have hjz : loopZPos ls Mo fi ≤ j ∧ j < loopZPos ls Mo fi + size z := ⟨by omega, by omega⟩
        obtain ⟨X, rfl, hX⟩ := isAtForm hj
        rcases hgn with h0 | ⟨t', ht', k, hk, hk'⟩ | h0 | h0
        · exact strNe2 _ _ _ h0
        · obtain ⟨j', hj1', hj2', hj'⟩ := (auxNames_spec sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).2 k
            (List.mem_filterMap.mpr ⟨t', List.mem_reverse.mp ht', hk⟩)
          rcases hk' with h0 | h0
          · have := isAt_inj (h0 ▸ (show IsAt (trName e.1) j (Name.str (Name.str (trName e.1) X) (toString j)) by
              rcases hX with rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl))) hj'
            simp only [loopZPos, loopSPos, size] at hjz hj1'
            omega
          · injection h0 with _ h0'; exact toString_ne_eq j h0'
        · injection h0 with h0'; exact strNe _ _ h0'
        · injection h0 with h0'; exact strNe _ _ h0'
  · simp at h

end Bridge.Close
