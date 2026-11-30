/- Bridge.Close.PdInputs (ENTRY-SRC): inputs of ALT-A's `pdB_full` (Close/FullPdIt).
* `pd_hty`: the N-form's `tyOk` at the program table, for every `.pd` record of `genClose kf o`: it is the third
  `tyOk` conjunct of `Thm.ok` of the def's own equation `n.eq`, which is in `fragThms kf o`. -/
import Bridge.Close.RecNodup
import Bridge.Gen.ProgCkFacts

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- a def's own equation (non-loop body) -/
def eqThmOf (ps : List Sh) (res : Sh) (b : X) (n : Name) : Thm :=
  ⟨n.str "eq", ps.map trS, AddOne.L1, trS res, apps (.const n []) (bvarsE ps.length), N n 0 ps.reverse b⟩

theorem itRK_pd {t : Thm} {ps : List Sh} {res : Sh} {b : X} {n en : Name} {hint : ReducibilityHint} :
    itRK t ≠ some (RK.pd ps res b n en hint) := by
  unfold itRK; split
  · split <;> simp
  · simp

theorem thmRK_pd {t : Thm} {ps : List Sh} {res : Sh} {b : X} {n en : Name} {hint : ReducibilityHint} :
    thmRK t ≠ some (RK.pd ps res b n en hint) := by
  unfold thmRK; split
  · simp
  · split <;> simp

/-- a `.pd` record comes with its def's own equation -/
theorem defRecs_pd {sig : String → Option (List Sh × Sh)} {kf : Nat} {e : String × X × X}
    {ps : List Sh} {res : Sh} {b : X} {n en : Name} {hint : ReducibilityHint}
    (h : RK.pd ps res b n en hint ∈ defRecs sig kf e) : eqThmOf ps res b n ∈ defEqs sig kf e := by
  obtain ⟨nm0, ty, v⟩ := e
  unfold defRecs at h
  unfold defEqs
  simp only at h ⊢
  split at h
  · rename_i ps' res' hs
    rw [hs]; simp only
    split at h
    · rename_i b' hb
      rw [hb]; simp only
      split at h
      · split at h
        · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at h
          rcases h with ((⟨t, -, ht⟩ | ⟨t, -, ht⟩) | h)
          · exact absurd ht itRK_pd
          · exact absurd ht thmRK_pd
          · cases h
        · cases h
      · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at h
        rcases h with (⟨t, -, ht⟩ | ⟨t, -, ht⟩) | h
        · exact absurd ht itRK_pd
        · exact absurd ht thmRK_pd
        · cases h
          split
          · rename_i heq; exact (heq _ _ _ _ _ _ rfl).elim
          · exact List.mem_cons_self ..
    · cases h
  · cases h

/-- **`pdB_full`'s `hty`**: for every `.pd` record of the program, the N-form types at the result shape, at any table
where all of `fragThms` pass -/
theorem pd_hty {kf K : Nat} {o : List (String × X × X)} {tab : Tab}
    {ps : List Sh} {res : Sh} {b : X} {n en : Name} {hint : ReducibilityHint}
    (hmem : RK.pd ps res b n en hint ∈ genClose kf o)
    (hthm : (Gen.fragThms kf o).all (fun t => t.ok tab Gen.fragEqs K) = true) :
    tyOk tab Gen.fragEqs (ps.reverse.map trS) K (N n 0 ps.reverse b) (trS res) = true := by
  obtain ⟨e, he, hr⟩ := List.mem_flatMap.1 (mem_dedupRK hmem)
  have ht : eqThmOf ps res b n ∈ Gen.fragThms kf o :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, defRecs_pd hr⟩)
  have hok := List.all_eq_true.1 hthm _ ht
  simp only [Thm.ok, Bool.and_eq_true] at hok
  have := hok.2
  simpa [eqThmOf, List.map_reverse] using this

/-- a plain (non-loop) def's own equation is in `defEqs` -/
theorem defEqs_plain {sig : String → Option (List Sh × Sh)} {kf : Nat} {n : String} {ty val : X}
    {ps : List Sh} {res : Sh} {b : X} (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    eqThmOf ps res b (trName n) ∈ defEqs sig kf (n, ty, val) := by
  unfold defEqs
  simp only [hs, hb]
  first
  | exact List.mem_cons_self ..
  | (split
     · rename_i ls Mo fi z T s heq; exact absurd heq (hl ls Mo fi z T s)
     · exact List.mem_cons_self ..)

/-- **`kindB_pd`'s `hty`, per def** (the form of `hdef`) -/
theorem def_hty {kf K : Nat} {o : List (String × X × X)} {tab : Tab} {n : String} {ty val : X}
    {ps : List Sh} {res : Sh} {b : X} (he : (n, ty, val) ∈ o) (hs : sigTy ty = some (ps, res))
    (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s))
    (hthm : (Gen.fragThms kf o).all (fun t => t.ok tab Gen.fragEqs K) = true) :
    tyOk tab Gen.fragEqs (ps.reverse.map trS) K (N (trName n) 0 ps.reverse b) (trS res) = true := by
  have ht : eqThmOf ps res b (trName n) ∈ Gen.fragThms kf o :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he, defEqs_plain hs hb hl⟩)
  have hok := List.all_eq_true.1 hthm _ ht
  simp only [Thm.ok, Bool.and_eq_true] at hok
  simpa [eqThmOf, List.map_reverse] using hok.2

/-- `pd_hty` for every `emitXs`-accepted program (renamed), at the program table, at all large fuels -/
theorem emitXs_pd_hty {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ kf0, ∀ kf, kf0 ≤ kf → ∃ K0, ∀ K, K0 ≤ K → ∀ ps res b n en hint,
      RK.pd ps res b n en hint ∈ genClose kf (renameProg o) →
      tyOk (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs (ps.reverse.map trS) K (N n 0 ps.reverse b)
        (trS res) = true := by
  obtain ⟨kf0, hev⟩ := Gen.ProgCkFacts.emitXs_progCk_facts_ev h
  refine ⟨kf0, fun kf hkf => ?_⟩
  obtain ⟨K0, hK⟩ := hev kf hkf
  exact ⟨K0, fun K hK0 ps res b n en hint hm => pd_hty hm (hK K hK0).2.2.2⟩

end Bridge.Close
