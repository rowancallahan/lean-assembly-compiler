/- Bridge.Close.LoopSuf (PROGCK-ALT-C): the names after a record of `genClose` are names of its def's later records or
of the later defs' records (with `ProgCk`'s distinct record names). -/
import Bridge.Close.AvoidSelf

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- **the suffix's names come from later**: for `x :: ys` a suffix of `genClose`, a name of `ys` is a name of a record
after `x` in its def's records, or of a later def's record -/
theorem suffix_names {kf : Nat} {o : List (String × X × X)} (hnd : (recNames (groupsOf kf o)).Nodup)
    {x : RK} {ys : List RK} (hs : x :: ys <:+ genClose kf o) :
    ∃ o1 e o2 Aj Bj, o = o1 ++ e :: o2 ∧ defRecs (sigOf o) kf e = Aj ++ x :: Bj ∧
      ∀ n ∈ recNames (ys.map RK.toG), n ∈ recNames (Bj.map RK.toG) ∨
        n ∈ recNames ((o2.flatMap (defRecs (sigOf o) kf)).map RK.toG) := by
  obtain ⟨P, hP⟩ := hs
  have hP' : (o.flatMap (defRecs (sigOf o) kf)).foldl ddStepE [] = P ++ x :: ys := by
    rw [← dedupRK_foldl]; exact hP.symm
  obtain ⟨A, B, e, hA⟩ := dd_split _ [] P x ys (Nat.zero_le _) hP'
  obtain ⟨o1, e', o2, Aj, Bj, ho, hd, -, hB⟩ := flatMap_split _ o A x B e
  refine ⟨o1, e', o2, Aj, Bj, ho, hd, fun n hn => ?_⟩
  have hnd' : (recNames ((P ++ x :: ys).map RK.toG)).Nodup := by
    have : groupsOf kf o = (dedupRK (o.flatMap (defRecs (sigOf o) kf))).map RK.toG := rfl
    rw [this] at hnd; rw [hP]; exact hnd
  rw [List.map_append, recNames_app, List.map_cons] at hnd'
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hn
  have hyF : y ∈ o.flatMap (defRecs (sigOf o) kf) := by
    have : y ∈ (o.flatMap (defRecs (sigOf o) kf)).foldl ddStepE [] := by
      rw [hP']; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    exact (dd_mem _ [] y this).resolve_left (by simp)
  have hnys : n ∈ recNames ((x :: ys).map RK.toG).tail ∨ True := .inr trivial
  clear hnys
  rw [e] at hyF
  rcases List.mem_append.mp hyF with hyA | hyB
  · exfalso
    obtain ⟨z, hz, hzy⟩ := hA y hyA
    exact (List.nodup_append.mp hnd').2.2 n (mem_recNames_map.mpr ⟨z, hz, hzy ▸ hny⟩) n
      (by simp only [recNames, List.flatMap_cons, List.mem_append]; exact .inr (by simpa [recNames] using hn)) rfl
  rcases List.mem_cons.mp hyB with rfl | hyB
  · exfalso
    -- `x`'s names and `ys`'s names are disjoint
    have h2 := (List.nodup_append.mp hnd').2.1
    simp only [recNames, List.flatMap_cons] at h2
    exact (List.nodup_append.mp h2).2.2 n hny n (by simpa [recNames] using hn) rfl
  rw [hB] at hyB
  rcases List.mem_append.mp hyB with h | h
  · exact .inl (mem_recNames_map.mpr ⟨y, h, hny⟩)
  · exact .inr (mem_recNames_map.mpr ⟨y, h, hny⟩)


/-! ## a loop group's reads are no names of later defs -/

/-- a name that is no record name of the defs `o2`: not a program name, or an extension of a def name
incomparable with theirs -/
def Cls (o2 : List (String × X × X)) (n : Name) : Prop :=
  closeName n = false ∨ ∃ D, ProgRoot D ∧ IsPre D n ∧ ∀ e' ∈ o2, Incomp D (trName e'.1)

theorem cls_not {sig : String → Option (List Sh × Sh)} {kf : Nat} {o2 : List (String × X × X)}
    (hcl : ∀ e' ∈ o2, ∀ n ∈ recNames ((defRecs sig kf e').map RK.toG), closeName n = true) {n : Name}
    (h : Cls o2 n) : n ∉ recNames ((o2.flatMap (defRecs sig kf)).map RK.toG) := fun hm => by
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hm
  obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp hy
  have hm' : n ∈ recNames ((defRecs sig kf e').map RK.toG) := mem_recNames_map.mpr ⟨y, hy', hny⟩
  rcases h with h | ⟨D, hD, hP, hI⟩
  · rw [hcl e' he' n hm'] at h; cases h
  · exact notMem_defRecs sig kf hD (hI e' he') hP hm'

theorem xcs_eq : ∀ x : X, xcs x = xcsA x
  | .bv _ | .nat _ | .c _ _ => rfl
  | .app f a | .lam f a | .pi f a => by simp [xcs, xcsA, xcs_eq f, xcs_eq a]
  | .lt _ t v b => by simp [xcs, xcsA, xcs_eq t, xcs_eq v, xcs_eq b]

theorem avoidX_consts {L : Name → Bool} : ∀ {x : X}, avoidX L x = true → ∀ c ∈ xcsA x, L (trName c) = false
  | .c n _, h, c, hc => by simp [xcsA] at hc; subst hc; simpa [avoidX] using h
  | .app f a, h, c, hc | .lam f a, h, c, hc | .pi f a, h, c, hc => by
    simp only [avoidX, Bool.and_eq_true] at h; simp only [xcsA, List.mem_append] at hc
    exact hc.elim (avoidX_consts h.1 c) (avoidX_consts h.2 c)
  | .lt _ t v b, h, c, hc => by
    simp only [avoidX, Bool.and_eq_true] at h; simp only [xcsA, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact avoidX_consts h.1.1 c hc
    · exact avoidX_consts h.1.2 c hc
    · exact avoidX_consts h.2 c hc
  | .bv _, _, c, hc | .nat _, _, c, hc => by simp [xcsA] at hc

/-- a subterm's constants (in the `avoidX` sense) are the term's -/
theorem xcs_sub {x y : X} (h : ∀ L : Name → Bool, avoidX L x = true → avoidX L y = true) :
    ∀ c ∈ xcsA y, ∃ c' ∈ xcsA x, trName c' = trName c := by
  intro c hc
  have hx : avoidX (fun n => !((xcsA x).map trName).contains n) x = true :=
    avoidX_of fun c' hc' => by simp [List.contains_iff_mem]; exact ⟨c', hc', rfl⟩
  have := avoidX_consts (h _ hx) c hc
  simp only [Bool.not_eq_false', List.contains_iff_mem, List.mem_map] at this
  exact this

theorem lpPre_close : lpPre.all (fun n => !closeName n) = true := by decide +kernel

theorem lp_in_defRecs {sig : String → Option (List Sh × Sh)} {kf : Nat} {e : String × X × X} {Aj Bj : List RK}
    {nS : String} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat} {sAux : List RK} {hint : ReducibilityHint}
    (hd : defRecs sig kf e = Aj ++ .lp nS rest res z s iz isu sAux hint :: Bj) :
    nS = e.1 ∧ Bj = [] ∧ ∃ ps res' ls Mo fi T0, sigTy e.2.1 = some (ps, res') ∧
      strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) ∧
      sAux = (auxEqs sig kf (trName e.1) isu (.nt :: ps.reverse) s).reverse.filterMap thmRK := by
  have noIt : ∀ (l : List Thm) x, x ∈ l.filterMap itRK → ∀ a b c d f g h i j, x ≠ .lp a b c d f g h i j :=
    fun l x hx _ _ _ _ _ _ _ _ _ e' => by
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx; obtain ⟨s', rfl⟩ := itRK_it ht; cases e'
  have noTh : ∀ (l : List Thm) x, x ∈ l.filterMap thmRK → ∀ a b c d f g h i j, x ≠ .lp a b c d f g h i j :=
    fun l x hx _ _ _ _ _ _ _ _ _ e' => by
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx
      obtain ⟨k, -, hr, -⟩ := thmRK_form ht; subst e'; simp [RK.rhs?] at hr
  cases hs : sigTy e.2.1 with
  | none => simp [defRecs, hs] at hd
  | some p =>
    obtain ⟨ps, res'⟩ := p
    cases hb : strip ps.length e.2.2 with
    | none => simp [defRecs, hs, hb] at hd
    | some b =>
      unfold defRecs at hd; rw [hs] at hd; simp only at hd; rw [hb] at hd; simp only at hd
      split at hd
      · rename_i ls Mo fi z' T0 s'
        split at hd
        · rcases append_split hd with ⟨P1, P2, h1, -⟩ | ⟨Q1, hl⟩
          · have hm : RK.lp nS rest res z s iz isu sAux hint ∈ _ := h1 ▸ List.mem_append_right P1 List.mem_cons_self
            rcases List.mem_append.mp hm with hm | hm
            · exact absurd rfl (noIt _ _ hm _ _ _ _ _ _ _ _ _)
            · exact absurd rfl (noTh _ _ hm _ _ _ _ _ _ _ _ _)
          cases Q1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, RK.lp.injEq] at hl
            obtain ⟨⟨rfl, -, -, rfl, rfl, -, rfl, rfl, -⟩, rfl⟩ := hl
            exact ⟨rfl, rfl, ps, res', ls, Mo, fi, T0, rfl, hb, rfl⟩
          | cons y Q2 => simp at hl
        · simp at hd
      · rcases append_split hd with ⟨P1, P2, h1, -⟩ | ⟨Q1, hl⟩
        · have hm : RK.lp nS rest res z s iz isu sAux hint ∈ _ := h1 ▸ List.mem_append_right P1 List.mem_cons_self
          rcases List.mem_append.mp hm with hm | hm
          · exact absurd rfl (noIt _ _ hm _ _ _ _ _ _ _ _ _)
          · exact absurd rfl (noTh _ _ hm _ _ _ _ _ _ _ _ _)
        cases Q1 with
        | nil => simp at hl
        | cons y Q2 => simp at hl

end Bridge.Close
