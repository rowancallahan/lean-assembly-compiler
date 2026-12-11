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


section
open Bridge.Gen
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

theorem cnstsL_mem {es : List Expr} {n : Name} (h : n ∈ cnstsL es) : ∃ e ∈ es, n ∈ cnsts e := by
  simpa [cnstsL] using h

/-- **the loop group's `LpAv` at every suffix of `genClose` (renamed, accepted program)**: what the group reads is
no record name of the records after it -/
theorem lpAv_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hFL : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ Bridge.Gen.Calls.FL) (kf : Nat) :
    ∀ x ys, x :: ys <:+ genClose kf (renameProg o) → ∀ nS rest res z s iz isu sAux hint,
      x = .lp nS rest res z s iz isu sAux hint →
      LpAv (fun n => (recNames (ys.map RK.toG)).contains n) (sigOf (renameProg o)) kf nS rest res z s iz isu sAux
        hint := by
  intro x ys hsx nS rest res z s iz isu sAux hint hx
  subst hx
  obtain ⟨hR, hnd⟩ := recNames_emitXs h kf
  obtain ⟨hnames, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n :=
    fun j n ty v hj m hm => (Bridge.Gen.Calls.emitXs_calls h j n ty v hj m hm).imp id (fun h' => h'.1)
  have hfrag := hfrag_of hFL (Bridge.Gen.Calls.emitXs_hdef h)
  obtain ⟨o1, e, o2, Aj, Bj, ho, hd, hsuf⟩ := suffix_names hnd hsx
  obtain ⟨rfl, rfl, ps, res', ls, Mo, fi, T0, hs', hb, rfl⟩ := lp_in_defRecs hd
  have he : e ∈ renameProg o := ho ▸ List.mem_append_right _ List.mem_cons_self
  have hcl2 : ∀ e' ∈ o2, ∀ n ∈ recNames ((defRecs (sigOf (renameProg o)) kf e').map RK.toG), closeName n = true :=
    fun e' he' => hcl_of hR e' (ho ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he'))
  -- a `Cls` name is off the suffix
  have hL : ∀ n, Cls o2 n → (recNames (ys.map RK.toG)).contains n = false := fun n hc => by
    cases hLn : (recNames (ys.map RK.toG)).contains n
    · rfl
    · exfalso
      rcases hsuf n (List.contains_iff_mem.mp hLn) with h1 | h1
      · simp [recNames] at h1
      · exact cls_not hcl2 hc h1
  have hInc := hInc_ren hnames hdot o1 e o2 ho
  have hDe := hD_ren hdot e he
  have clsD : ∀ n, IsPre (trName e.1) n → Cls o2 n := fun n hn =>
    .inr ⟨_, hDe, hn, hInc e (List.mem_append_right _ (List.mem_singleton_self _))⟩
  -- the constants of the loop body
  obtain ⟨⟨n0, ty, v⟩, h0, rfl, hl1⟩ := map_split _ o o1 e o2 ho
  have hconst : ∀ c ∈ xcsA (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)),
      Cls o2 (trName c) := by
    intro c hc
    rcases body_const hcalls (fun e he m hm hf => (hfrag e he m hm hf).2.2) h0 hb hc with
      ⟨m, hm, hf, hcm⟩ | ⟨j', hj', e1, h1, rfl⟩ | ⟨-, rfl⟩
    · rw [hcm]; exact .inl (hfrag _ (List.mem_of_getElem? h0) m hm hf).1
    · have hm1 := hl1 j' hj' e1 h1
      have := hInc _ (List.mem_append_left _ hm1)
      refine .inr ⟨_, hD_ren hdot _ (ho ▸ List.mem_append_left _ hm1), ?_, this⟩
      rw [renN_renS (List.mem_map_of_mem (List.mem_of_getElem? h1))]; exact IsPre.refl _
    · refine clsD _ ?_
      simp only; rw [renN_renS (List.mem_map_of_mem (List.mem_of_getElem? h0))]; exact IsPre.refl _
  have hzc : ∀ c ∈ xcsA z, Cls o2 (trName c) := fun c hc => hconst c (by simp [xcsA, hc])
  have hsc : ∀ c ∈ xcsA s, Cls o2 (trName c) := fun c hc => hconst c (by simp [xcsA, hc])
  have rd : ∀ (y : X), (∀ c ∈ xcsA y, Cls o2 (trName c)) → ∀ i n, RDn (trName (renN (renDom o) n0)) i y n →
      Cls o2 n := by
    intro y hy i n hn
    rcases hn with hn | hn | ⟨j, -, -, hj⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact hy c (xcs_eq y ▸ hc)
    · exact .inl (by simpa using List.all_eq_true.mp fixedN_not_close n hn)
    · refine clsD n ?_
      rcases hj with rfl | rfl | rfl
      · exact isPre_kname _ _
      · exact isPre_kbname _ _ _
      · exact isPre_kbname _ _ _
  have hsuffix : ∀ t ∈ auxEqs (sigOf (renameProg o)) kf (trName (renN (renDom o) n0)) isu (.nt :: ps.reverse) s,
      ∀ r, thmRK t = some r → ∀ n ∈ r.reads (sigOf (renameProg o)) kf, Cls o2 n := by
    intro t ht r hr n hn
    obtain ⟨k, hk, hrhs, -⟩ := thmRK_form hr
    have hSh := thmRK_shapes (L := closeName) (fun n h => h) _ kf _ _ _ _ t ht r hr
    obtain ⟨q, Γ', y, ey, -, -, hy⟩ := auxEqs_rhs _ kf _ _ _ _ t ht (by rw [hk]; simp)
    have hyc : ∀ c ∈ xcsA y, Cls o2 (trName c) := fun c hc => by
      obtain ⟨c', hc', e'⟩ := xcs_sub hy c hc
      rw [← e']; exact hsc c' hc'
    have shapeC : ∀ (e' : Expr), avoidC closeName e' = true → n ∈ cnsts e' → Cls o2 n := fun e' ha hn' =>
      .inl (cnsts_of_avoidC ha n hn')
    have rhsC : n ∈ cnsts t.rhs → Cls o2 n := fun hn' => by
      rw [ey] at hn'; exact rd y hyc q n (N_cnsts _ q Γ' y n hn')
    cases r with
    | aux t' k' hint' =>
      simp only [RK.rhs?, Option.some.injEq] at hrhs
      simp only [RK.reads, List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact .inl (by decide)
      obtain ⟨e', he', hn'⟩ := cnstsL_mem hn
      simp only [thmCts, List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact shapeC _ hSh.2 hn'
      · exact rhsC (hrhs ▸ hn')
      · exact shapeC _ (hSh.1 _ he') hn'
    | cs envTs A B S rhs a0 b0 k' n' hint' =>
      simp only [RK.rhs?, Option.some.injEq] at hrhs
      simp only [RK.reads, List.mem_cons] at hn
      rcases hn with rfl | rfl | hn
      · exact .inl (by decide)
      · exact .inl (by decide)
      obtain ⟨e', he', hn'⟩ := cnstsL_mem hn
      simp only [csCts, List.mem_cons] at he'
      obtain ⟨h1, h2, h3, h4⟩ := hSh
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | he'
      · exact shapeC _ (h1 _ (by simp)) hn'
      · exact shapeC _ (h1 _ (by simp)) hn'
      · exact shapeC _ h2 hn'
      · exact shapeC _ h3 hn'
      · exact shapeC _ h4 hn'
      · exact rhsC (hrhs ▸ hn')
      · exact shapeC _ (h1 _ (List.mem_append_left _ he')) hn'
    | _ => simp [RK.rhs?] at hrhs
  refine lpAv_of_reads (fun n hn => hL n (rd z hzc _ n hn)) (fun n hn => hL n (rd s hsc _ n hn))
    (fun n hn => hL n (.inl (by simpa using List.all_eq_true.mp lpPre_close n hn)))
    ⟨hL _ (clsD _ (IsPre.refl _)), hL _ (clsD _ (.inr (IsPre.refl _))), hL _ (clsD _ (.inr (IsPre.refl _)))⟩
    (fun g hg en hen => ?_) (fun r hr n hn => ?_)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨t, ht, htr⟩ := List.mem_filterMap.mp hr
    exact hL _ (clsD _ (thmRK_pre _ kf _ _ _ _ (List.mem_reverse.mp ht) htr _ (List.mem_map_of_mem hen)))
  · obtain ⟨t, ht, htr⟩ := List.mem_filterMap.mp hr
    exact hL _ (hsuffix t (List.mem_reverse.mp ht) r htr n hn)

end


section
open Bridge.Gen
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

/-- **`hlp` of `allSuf_emitXs''`** from the loop groups' check at the FULL table (`lpAt_of_full`, ALT-B) and their
avoidance at every suffix (`lpAv_emitXs`) -/
theorem hlp_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hFL : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ Bridge.Gen.Calls.FL) (kf K : Nat)
    (hfull : ∀ nS rest res z s iz isu sAux hint, RK.lp nS rest res z s iz isu sAux hint ∈ genClose kf (renameProg o) →
      lpB (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) nS rest res z s iz isu sAux hint = true) :
    ∀ x ys, x :: ys <:+ genClose kf (renameProg o) →
      LpOkA (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) ys x := by
  intro x ys hs
  cases x with
  | lp nS rest res z s iz isu sAux hint =>
    exact lpAt_of_full (hfull _ _ _ _ _ _ _ _ _ (hs.subset List.mem_cons_self))
      (lpAv_emitXs h hFL kf _ ys hs nS rest res z s iz isu sAux hint rfl)
  | _ => trivial

/-- **`ProgCkE`'s `allSuf` for every accepted program**, from the full-table typing: `kindB` for the non-loop
records (`hk`) and `lpB` for the loop groups (`hfull`), and the emitter's FL fact (`hFL`) -/
theorem allSuf_emitXs_full {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) (kf K : Nat)
    (hk : ∀ x ∈ genClose kf (renameProg o), x.isLp = false →
      kindB (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) x = true)
    (hfull : ∀ nS rest res z s iz isu sAux hint, RK.lp nS rest res z s iz isu sAux hint ∈ genClose kf (renameProg o) →
      lpB (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) nS rest res z s iz isu sAux hint = true)
    (hFL : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ Bridge.Gen.Calls.FL) :
    allSuf (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
      (groupsOf kf (renameProg o)) (genClose kf (renameProg o)) = true :=
  allSuf_emitXs'' h kf K hk (hlp_emitXs h hFL kf K hfull) hFL

end

end Bridge.Close
