/- Bridge.Close.FullLpT (PROGCK-ALT-C): the `LpPartsT` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.NokComplete
import Bridge.Close.FullAux
import Bridge.Gen.RenProg
import Bridge.Gen.ProgAll
import Bridge.Gen.AuxTab
import Bridge.GenNames

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.InferN (KTab DefTab)
open Bridge.Gen.Ann (annOk)
open Bridge.Close.NokC Bridge.GenCases Bridge.GenR

/-- the side conditions making `auxRecs` and `auxEqs` agree: the `let` bodies, `ite` branches type -/
def AuxIte (sig : String → Option (List Sh × Sh)) (kf : Nat) : Nat → List Sh → X → Prop
  | i, Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => (∃ sb, xsh sig kf (sv :: Γ) b = some sb) ∧ AuxIte sig kf (i + 1 + size t) Γ v ∧
        AuxIte sig kf (i + 1 + size t + size v) (sv :: Γ) b
    | none => True
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => AuxIte sig kf (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ∧
            AuxIte sig kf (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body
      | none => True
    | _ => True
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    (∃ s, xsh sig kf Γ t = some s) ∧
    AuxIte sig kf (i + 4 + size (.app (.c "ite" ls) T)) Γ c ∧
      AuxIte sig kf (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t ∧
      AuxIte sig kf (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f
  | i, Γ, .app f a => AuxIte sig kf (i + 1) Γ f ∧ AuxIte sig kf (i + 1 + size f) Γ a
  | _, _, _ => True


private theorem lastArg_apps_bvar : ∀ (l : List Expr) (f : Expr), (∀ a ∈ l, ∃ i, a = .bvar i) →
    (Gen.lastArg f = none ∨ ∃ i, Gen.lastArg f = some (.bvar i)) →
    (Gen.lastArg (Engine.apps f l) = none ∨ ∃ i, Gen.lastArg (Engine.apps f l) = some (.bvar i))
  | [], _, _, h => h
  | a :: l, f, h, _ => by
    obtain ⟨i, rfl⟩ := h a (by simp)
    exact lastArg_apps_bvar l (.app f (.bvar i)) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Or.inr ⟨i, rfl⟩)

private theorem bvarsE_bvar : ∀ n, ∀ a ∈ bvarsE n, ∃ i, a = .bvar i
  | 0, a, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · exact bvarsE_bvar n a h

private theorem lastArg_apps_append (f : Expr) (l : List Expr) (x : Expr) :
    Gen.lastArg (Engine.apps f (l ++ [x])) = some x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih (.app f a)

theorem thmRK_aux_rec {name : Name} (hn : auxNameOf? (name.str "eq") = some name) (Ts : List Sh) (S : Sh) (rhs : Expr) :
    ∃ r h, thmRK (auxThm name Ts S rhs) = some r ∧ (name, Gen.lamV (Ts.map trS).reverse rhs) ∈ defsOf r.toG ∧
      Gen.auxHead (auxThm name Ts S rhs) = some (name, h) ∧ h.ps = [] := by
  have key : (Gen.lastArg (auxThm name Ts S rhs).lhs).bind Gen.pmkArgs? = none := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE Ts.length))).bind Gen.pmkArgs? = none
    rcases lastArg_apps_bvar (bvarsE Ts.length) (.const name []) (bvarsE_bvar _) (Or.inl rfl) with h | ⟨i, h⟩ <;>
      simp [h, Gen.pmkArgs?]
  have hn' : Gen.auxName? (auxThm name Ts S rhs).n = some name := hn
  refine ⟨.aux (auxThm name Ts S rhs) name (.regular 1), ⟨[], (auxThm name Ts S rhs).Ts, (auxThm name Ts S rhs).S⟩, ?_, ?_, ?_, rfl⟩
  · simp only [thmRK, hn', key]
  · simp [RK.toG, defsOf, auxThm]
  · simp only [Gen.auxHead, hn', key]; rfl


theorem thmRK_cases_rec {name : Name} (hn : auxNameOf? (name.str "eq") = some name) (Γ : List Sh) (l r S : Sh)
    (rhs : Expr) :
    ∃ rk h, thmRK (casesThm name Γ l r S rhs) = some rk ∧
      (name, Gen.lamV ((Γ.map trS).reverse ++ [PTe (trS l) (trS r)]) (caseBody (trS l) (trS r) (trS S) rhs)) ∈
        defsOf rk.toG ∧ Gen.auxHead (casesThm name Γ l r S rhs) = some (name, h) ∧ h.ps = [] := by
  have key : (Gen.lastArg (casesThm name Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
      Gen.pmkArgs? = _
    rw [lastArg_apps_append]
    rfl
  have hn' : Gen.auxName? (casesThm name Γ l r S rhs).n = some name := hn
  have hT : (casesThm name Γ l r S rhs).Ts.take ((casesThm name Γ l r S rhs).Ts.length - 2) = (Γ.map trS).reverse := by
    simp [casesThm]
  refine ⟨.cs (Γ.map trS).reverse (trS l) (trS r) (trS S) rhs (inhE (trS l)) (inhE (trS r)) name
    (casesThm name Γ l r S rhs).n (.regular 1),
    ⟨[], (Γ.map trS).reverse ++ [Engine.apps (.const (NanoDen.nm "Prod") [.zero, .zero]) [trS l, trS r]], trS S⟩,
    ?_, ?_, ?_, rfl⟩
  · simp only [thmRK, hn', key, hT]; rfl
  · simp only [RK.toG, defsOf, casesThm]
    simp
  · simp only [Gen.auxHead, hn', key, hT]; rfl


theorem auxRecs_rec (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), AuxIte sig kf i Γ x → ∀ p ∈ auxRecs sig kf d i Γ x,
      ∃ t ∈ auxEqs sig kf d i Γ x, ∃ r h, thmRK t = some r ∧ p ∈ defsOf r.toG ∧ Gen.auxHead t = some (p.1, h) ∧
        h.ps = [] := by
  intro i Γ x
  induction i, Γ, x using auxRecs.induct sig kf with
  | case1 i Γ nd t v b sv hv ihv ihb =>
    intro hI p hp
    simp only [AuxIte, hv] at hI
    obtain ⟨⟨sb, hb⟩, hIv, hIb⟩ := hI
    simp only [auxRecs, hv, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · obtain ⟨r, h, h1, h2, h3, h4⟩ := thmRK_aux_rec (auxName_kname d i) (sv :: Γ) sb
        (N d (i + 1 + size t + size v) (sv :: Γ) b)
      exact ⟨_, by simp [auxEqs, hv, hb], r, h, h1, h2, h3, h4⟩
    · obtain ⟨t', ht', rest⟩ := ihv hIv p (by simpa using hp)
      exact ⟨t', by simp [auxEqs, hv, hb, ht'], rest⟩
    · obtain ⟨t', ht', rest⟩ := ihb hIb p (by simpa using hp)
      exact ⟨t', by simp [auxEqs, hv, hb, ht'], rest⟩
  | case2 i Γ nd t v b hv =>
    intro hI p hp
    simp [auxRecs, hv] at hp
  | case3 i Γ ls A B Mo v T1 T2 body l r hv sb hb ihv ihb =>
    intro hI p hp
    simp only [AuxIte, hv, hb] at hI
    obtain ⟨hIv, hIb⟩ := hI
    simp only [auxRecs, hv, hb, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · obtain ⟨rk, h, h1, h2, h3, h4⟩ := thmRK_cases_rec (auxName_kname d i) Γ l r sb
        (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body)
      exact ⟨_, by simp [auxEqs, hv, hb], rk, h, h1, h2, h3, h4⟩
    · obtain ⟨t', ht', rest⟩ := ihv hIv p hp
      exact ⟨t', by simp [auxEqs, hv, hb, ht'], rest⟩
    · obtain ⟨t', ht', rest⟩ := ihb hIb p hp
      exact ⟨t', by simp [auxEqs, hv, hb, ht'], rest⟩
  | case4 i Γ ls A B Mo v T1 T2 body l r hv hb =>
    intro hI p hp
    simp [auxRecs, hv, hb] at hp
  | case5 i Γ ls A B Mo v T1 T2 body hv =>
    intro hI p hp
    simp only [auxRecs] at hp
    simp at hp
  | case6 i Γ ls T c dd t f ihc iht ihf =>
    intro hI p hp
    simp only [AuxIte] at hI
    obtain ⟨⟨s, hs⟩, hIc, hIt, hIf⟩ := hI
    simp only [auxRecs, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | rfl | (hp | hp) | hp
    · obtain ⟨r, h, h1, h2, h3, h4⟩ := thmRK_aux_rec (auxName_kbname d i true) Γ s
        (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t)
      exact ⟨_, by simp [auxEqs, hs], r, h, h1, h2, h3, h4⟩
    · obtain ⟨r, h, h1, h2, h3, h4⟩ := thmRK_aux_rec (auxName_kbname d i false) Γ s
        (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)
      exact ⟨_, by simp [auxEqs, hs], r, h, h1, h2, h3, h4⟩
    · obtain ⟨t', ht', rest⟩ := ihc hIc p hp
      exact ⟨t', by simp [auxEqs, hs, ht'], rest⟩
    · obtain ⟨t', ht', rest⟩ := iht hIt p hp
      exact ⟨t', by simp [auxEqs, hs, ht'], rest⟩
    · obtain ⟨t', ht', rest⟩ := ihf hIf p hp
      exact ⟨t', by simp [auxEqs, hs, ht'], rest⟩
  | case7 i Γ f a h1 h2 ihf iha =>
    intro hI p hp
    rw [AuxIte.eq_4 _ _ _ _ _ _ h1 h2] at hI
    rw [auxRecs.eq_4 _ _ _ _ _ _ _ h1 h2] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨t', ht', rest⟩ := ihf hI.1 p hp
      exact ⟨t', by rw [auxEqs.eq_4 _ _ _ _ _ _ _ h1 h2]; exact List.mem_append_left _ ht', rest⟩
    · obtain ⟨t', ht', rest⟩ := iha hI.2 p hp
      exact ⟨t', by rw [auxEqs.eq_4 _ _ _ _ _ _ _ h1 h2]; exact List.mem_append_right _ ht', rest⟩
  | case8 t i Γ h1 h2 h3 h4 =>
    intro hI p hp
    simp [auxRecs] at hp

theorem auxInB_of {tab : Tab} {R : List (List Ent)} {L : List (Name × Expr)}
    (h : ∀ p ∈ L, (∃ hd : Head, tab p.1 = some hd ∧ hd.ps = []) ∧ ∃ g ∈ R, p ∈ defsOf g) : auxInB tab R L = true := by
  simp only [auxInB, List.all_eq_true, Bool.and_eq_true]
  intro p hp
  obtain ⟨⟨hd, h1, h2⟩, g, hg, hpg⟩ := h p hp
  refine ⟨by simp [h1, h2], ?_⟩
  exact List.any_eq_true.2 ⟨g, hg, by simpa using hpg⟩

theorem lpPartsT_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (haz : annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true)
    (hddz : DdAll z) (hdds : DdAll s)
    (hite : AuxIte (sigOf (renameProg o)) kf (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsT (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨⟨src, hsrc⟩, hprog, hmem, hsig, hbody, hfi, hhd⟩ := hc
  obtain ⟨n, ty, v⟩ := e
  cases ps with
  | nil => simp at hhd
  | cons a ps' =>
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names hsrc
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hN := namesOk_renameProg hnd hdot
  have hmain := Gen.RenProg.emitXs_main_ren hsrc
  have hsr := Gen.RenProg.emitXs_sig_res_ren hsrc
  have hnm : ∀ e ∈ renameProg o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool" := by
    intro e he
    have h := deqHeads_ren hdot e he
    constructor <;> intro h' <;> rw [h'] at h <;> simp [deqHeads] at h
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog
    exact hprog.1.1.1 _ hmem
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName n) (Sh.nt :: ps') res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hsig, hbody, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  obtain ⟨hnd', hinj, hA, -⟩ := hN.parts
  have hdef := Gen.defTab_names (kf := kf) hN (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hph := progHeads_deq (kf := kf) hnm
  have hx := closeTab_ext hph
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi', hhd', hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    have hd := GenCases.defEqs_loop (sig := sigOf (renameProg o)) (k := kf) (n := n) hsig hbody hfi hhd'
    have hKz : KTab (sigOf (renameProg o)) (Gen.progHeadsF kf (renameProg o)) kf (trName n) (loopZPos ls Mo fi)
        (Sh.nt :: ps').reverse z :=
      fun t ht m h hh => Gen.fragTab_aux hnd' hinj hA t (List.mem_flatMap.2 ⟨_, hmem, hd.2.2.1 t ht⟩) m h hh
    have hKs : KTab (sigOf (renameProg o)) (Gen.progHeadsF kf (renameProg o)) kf (trName n)
        (loopSPos ls Mo fi z T0) (.nt :: (Sh.nt :: ps').reverse) s :=
      fun t ht m h hh => Gen.fragTab_aux hnd' hinj hA t (List.mem_flatMap.2 ⟨_, hmem, hd.2.2.2 t ht⟩) m h hh
    obtain ⟨hnz, hns⟩ := nok_loop hN hmain hsr hnm hmem hok hsig hbody haz has hddz hdds
    have tz := tyN hdef hsr hx (k := kf) (Nat.le_refl _) hxz hncz hKz
    have ts := tyN hdef hsr hx (k := kf) (Nat.le_refl _) hxs hncs hKs
    have hsAux : ∀ p ∈ auxRecs (sigOf (renameProg o)) kf (trName n) (loopSPos ls Mo fi z T0)
        (.nt :: (Sh.nt :: ps').reverse) s,
        (∃ hd : Head, closeTab (Gen.progHeadsF kf (renameProg o)) p.1 = some hd ∧ hd.ps = []) ∧
          ∃ g ∈ (lpSAux o kf (n, ty, v) (Sh.nt :: ps') ls Mo fi z T0 s).map RK.toG, p ∈ defsOf g := by
      intro p hp
      obtain ⟨t, ht, r, hd, hr, hpm, hah, hps⟩ := auxRecs_rec _ kf (trName n) _ _ _ hite p hp
      refine ⟨⟨hd, hx _ _ (hKs t ht _ _ hah), hps⟩, r.toG, List.mem_map.2 ⟨r, ?_, rfl⟩, hpm⟩
      exact List.mem_filterMap.2 ⟨t, List.mem_reverse.2 ht, hr⟩
    obtain ⟨K1, h1⟩ := hnz
    obtain ⟨K2, h2⟩ := hns
    obtain ⟨K3, h3⟩ := tz
    obtain ⟨K4, h4⟩ := ts
    refine ⟨K1 + K2 + K3 + K4, fun K hK => ⟨h1 K (by omega), h2 K (by omega), h3 K (by omega), h4 K (by omega), ?_⟩⟩
    exact auxInB_of hsAux

end Bridge.Close
