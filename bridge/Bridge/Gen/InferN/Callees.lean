/- Bridge.Gen.InferN.Callees: `inferN` with the def-table hypothesis restricted to the constants of the term. -/
import Bridge.Gen.InferN.Main
import Bridge.Gen.Local

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)

/-- the names of the constants occurring in `x` -/
def callees (x : X) : List String := (cOf x).map Prod.fst

theorem cOf_apps_sub_g : ∀ (as : List X) (g : X), ∀ c ∈ cOf g, c ∈ cOf (ExprSpec.apps g as)
  | [], g, c, h => h
  | b :: as, g, c, h => cOf_apps_sub_g as (.app g b) c (by simp [cOf, h])

theorem cOf_apps_sub_arg : ∀ (as : List X) (g a : X), a ∈ as → ∀ c ∈ cOf a, c ∈ cOf (ExprSpec.apps g as)
  | [], g, a, ha, c, h => by simp at ha
  | b :: as, g, a, ha, c, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact cOf_apps_sub_g as (.app g a) c (by simp [cOf, h])
    · exact cOf_apps_sub_arg as (.app g b) a ha c h

theorem spArgs_mem {i : Nat} : ∀ (as : List X) (g : X) (q : X × Nat), q ∈ spArgs i g as → q.1 ∈ as := by
  intro as g q hq
  rw [← spArgs_fst i as g]; exact List.mem_map_of_mem hq

theorem fa2_of_mapM' {sig ph kf} {k : Nat} {d : Name} {Γ : List Sh} {Q : X → Prop}
    (rec : ∀ (p : Nat) y s', Q y → xsh sig k Γ y = some s' → noNC y = true → KTab sig ph kf d p Γ y → IH ph d p Γ y s') :
    ∀ (qs : List (X × Nat)) (ps : List Sh), (qs.map Prod.fst).mapM (xsh sig k Γ) = some ps →
      (∀ q ∈ qs, Q q.1 ∧ noNC q.1 = true ∧ KTab sig ph kf d q.2 Γ q.1) →
      Bridge.Skel.Fa2 (fun (q : X × Nat) p => IH ph d q.2 Γ q.1 p) qs ps
  | [], ps, h, _ => by simp at h; subst h; exact .nil
  | a :: as, ps, h, hall => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind] at h
    cases ha : xsh sig k Γ a.1 with
    | none => simp [ha] at h
    | some p =>
      cases hs : (as.map Prod.fst).mapM (xsh sig k Γ) with
      | none => simp [ha, hs] at h
      | some qs =>
        simp [ha, hs] at h; subst h
        have h0 := hall a (by simp)
        exact .cons (rec a.2 a.1 p h0.1 ha h0.2.1 h0.2.2) (fa2_of_mapM' rec as qs hs fun b hb => hall b (by simp [hb]))

set_option maxHeartbeats 1000000 in
/-- an application node -/
theorem case_app' {sig ph kf} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {e : X} {s : Sh} (hk : k ≤ kf) (hdef : ∀ n ∈ callees e, ∀ ps res, sig n = some (ps, res) → fragTab ph (trName n) = some ⟨[], ps.map trS, trS res⟩)
    (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (rec : ∀ (p : Nat) y s', (∀ cc ∈ cOf y, cc ∈ cOf e) → xsh sig k Γ y = some s' → noNC y = true → KTab sig ph kf d p Γ y → IH ph d p Γ y s')
    (hx : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) (ht : KTab sig ph kf d i Γ e) : IH ph d i Γ e s := by
  have he := GenIte.apps_spine e
  unfold xshApp at hx
  generalize hsp : ExprSpec.spine e = sp at hx he
  split at hx
  case h_1 ls kk i' =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl, hkk⟩ := hc; cases hx; exact case_ofNatU hkk
    · cases hx
  case h_2 ls kk i' =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases hx; exact case_ofNatN
    · cases hx
  case h_4 ls A B a b =>
    subst he
    have hn : "Prod.mk" ≠ "Prod.casesOn" ∧ "Prod.mk" ≠ "ite" := by decide
    split at hx
    · rename_i sa sb ha hb
      split at hx
      · rename_i hc; obtain ⟨rfl, rfl, rfl, hfa, hfb⟩ := hc; cases hx
        exact case_pair hfa hfb (rec _ _ _ (by intro cc hc; exact cOf_apps_sub_arg _ _ _ (by simp) cc hc) ha (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs])))
          (rec _ _ _ (by intro cc hc; exact cOf_apps_sub_arg _ _ _ (by simp) cc hc) hb (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs])))
      · cases hx
    · cases hx
  case h_5 ls A B Mo v T1 T2 body =>
    subst he
    split at hx
    · rename_i l r hv
      split at hx
      · rename_i hc
        have hv' := xsh_le hv hk
        have hb' := xsh_le hx hk
        have hnc' : noNC v = true := by simp [ExprSpec.apps, noNC] at hnc; exact hnc.1.2
        have htv : KTab sig ph kf d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v :=
          ht.sub fun t h => by simp [ExprSpec.apps, auxEqs, h]
        have hmem : casesThm (kname d i) Γ l r s
            (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "Prod.casesOn" ls) [A, B, Mo, v, .lam T1 (.lam T2 body)]) := by
          simp [ExprSpec.apps, auxEqs, hv', hb']
        exact case_cases (ht _ hmem _ _ (auxHead_casesThm (auxName_kname _ _) _ _ _ _ _)) (rec _ _ _ (by intro cc hc; exact cOf_apps_sub_arg _ _ _ (by simp) cc hc) hv hnc' htv)
      · cases hx
    · cases hx
  case h_6 => subst he; simp [ExprSpec.apps, noNC, outside] at hnc
  case h_7 ls T =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases hx; exact case_nil
    · cases hx
  case h_9 => cases hx
  case h_8 n ls as _ _ _ _ _ _ _ =>
    subst he
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i1, j1⟩ := q
      rw [hbi] at hx; dsimp only at hx
      have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
        constructor <;> (rintro rfl; simp [binInst] at hbi)
      split at hx
      · rename_i t1 t2 t3 ins a b
        split at hx
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
          cases hx
          exact case_bin hbi (rec _ _ _ (by intro cc hc; exact cOf_apps_sub_arg _ _ _ (by simp) cc hc) ha (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs, U, ExprSpec.apps, size])))
            (rec _ _ _ (by intro cc hc; exact cOf_apps_sub_arg _ _ _ (by simp) cc hc) hb (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs, U, ExprSpec.apps, size])))
        · cases hx
      · cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      split at hx
      · rename_i hls
        subst hls
        have hall : (n ≠ "Prod.casesOn" ∧ n ≠ "ite") → ∀ q ∈ spArgs i (.c n []) as,
            (∀ cc ∈ cOf q.1, cc ∈ cOf (ExprSpec.apps (.c n []) as)) ∧ noNC q.1 = true ∧ KTab sig ph kf d q.2 Γ q.1 :=
          fun hn q hq => ⟨fun cc hc => cOf_apps_sub_arg _ _ _ (spArgs_mem _ _ _ hq) cc hc,
            noNC_arg hnc (by rw [← spArgs_fst i as (.c n [])]; exact List.mem_map_of_mem hq),
            KTab.arg hn rfl ht hq⟩
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hx; dsimp only at hx
          split at hx
          · rename_i hm
            cases hx
            have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
              constructor <;> (rintro rfl; simp [hres] at hs)
            have hm' : ((spArgs i (.c n []) as).map Prod.fst).mapM (xsh sig k Γ) = some ps := by
              rw [spArgs_fst]; exact hm
            exact case_call hn (hdef n (List.mem_map.2 ⟨(n, []), cOf_apps_sub_g as (.c n []) _ (by simp [cOf]), rfl⟩) _ _ hs) (fa2_of_mapM' rec _ ps hm' (hall hn))
          · cases hx
        | none =>
          rw [hs] at hx; dsimp only at hx
          cases hp : VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hx; dsimp only at hx
            split at hx
            · rename_i hm
              cases hx
              have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
                have := VType.primSig_names hp
                constructor <;> (rintro rfl; simp at this)
              have hm' : ((spArgs i (.c n []) as).map Prod.fst).mapM (xsh sig k Γ) = some ps := by
                rw [spArgs_fst]; exact hm
              exact case_call hn (prim_tab hp) (fa2_of_mapM' rec _ ps hm' (hall hn))
            · cases hx
          | none => rw [hp] at hx; cases hx
      · cases hx
  case h_3 ls T c dd t f =>
    subst he
    split at hx
    · rename_i a b ha hb
      split at hx
      · rename_i hc
        obtain ⟨hab, hls, hT, hfl, hic⟩ := hc
        subst hab
        cases hx
        have hncc : noNC c = true := noNC_arg hnc (by simp)
        have htc : KTab sig ph kf d (i + 4 + size (.app (.c "ite" ls) T)) Γ c :=
          ht.sub fun t' h => by simp [ExprSpec.apps, auxEqs, h]
        have ha' := xsh_le ha hk
        have hmT : auxThm (kbname d i true) Γ s (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) := by simp [ExprSpec.apps, auxEqs, ha']
        have hmF : auxThm (kbname d i false) Γ s (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) := by simp [ExprSpec.apps, auxEqs, ha']
        exact case_ite (xsh sig k Γ) (fun p x => (∀ cc ∈ cOf x, cc ∈ cOf (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f])) ∧ noNC x = true ∧ KTab sig ph kf d p Γ x)
          (fun p x s' h hq => rec p x s' hq.1 h hq.2.1 hq.2.2)
          (fun p g as n ls' hn hg hq q hqm =>
            ⟨fun cc hc => hq.1 cc (cOf_apps_sub_arg _ _ _ (spArgs_mem _ _ _ hqm) cc hc),
              noNC_arg' hq.2.1 (by rw [← spArgs_fst p as g]; exact List.mem_map_of_mem hqm), KTab.arg hn hg hq.2.2 hqm⟩)
          ⟨fun cc hc => cOf_apps_sub_arg _ _ _ (by simp) cc hc, hncc, htc⟩ hls hT hfl hic
          (ht _ hmT _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
          (ht _ hmF _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
      · cases hx
    · cases hx

/-- **inferN restricted to the called constants**: only the defs of constants occurring in `x` need heads -/
theorem inferN' {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) :
    ∀ (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh), k ≤ kf → xsh sig k Γ x = some s → noNC x = true →
      KTab sig ph kf d i Γ x →
      (∀ n ∈ callees x, ∀ ps res, sig n = some (ps, res) → fragTab ph (trName n) = some ⟨[], ps.map trS, trS res⟩) →
      IH ph d i Γ x s
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [xsh] at h
  | k + 1, d, i, Γ, .bv j, s, _, h, _, _, _ => case_bvar h
  | k + 1, d, i, Γ, .lt nd t v b, s, hk, h, hnc, ht, hd => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · have hncv : noNC v = true := by simp [noNC] at hnc; exact hnc.1.2
        have htv : KTab sig ph kf d (i + 1 + size t) Γ v := ht.sub fun t' h' => by simp [auxEqs, h']
        exact case_let' (by omega) hv h ht (inferN' hres k d _ Γ v sv (by omega) hv hncv htv
          (fun n hn => hd n (by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
            exact List.mem_map.2 ⟨q, by simp [cOf, hq], rfl⟩)))
      · cases h
    · cases h
  | k + 1, d, i, Γ, .c n ls, s, hk, h, hnc, ht, hd =>
    case_app' (k := k) (by omega) hd hres (fun p y s' hsub hy hn ht' => inferN' hres k d p Γ y s' (by omega) hy hn ht'
      (fun m hm => hd m (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨q, hsub q hq, rfl⟩))) h hnc ht
  | k + 1, d, i, Γ, .app f a, s, hk, h, hnc, ht, hd =>
    case_app' (k := k) (by omega) hd hres (fun p y s' hsub hy hn ht' => inferN' hres k d p Γ y s' (by omega) hy hn ht'
      (fun m hm => hd m (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨q, hsub q hq, rfl⟩))) h hnc ht
  | _ + 1, _, _, _, .lam _ _, _, _, h, _, _, _ | _ + 1, _, _, _, .pi _ _, _, _, h, _, _, _ | _ + 1, _, _, _, .nat _, _, _, h, _, _, _ => by
    simp [xsh] at h

end Bridge.Gen.InferN
