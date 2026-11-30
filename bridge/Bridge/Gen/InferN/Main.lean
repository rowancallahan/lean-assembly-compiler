/- Bridge.Gen.InferN.Main: infer completeness for the normal form, by induction on `xsh`'s fuel. -/
import Bridge.Gen.InferN.Lit
import Bridge.Gen.InferN.Pair
import Bridge.Gen.InferN.Call
import Bridge.Gen.InferN.Let
import Bridge.Gen.InferN.Ite

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)

theorem xsh_le {sig : String → Option (List Sh × Sh)} {k k' : Nat} {Γ : List Sh} {e : X} {s : Sh}
    (h : xsh sig k Γ e = some s) (hk : k ≤ k') : xsh sig k' Γ e = some s := by
  induction hk with
  | refl => exact h
  | step _ ih => exact xsh_mono ih

theorem apps_append' : ∀ (g : Expr) (as bs : List Expr), Engine.apps g (as ++ bs) = Engine.apps (Engine.apps g as) bs
  | _, [], _ => rfl
  | g, a :: as, bs => apps_append' (.app g a) as bs

theorem auxName_kname (d : Name) (i : Nat) : auxName? ((kname d i).str "eq") = some (kname d i) := rfl
theorem auxName_kbname (d : Name) (i : Nat) (b : Bool) :
    auxName? ((kbname d i b).str "eq") = some (kbname d i b) := by cases b <;> rfl

theorem lastArg_bvarsE (k : Name) : ∀ n, lastArg (Engine.apps (.const k []) (bvarsE n)) = none ∨
    lastArg (Engine.apps (.const k []) (bvarsE n)) = some (.bvar 0)
  | 0 => .inl rfl
  | n + 1 => by
    right
    suffices ∀ (m : Nat) (g : Expr), lastArg (Engine.apps g (bvarsE (m + 1))) = some (.bvar 0) from this n _
    intro m
    induction m with
    | zero => intro g; rfl
    | succ m ih => intro g; exact ih (.app g (.bvar (m + 1)))

/-- the head of a let / ite-branch aux equation -/
theorem auxHead_auxThm {k : Name} (hk : auxName? (k.str "eq") = some k) (Ts : List Sh) (S : Sh) (rhs : Expr) :
    auxHead (auxThm k Ts S rhs) = some (k, ⟨[], (Ts.map trS).reverse, trS S⟩) := by
  unfold auxHead auxThm
  simp only [hk, Option.bind_eq_bind, Option.bind_some]
  rcases lastArg_bvarsE k Ts.length with h | h <;> simp [h, pmkArgs?]

/-- the head of a casesOn aux equation -/
theorem auxHead_casesThm {k : Name} (hk : auxName? (k.str "eq") = some k) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    auxHead (casesThm k Γ l r S rhs) =
      some (k, ⟨[], (Γ.map trS).reverse ++ [Engine.apps (.const (nm "Prod") [.zero, .zero]) [trS l, trS r]], trS S⟩) := by
  unfold auxHead casesThm
  simp only [hk, Option.bind_eq_bind, Option.bind_some]
  have hl : ∀ g : Expr, lastArg (Engine.apps g (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)])) =
      some (pmkC l r (.bvar 1) (.bvar 0)) := by
    intro g; rw [apps_append']; rfl
  rw [hl]
  simp only [List.map_cons, List.reverse_cons, List.length_append, List.length_reverse, List.length_map,
    List.length_cons, List.length_nil]
  rw [show (Γ.length + 1 + 1 - 2) = ((Γ.map trS).reverse).length by simp]
  rw [List.append_assoc, List.take_left]
  rfl

/-- the program-head table gives every aux def reachable in `x` its stored head -/
def KTab (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) : Prop :=
  ∀ t ∈ auxEqs sig kf d i Γ x, ∀ n h, auxHead t = some (n, h) → fragTab ph n = some h

theorem KTab.sub {sig ph kf d i Γ x d' i' Γ' y} (h : KTab sig ph kf d i Γ x)
    (hs : ∀ t ∈ auxEqs sig kf d' i' Γ' y, t ∈ auxEqs sig kf d i Γ x) : KTab sig ph kf d' i' Γ' y :=
  fun t ht => h t (hs t ht)

/-- the def heads: every signature's def is in the table at its head -/
def DefTab (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) : Prop :=
  ∀ n ps res, sig n = some (ps, res) → fragTab ph (trName n) = some ⟨[], ps.map trS, trS res⟩

theorem case_let' {sig ph kf} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {nd : Bool} {t v b : X} {s sv : Sh} (hk : k ≤ kf)
    (hv : xsh sig k Γ v = some sv) (hb : xsh sig k (sv :: Γ) b = some s) (ht : KTab sig ph kf d i Γ (.lt nd t v b))
    (ihv : IH ph d (i + 1 + size t) Γ v sv) : IH ph d i Γ (.lt nd t v b) s := by
  have hv' := xsh_le hv hk
  have hb' := xsh_le hb hk
  have hmem : auxThm (kname d i) (sv :: Γ) s (N d (i + 1 + size t + size v) (sv :: Γ) b) ∈ auxEqs sig kf d i Γ (.lt nd t v b) := by
    simp [auxEqs, hv', hb']
  exact case_let (ht _ hmem _ _ (auxHead_auxThm (auxName_kname _ _) _ _ _)) ihv

theorem KTab.arg {sig ph kf d i Γ} {n : String} {ls : List Nat} {as : List X} {g : X} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (hg : (ExprSpec.spine g).1 = .c n ls)
    (ht : KTab sig ph kf d i Γ (ExprSpec.apps g as)) {q : X × Nat} (hq : q ∈ spArgs i g as) : KTab sig ph kf d q.2 Γ q.1 :=
  ht.sub fun t h => by
    rw [auxEqs_spine_eq hn as g hg]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, h⟩)

theorem noNC_arg {n : String} {ls : List Nat} {as : List X} (h : noNC (ExprSpec.apps (.c n ls) as) = true)
    {a : X} (ha : a ∈ as) : noNC a = true := noNC_args h a (by rw [Bridge.Real.NanoTiny.spine_c]; exact ha)

theorem noNC_arg' {g : X} {as : List X} (h : noNC (ExprSpec.apps g as) = true) {a : X} (ha : a ∈ as) : noNC a = true := by
  rw [noNC_apps] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 a ha

theorem fa2_of_mapM {sig ph kf} {k : Nat} {d : Name} {Γ : List Sh}
    (rec : ∀ (p : Nat) y s', xsh sig k Γ y = some s' → noNC y = true → KTab sig ph kf d p Γ y → IH ph d p Γ y s') :
    ∀ (qs : List (X × Nat)) (ps : List Sh), (qs.map Prod.fst).mapM (xsh sig k Γ) = some ps →
      (∀ q ∈ qs, noNC q.1 = true ∧ KTab sig ph kf d q.2 Γ q.1) →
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
        exact .cons (rec a.2 a.1 p ha h0.1 h0.2) (fa2_of_mapM rec as qs hs fun b hb => hall b (by simp [hb]))

set_option maxHeartbeats 1000000 in
/-- an application node -/
theorem case_app {sig ph kf} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {e : X} {s : Sh} (hk : k ≤ kf) (hdef : DefTab sig ph)
    (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (rec : ∀ (p : Nat) y s', xsh sig k Γ y = some s' → noNC y = true → KTab sig ph kf d p Γ y → IH ph d p Γ y s')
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
        exact case_pair hfa hfb (rec _ _ _ ha (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs])))
          (rec _ _ _ hb (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs])))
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
        exact case_cases (ht _ hmem _ _ (auxHead_casesThm (auxName_kname _ _) _ _ _ _ _)) (rec _ _ _ hv hnc' htv)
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
          exact case_bin hbi (rec _ _ _ ha (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs, U, ExprSpec.apps, size])))
            (rec _ _ _ hb (noNC_arg hnc (by simp)) (KTab.arg hn rfl ht (q := (_, _)) (by simp [spArgs, U, ExprSpec.apps, size])))
        · cases hx
      · cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      split at hx
      · rename_i hls
        subst hls
        have hall : (n ≠ "Prod.casesOn" ∧ n ≠ "ite") → ∀ q ∈ spArgs i (.c n []) as,
            noNC q.1 = true ∧ KTab sig ph kf d q.2 Γ q.1 :=
          fun hn q hq => ⟨noNC_arg hnc (by rw [← spArgs_fst i as (.c n [])]; exact List.mem_map_of_mem hq),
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
            exact case_call hn (hdef _ _ _ hs) (fa2_of_mapM rec _ ps hm' (hall hn))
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
              exact case_call hn (prim_tab hp) (fa2_of_mapM rec _ ps hm' (hall hn))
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
        exact case_ite (xsh sig k Γ) (fun p x => noNC x = true ∧ KTab sig ph kf d p Γ x)
          (fun p x s' h hq => rec p x s' h hq.1 hq.2)
          (fun p g as n ls' hn hg hq q hqm =>
            ⟨noNC_arg' hq.1 (by rw [← spArgs_fst p as g]; exact List.mem_map_of_mem hqm), KTab.arg hn hg hq.2 hqm⟩)
          ⟨hncc, htc⟩ hls hT hfl hic
          (ht _ hmT _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
          (ht _ hmF _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
      · cases hx
    · cases hx

/-- **infer completeness**: an emitted term (no `Nat.casesOn` inside) that `xsh` gives shape `s`, with its aux
heads in the table, has a normal form that `infer` types `trS s` at every large fuel (at def `d`, position `i`) -/
theorem inferN {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat} (hdef : DefTab sig ph)
    (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) :
    ∀ (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh), k ≤ kf → xsh sig k Γ x = some s → noNC x = true →
      KTab sig ph kf d i Γ x → IH ph d i Γ x s
  | 0, _, _, _, _, _, _, h, _, _ => by simp [xsh] at h
  | k + 1, d, i, Γ, .bv j, s, _, h, _, _ => case_bvar h
  | k + 1, d, i, Γ, .lt nd t v b, s, hk, h, hnc, ht => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · have hncv : noNC v = true := by simp [noNC] at hnc; exact hnc.1.2
        have htv : KTab sig ph kf d (i + 1 + size t) Γ v := ht.sub fun t' h' => by simp [auxEqs, h']
        exact case_let' (by omega) hv h ht (inferN hdef hres k d _ Γ v sv (by omega) hv hncv htv)
      · cases h
    · cases h
  | k + 1, d, i, Γ, .c n ls, s, hk, h, hnc, ht =>
    case_app (k := k) (by omega) hdef hres (fun p y s' => inferN hdef hres k d p Γ y s' (by omega)) h hnc ht
  | k + 1, d, i, Γ, .app f a, s, hk, h, hnc, ht =>
    case_app (k := k) (by omega) hdef hres (fun p y s' => inferN hdef hres k d p Γ y s' (by omega)) h hnc ht
  | _ + 1, _, _, _, .lam _ _, _, _, h, _, _ | _ + 1, _, _, _, .pi _ _, _, _, h, _, _ | _ + 1, _, _, _, .nat _, _, _, h, _, _ => by
    simp [xsh] at h

end Bridge.Gen.InferN
