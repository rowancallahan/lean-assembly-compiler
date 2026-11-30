/- Bridge.Close.NokComplete (EXPR-1 T8): **`nok` holds of every checked emitted term** at every large fuel `K`, at
any table that extends the fragment table of the program heads (`closeTab` does, `closeTab_ext`).

`nok`'s conjuncts come from:
* the N-subterm typings: `InferN.inferN` (moved along the table extension, `inf_ext`);
* scoping: `GenNorm.sc_N` + `TySubst.sc_wfk`; `lf`: `lf_N`;
* the annotations: `xsh` checks `let`'s type and `Prod.casesOn`'s `A B T1 T2`; `Prod.casesOn`'s levels and motive are
  NOT checked by `xsh`: `annB` (the emitter's post-check);
* the `ite` node's decision-term conjuncts (`decOk`, `nok dd`, no aux in `dd`): the hypothesis `IteH` (CLOSE-PORT is
  changing that case). -/
import Bridge.Close.NTr
import Bridge.Gen.InferN.Main
import Bridge.GenScope
import Bridge.Gen.XshOk

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases
open Bridge.Gen (fragTab fragEqs)
open Bridge.Gen.InferN (Inf IH KTab DefTab inferN)

namespace NokC

/-! ## "at every large fuel" -/

abbrev Ev (P : Nat → Prop) : Prop := ∃ K0, ∀ K, K0 ≤ K → P K

theorem Ev.and {P Q : Nat → Prop} (hp : Ev P) (hq : Ev Q) : Ev fun K => P K ∧ Q K := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  exact ⟨a + b, fun K hK => ⟨ha K (by omega), hb K (by omega)⟩⟩

theorem Ev.const {p : Prop} (h : p) : Ev fun _ => p := ⟨0, fun _ _ => h⟩

theorem Ev.mono {P Q : Nat → Prop} (hp : Ev P) (h : ∀ K, P K → Q K) : Ev Q := by
  obtain ⟨a, ha⟩ := hp; exact ⟨a, fun K hK => h K (ha K hK)⟩

theorem ev_all {α : Type} (P : α → Nat → Bool) : ∀ (l : List α), (∀ q ∈ l, Ev fun K => P q K = true) →
    Ev fun K => l.all (fun q => P q K) = true
  | [], _ => ⟨0, fun K _ => by simp⟩
  | q :: l, h => (Ev.and (h q (by simp)) (ev_all P l fun r hr => h r (by simp [hr]))).mono fun K hK => by
      simp only [List.all_cons, Bool.and_eq_true]; exact hK

/-! ## a table extension keeps `infer` -/

abbrev TabExt (tab tab' : Tab) : Prop := ∀ n h, tab n = some h → tab' n = some h

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_ext (hx : TabExt tab tab') :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab' eqs Γ k e = some T
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · rename_i hb hs hl'
      split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rw [hx n hd htn]; dsimp only
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_ext hx k _ _ _ _ _ hc.2)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_ext (hx : TabExt tab tab') :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_ext hx k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_ext hx k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem inf_ext (hx : TabExt tab tab') {e T : Expr} (h : Inf tab eqs Γ e T) : Inf tab' eqs Γ e T := by
  obtain ⟨K0, hK⟩ := h
  exact ⟨K0, fun K hK' => infer_ext hx K e T (hK K hK')⟩

/-- an eventual inference is an eventual `tyOk` at the inferred type -/
theorem tyOk_of_inf {e T : Expr} (h : Inf tab eqs Γ e T) : Ev fun K => tyOk tab eqs Γ K e T = true := by
  obtain ⟨K0, hK⟩ := h
  exact ⟨K0, fun K hK' => by unfold tyOk; rw [hK K hK']; simp⟩
end

theorem lookup_app {β : Type} (n : Name) : ∀ (l1 l2 : List (Name × β)),
    (l1 ++ l2).lookup n = (l1.lookup n).or (l2.lookup n)
  | [], l2 => by simp [List.lookup]
  | (k, b) :: l1, l2 => by
    simp only [List.cons_append, List.lookup]
    cases n == k
    · exact lookup_app n l1 l2
    · rfl

/-- `closeTab` extends the fragment table when no program head is named like a `deqHeads` head -/
theorem closeTab_ext {ph : List (Name × Head)} (hph : ∀ n, deqHeads.lookup n ≠ none → ph.lookup n = none) :
    TabExt (fragTab ph) (closeTab ph) := by
  intro n h hn
  simp only [fragTab, Gen.fragTabL, lookup_app] at hn
  simp only [closeTab, closeTabL, lookup_app]
  cases h1 : Gen.fragPre.lookup n with
  | some h' => rw [h1] at hn; simpa using hn
  | none =>
    rw [h1] at hn
    change ph.lookup n = some h at hn
    change (deqHeads.lookup n).or (ph.lookup n) = some h
    cases h2 : deqHeads.lookup n with
    | none => simpa using hn
    | some h'' => rw [hph n (by rw [h2]; simp)] at hn; cases hn

/-! ## `lf` of a normal form -/

theorem lf_apps : ∀ (l : List Expr) (f : Expr), lf (Engine.apps f l) = (lf f && l.all lf)
  | [], f => by simp [Engine.apps]
  | a :: l, f => by simp [Engine.apps, lf_apps l, lf, Bool.and_assoc]

theorem lf_tr : ∀ x : X, lf (tr x) = true
  | .bv _ => rfl
  | .c _ _ => rfl
  | .nat _ => rfl
  | .app f a => by simp [tr, lf, lf_tr f, lf_tr a]
  | .lam t b => by simp [tr, lf, lf_tr t, lf_tr b]
  | .pi t b => by simp [tr, lf, lf_tr t, lf_tr b]
  | .lt _ t v b => by simp [tr, lf, lf_tr t, lf_tr v, lf_tr b]

theorem lf_bvarsE : ∀ n, (bvarsE n).all lf = true
  | 0 => rfl
  | n + 1 => by simp [bvarsE, lf, lf_bvarsE n]

theorem lf_decOf {nc nd : Expr} (hc : lf nc = true) (hd : lf nd = true) : lf (decOf nc nd) = true := by
  unfold decOf
  split <;> simp_all [lf]

theorem lf_N_aux (d : Name) : ∀ (m i : Nat) (Γ : List Sh) (x : X), size x < m → lf (N d i Γ x) = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, Γ, x, hx => by
    match x with
    | .bv _ => simp [N, lf]
    | .nat _ => simp [N, lf]
    | .c _ _ => simp [N, lf]
    | .lam t b => simp [N, lf, lf_tr]
    | .pi t b => simp [N, lf, lf_tr]
    | .lt nd t v b =>
      have hv := lf_N_aux d m (i + 1 + size t) Γ v (by simp only [size] at hx; omega)
      simp [N, lf_apps, lf_bvarsE, lf, hv]
    | .app f a =>
      rcases Bridge.Gen.InferN.N_app d i Γ f a with h | ⟨ls, A, B, Mo, v, t1, t2, b, rfl, rfl⟩ | ⟨ls, T, c, dd, t, rfl⟩
      · rw [h]
        simp only [lf, Bool.and_eq_true]
        exact ⟨lf_N_aux d m _ Γ f (by simp only [size] at hx; omega), lf_N_aux d m _ Γ a (by simp only [size] at hx; omega)⟩
      · have hv := lf_N_aux d m (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v
          (by simp only [size] at hx ⊢; omega)
        simp [N, lf_apps, lf_bvarsE, lf, hv]
      · have hc := lf_N_aux d m (i + 4 + size (.app (.c "ite" ls) T)) Γ c (by simp only [size] at hx ⊢; omega)
        have hd := lf_N_aux d m (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd (by simp only [size] at hx ⊢; omega)
        simp [N, lf_apps, lf_bvarsE, lf_tr, lf, hc, lf_decOf hc hd]

theorem lf_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : lf (N d i Γ x) = true :=
  lf_N_aux d (size x + 1) i Γ x (Nat.lt_succ_self _)

/-! ## terms with no aux node and no special head: `nok` is trivially true -/

def inert : X → Bool
  | .lt .. => false
  | .c n _ => n != "ite" && n != "Prod.casesOn"
  | .app f a => inert f && inert a
  | _ => true

section
variable (sig : String → Option (List Sh × Sh)) (kf K : Nat) (tab : Tab) (eqs : List (Expr × Expr))

theorem nok_inert (d : Name) : ∀ (x : X) (i : Nat) (Γ : List Sh), inert x = true → nok sig kf K tab eqs d i Γ x = true
  | .bv _, _, _, _ => by simp [nok]
  | .c _ _, _, _, _ => by simp [nok]
  | .nat _, _, _, _ => by simp [nok]
  | .lam _ _, _, _, _ => by simp [nok]
  | .pi _ _, _, _, _ => by simp [nok]
  | .lt .., _, _, h => by simp [inert] at h
  | .app f a, i, Γ, h => by
    simp only [inert, Bool.and_eq_true] at h
    rw [nok.eq_9 _ _ _ _ _ _ _ _ _ _ (fun ls A B a1 v t t1 b hf _ => by subst hf; simp [inert] at h)
      (fun ls T c dd t hf => by subst hf; simp [inert] at h)]
    simp [nok_inert d f _ _ h.1, nok_inert d a _ _ h.2]

/-- `nok` on an application whose head is not special: the two children's -/
theorem nok_app {d : Name} {i : Nat} {Γ : List Sh} {g a : X} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hg : (ExprSpec.spine g).1 = .c n ls) :
    nok sig kf K tab eqs d i Γ (.app g a) =
      (nok sig kf K tab eqs d (i + 1) Γ g && nok sig kf K tab eqs d (i + 1 + size g) Γ a) := by
  refine nok.eq_9 sig kf K tab eqs d i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

theorem nok_spine {d : Name} {i : Nat} {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") :
    ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      nok sig kf K tab eqs d i Γ (ExprSpec.apps g as) =
        (nok sig kf K tab eqs d (i + as.length) Γ g && (spArgs i g as).all (fun p => nok sig kf K tab eqs d p.2 Γ p.1))
  | [], _, _ => by simp [ExprSpec.apps, spArgs]
  | a :: as, g, hg => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, nok_spine hn as (.app g a) hg', nok_app sig kf K tab eqs hn hg]
    simp only [spArgs, List.all_cons, List.length_cons]
    rw [show i + (as.length + 1) = i + as.length + 1 by omega]
    simp [Bool.and_assoc]

/-- a call of `n` (not special): its arguments at the `spArgs` positions -/
theorem nok_call {d : Name} {i : Nat} {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (as : List X) : nok sig kf K tab eqs d i Γ (ExprSpec.apps (.c n ls) as) =
      (spArgs i (.c n ls) as).all (fun p => nok sig kf K tab eqs d p.2 Γ p.1) := by
  rw [nok_spine sig kf K tab eqs hn as (.c n ls) rfl]; simp [nok]
end

theorem inert_shTy : ∀ s : Sh, inert (shTy s) = true
  | .uw | .nt | .ls | .bf => by simp [shTy, inert, U]
  | .p a b => by simp [shTy, ExprSpec.apps, inert, inert_shTy a, inert_shTy b]

/-! ## the annotation post-check: what `nok` reads that `xsh` does not check -/

/-- `Prod.casesOn`'s level list and motive, at every `Prod.casesOn` node (as `nok` reaches them; not inside an
`ite`'s decision term) -/
def annB (sig : String → Option (List Sh × Sh)) (kf : Nat) : List Sh → X → Bool
  | Γ, .lt _ _ v b => match xsh sig kf Γ v with
    | some sv => annB sig kf Γ v && annB sig kf (sv :: Γ) b
    | none => false
  | Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) _) _) Mo) v) (.lam _ (.lam _ body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => decide (ls = [1, 0, 0] ∧ Mo = .lam (shTy (.p l r)) (shTy sb)) && annB sig kf Γ v &&
          annB sig kf (r :: l :: Γ) body
      | none => false
    | _ => false
  | Γ, .app (.app (.app (.app (.app (.c "ite" _) _) c) _) t) f =>
    annB sig kf Γ c && annB sig kf Γ t && annB sig kf Γ f
  | Γ, .app f a => annB sig kf Γ f && annB sig kf Γ a
  | _, _ => true

theorem annB_app {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh} {g a : X} {n : String}
    {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hg : (ExprSpec.spine g).1 = .c n ls) :
    annB sig kf Γ (.app g a) = (annB sig kf Γ g && annB sig kf Γ a) := by
  refine annB.eq_4 sig kf Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

theorem annB_spine {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") :
    ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      annB sig kf Γ (ExprSpec.apps g as) = (annB sig kf Γ g && as.all (annB sig kf Γ))
  | [], _, _ => by simp [ExprSpec.apps]
  | a :: as, g, hg => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, annB_spine hn as (.app g a) hg', annB_app hn hg]
    simp [Bool.and_assoc]

theorem annB_arg {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") {as : List X} (h : annB sig kf Γ (ExprSpec.apps (.c n ls) as) = true)
    {a : X} (ha : a ∈ as) : annB sig kf Γ a = true := by
  rw [annB_spine hn as (.c n ls) rfl] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 a ha

/-! ## the `ite` node's decision-term conjuncts (CLOSE-PORT's case; a hypothesis here) -/

section
variable (sig : String → Option (List Sh × Sh)) (kf : Nat) (tab : Tab) (eqs : List (Expr × Expr)) (d : Name)

/-- the conjuncts of `nok`'s `ite` case that read the decision term `dd` -/
def IteRest (K i : Nat) (Γ : List Sh) (ls : List Nat) (T c dd : X) : Bool :=
  decOk tab eqs (Γ.map trS) K (N d (i + 4 + size (.app (.c "ite" ls) T)) Γ c)
      (N d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd) &&
    nok sig kf K tab eqs d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd &&
    (auxRecs sig kf d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd).isEmpty

/-- placeholder for CLOSE-PORT's new `ite` case: the decision-term conjuncts hold at every checked `ite` node -/
def IteH : Prop :=
  ∀ (i : Nat) (Γ : List Sh) (ls : List Nat) (T c dd t f : X) (s : Sh),
    xsh sig kf Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) = some s →
      Ev fun K => IteRest sig kf tab eqs d K i Γ ls T c dd = true
end


/-! ## the induction -/

section main
variable {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat} {tab : Tab}

/-- the recursion hypothesis at fuel `k` -/
abbrev Rec (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (tab : Tab) (d : Name) (k : Nat) :
    Prop :=
  ∀ (p : Nat) (Γ : List Sh) (y : X) (s : Sh), xsh sig k Γ y = some s → noNC y = true → KTab sig ph kf d p Γ y →
    annB sig kf Γ y = true → Ev fun K => nok sig kf K tab fragEqs d p Γ y = true

/-- what an argument of a call node gives -/
abbrev ArgOk (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (tab : Tab) (d : Name)
    (Γ : List Sh) (a : X) : Prop :=
  ∀ p, noNC a = true → KTab sig ph kf d p Γ a → annB sig kf Γ a = true → Ev fun K => nok sig kf K tab fragEqs d p Γ a = true

theorem argI {d : Name} {Γ : List Sh} {a : X} (h : inert a = true) : ArgOk sig ph kf tab d Γ a :=
  fun p _ _ _ => ⟨0, fun K _ => nok_inert sig kf K tab fragEqs d a p Γ h⟩

theorem argX {d : Name} {k : Nat} (rec : Rec sig ph kf tab d k) {Γ : List Sh} {a : X} {s : Sh}
    (h : xsh sig k Γ a = some s) : ArgOk sig ph kf tab d Γ a :=
  fun p h1 h2 h3 => rec p Γ a s h h1 h2 h3

theorem call_gen {d : Name} {i : Nat} {Γ : List Sh} {n : String} {ls : List Nat} {as : List X}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hnc : noNC (ExprSpec.apps (.c n ls) as) = true)
    (ht : KTab sig ph kf d i Γ (ExprSpec.apps (.c n ls) as)) (ha : annB sig kf Γ (ExprSpec.apps (.c n ls) as) = true)
    (hq : ∀ a ∈ as, ArgOk sig ph kf tab d Γ a) :
    Ev fun K => nok sig kf K tab fragEqs d i Γ (ExprSpec.apps (.c n ls) as) = true := by
  refine (ev_all (fun (q : X × Nat) K => nok sig kf K tab fragEqs d q.2 Γ q.1) (spArgs i (.c n ls) as)
    fun q hqm => ?_).mono fun K hK => by
    rw [nok_call sig kf K tab fragEqs hn]; exact hK
  have hmem : q.1 ∈ as := by rw [← spArgs_fst i as (.c n ls)]; exact List.mem_map_of_mem hqm
  exact hq q.1 hmem q.2 (Bridge.Gen.InferN.noNC_arg' hnc hmem) (Bridge.Gen.InferN.KTab.arg hn rfl ht hqm)
    (annB_arg hn ha hmem)

theorem mapM_some {f : X → Option Sh} : ∀ {as : List X} {ps : List Sh}, as.mapM f = some ps → ∀ a ∈ as, ∃ s, f a = some s
  | [], _, _, a, ha => by simp at ha
  | b :: as, ps, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some p =>
      cases hs : as.mapM f with
      | none => simp [hb, hs] at h
      | some qs =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨p, hb⟩
        · exact mapM_some hs a ha

theorem binInst_inert {n i j : String} (h : binInst n = some (i, j)) :
    inert (ExprSpec.apps (.c i [0]) [U, .c j []]) = true := by
  unfold binInst at h
  split at h <;> first | (cases h; simp [inert, ExprSpec.apps, U]) | cases h

theorem tyN (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hx : TabExt (fragTab ph) tab)
    {k : Nat} {d : Name} {p : Nat} {Γ : List Sh} {y : X} {s : Sh} (hk : k ≤ kf)
    (h : xsh sig k Γ y = some s) (hnc : noNC y = true) (ht : KTab sig ph kf d p Γ y) :
    Ev fun K => tyOk tab fragEqs (Γ.map trS) K (N d p Γ y) (trS s) = true :=
  tyOk_of_inf (inf_ext hx (inferN hdef hres k d p Γ y s hk h hnc ht))

theorem tySort (hx : TabExt (fragTab ph) tab) (s : Sh) :
    Ev fun K => tyOk tab fragEqs [] K (trS s) (.sort (.succ .zero)) = true := by
  obtain ⟨K0, hK⟩ := inf_ext hx (Bridge.Gen.InferN.ite_inf_trS (ph := ph) (Γ' := []) s (Gen.XshOk.flatSh_all s))
  refine ⟨K0, fun K hK' => ?_⟩
  unfold tyOk; rw [hK K hK']; exact Bridge.Gen.InferN.sortOk s

theorem wfkN (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) {k : Nat} {d : Name} {p : Nat} {Γ : List Sh} {y : X}
    {s : Sh} (h : xsh sig k Γ y = some s) (hnc : noNC y = true) : EngineLam.wfk Γ.length (N d p Γ y) = true :=
  TySubst.sc_wfk (sc_N sig ⟨hres.2, hres.1⟩ k d p Γ y s h hnc)

/-- an `ite` condition (`iteCond`): a call whose operands are checked -/
theorem cond_ok {d : Name} {k : Nat} (rec : Rec sig ph kf tab d k) {i : Nat} {Γ : List Sh} {c dd : X}
    (hic : iteCond (xsh sig k Γ) c dd = true) (hnc : noNC c = true) (ht : KTab sig ph kf d i Γ c)
    (ha : annB sig kf Γ c = true) : Ev fun K => nok sig kf K tab fragEqs d i Γ c = true := by
  have he := GenIte.apps_spine c
  unfold iteCond at hic
  generalize hsp : ExprSpec.spine c = sp at hic he
  split at hic
  · rename_i ls T I a b
    subst he
    simp only [decide_eq_true_eq] at hic
    refine call_gen (by decide) hnc ht ha ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hic with ⟨-, rfl, rfl, -, h1, h2⟩ | ⟨-, rfl, rfl, -, h1, h2⟩ <;>
      rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact argI (by simp [inert, U]) | exact argX rec h1 | exact argX rec h2
  · rename_i ls Bo q tt
    subst he
    have hq := GenIte.apps_spine q
    generalize hsq : ExprSpec.spine q = sq at hic hq
    split at hic
    · rename_i ls' T I a b
      subst hq
      simp only [decide_eq_true_eq] at hic
      obtain ⟨-, rfl, rfl, -, -, hc2⟩ := hic
      have hqa : ArgOk sig ph kf tab d Γ (ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b]) := by
        intro p hnq htq haq
        refine call_gen (by decide) hnq htq haq ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hc2 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ <;>
          rcases hx with rfl | rfl | rfl | rfl
        all_goals first | exact argI (by simp [inert, U, ExprSpec.apps]) | exact argX rec h1 | exact argX rec h2
      refine call_gen (by decide) hnc ht ha ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact argI (by simp [inert])
      · exact hqa
      · exact argI (by simp [inert])
    · cases hic
  · cases hic

set_option maxHeartbeats 4000000 in
/-- an application node (mirrors `InferN.case_app`) -/
theorem case_appN (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hx : TabExt (fragTab ph) tab) {d : Name} (hite : IteH sig kf tab fragEqs d) {k : Nat} (hk : k + 1 ≤ kf)
    (rec : Rec sig ph kf tab d k) {i : Nat} {Γ : List Sh} {e : X} {s : Sh}
    (hxs : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) (ht : KTab sig ph kf d i Γ e)
    (ha : annB sig kf Γ e = true) : Ev fun K => nok sig kf K tab fragEqs d i Γ e = true := by
  have he := GenIte.apps_spine e
  have hxs0 := hxs
  unfold xshApp at hxs
  generalize hsp : ExprSpec.spine e = sp at hxs he
  split at hxs
  case h_1 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl, -⟩ := hc
      refine call_gen (by decide) hnc ht ha ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact argI (by simp [inert])
    · cases hxs
  case h_2 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      refine call_gen (by decide) hnc ht ha ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact argI (by simp [inert])
    · cases hxs
  case h_4 ls A B a b =>
    subst he
    split at hxs
    · rename_i sa sb ha' hb'
      split at hxs
      · rename_i hc; obtain ⟨rfl, rfl, rfl, -, -⟩ := hc; cases hxs
        refine call_gen (by decide) hnc ht ha ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact argI (inert_shTy _)
        · exact argI (inert_shTy _)
        · exact argX rec ha'
        · exact argX rec hb'
      · cases hxs
    · cases hxs
  case h_5 ls A B Mo v T1 T2 body =>
    subst he
    split at hxs
    · rename_i l r hv
      split at hxs
      · rename_i hc
        obtain ⟨hA, hB, hT1, hT2⟩ := hc
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le hxs kf (by omega)
        have hncv : noNC v = true := by simp [ExprSpec.apps, noNC] at hnc; simp [hnc]
        have hncb : noNC body = true := by simp [ExprSpec.apps, noNC] at hnc; simp [hnc]
        have htv : KTab sig ph kf d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v :=
          ht.sub fun t h => by simp [ExprSpec.apps, auxEqs, h]
        have htb : KTab sig ph kf d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body :=
          ht.sub fun t h => by simp [ExprSpec.apps, auxEqs, hv', hb', h]
        have ha2 : annB sig kf Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v)
            (.lam T1 (.lam T2 body))) = true := ha
        rw [annB.eq_2] at ha2
        simp only [hv', hb', Bool.and_eq_true, decide_eq_true_eq] at ha2
        obtain ⟨⟨⟨hls, hMo⟩, hav⟩, hab⟩ := ha2
        have e1 := rec _ Γ v _ hv hncv htv hav
        have e2 := rec _ (r :: l :: Γ) body s hxs hncb htb hab
        have e3 := tyN hdef hres hx (k := k) (by omega) hv hncv htv
        have e4 := tyN hdef hres hx (k := k) (by omega) hxs hncb htb
        have e5 := tySort (ph := ph) hx s
        have w := wfkN hres (d := d) (p := casesBodyPos i ls A B Mo v T1 T2) hxs hncb
        refine (((e1.and e2).and (e3.and e4)).and e5).mono fun K ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ => ?_
        show nok sig kf K tab fragEqs d i Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v)
            (.lam T1 (.lam T2 body))) = true
        rw [nok.eq_7]
        simp only [hv', hb', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨hls, hA, hB, hT1, hT2, hMo⟩, h1⟩, h2⟩, h3⟩, h4⟩, w⟩, lf_N _ _ _ _⟩, h5⟩
      · cases hxs
    · cases hxs
  case h_6 => subst he; simp [ExprSpec.apps, noNC, outside] at hnc
  case h_7 ls T =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      refine call_gen (by decide) hnc ht ha ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact argI (by simp [inert])
    · cases hxs
  case h_9 => cases hxs
  case h_8 n ls as _ _ _ _ _ _ _ =>
    subst he
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i1, j1⟩ := q
      rw [hbi] at hxs; dsimp only at hxs
      have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
        constructor <;> (rintro rfl; simp [binInst] at hbi)
      split at hxs
      · rename_i t1 t2 t3 ins a b
        split at hxs
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, ha', hb'⟩ := hc
          cases hxs
          refine call_gen hn hnc ht ha ?_
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact argI (by simp [inert, U])
          · exact argI (by simp [inert, U])
          · exact argI (by simp [inert, U])
          · exact argI (binInst_inert hbi)
          · exact argX rec ha'
          · exact argX rec hb'
        · cases hxs
      · cases hxs
    | none =>
      rw [hbi] at hxs; dsimp only at hxs
      split at hxs
      · rename_i hls
        subst hls
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hxs; dsimp only at hxs
          split at hxs
          · rename_i hm
            have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
              constructor <;> (rintro rfl; simp [hres] at hs)
            refine call_gen hn hnc ht ha fun x hx => ?_
            obtain ⟨s', hs'⟩ := mapM_some hm x hx
            exact argX rec hs'
          · cases hxs
        | none =>
          rw [hs] at hxs; dsimp only at hxs
          cases hp : VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hxs; dsimp only at hxs
            split at hxs
            · rename_i hm
              have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
                have := VType.primSig_names hp
                constructor <;> (rintro rfl; simp at this)
              refine call_gen hn hnc ht ha fun x hx => ?_
              obtain ⟨s', hs'⟩ := mapM_some hm x hx
              exact argX rec hs'
            · cases hxs
          | none => rw [hp] at hxs; cases hxs
      · cases hxs
  case h_3 ls T c dd t f =>
    subst he
    split at hxs
    · rename_i a b hta hfa
      split at hxs
      · rename_i hc
        obtain ⟨hab, hls, hT, hfl, hic⟩ := hc
        subst hab
        cases hxs
        have hnode0 : xsh sig (k + 1) Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) =
            xshApp sig (xsh sig k) Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) := xsh_apps
        have hnode := Gen.XshOk.xsh_le (hnode0.trans hxs0) kf hk
        have hta' := Gen.XshOk.xsh_le hta kf (by omega)
        have hncc : noNC c = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have hnct : noNC t = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have hncf : noNC f = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have htc : KTab sig ph kf d (i + 4 + size (.app (.c "ite" ls) T)) Γ c :=
          ht.sub fun t' h => by simp [ExprSpec.apps, auxEqs, h]
        have htt : KTab sig ph kf d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t :=
          ht.sub fun t' h => by simp [ExprSpec.apps, auxEqs, hta', h]
        have htf : KTab sig ph kf d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f :=
          ht.sub fun t' h => by simp [ExprSpec.apps, auxEqs, hta', h]
        have ha2 : annB sig kf Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f) = true := ha
        rw [annB.eq_3] at ha2
        simp only [Bool.and_eq_true] at ha2
        obtain ⟨⟨hac, hat⟩, haf⟩ := ha2
        have ec := cond_ok rec hic hncc htc hac
        have et := rec _ Γ t _ hta hnct htt hat
        have ef := rec _ Γ f _ hfa hncf htf haf
        have wt := wfkN hres (d := d) (p := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) hta hnct
        have wf := wfkN hres (d := d) (p := i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) hfa hncf
        have er := hite i Γ ls T c dd t f _ hnode
        refine (((ec.and et).and ef).and er).mono fun K ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ?_
        show nok sig kf K tab fragEqs d i Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f) = true
        rw [nok.eq_8]
        simp only [IteRest, Bool.and_eq_true] at h4
        obtain ⟨⟨h41, h42⟩, h43⟩ := h4
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨h41, h1⟩, h42⟩, h2⟩, h3⟩, wt⟩, wf⟩, h43⟩
      · cases hxs
    · cases hxs

/-- **`nok` completeness**, at a table extending the fragment table -/
theorem nokN (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hx : TabExt (fragTab ph) tab) (d : Name) (hite : IteH sig kf tab fragEqs d) :
    ∀ (k : Nat) (i : Nat) (Γ : List Sh) (x : X) (s : Sh), k ≤ kf → xsh sig k Γ x = some s → noNC x = true →
      KTab sig ph kf d i Γ x → annB sig kf Γ x = true → Ev fun K => nok sig kf K tab fragEqs d i Γ x = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [xsh] at h
  | k + 1, i, Γ, .bv j, s, _, _, _, _, _ => ⟨0, fun K _ => by simp [nok]⟩
  | k + 1, i, Γ, .lt nd t v b, s, hk, h, hnc, ht, ha => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · rename_i htv
        have hncv : noNC v = true := by simp [noNC] at hnc; simp [hnc]
        have hncb : noNC b = true := by simp [noNC] at hnc; simp [hnc]
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le h kf (by omega)
        have htv' : KTab sig ph kf d (i + 1 + size t) Γ v := ht.sub fun t' h' => by simp [auxEqs, h']
        have htb : KTab sig ph kf d (i + 1 + size t + size v) (sv :: Γ) b :=
          ht.sub fun t' h' => by simp [auxEqs, hv', hb', h']
        rw [annB.eq_1] at ha
        simp only [hv', Bool.and_eq_true] at ha
        have e1 := nokN hdef hres hx d hite k _ Γ v sv (by omega) hv hncv htv' ha.1
        have e2 := nokN hdef hres hx d hite k _ (sv :: Γ) b s (by omega) h hncb htb ha.2
        have e3 := tyN hdef hres hx (k := k) (by omega) hv hncv htv'
        have e4 := tyN hdef hres hx (k := k) (by omega) h hncb htb
        have w := wfkN hres (d := d) (p := i + 1 + size t + size v) h hncb
        refine ((e1.and e2).and (e3.and e4)).mono fun K ⟨⟨h1, h2⟩, h3, h4⟩ => ?_
        rw [nok.eq_6]
        simp only [hv', hb', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨htv, h1⟩, h2⟩, h3⟩, h4⟩, w⟩
      · cases h
    · cases h
  | k + 1, i, Γ, .c n ls, s, hk, h, hnc, ht, ha =>
    case_appN hdef hres hx hite hk (fun p Γ' y s' h1 h2 h3 h4 => nokN hdef hres hx d hite k p Γ' y s' (by omega) h1 h2 h3 h4)
      h hnc ht ha
  | k + 1, i, Γ, .app f a, s, hk, h, hnc, ht, ha =>
    case_appN hdef hres hx hite hk (fun p Γ' y s' h1 h2 h3 h4 => nokN hdef hres hx d hite k p Γ' y s' (by omega) h1 h2 h3 h4)
      h hnc ht ha
  | _ + 1, _, _, .lam _ _, _, _, h, _, _, _ | _ + 1, _, _, .pi _ _, _, _, h, _, _, _
  | _ + 1, _, _, .nat _, _, _, h, _, _, _ => by simp [xsh] at h

/-- **T8, `nok_complete`**: at `closeTab` of the program heads -/
theorem nok_complete (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hph : ∀ n, deqHeads.lookup n ≠ none → ph.lookup n = none) (d : Name)
    (hite : IteH sig kf (closeTab ph) fragEqs d) {k i : Nat} {Γ : List Sh} {x : X} {s : Sh} (hk : k ≤ kf)
    (h : xsh sig k Γ x = some s) (hnc : noNC x = true) (ht : KTab sig ph kf d i Γ x) (ha : annB sig kf Γ x = true) :
    ∃ K0, ∀ K, K0 ≤ K → nok sig kf K (closeTab ph) fragEqs d i Γ x = true :=
  nokN hdef hres (closeTab_ext hph) d hite k i Γ x s hk h hnc ht ha

end main

end NokC
end Bridge.Close
