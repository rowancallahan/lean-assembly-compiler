/- Bridge.Close.NokComplete (EXPR-1 T8): **`nok` holds of every checked emitted term** at every large fuel `K`, at
any table that extends the fragment table of the program heads (`closeTab` does, `closeTab_ext`).

`nok`'s conjuncts come from:
* the N-subterm typings: `InferN.inferN` (moved along the table extension, `inf_ext`);
* scoping: `GenNorm.sc_N` + `TySubst.sc_wfk`; `lf`: `lf_N`;
* the annotations: EXPR-1's `Ann.annOk` (the emitter's post-check);
* the `ite` node's `decX`: `DXH` (proved separately, `decX_ok`) at every `ite` node whose decision term has the
  emitter's shape with the condition's own operands (`DdAll`, `DdShape`). -/
import Bridge.Close.NTr
import Bridge.Gen.InferN.Main
import Bridge.GenScope
import Bridge.Gen.XshOk
import Bridge.Gen.Ann
import Bridge.Gen.Local
import Bridge.Close.Gen
import Bridge.Gen.NamesOk
import Bridge.Gen.AuxTab
import Bridge.Gen.DdAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases
open Bridge.Gen (fragTab fragEqs)
open Bridge.Gen.InferN (Inf IH KTab DefTab inferN)
open Bridge.Gen.Ann (annOk annOk_apps)
open Bridge.GenR (noNC outside)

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
theorem tyOk_of_inf {e T : Expr} (h : Inf tab eqs Γ e T) : Ev fun K => Bridge.Real.Engine.tyOk tab eqs Γ K e T = true := by
  obtain ⟨K0, hK⟩ := h
  exact ⟨K0, fun K hK' => by unfold Bridge.Real.Engine.tyOk; dsimp only; rw [hK K hK']; simp⟩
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

/-! ## subterms, and the decision-term shape -/

/-- `y` is a subterm of `x` (through applications, `let` values / bodies and `λ` bodies) -/
inductive Sub : X → X → Prop
  | refl (x : X) : Sub x x
  | appL {y f a : X} : Sub y f → Sub y (.app f a)
  | appR {y f a : X} : Sub y a → Sub y (.app f a)
  | ltV {y : X} {nd : Bool} {t v b : X} : Sub y v → Sub y (.lt nd t v b)
  | ltB {y : X} {nd : Bool} {t v b : X} : Sub y b → Sub y (.lt nd t v b)
  | lamB {y t b : X} : Sub y b → Sub y (.lam t b)

theorem sub_apps_head {y g : X} (h : Sub y g) : ∀ as : List X, Sub y (ExprSpec.apps g as)
  | [] => h
  | b :: as => sub_apps_head (.appL h) as

theorem sub_apps_arg {y a : X} (h : Sub y a) : ∀ (as : List X) (g : X), a ∈ as → Sub y (ExprSpec.apps g as)
  | [], _, ha => absurd ha (by simp)
  | b :: as, g, ha => by
    show Sub y (ExprSpec.apps (.app g b) as)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact sub_apps_head (.appR h) as
    · exact sub_apps_arg h as (.app g b) ha

/-- the emitter's decision term (`iteX`): for `<`, the instance on the operands with leading unused `have`s dropped -/
def DdShape (c dd : X) : Prop :=
  (∃ ls T I a b dn, (dn = "UInt64.decLt" ∨ dn = "Nat.decLt") ∧ c = ExprSpec.apps (.c "LT.lt" ls) [T, I, a, b] ∧
    dd = ExprSpec.apps (.c dn []) [a.dropHead, b.dropHead]) ∨
  (∃ ls Bo q tt, c = ExprSpec.apps (.c "Eq" ls) [Bo, q, tt] ∧ dd = ExprSpec.apps (.c "instDecidableEqBool" []) [q, tt])

/-- every `ite` node inside `x` has the emitter's decision term -/
def DdAll (x : X) : Prop :=
  ∀ (ls : List Nat) (T c dd t f : X), Sub (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) x → DdShape c dd

theorem DdAll.sub {x x' : X} (h : DdAll x) (hs : ∀ y, Sub y x' → Sub y x) : DdAll x' :=
  fun ls T c dd t f hy => h ls T c dd t f (hs _ hy)

theorem DdAll.arg {g : X} {as : List X} (h : DdAll (ExprSpec.apps g as)) {a : X} (ha : a ∈ as) : DdAll a :=
  h.sub fun _ hy => sub_apps_arg hy as g ha

/-- the `ite` node's `decX` conjunct, from the condition's shape (`decX_ok`) -/
def DXH (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (tab : Tab) : Prop :=
  ∀ (k : Nat) (d : Name) (pc pd : Nat) (Γ : List Sh) (c dd : X), k ≤ kf → iteCond (xsh sig k Γ) c dd = true →
    DdShape c dd → noNC c = true → KTab sig ph kf d pc Γ c →
    Ev fun K => decX tab fragEqs (Γ.map trS) K ((opPos pc c).flatMap fun p =>
      [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)]) (N d pc Γ c)
      (N d pd Γ dd) (tr dd) = true

/-- EXPR-1's post-check `ddAllB` passes to subterms -/
theorem ddAllB_sub {y x : X} (h : Sub y x) : ddAllB x = true → ddAllB y = true := by
  induction h with
  | refl => exact id
  | appL _ ih => exact fun hx => ih (Gen.DdAll.ddAllB_app hx).1
  | appR _ ih => exact fun hx => ih (Gen.DdAll.ddAllB_app hx).2
  | ltV _ ih => exact fun hx => ih (Gen.DdAll.ddAllB_lt hx).1
  | ltB _ ih => exact fun hx => ih (Gen.DdAll.ddAllB_lt hx).2
  | lamB _ ih => exact fun hx => ih (Gen.DdAll.ddAllB_lam hx)

/-- **`DdAll` from EXPR-1's post-check** -/
theorem ddAll_of {x : X} (h : ddAllB x = true) : DdAll x :=
  fun _ _ _ _ _ _ hs => Gen.DdAll.ddShape_of (Gen.DdAll.ddAllB_ite (ddAllB_sub hs h))

/-- the check passes through a def's leading `λ`s -/
theorem ddAllB_strip : ∀ (k : Nat) (v b : X), strip k v = some b → ddAllB v = true → ddAllB b = true
  | 0, v, b, h, hv => by simp [strip] at h; subst h; exact hv
  | k + 1, .lam _ v', b, h, hv => ddAllB_strip k v' b h (Gen.DdAll.ddAllB_lam hv)
  | _ + 1, .bv _, _, h, _ | _ + 1, .c _ _, _, h, _ | _ + 1, .app _ _, _, h, _ | _ + 1, .pi _ _, _, h, _
  | _ + 1, .lt _ _ _ _, _, h, _ | _ + 1, .nat _, _, h, _ => by simp [strip] at h

theorem annOk_arg {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") {as : List X} (h : annOk sig kf Γ (ExprSpec.apps (.c n ls) as) = true)
    {a : X} (ha : a ∈ as) : annOk sig kf Γ a = true := by
  rw [annOk_apps sig kf Γ ls hn.1 hn.2] at h
  exact List.all_eq_true.mp h a ha

/-! ## the induction -/

section main
variable {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat} {tab : Tab}

/-- the recursion hypothesis at fuel `k` -/
abbrev Rec (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (tab : Tab) (d : Name) (k : Nat) :
    Prop :=
  ∀ (p : Nat) (Γ : List Sh) (y : X) (s : Sh), xsh sig k Γ y = some s → noNC y = true → KTab sig ph kf d p Γ y →
    annOk sig kf Γ y = true → DdAll y → Ev fun K => nok sig kf K tab fragEqs d p Γ y = true

/-- what an argument of a call node gives -/
abbrev ArgOk (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (tab : Tab) (d : Name)
    (Γ : List Sh) (a : X) : Prop :=
  ∀ p, noNC a = true → KTab sig ph kf d p Γ a → annOk sig kf Γ a = true → DdAll a →
    Ev fun K => nok sig kf K tab fragEqs d p Γ a = true

theorem argI {d : Name} {Γ : List Sh} {a : X} (h : inert a = true) : ArgOk sig ph kf tab d Γ a :=
  fun p _ _ _ _ => ⟨0, fun K _ => nok_inert sig kf K tab fragEqs d a p Γ h⟩

theorem argX {d : Name} {k : Nat} (rec : Rec sig ph kf tab d k) {Γ : List Sh} {a : X} {s : Sh}
    (h : xsh sig k Γ a = some s) : ArgOk sig ph kf tab d Γ a :=
  fun p h1 h2 h3 h4 => rec p Γ a s h h1 h2 h3 h4

theorem call_gen {d : Name} {i : Nat} {Γ : List Sh} {n : String} {ls : List Nat} {as : List X}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hnc : noNC (ExprSpec.apps (.c n ls) as) = true)
    (ht : KTab sig ph kf d i Γ (ExprSpec.apps (.c n ls) as)) (ha : annOk sig kf Γ (ExprSpec.apps (.c n ls) as) = true)
    (hdd : DdAll (ExprSpec.apps (.c n ls) as)) (hq : ∀ a ∈ as, ArgOk sig ph kf tab d Γ a) :
    Ev fun K => nok sig kf K tab fragEqs d i Γ (ExprSpec.apps (.c n ls) as) = true := by
  refine (ev_all (fun (q : X × Nat) K => nok sig kf K tab fragEqs d q.2 Γ q.1) (spArgs i (.c n ls) as)
    fun q hqm => ?_).mono fun K hK => by
    rw [nok_call sig kf K tab fragEqs hn]; exact hK
  have hmem : q.1 ∈ as := by rw [← spArgs_fst i as (.c n ls)]; exact List.mem_map_of_mem hqm
  exact hq q.1 hmem q.2 (Bridge.Gen.InferN.noNC_arg' hnc hmem) (Bridge.Gen.InferN.KTab.arg hn rfl ht hqm)
    (annOk_arg hn ha hmem) (hdd.arg hmem)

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
    Ev fun K => Bridge.Real.Engine.tyOk tab fragEqs (Γ.map trS) K (N d p Γ y) (trS s) = true :=
  tyOk_of_inf (inf_ext hx (inferN hdef hres k d p Γ y s hk h hnc ht))

theorem tySort (hx : TabExt (fragTab ph) tab) (s : Sh) :
    Ev fun K => Bridge.Real.Engine.tyOk tab fragEqs [] K (trS s) (.sort (.succ .zero)) = true := by
  obtain ⟨K0, hK⟩ := inf_ext hx (Bridge.Gen.InferN.ite_inf_trS (ph := ph) (Γ' := []) s (Gen.XshOk.flatSh_all s))
  refine ⟨K0, fun K hK' => ?_⟩
  unfold Bridge.Real.Engine.tyOk; dsimp only; rw [hK K hK']; exact Bridge.Gen.InferN.sortOk s

theorem wfkN (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) {k : Nat} {d : Name} {p : Nat} {Γ : List Sh} {y : X}
    {s : Sh} (h : xsh sig k Γ y = some s) (hnc : noNC y = true) : EngineLam.wfk Γ.length (N d p Γ y) = true :=
  TySubst.sc_wfk (sc_N sig ⟨hres.2, hres.1⟩ k d p Γ y s h hnc)

/-- an `ite` condition (`iteCond`): a call whose operands are checked -/
theorem cond_ok {d : Name} {k : Nat} (rec : Rec sig ph kf tab d k) {i : Nat} {Γ : List Sh} {c dd : X}
    (hic : iteCond (xsh sig k Γ) c dd = true) (hnc : noNC c = true) (ht : KTab sig ph kf d i Γ c)
    (ha : annOk sig kf Γ c = true) (hdd : DdAll c) : Ev fun K => nok sig kf K tab fragEqs d i Γ c = true := by
  have he := GenIte.apps_spine c
  unfold iteCond at hic
  generalize hsp : ExprSpec.spine c = sp at hic he
  split at hic
  · rename_i ls T I a b
    subst he
    simp only [decide_eq_true_eq] at hic
    refine call_gen (by decide) hnc ht ha hdd ?_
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
        intro p hnq htq haq hdq
        refine call_gen (by decide) hnq htq haq hdq ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hc2 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ <;>
          rcases hx with rfl | rfl | rfl | rfl
        all_goals first | exact argI (by simp [inert, U, ExprSpec.apps, ExprSpec.beqInstU]) | exact argX rec h1 | exact argX rec h2
      refine call_gen (by decide) hnc ht ha hdd ?_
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
    (hx : TabExt (fragTab ph) tab) (hdx : DXH sig ph kf tab) {d : Name} {k : Nat} (hk : k + 1 ≤ kf)
    (rec : Rec sig ph kf tab d k) {i : Nat} {Γ : List Sh} {e : X} {s : Sh}
    (hxs : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) (ht : KTab sig ph kf d i Γ e)
    (ha : annOk sig kf Γ e = true) (hdd : DdAll e) : Ev fun K => nok sig kf K tab fragEqs d i Γ e = true := by
  have he := GenIte.apps_spine e
  unfold xshApp at hxs
  generalize hsp : ExprSpec.spine e = sp at hxs he
  split at hxs
  case h_1 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl, -⟩ := hc
      refine call_gen (by decide) hnc ht ha hdd ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact argI (by simp [inert])
    · cases hxs
  case h_2 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      refine call_gen (by decide) hnc ht ha hdd ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact argI (by simp [inert])
    · cases hxs
  case h_4 ls A B a b =>
    subst he
    split at hxs
    · rename_i sa sb ha' hb'
      split at hxs
      · rename_i hc; obtain ⟨rfl, rfl, rfl, -, -⟩ := hc; cases hxs
        refine call_gen (by decide) hnc ht ha hdd ?_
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
        have hddv : DdAll v := hdd.arg (as := [A, B, Mo, v, .lam T1 (.lam T2 body)]) (.tail _ (.tail _ (.tail _ (.head _))))
        have hddb : DdAll body := hdd.sub fun _ hy =>
          sub_apps_arg (.lamB (.lamB hy)) [A, B, Mo, v, .lam T1 (.lam T2 body)] (.c "Prod.casesOn" ls)
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        have ha2 : annOk sig kf Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v)
            (.lam T1 (.lam T2 body))) = true := ha
        rw [annOk.eq_7] at ha2
        simp only [hv', hb', Bool.and_eq_true, decide_eq_true_eq] at ha2
        obtain ⟨⟨⟨hls, -, -, -, -, hMo⟩, hav⟩, hab⟩ := ha2
        have e1 := rec _ Γ v _ hv hncv htv hav hddv
        have e2 := rec _ (r :: l :: Γ) body s hxs hncb htb hab hddb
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
      refine call_gen (by decide) hnc ht ha hdd ?_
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
          refine call_gen hn hnc ht ha hdd ?_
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
            refine call_gen hn hnc ht ha hdd fun x hx => ?_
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
              refine call_gen hn hnc ht ha hdd fun x hx => ?_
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
        have hddc : DdAll c := hdd.arg (by simp)
        have hddt : DdAll t := hdd.arg (by simp)
        have hddf : DdAll f := hdd.arg (by simp)
        have hsh : DdShape c dd := hdd ls T c dd t f (.refl _)
        have ha2 : annOk sig kf Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f) = true := ha
        rw [annOk.eq_8] at ha2
        simp only [Bool.and_eq_true] at ha2
        obtain ⟨⟨hac, hat⟩, haf⟩ := ha2
        have ec := cond_ok rec hic hncc htc hac hddc
        have et := rec _ Γ t _ hta hnct htt hat hddt
        have ef := rec _ Γ f _ hfa hncf htf haf hddf
        have wt := wfkN hres (d := d) (p := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) hta hnct
        have wf := wfkN hres (d := d) (p := i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) hfa hncf
        have ex := hdx k d (i + 4 + size (.app (.c "ite" ls) T)) (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ c dd
          (by omega) hic hsh hncc htc
        refine (((ex.and ec).and et).and ef).mono fun K ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_
        show nok sig kf K tab fragEqs d i Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f) = true
        rw [nok.eq_8]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, wt⟩, wf⟩
      · cases hxs
    · cases hxs

/-- **`nok` completeness**, at a table extending the fragment table -/
theorem nokN (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hx : TabExt (fragTab ph) tab) (hdx : DXH sig ph kf tab) (d : Name) :
    ∀ (k : Nat) (i : Nat) (Γ : List Sh) (x : X) (s : Sh), k ≤ kf → xsh sig k Γ x = some s → noNC x = true →
      KTab sig ph kf d i Γ x → annOk sig kf Γ x = true → DdAll x →
        Ev fun K => nok sig kf K tab fragEqs d i Γ x = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [xsh] at h
  | k + 1, i, Γ, .bv j, s, _, _, _, _, _, _ => ⟨0, fun K _ => by simp [nok]⟩
  | k + 1, i, Γ, .lt nd t v b, s, hk, h, hnc, ht, ha, hdd => by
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
        rw [annOk.eq_6] at ha
        simp only [hv', Bool.and_eq_true] at ha
        have e1 := nokN hdef hres hx hdx d k _ Γ v sv (by omega) hv hncv htv' ha.1.2 (hdd.sub fun _ hy => .ltV hy)
        have e2 := nokN hdef hres hx hdx d k _ (sv :: Γ) b s (by omega) h hncb htb ha.2 (hdd.sub fun _ hy => .ltB hy)
        have e3 := tyN hdef hres hx (k := k) (by omega) hv hncv htv'
        have e4 := tyN hdef hres hx (k := k) (by omega) h hncb htb
        have w := wfkN hres (d := d) (p := i + 1 + size t + size v) h hncb
        refine ((e1.and e2).and (e3.and e4)).mono fun K ⟨⟨h1, h2⟩, h3, h4⟩ => ?_
        rw [nok.eq_6]
        simp only [hv', hb', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨htv, h1⟩, h2⟩, h3⟩, h4⟩, w⟩
      · cases h
    · cases h
  | k + 1, i, Γ, .c n ls, s, hk, h, hnc, ht, ha, hdd =>
    case_appN hdef hres hx hdx hk
      (fun p Γ' y s' h1 h2 h3 h4 h5 => nokN hdef hres hx hdx d k p Γ' y s' (by omega) h1 h2 h3 h4 h5) h hnc ht ha hdd
  | k + 1, i, Γ, .app f a, s, hk, h, hnc, ht, ha, hdd =>
    case_appN hdef hres hx hdx hk
      (fun p Γ' y s' h1 h2 h3 h4 h5 => nokN hdef hres hx hdx d k p Γ' y s' (by omega) h1 h2 h3 h4 h5) h hnc ht ha hdd
  | _ + 1, _, _, .lam _ _, _, _, h, _, _, _, _ | _ + 1, _, _, .pi _ _, _, _, h, _, _, _, _
  | _ + 1, _, _, .nat _, _, _, h, _, _, _, _ => by simp [xsh] at h

/-- **T8, `nok_complete`**: at `closeTab` of the program heads -/
theorem nok_complete (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hph : ∀ n, deqHeads.lookup n ≠ none → ph.lookup n = none) (hdx : DXH sig ph kf (closeTab ph)) (d : Name)
    {k i : Nat} {Γ : List Sh} {x : X} {s : Sh} (hk : k ≤ kf)
    (h : xsh sig k Γ x = some s) (hnc : noNC x = true) (ht : KTab sig ph kf d i Γ x) (ha : annOk sig kf Γ x = true)
    (hdd : DdAll x) : ∃ K0, ∀ K, K0 ≤ K → nok sig kf K (closeTab ph) fragEqs d i Γ x = true :=
  nokN hdef hres (closeTab_ext hph) hdx d k i Γ x s hk h hnc ht ha hdd


/-! ## `decX` at an emitted `ite` node -/

theorem cong_mem {L : List (Expr × Expr)} {e e' : Expr} (h : (e, e') ∈ L) : cong L e e' = true := by
  have hany : L.any (fun p => decide (p = (e, e'))) = true := List.any_eq_true.mpr ⟨_, h, by simp⟩
  cases e <;> simp [cong, hany]

theorem cong_refl {L : List (Expr × Expr)} {e e' : Expr} (h : e = e') : cong L e e' = true := by
  subst h; cases e <;> simp [cong]

theorem cong_app {L : List (Expr × Expr)} {f a f' a' : Expr} (hf : cong L f f' = true) (ha : cong L a a' = true) :
    cong L (.app f a) (.app f' a') = true := by
  rw [cong.eq_1]; simp [hf, ha]

theorem decX_lt {tab : Tab} {eqs : List (Expr × Expr)} {Γ' : List Expr} {K : Nat} {d : Name} {pc pd : Nat}
    {Γ : List Sh} {ls : List Nat} {T I a b : X} {dn : String} (hdn : dn ≠ "Prod.casesOn" ∧ dn ≠ "ite") :
    decX tab eqs Γ' K ((opPos pc (ExprSpec.apps (.c "LT.lt" ls) [T, I, a, b])).flatMap fun p =>
      [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)])
      (N d pc Γ (ExprSpec.apps (.c "LT.lt" ls) [T, I, a, b])) (N d pd Γ (ExprSpec.apps (.c dn []) [a.dropHead, b.dropHead]))
      (tr (ExprSpec.apps (.c dn []) [a.dropHead, b.dropHead])) = true := by
  have hn : "LT.lt" ≠ "Prod.casesOn" ∧ "LT.lt" ≠ "ite" := by decide
  show decX tab eqs Γ' K ((opPos pc (.app (.app (.app (.app (.c "LT.lt" ls) T) I) a) b)).flatMap
      fun p => [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)]) (N d pc Γ (.app (.app (.app (.app (.c "LT.lt" ls) T) I) a) b))
      (N d pd Γ (.app (.app (.c dn []) a.dropHead) b.dropHead)) (tr (.app (.app (.c dn []) a.dropHead) b.dropHead)) = true
  rw [opPos.eq_1, ite_eq_left hn]
  rw [GenCases.N_app (g := .app (.app (.app (.c "LT.lt" ls) T) I) a) hn rfl,
    GenCases.N_app (g := .app (.app (.c "LT.lt" ls) T) I) hn rfl,
    GenCases.N_app (g := .app (.c "LT.lt" ls) T) hn rfl,
    GenCases.N_app (g := .c "LT.lt" ls) hn rfl,
    GenCases.N_app (g := .app (.c dn []) a.dropHead) hdn rfl, GenCases.N_app (g := .c dn []) hdn rfl]
  simp only [N.eq_2]
  unfold decX
  rw [decOf.eq_1]
  simp only [tr, List.map_nil, Bool.or_eq_true]
  left
  exact cong_app (cong_app (cong_refl rfl) (cong_mem (by simp))) (cong_mem (by simp))

set_option maxHeartbeats 2000000 in
theorem decX_eqU {tab : Tab} {eqs : List (Expr × Expr)} {Γ' : List Expr} {K : Nat} {d : Name} {pc pd : Nat}
    {Γ : List Sh} {ls : List Nat} {a b : X}
    (ha : Bridge.Real.Engine.tyOk tab eqs Γ' K (N d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 + 1 +
        size (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" [])))))) Γ a) NanoDen.u64C = true)
    (hb : Bridge.Real.Engine.tyOk tab eqs Γ' K (N d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 +
        size (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a)) Γ b) NanoDen.u64C = true) :
    decX tab eqs Γ' K ((opPos pc (.app (.app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) b)) (.c "Bool.true" []))).flatMap
        fun p => [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)])
      (N d pc Γ (.app (.app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) b)) (.c "Bool.true" []))) (N d pd Γ (.app (.app (.c "instDecidableEqBool" []) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) b)) (.c "Bool.true" []))) (tr (.app (.app (.c "instDecidableEqBool" []) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) b)) (.c "Bool.true" []))) = true := by
  have hn : "Eq" ≠ "Prod.casesOn" ∧ "Eq" ≠ "ite" := by decide
  have hm : "BEq.beq" ≠ "Prod.casesOn" ∧ "BEq.beq" ≠ "ite" := by decide
  rw [opPos.eq_2, ite_eq_left ⟨hn, hm⟩]
  rw [GenCases.N_app (g := .app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) b)) hn rfl,
    GenCases.N_app (g := .app (.c "Eq" ls) (.c "Bool" [])) hn rfl,
    GenCases.N_app (g := .c "Eq" ls) hn rfl,
    GenCases.N_app (g := .app (.app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) a) hm rfl,
    GenCases.N_app (g := .app (.app (.c "BEq.beq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.PreorderPackage.toBEq" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) (.c "UInt64" [])) (.app (.app (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) (.c "UInt64" [])) (.c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []))))) hm rfl,
    GenCases.N_app (g := .app (.c "BEq.beq" [0]) (.c "UInt64" [])) hm rfl,
    GenCases.N_app (g := .c "BEq.beq" [0]) hm rfl]
  unfold decX
  simp only [Bool.or_eq_true]
  right
  simp only [N.eq_2, List.map_nil]
  rw [ite_eq_right (by decide)]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ha⟩, hb⟩
  simp only [instDEqBoolT, beqUC, instBU, Engine.apps, tr, List.map_cons, List.map_nil, NanoLDen.boolC]
  repeat' (first | (apply cong_app) | (apply cong_mem; simp; done) | (apply cong_refl; first | rfl | decide))

set_option maxHeartbeats 2000000 in
theorem decX_eqN {tab : Tab} {eqs : List (Expr × Expr)} {Γ' : List Expr} {K : Nat} {d : Name} {pc pd : Nat}
    {Γ : List Sh} {ls : List Nat} {a b : X}
    (ha : Bridge.Real.Engine.tyOk tab eqs Γ' K (N d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 + 1 +
        size (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" [])))) Γ a) Real.Tiny.natC = true)
    (hb : Bridge.Real.Engine.tyOk tab eqs Γ' K (N d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 +
        size (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a)) Γ b) Real.Tiny.natC = true) :
    decX tab eqs Γ' K ((opPos pc (.app (.app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) b)) (.c "Bool.true" []))).flatMap
        fun p => [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)])
      (N d pc Γ (.app (.app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) b)) (.c "Bool.true" []))) (N d pd Γ (.app (.app (.c "instDecidableEqBool" []) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) b)) (.c "Bool.true" []))) (tr (.app (.app (.c "instDecidableEqBool" []) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) b)) (.c "Bool.true" []))) = true := by
  have hn : "Eq" ≠ "Prod.casesOn" ∧ "Eq" ≠ "ite" := by decide
  have hm : "BEq.beq" ≠ "Prod.casesOn" ∧ "BEq.beq" ≠ "ite" := by decide
  rw [opPos.eq_2, ite_eq_left ⟨hn, hm⟩]
  rw [GenCases.N_app (g := .app (.app (.c "Eq" ls) (.c "Bool" [])) (.app (.app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) b)) hn rfl,
    GenCases.N_app (g := .app (.c "Eq" ls) (.c "Bool" [])) hn rfl,
    GenCases.N_app (g := .c "Eq" ls) hn rfl,
    GenCases.N_app (g := .app (.app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) a) hm rfl,
    GenCases.N_app (g := .app (.app (.c "BEq.beq" [0]) (.c "Nat" [])) (.app (.app (.c "instBEqOfDecidableEq" [0]) (.c "Nat" [])) (.c "instDecidableEqNat" []))) hm rfl,
    GenCases.N_app (g := .app (.c "BEq.beq" [0]) (.c "Nat" [])) hm rfl,
    GenCases.N_app (g := .c "BEq.beq" [0]) hm rfl]
  unfold decX
  simp only [Bool.or_eq_true]
  right
  simp only [N.eq_2, List.map_nil]
  rw [ite_eq_left (by first | rfl | decide)]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ha⟩, hb⟩
  simp only [instDEqBoolT, beqNatC, instBC, Engine.apps, tr, List.map_cons, List.map_nil, NanoLDen.boolC]
  repeat' (first | (apply cong_app) | (apply cong_mem; simp; done) | (apply cong_refl; first | rfl | decide))

/-- **`decX` holds at every emitted `ite` node** -/
theorem decX_ok (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hx : TabExt (fragTab ph) tab) : DXH sig ph kf tab := by
  intro k d pc pd Γ c dd hk hic hsh hnc ht
  have he := GenIte.apps_spine c
  unfold iteCond at hic
  generalize hsp : ExprSpec.spine c = sp at hic he
  split at hic
  · rename_i ls T I a b
    subst he
    rcases hsh with ⟨ls2, T2, I2, a2, b2, dn, hdn, hc, rfl⟩ | ⟨ls2, Bo, q, tt, hc, -⟩
    · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj hc
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
      have hdn' : dn ≠ "Prod.casesOn" ∧ dn ≠ "ite" := by rcases hdn with rfl | rfl <;> decide
      exact ⟨0, fun K _ => decX_lt hdn'⟩
    · exact absurd (Bridge.Real.NanoTiny.apps_c_inj hc).1 (by decide)
  · rename_i ls Bo q tt
    subst he
    have hq := GenIte.apps_spine q
    generalize hsq : ExprSpec.spine q = sq at hic hq
    split at hic
    · rename_i ls' T I a b
      subst hq
      simp only [decide_eq_true_eq] at hic
      obtain ⟨-, rfl, rfl, rfl, -, hc2⟩ := hic
      rcases hsh with ⟨ls2, T2, I2, a2, b2, dn, -, hc, -⟩ | ⟨ls2, Bo2, q2, tt2, hc, rfl⟩
      · exact absurd (Bridge.Real.NanoTiny.apps_c_inj hc).1 (by decide)
      · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj hc
        simp only [List.cons.injEq, and_true] at hl
        obtain ⟨rfl, rfl, rfl⟩ := hl
        have hnq : "Eq" ≠ "Prod.casesOn" ∧ "Eq" ≠ "ite" := by decide
        have hmq : "BEq.beq" ≠ "Prod.casesOn" ∧ "BEq.beq" ≠ "ite" := by decide
        have hncq : noNC (ExprSpec.apps (.c "BEq.beq" [0]) [T, I, a, b]) = true :=
          Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have htq : KTab sig ph kf d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" []))) Γ
            (ExprSpec.apps (.c "BEq.beq" [0]) [T, I, a, b]) :=
          Bridge.Gen.InferN.KTab.arg hnq rfl ht (q := (_, _)) (.tail _ (.head _))
        have hta : KTab sig ph kf d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 + 1 +
            size (.app (.app (.c "BEq.beq" [0]) T) I)) Γ a :=
          Bridge.Gen.InferN.KTab.arg hmq rfl htq (q := (_, _)) (.tail _ (.tail _ (.head _)))
        have htb : KTab sig ph kf d (pc + 1 + 1 + size (.app (.c "Eq" ls) (.c "Bool" [])) + 1 +
            size (.app (.app (.app (.c "BEq.beq" [0]) T) I) a)) Γ b :=
          Bridge.Gen.InferN.KTab.arg hmq rfl htq (q := (_, _)) (.tail _ (.tail _ (.tail _ (.head _))))
        have hna : noNC a = true := Bridge.Gen.InferN.noNC_arg hncq (by simp)
        have hnb : noNC b = true := Bridge.Gen.InferN.noNC_arg hncq (by simp)
        rcases hc2 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
        · have ea := tyN hdef hres hx (by omega) h1 hna hta
          have eb := tyN hdef hres hx (by omega) h2 hnb htb
          refine (ea.and eb).mono fun K ⟨k1, k2⟩ => ?_
          exact decX_eqU k1 k2
        · have ea := tyN hdef hres hx (by omega) h1 hna hta
          have eb := tyN hdef hres hx (by omega) h2 hnb htb
          refine (ea.and eb).mono fun K ⟨k1, k2⟩ => ?_
          exact decX_eqN k1 k2
    · cases hic
  · cases hic

/-- **T8, `nok_complete`**, with `decX` discharged (`decX_ok`) -/
theorem nok_complete' (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    (hph : ∀ n, deqHeads.lookup n ≠ none → ph.lookup n = none) (d : Name)
    {k i : Nat} {Γ : List Sh} {x : X} {s : Sh} (hk : k ≤ kf)
    (h : xsh sig k Γ x = some s) (hnc : noNC x = true) (ht : KTab sig ph kf d i Γ x) (ha : annOk sig kf Γ x = true)
    (hdd : DdAll x) : ∃ K0, ∀ K, K0 ≤ K → nok sig kf K (closeTab ph) fragEqs d i Γ x = true :=
  nok_complete hdef hres hph (decX_ok hdef hres (closeTab_ext hph)) d hk h hnc ht ha hdd

/-! ## program level -/

/-- no program head is named like a `deqHeads` head, when no def is -/
theorem progHeads_deq {kf : Nat} {o : List (String × X × X)}
    (hnm : ∀ e ∈ o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool") :
    ∀ n, deqHeads.lookup n ≠ none → (Gen.progHeadsF kf o).lookup n = none := by
  intro n hn
  have hn' : n = NanoDen.nm "Decidable" ∨ n = NanoDen.nm "instDecidableEqBool" := by
    refine Classical.byContradiction fun hc => hn (Gen.lookup_none_of fun p hp => ?_)
    simp only [deqHeads, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun e => hc (.inl e.symm)
    · exact fun e => hc (.inr e.symm)
  refine Gen.lookup_none_of fun p hp => ?_
  obtain ⟨m, h⟩ := p
  unfold Gen.progHeadsF at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, he, hpe⟩ := List.mem_filterMap.mp hp
    cases hs : sigTy e.2.1 with
    | none => simp [hs] at hpe
    | some q =>
      obtain ⟨ps, res⟩ := q
      simp [hs] at hpe
      obtain ⟨rfl, -⟩ := hpe
      intro heq
      obtain rfl : trName e.1 = n := heq
      rcases hn' with h' | h'
      · exact (hnm e he).1 h'
      · exact (hnm e he).2 h'
  · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
    have hia := Gen.isAux_of (Gen.auxHead_name ht)
    intro heq
    obtain rfl : m = n := heq
    rcases hn' with rfl | rfl <;> exact absurd hia (by decide)

/-- **a plain def's body**: `nok` at the record's position, at `closeTab` of the program heads -/
theorem nok_plain {kf : Nat} {o : List (String × X × X)} (hN : Gen.NamesOk o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) (hsr : sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none)
    (hnm : ∀ e ∈ o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool")
    {n : String} {ty v : X} (he : (n, ty, v) ∈ o) (hok : Gen.entryOkB (sigOf o) kf (n, ty, v) = true)
    (hann : Gen.Ann.entryAnn (sigOf o) kf (n, ty, v) = true)
    {ps : List Sh} {res : Sh} {b : X} (hty : sigTy ty = some (ps, res)) (hs : strip ps.length v = some b)
    (hnc : noNC b = true) (hdd : DdAll b) :
    ∃ K0, ∀ K, K0 ≤ K →
      nok (sigOf o) kf K (closeTab (Gen.progHeadsF kf o)) fragEqs (trName n) 0 ps.reverse b = true := by
  obtain ⟨hnd, hinj, hA, -⟩ := hN.parts
  have hdef := Gen.defTab_names (kf := kf) hN (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hx : xsh (sigOf o) kf ps.reverse b = some res := by
    unfold Gen.entryOkB at hok
    simp only [hty, hs, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.1
  have hK : KTab (sigOf o) (Gen.progHeadsF kf o) kf (trName n) 0 ps.reverse b := fun t ht m h hh =>
    Gen.fragTab_aux hnd hinj hA t (List.mem_flatMap.2 ⟨_, he, (GenCases.defEqs_plain hty hs hnc).2 t ht⟩) m h hh
  have ha : annOk (sigOf o) kf ps.reverse b = true := by
    unfold Gen.Ann.entryAnn at hann
    simp only [hty, hs] at hann
    unfold Gen.Ann.bodyAnn at hann
    simp only [Bool.or_eq_true] at hann
    rcases hann with h | h
    · exact h
    · split at h
      · simp_all [ExprSpec.apps, noNC, outside]
      · cases h
  exact nok_complete' hdef hsr (progHeads_deq hnm) (trName n) (Nat.le_refl kf) hx hnc hK ha hdd

/-- **a loop def's two arms** (the `.lp` record's `nok` conjuncts), at `closeTab` of the program heads -/
theorem nok_loop {kf : Nat} {o : List (String × X × X)} (hN : Gen.NamesOk o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) (hsr : sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none)
    (hnm : ∀ e ∈ o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool")
    {n : String} {ty v : X} (he : (n, ty, v) ∈ o) (hok : Gen.entryOkB (sigOf o) kf (n, ty, v) = true)
    {ps : List Sh} {res : Sh} {ls : List Nat} {Mo z T s : X} {fi : Nat} (hty : sigTy ty = some (ps, res))
    (hs : strip ps.length v = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s]))
    (haz : annOk (sigOf o) kf ps.reverse z = true) (has : annOk (sigOf o) kf (.nt :: ps.reverse) s = true)
    (hddz : DdAll z) (hdds : DdAll s) :
    (∃ K0, ∀ K, K0 ≤ K → nok (sigOf o) kf K (closeTab (Gen.progHeadsF kf o)) fragEqs (trName n)
      (loopZPos ls Mo fi) ps.reverse z = true) ∧
    (∃ K0, ∀ K, K0 ≤ K → nok (sigOf o) kf K (closeTab (Gen.progHeadsF kf o)) fragEqs (trName n)
      (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s = true) := by
  obtain ⟨hnd, hinj, hA, -⟩ := hN.parts
  have hdef := Gen.defTab_names (kf := kf) hN (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hbo : BodyOk (sigOf o) kf (trName n) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s]) := by
    unfold Gen.entryOkB at hok
    simp only [hty, hs, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi, hhd, hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    have hd := GenCases.defEqs_loop (sig := sigOf o) (k := kf) (n := n) hty hs hfi hhd
    have hKz : KTab (sigOf o) (Gen.progHeadsF kf o) kf (trName n) (loopZPos ls Mo fi) ps.reverse z :=
      fun t ht m h hh => Gen.fragTab_aux hnd hinj hA t (List.mem_flatMap.2 ⟨_, he, hd.2.2.1 t ht⟩) m h hh
    have hKs : KTab (sigOf o) (Gen.progHeadsF kf o) kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s :=
      fun t ht m h hh => Gen.fragTab_aux hnd hinj hA t (List.mem_flatMap.2 ⟨_, he, hd.2.2.2 t ht⟩) m h hh
    exact ⟨nok_complete' hdef hsr (progHeads_deq hnm) _ (Nat.le_refl kf) hxz hncz hKz haz hddz,
      nok_complete' hdef hsr (progHeads_deq hnm) _ (Nat.le_refl kf) hxs hncs hKs has hdds⟩

end main

end NokC
end Bridge.Close
