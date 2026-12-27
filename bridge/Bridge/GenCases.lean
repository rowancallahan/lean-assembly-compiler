/- Bridge.GenCases: the structural fields of `GenR.Cases` (variables, fuel-loop branches, let, Prod.casesOn, calls). -/
import Bridge.GenR
import Bridge.Real.NanoF

namespace Bridge.GenCases
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)

universe w
variable {V : Type w} [SetTheory V]

/-! ## helpers -/

theorem substB_apps {as : List Expr} : ∀ (f : Expr) (bs : List Expr),
    substB as (Engine.apps f bs) = Engine.apps (substB as f) (bs.map (substB as))
  | _, [] => rfl
  | f, b :: bs => by simp only [Engine.apps, List.map_cons]; rw [substB_apps (.app f b) bs]; rfl

theorem bvarsE_take {ws : List Expr} : ∀ n, n ≤ ws.length → (bvarsE n).map (substB ws) = (ws.take n).reverse
  | 0, _ => rfl
  | n + 1, h => by
    have hl : n < ws.length := by omega
    simp only [bvarsE, List.map_cons, bvarsE_take (ws := ws) n (by omega), List.take_add_one, List.getElem?_eq_getElem hl,
      Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem bvarsE_subst (ws : List Expr) : (bvarsE ws.length).map (substB ws) = ws.reverse := by
  rw [bvarsE_take _ (Nat.le_refl _), List.take_length]

theorem DenL.split {M : Model V env} {φ ρ} : ∀ {as bs : List Expr} {zs : List V}, DenL M φ ρ (as ++ bs) zs →
    ∃ xs ys, zs = xs ++ ys ∧ DenL M φ ρ as xs ∧ DenL M φ ρ bs ys
  | [], _, zs, h => ⟨[], zs, rfl, .nil, h⟩
  | a :: as, bs, _, .cons h1 h2 => by
    obtain ⟨xs, ys, rfl, d1, d2⟩ := DenL.split (as := as) h2
    exact ⟨_ :: xs, ys, rfl, .cons h1 d1, d2⟩

/-- replacing the last argument by a term with the same denotation -/
theorem den_apps_last {M : Model V env} {φ ρ} {h e1 e2 : Expr} {L : List Expr} {X Y : V}
    (hd : Denotes M.cval env φ ρ (Engine.apps h (L ++ [e1])) X) (h1 : Denotes M.cval env φ ρ e1 Y)
    (h2 : Denotes M.cval env φ ρ e2 Y) : Denotes M.cval env φ ρ (Engine.apps h (L ++ [e2])) X := by
  obtain ⟨F, zs, dF, dz, rfl⟩ := apps_inv hd
  obtain ⟨xs, ys, rfl, d1, d2⟩ := DenL.split dz
  cases d2 with
  | cons d hn =>
    cases hn
    obtain rfl := Denotes_functional d h1
    exact den_apps dF (d1.append (.cons h2 .nil))

/-- the encodings of a value list, typed at their shapes' types -/
theorem argsC_enc {tab : Tab} {eqs : List (Expr × Expr)} {encB : List UInt64 → Expr}
    (hty : ∀ v, flatSh (valSh v) = true → HasTy tab eqs [] (encV encB v) (trS (valSh v))) :
    ∀ ws : List ExprSpec.V, (∀ v ∈ ws, flatSh (valSh v) = true) →
      ArgsC tab eqs [] (ws.map (fun v => trS (valSh v))) (ws.map (encV encB))
  | [], _ => .nil
  | w :: ws, hf => .cons (hty w (hf w List.mem_cons_self)) (argsC_enc hty ws (fun v hv => hf v (List.mem_cons_of_mem _ hv)))

/-- flatness of values from their shapes -/
theorem flat_of_sh {vs : List ExprSpec.V} {ps : List Sh} (h : vs.map valSh = ps) (hp : ∀ p ∈ ps, flatSh p = true) :
    ∀ v ∈ vs, flatSh (valSh v) = true := fun _ hv => hp _ (h ▸ List.mem_map_of_mem hv)

theorem flat_map {vs : List ExprSpec.V} (h : ∀ v ∈ vs, flatSh (valSh v) = true) : ∀ g ∈ vs.map valSh, flatSh g = true := by
  intro g hg; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg; exact h v hv

/-- `R` at a term without `Nat.casesOn` is its main branch -/
theorem R_main {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr} {o : List (String × X × X)}
    {kf : Nat} {thms : List Thm} {vs : List ExprSpec.V} {e : X} {r : ExprSpec.V} (hnc : noNC e = true)
    (h : GenR.R M φ encB o kf thms vs e r) (hfl : ∀ v ∈ vs, flatSh (valSh v) = true) : ∀ sh, xsh (sigOf o) kf (vs.map valSh) e = some sh → ∀ (d : Name) (i : Nat) ,
      (∀ t ∈ auxEqs (sigOf o) kf d i (vs.map valSh) e, t ∈ thms) →
      Same M φ encB (substB (vs.map (encV encB)) (N d i (vs.map valSh) e)) r := by
  unfold GenR.R at h
  split at h
  · simp [noNC, outside] at hnc
  · exact fun sh hx d i ha => h hfl sh hnc hx d i ha

/-! ## more helpers (calls) -/

theorem spine_app_head {g a : X} : (ExprSpec.spine (.app g a)).1 = (ExprSpec.spine g).1 := by
  simp [ExprSpec.spine]

/-- a head-`Prod.casesOn`-free application normalizes pointwise (`.app g a` at `i`: `g` at `i+1`, `a` at `i+1+size g`) -/
theorem N_app {d : Name} {i : Nat} {Γ : List Sh} {g a : X} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (hg : (ExprSpec.spine g).1 = .c n ls) :
    N d i Γ (.app g a) = .app (N d (i + 1) Γ g) (N d (i + 1 + size g) Γ a) := by
  refine N.eq_9 d i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

/-- the arguments of the spine `ExprSpec.apps g as` at position `i`, each with its preorder position: the head `g`
sits at `i + as.length`, and `(as ++ [a])`'s last argument at `i + 1 + size (apps g as)` (the `.app` rule) -/
def spArgs (i : Nat) : X → List X → List (X × Nat)
  | _, [] => []
  | g, a :: as => (a, i + as.length + 1 + size g) :: spArgs i (.app g a) as

theorem spArgs_fst (i : Nat) : ∀ (as : List X) (g : X), (spArgs i g as).map Prod.fst = as
  | [], _ => rfl
  | a :: as, g => by simp [spArgs, spArgs_fst i as]

/-- `N` on a call spine at `i`: the head at `i + as.length` and the arguments at `spArgs i g as` positions -/
theorem N_spine {d : Name} {i : Nat} {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") :
    ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      N d i Γ (ExprSpec.apps g as) =
        Engine.apps (N d (i + as.length) Γ g) ((spArgs i g as).map (fun p => N d p.2 Γ p.1))
  | [], _, _ => rfl
  | a :: as, g, hg => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, N_spine hn as (.app g a) hg', N_app hn hg]
    simp only [spArgs, List.map_cons, List.length_cons, Engine.apps]
    rw [show i + (as.length + 1) = i + as.length + 1 by omega]

/-- a call of a constant `n` (not `Prod.casesOn`/`ite`) at position `i`: the arguments at `spArgs i (.c n []) as` -/
theorem N_call {d : Name} {i : Nat} {Γ : List Sh} {n : String} {as : List X} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") :
    N d i Γ (ExprSpec.apps (.c n []) as) =
      Engine.apps (.const (trName n) []) ((spArgs i (.c n []) as).map (fun p => N d p.2 Γ p.1)) := by
  rw [N_spine hn as (.c n []) rfl]; rfl

/-- `auxEqs` on an application whose head is not special: the two children's, at `i+1` and `i+1+size g` -/
theorem auxEqs_app {sig : String → Option (List Sh × Sh)} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {g a : X} {n : String}
    {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hg : (ExprSpec.spine g).1 = .c n ls) :
    auxEqs sig k d i Γ (.app g a) = auxEqs sig k d (i + 1) Γ g ++ auxEqs sig k d (i + 1 + size g) Γ a := by
  refine auxEqs.eq_4 sig k d i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

theorem auxEqs_spine_eq {sig : String → Option (List Sh × Sh)} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {n : String}
    {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") : ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      auxEqs sig k d i Γ (ExprSpec.apps g as) =
        auxEqs sig k d (i + as.length) Γ g ++ (spArgs i g as).flatMap (fun p => auxEqs sig k d p.2 Γ p.1)
  | [], _, _ => by simp [ExprSpec.apps, spArgs]
  | a :: as, g, hg => by
    have hg' : (ExprSpec.spine (.app g a) ).1 = .c n ls := by rw [spine_app_head]; exact hg
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, auxEqs_spine_eq hn as (.app g a) hg', auxEqs_app hn hg]
    simp only [spArgs, List.flatMap_cons, List.length_cons]
    rw [show i + (as.length + 1) = i + as.length + 1 by omega]
    simp

/-- `auxEqs` on such a spine is the head's (none for a constant) or an argument's, at its `spArgs` position -/
theorem auxEqs_spine {sig : String → Option (List Sh × Sh)} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {n : String}
    {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (as : List X) (g : X) (hg : (ExprSpec.spine g).1 = .c n ls) :
    ∀ t ∈ auxEqs sig k d i Γ (ExprSpec.apps g as),
      t ∈ auxEqs sig k d (i + as.length) Γ g ∨ ∃ p ∈ spArgs i g as, t ∈ auxEqs sig k d p.2 Γ p.1 := by
  intro t ht
  rw [auxEqs_spine_eq hn as g hg] at ht
  rcases List.mem_append.mp ht with h | h
  · exact .inl h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h; exact .inr ⟨p, hp, h⟩

/-- `lit (k+1)` and `succ (lit k)` denote the same (`Denotes.natLit`) -/
theorem den_litS {M : Model V env} {φ ρ} {k : Nat} {X : V} :
    Denotes M.cval env φ ρ (.lit (.natVal (k + 1))) X ↔ Denotes M.cval env φ ρ (.app Tiny.succC (.lit (.natVal k))) X := by
  constructor
  · intro h; cases h with | natLit h => exact h
  · intro h; exact .natLit h

theorem substB_comp {A B : List Expr} : ∀ {k : Nat} {e : Expr}, sc k e = true → k ≤ B.length →
    substB A (substB B e) = substB (B.map (substB A)) e
  | _, .bvar j, h, hk => by
    simp only [sc, decide_eq_true_eq] at h
    have hj : j < B.length := by omega
    simp [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit (.natVal _), _, _ => rfl
  | _, .app f a, h, hk => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, substB_comp h.1 hk, substB_comp h.2 hk]
  | _, .lit (.strVal _), h, _ | _, .fvar _ _, h, _ | _, .lam _ _ _, h, _ | _, .forallE _ _ _, h, _
  | _, .letE _ _ _, h, _ | _, .proj _ _ _, h, _ => by simp [sc] at h

/-- substitution respects pointwise-equal denotations (binder-free, scoped) -/
theorem den_substB_congr {M : Model V env} {φ ρ} {A B : List Expr} (hl : A.length = B.length)
    (hAB : ∀ (j : Nat) (a b : Expr), A[j]? = some a → B[j]? = some b → ∀ X, Denotes M.cval env φ ρ a X → Denotes M.cval env φ ρ b X) :
    ∀ {k : Nat} {e : Expr} {X : V}, sc k e = true → k ≤ A.length →
      Denotes M.cval env φ ρ (substB A e) X → Denotes M.cval env φ ρ (substB B e) X
  | _, .bvar j, X, h, hk, d => by
    simp only [sc, decide_eq_true_eq] at h
    have hjA : j < A.length := by omega
    have hjB : j < B.length := by omega
    simp only [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
      Option.getD_some] at d ⊢
    exact hAB j _ _ (List.getElem?_eq_getElem hjA) (List.getElem?_eq_getElem hjB) X d
  | _, .sort _, _, _, _, d | _, .const _ _, _, _, _, d | _, .lit (.natVal _), _, _, _, d => d
  | _, .app f a, X, h, hk, d => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB] at d ⊢
    cases d with
    | app hf ha => exact .app (den_substB_congr hl hAB h.1 hk hf) (den_substB_congr hl hAB h.2 hk ha)
  | _, .lit (.strVal _), _, h, _, _ | _, .fvar _ _, _, h, _, _ | _, .lam _ _ _, _, h, _, _
  | _, .forallE _ _ _, _, h, _, _ | _, .letE _ _ _, _, h, _, _ | _, .proj _ _ _, _, h, _, _ => by simp [sc] at h

theorem lookup_progOf : ∀ {o : List (String × X × X)} {n : String} {body : X},
    (progOf o).lookup n = some body → ∃ ty, o.lookup n = some (ty, body)
  | [], _, _, h => by simp [progOf] at h
  | (m, ty, v) :: o, n, body, h => by
    simp only [progOf, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨ty, rfl⟩
    · exact lookup_progOf (o := o) h

theorem noNC_apps : ∀ (as : List X) (g : X), noNC (ExprSpec.apps g as) = (noNC g && as.all noNC)
  | [], g => by simp [ExprSpec.apps]
  | a :: as, g => by
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, noNC_apps as (.app g a)]; simp [noNC, Bool.and_assoc]

/-- the arguments of a call, from their `R` facts: the substituted terms and the encodings denote alike.
`qs` are the arguments with their positions (`spArgs`); `hq : qs.map Prod.fst = as`. -/
theorem pw_den {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
    {o : List (String × X × X)} {kf : Nat} {thms : List Thm} {vs : List ExprSpec.V} {k : Nat} (hk : kf = k + 1)
    (hfl : ∀ v ∈ vs, flatSh (valSh v) = true) (ρ : BVarIdx → V) (d : Name) :
    ∀ {as : List X} {vs' : List ExprSpec.V} {ps : List Sh} {qs : List (X × Nat)}, qs.map Prod.fst = as →
      Pw (GenR.R M φ encB o kf thms vs) as vs' →
      as.all noNC = true → as.mapM (xsh (sigOf o) k (vs.map valSh)) = some ps →
      (∀ q ∈ qs, ∀ t ∈ auxEqs (sigOf o) kf d q.2 (vs.map valSh) q.1, t ∈ thms) →
      ∃ xs, DenL M φ ρ (qs.map (fun q => substB (vs.map (encV encB)) (N d q.2 (vs.map valSh) q.1))) xs ∧
        DenL M φ ρ (vs'.map (encV encB)) xs
  | [], [], _, qs, hq, .nil, _, _, _ => by
    cases qs with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons _ _ => simp at hq
  | a :: as, v :: vs', ps, qs, hq, .cons h1 h2, hnc, hm, haux => by
    cases qs with
    | nil => simp at hq
    | cons q qs =>
    simp only [List.map_cons, List.cons.injEq] at hq
    obtain ⟨hq1, hq2⟩ := hq
    simp only [List.all_cons, Bool.and_eq_true] at hnc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨s, hs, ss', hss, rfl⟩ := hm
    subst hq1
    obtain ⟨X, d1, d2⟩ := R_main hnc.1 h1 hfl s (hk ▸ xsh_mono hs) d q.2 (haux q List.mem_cons_self) ρ
    obtain ⟨xs, e1, e2⟩ := pw_den hk hfl ρ d hq2 h2 hnc.2 hss (fun a' ha' => haux a' (List.mem_cons_of_mem _ ha'))
    exact ⟨X :: xs, .cons d1 e1, .cons d2 e2⟩

theorem DenL.functional' {env : Env} {M : Model V env} {φ ρ} : ∀ {as : List Expr} {xs ys : List V},
    DenL M φ ρ as xs → DenL M φ ρ as ys → xs = ys
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons d1 r1, .cons d2 r2 => by rw [Denotes_functional d1 d2, DenL.functional' r1 r2]

/-- the preorder index of the zero branch `z` of a fuel loop `Nat.casesOn ls Mo (.bv fi) z (λ T. s)` at index 0
(the `zP` of `defEqs`) -/
def loopZPos (ls : List Nat) (Mo : X) (fi : Nat) : Nat := 2 + size (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi))

/-- the preorder index of the succ branch's body `s` (the `sP` of `defEqs`) -/
def loopSPos (ls : List Nat) (Mo : X) (fi : Nat) (z T : X) : Nat :=
  1 + size (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) + 1 + size T

/-- a body is checkable: plain, or a fuel loop at the top.  `d` is the def's (translated) name: the sc facts are about
the normal forms at the loop branches' positions (`loopZPos`, `loopSPos`) in def `d` -/
def BodyOk (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (ps : List Sh) (res : Sh) (b : X) : Prop :=
  (noNC b = true ∧ xsh sig kf ps.reverse b = some res) ∨
  (∃ ls Mo fi z T s, b = ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s] ∧
    ps.reverse[fi]? = some .nt ∧ noNC z = true ∧ noNC s = true ∧ xsh sig kf ps.reverse z = some res ∧
    xsh sig kf (.nt :: ps.reverse) s = some res ∧ sc ps.length (N d (loopZPos ls Mo fi) ps.reverse z) = true ∧
    sc (ps.length + 1) (N d (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s) = true)

/-- **the program-level hypotheses** (decidable per program; part of the generator's checks) -/
structure ProgOk (o : List (String × X × X)) (kf : Nat) (thms : List Thm) : Prop where
  sh : ProgSh (progOf o) (sigOf o)
  defsIn : ∀ e ∈ o, ∀ t ∈ defEqs (sigOf o) kf e, t ∈ thms
  bodies : ∀ n ty body, o.lookup n = some (ty, body) →
    ∃ ps res b, sigTy ty = some (ps, res) ∧ strip ps.length body = some b ∧ BodyOk (sigOf o) kf (trName n) ps res b

theorem lookup_mem : ∀ {o : List (String × X × X)} {n : String} {ty body : X},
    o.lookup n = some (ty, body) → (n, ty, body) ∈ o
  | [], _, _, _, h => by simp at h
  | (m, p) :: o, n, ty, body, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hb; cases h; simp at hb; subst hb; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem defEqs_plain {sig : String → Option (List Sh × Sh)} {k : Nat} {n : String} {ty body b : X}
    {ps : List Sh} {res : Sh} (hty : sigTy ty = some (ps, res)) (hs : strip ps.length body = some b)
    (hnc : noNC b = true) :
    (⟨(trName n).str "eq", ps.map trS, AddOne.L1, trS res, Engine.apps (.const (trName n) []) (bvarsE ps.length),
        N (trName n) 0 ps.reverse b⟩ : Thm) ∈ defEqs sig k (n, ty, body) ∧
      ∀ t ∈ auxEqs sig k (trName n) 0 ps.reverse b, t ∈ defEqs sig k (n, ty, body) := by
  simp only [defEqs, hty, hs]
  split
  · simp [noNC, outside] at hnc
  · exact ⟨List.mem_cons_self, fun t ht => List.mem_cons_of_mem _ ht⟩

/-- introduce `R` at a call whose head is not `Nat.casesOn` -/
theorem R_call_intro {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
    {o : List (String × X × X)} {kf : Nat} {thms : List Thm} {vs : List ExprSpec.V} {n : String} {as : List X}
    {r : ExprSpec.V} (hn : n ≠ "Nat.casesOn")
    (h : (∀ v ∈ vs, flatSh (valSh v) = true) → ∀ sh, noNC (ExprSpec.apps (.c n []) as) = true →
      xsh (sigOf o) kf (vs.map valSh) (ExprSpec.apps (.c n []) as) = some sh → ∀ (d : Name) (i : Nat),
      (∀ t ∈ auxEqs (sigOf o) kf d i (vs.map valSh) (ExprSpec.apps (.c n []) as), t ∈ thms) →
      Same M φ encB (substB (vs.map (encV encB)) (N d i (vs.map valSh) (ExprSpec.apps (.c n []) as))) r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n []) as) r := by
  unfold GenR.R
  split
  · rename_i ls Mo fi z T s heq
    have := congrArg (fun e => (ExprSpec.spine e).1) heq
    simp [Bridge.Real.NanoTiny.spine_c, ExprSpec.spine] at this
    exact absurd this.1 hn
  · exact h

theorem range_subst {A : List Expr} : ∀ n, n ≤ A.length →
    (List.range n).map (fun j => substB A (.bvar j)) = A.take n := by
  intro n hn
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1
    simp [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < A.length by omega)]

theorem defEqs_loop {sig : String → Option (List Sh × Sh)} {k : Nat} {n : String} {ty body : X}
    {ps : List Sh} {res : Sh} {ls : List Nat} {Mo z T s : X} {fi : Nat} (hty : sigTy ty = some (ps, res))
    (hs : strip ps.length body = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s]))
    {c : Nat} {rest : List Sh} (hps : ps = mv c (.nt :: rest)) (hc : c + fi = rest.length) :
    (⟨(trName n).str "zero", rest.map trS, AddOne.L1, trS res,
        Engine.apps (.const (trName n) []) (mv c (.lit (.natVal 0) :: bvarsE rest.length)),
        substB (ctrSub fi rest.length (.lit (.natVal 0))) (N (trName n) (loopZPos ls Mo fi) ps.reverse z)⟩ : Thm) ∈
        defEqs sig k (n, ty, body) ∧
    (⟨(trName n).str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
        Engine.apps (.const (trName n) []) (mv c (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length)),
        substB (loopSub fi rest.length) (N (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s)⟩ : Thm) ∈
        defEqs sig k (n, ty, body) ∧
    (∀ t ∈ auxEqs sig k (trName n) (loopZPos ls Mo fi) ps.reverse z, t ∈ defEqs sig k (n, ty, body)) ∧
    (∀ t ∈ auxEqs sig k (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s, t ∈ defEqs sig k (n, ty, body)) := by
  have hget : ps.reverse[fi]? = some .nt := by rw [hps]; exact Gen.mv_rev_get hc
  have hpl : Gen.placeOf ps fi = c := by rw [hps]; exact Gen.placeOf_mv hc
  have her : ps.eraseIdx c = rest := by rw [hps]; exact Gen.mv_eraseIdx (by omega)
  simp only [defEqs, hty, hs, loopZPos, loopSPos]
  simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil, hget, hpl, her, ite_true]
  refine ⟨by simp, by simp, fun t ht => by simp [ht], fun t ht => by simp [ht]⟩

/-- two values of the counter that denote alike can be exchanged -/
theorem den_substB_ctr {M : Model V env} {φ ρ} {x a b : Expr} {L : List Expr} {f : Nat} (hf : f ≤ L.length)
    (hab : ∀ X, Denotes M.cval env φ ρ a X → Denotes M.cval env φ ρ b X) {k : Nat} {e : Expr} {X : V}
    (hs : sc k e = true) (hk : k ≤ L.length + 2) (d : Denotes M.cval env φ ρ (substB (x :: mv f (a :: L)) e) X) :
    Denotes M.cval env φ ρ (substB (x :: mv f (b :: L)) e) X := by
  refine den_substB_congr (by simp [mv_length]) ?_ hs (by simp [mv_length]; omega) d
  intro j y w hy hw Z hZ
  have same : ∀ {o : Option Expr}, o = some y → o = some w → Denotes M.cval env φ ρ w Z := fun h1 h2 => by
    rw [h1] at h2; cases h2; exact hZ
  cases j with
  | zero => exact same hy hw
  | succ j =>
    simp only [List.getElem?_cons_succ] at hy hw
    rcases Nat.lt_trichotomy j f with h | h | h
    · rw [Gen.mv_get_lt hf h] at hy hw; exact same hy hw
    · subst h; rw [Gen.mv_get hf] at hy hw; cases hy; cases hw; exact hab Z hZ
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Gen.mv_get_gt hf (by omega)] at hy hw; exact same hy hw

theorem DenL.app {M : Model V env} {φ ρ} : ∀ {as bs : List Expr} {xs ys : List V}, DenL M φ ρ as xs → DenL M φ ρ bs ys →
    DenL M φ ρ (as ++ bs) (xs ++ ys)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons d r, h => .cons d (DenL.app r h)
/-- an argument list with the counter at place `c`: exchange the counter's term -/
theorem DenL.ctr {M : Model V env} {φ ρ} {c : Nat} {a b : Expr} {L : List Expr} {zs : List V}
    (hab : ∀ X, Denotes M.cval env φ ρ a X → Denotes M.cval env φ ρ b X) (h : DenL M φ ρ (mv c (a :: L)) zs) :
    DenL M φ ρ (mv c (b :: L)) zs := by
  simp only [mv] at h ⊢
  obtain ⟨xs, ys, rfl, h1, h2⟩ := DenL.split h
  cases h2 with
  | cons d r => exact DenL.app h1 (.cons (hab _ d) r)

@[simp] theorem substB_const {as : List Expr} {n : Name} {us : List Level} : substB as (.const n us) = .const n us := rfl

/-- introduce `R` at any spine whose head is not `Nat.casesOn` -/
theorem R_spine_intro {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
    {o : List (String × X × X)} {kf : Nat} {thms : List Thm} {vs : List ExprSpec.V} {n : String} {ls : List Nat}
    {as : List X} {r : ExprSpec.V} (hn : n ≠ "Nat.casesOn")
    (h : (∀ v ∈ vs, flatSh (valSh v) = true) → ∀ sh, noNC (ExprSpec.apps (.c n ls) as) = true →
      xsh (sigOf o) kf (vs.map valSh) (ExprSpec.apps (.c n ls) as) = some sh → ∀ (d : Name) (i : Nat),
      (∀ t ∈ auxEqs (sigOf o) kf d i (vs.map valSh) (ExprSpec.apps (.c n ls) as), t ∈ thms) →
      Same M φ encB (substB (vs.map (encV encB)) (N d i (vs.map valSh) (ExprSpec.apps (.c n ls) as))) r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n ls) as) r := by
  unfold GenR.R
  split
  · rename_i ls' Mo fi z T s heq
    have := congrArg (fun e => (ExprSpec.spine e).1) heq
    simp [Bridge.Real.NanoTiny.spine_c, ExprSpec.spine] at this
    exact absurd this.1 hn
  · exact h

theorem trName_ofNat : trName "OfNat.ofNat" = nm2 "OfNat" "ofNat" := by decide +kernel
theorem trName_u64 : trName "UInt64" = nm "UInt64" := by decide +kernel
theorem trName_nat : trName "Nat" = nm "Nat" := by decide +kernel
theorem trName_u64inst : trName "UInt64.instOfNat" = nm2 "UInt64" "instOfNat" := by decide +kernel
theorem trName_natinst : trName "instOfNatNat" = nm "instOfNatNat" := by decide +kernel
theorem trName_nil : trName "List.nil" = nm2 "List" "nil" := by decide +kernel
theorem trName_u8 : trName "UInt8" = nm "UInt8" := by decide +kernel
theorem N_nil {d : Name} {i : Nat} {Γ : List Sh} : N d i Γ (.app (.c "List.nil" [0]) (.c "UInt8" [])) = NanoDen.nilC := by
  rw [N_app (n := "List.nil") (ls := [0]) (by decide) rfl]
  simp [N, trName_nil, trName_u8, trLevel, NanoDen.nilC, NanoDen.u8C, NanoDen.nm, NanoDen.nm2]

section
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}

/-- encodings denote (from their typing; buffers by the prelude's choice) -/
def EncDen (M : Model V env) (φ : LevelParam → Nat) (encB : List UInt64 → Expr) : Prop :=
  ∀ (v : ExprSpec.V), flatSh (valSh v) = true → ∀ (ρ : BVarIdx → V), ∃ X, Denotes M.cval env φ ρ (encV encB v) X

theorem case_bv (henc : EncDen M φ encB) {vs : List ExprSpec.V} {i : Nat} {v : ExprSpec.V}
    (hi : vs[i]? = some v) : GenR.R M φ encB o kf thms vs (.bv i) v := by
  intro hfl sh _ _ _ _ _ ρ
  have : (vs.map (encV encB)).getD i (.bvar 0) = encV encB v := by
    simp [List.getD_eq_getElem?_getD, hi]
  simp only [N, substB, this]
  obtain ⟨X, hX⟩ := henc v (hfl v (List.mem_of_getElem? hi)) ρ
  exact ⟨X, hX, hX⟩

theorem natCases_none (hres : sigOf o "Nat.casesOn" = none) {Γ : List Sh} {ls : List Nat} {Mo d z T s : X} {sh : Sh}
    (hd : ∀ i, d ≠ .bv i) : xsh (sigOf o) kf Γ (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) ≠ some sh := by
  intro hx
  cases kf with
  | zero => simp [xsh] at hx
  | succ k => rw [xsh_apps] at hx; obtain ⟨i, hi⟩ := natCases_bv hres hx; exact hd i hi

theorem case_nil (henc : EncDen M φ encB) {vs : List ExprSpec.V} {ls : List Nat} {T : X} :
    GenR.R M φ encB o kf thms vs (.app (.c "List.nil" ls) T) (.l []) := by
  intro _ sh _ hx d i _ ρ
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    simp [xsh, xshApp, ExprSpec.spine] at hx
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hx
    rw [N_nil]
    obtain ⟨X, hX⟩ := henc (.l []) rfl ρ
    have e : substB (vs.map (encV encB)) NanoDen.nilC = encV encB (.l []) := by
      simp [substB, NanoDen.nilC, NanoDen.u8C, encV, encL]
    rw [e]; exact ⟨X, hX, hX⟩

theorem case_natZ (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n 0)) (hz : GenR.R M φ encB o kf thms vs z r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inl ⟨NanoF.ev_bv hd, hz⟩
  | _ => intro _ sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h

theorem case_natS (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {k : Nat} {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n (k + 1))) (hs : GenR.R M φ encB o kf thms (.n k :: vs) s r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inr ⟨k, NanoF.ev_bv hd, hs⟩
  | _ => intro _ sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h
end

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hty : ∀ v, flatSh (valSh v) = true → HasTy tab eqs [] (encV encB v) (trS (valSh v)))
  (hps : ProgSh (progOf o) (sigOf o)) (hsf : SigFlat (sigOf o))
include acc hP hnat htab heqs hthms hty hps hsf

/-- **the `let` case**: the aux equation at the env's and the value's encodings, then the body -/
theorem case_lt {vs : List ExprSpec.V} {nd : Bool} {t v b : X} {a r : ExprSpec.V}
    (hev : Ev (progOf o) vs v a) (hv : GenR.R M φ encB o kf thms vs v a)
    (hb : GenR.R M φ encB o kf thms (a :: vs) b r) : GenR.R M φ encB o kf thms vs (.lt nd t v b) r := by
  intro hfl sh hnc hx d i haux ρ
  simp only [noNC, Bool.and_eq_true] at hnc
  obtain ⟨⟨-, hvn⟩, hbn⟩ := hnc
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    simp only [xsh] at hx
    split at hx
    · rename_i sv hsv
      split at hx
      · rename_i htsv
        have hva := ev_sh hps hev k sv hsv
        have hsv' := xsh_mono hsv
        have hx' := xsh_mono hx
        have hfa : flatSh (valSh a) = true := hva ▸ xsh_flat hsf (flat_map hfl) hvn hsv
        have hfl' : ∀ v ∈ a :: vs, flatSh (valSh v) = true := List.forall_mem_cons.2 ⟨hfa, hfl⟩
        simp only [auxEqs, hsv', hx'] at haux
        -- the value and the body
        obtain ⟨Xa, dv, da⟩ := R_main hvn hv hfl sv hsv' d (i + 1 + size t) (fun t' ht => haux t' (List.mem_append_left _ ht)) ρ
        have hbm := R_main hbn hb hfl' sh (by rw [List.map_cons, hva]; exact hx') d (i + 1 + size t + size v)
          (by rw [List.map_cons, hva]; intro t' ht; exact haux t' (List.mem_append_right _ (List.mem_cons_of_mem _ ht)))
        simp only [List.map_cons, hva] at hbm
        obtain ⟨Y, dY1, dY2⟩ := hbm ρ
        -- the aux equation's instance
        let t0 := auxThm (kname d i) (sv :: vs.map valSh) sh (N d (i + 1 + size t + size v) (sv :: vs.map valSh) b)
        have hmem : t0 ∈ thms := haux t0 (List.mem_append_right _ List.mem_cons_self)
        have hTs : t0.Ts = ((a :: vs).reverse).map (fun v => trS (valSh v)) := by
          simp [t0, auxThm, hva, List.map_reverse]
        have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := t0)
          (as := ((a :: vs).reverse).map (encV encB)) hmem (hTs ▸ argsC_enc hty _ (fun v hv => hfl' v (List.mem_reverse.1 hv)))
        have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
        obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
        have hrev : (((a :: vs).reverse).map (encV encB)).reverse = encV encB a :: vs.map (encV encB) := by
          simp [List.map_reverse]
        rw [hrev] at d1 d2
        obtain rfl := Denotes_functional d2 dY1
        refine ⟨X, ?_, dY2⟩
        -- the let term is the aux call with the value in place of its encoding
        have e1 : substB (encV encB a :: vs.map (encV encB)) t0.lhs =
            Engine.apps (.const (kname d i) [])
              ((vs.map (encV encB)).reverse ++ [encV encB a]) := by
          simp only [t0, auxThm, substB_apps]
          rw [show (sv :: List.map valSh vs).length = (encV encB a :: vs.map (encV encB)).length by simp,
            bvarsE_subst]
          simp [substB]
        rw [e1] at d1
        have e2 : substB (vs.map (encV encB)) (N d i (vs.map valSh) (.lt nd t v b)) =
            Engine.apps (.const (kname d i) [])
              ((vs.map (encV encB)).reverse ++ [substB (vs.map (encV encB)) (N d (i + 1 + size t) (vs.map valSh) v)]) := by
          simp only [N, substB_apps, List.map_append, List.map_cons, List.map_nil]
          rw [show (List.map valSh vs).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
          simp [substB]
        rw [e2]
        exact den_apps_last d1 da dv
      · cases hx
    · cases hx
/-- **a call of a plain def**: the args' values, the stored `n.eq` at their encodings, then the body -/
theorem call_plain (hprog : ProgOk o kf thms) {vs : List ExprSpec.V} {n : String} {as : List X}
    {vs' : List ExprSpec.V} {body b : X} {r : ExprSpec.V}
    (ha : EvL (progOf o) vs as vs') (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs')
    (hl : (progOf o).lookup n = some body) (hs : strip vs'.length body = some b)
    (hb : GenR.R M φ encB o kf thms vs'.reverse b r)
    {ty : X} {ps : List Sh} {res : Sh} (hlo : o.lookup n = some (ty, body)) (hty' : sigTy ty = some (ps, res))
    {b0 : X} (hs0 : strip ps.length body = some b0)
    (hplain : noNC b0 = true ∧ xsh (sigOf o) kf ps.reverse b0 = some res) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n []) as) r := by
  have hn := not_res hps hl
  have hpc : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := ⟨fun h => hn (by simp [resNames, h]), fun h => hn (by simp [resNames, h])⟩
  have hnc0 : n ≠ "Nat.casesOn" := fun h => hn (by simp [resNames, h])
  refine R_call_intro hnc0 (fun hfl sh hnc hx dd ii haux ρ => ?_)
  rw [noNC_apps] at hnc
  simp only [noNC, Bool.and_eq_true] at hnc
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps', hm, hsig | ⟨hsig0, -⟩⟩ := xshApp_call hn hx
    · have hsigo : sigOf o n = some (ps, res) := by simp [sigOf, hlo, hty']
      rw [hsigo] at hsig; simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      have hvs : vs'.map valSh = ps := evL_sh hps ha k ps hm
      have hlen : vs'.length = ps.length := by rw [← hvs]; simp
      have hfv : ∀ v ∈ vs', flatSh (valSh v) = true := flat_of_sh hvs (hsf n ps res hsigo).1
      have hbb : b = b0 := by rw [hlen] at hs; rw [hs] at hs0; cases hs0; rfl
      subst hbb
      -- the args
      have hauxa : ∀ q ∈ spArgs ii (.c n []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq hpc as (.c n []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c n [])) hpw hnc.2 hm hauxa
      -- the stored equation
      obtain ⟨hmem, hauxb⟩ := defEqs_plain (sig := sigOf o) (k := k + 1) (n := n) hty' (hlen ▸ hs) hplain.1
      have hin := hprog.defsIn _ (lookup_mem hlo)
      have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (as := vs'.map (encV encB))
        (hin _ hmem) (by rw [← hvs, List.map_map]; exact argsC_enc hty vs' hfv)
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
      -- the body
      have hbm := R_main hplain.1 hb (fun v hv => hfv v (List.mem_reverse.1 hv)) res (by rw [List.map_reverse, hvs]; exact hplain.2) (trName n) 0
        (by rw [List.map_reverse, hvs]; intro t ht; exact hin t (hauxb t ht))
      simp only [List.map_reverse, hvs] at hbm
      obtain ⟨Y, dY1, dY2⟩ := hbm ρ
      simp only at d2
      obtain rfl := Denotes_functional d2 dY1
      refine ⟨X, ?_, dY2⟩
      -- the call term
      simp only at d1
      rw [substB_apps, show ps.length = ((vs'.map (encV encB)).reverse).length by simp [hlen], bvarsE_subst,
        List.reverse_reverse] at d1
      rw [N_call hpc, substB_apps, List.map_map]
      obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
      obtain rfl := DenL.functional' dys denc
      exact den_apps dF dterm
    · have hsigo : sigOf o n = some (ps, res) := by simp [sigOf, hlo, hty']
      rw [hsigo] at hsig0; cases hsig0

/-- **a call of a fuel loop**: `n.zero` at fuel `0`, `n.succ` at fuel `k+1` (`lit (k+1)` ≡ `succ (lit k)`) -/
theorem call_loop (hprog : ProgOk o kf thms) {vs : List ExprSpec.V} {n : String} {as : List X}
    {vs' : List ExprSpec.V} {body b : X} {r : ExprSpec.V}
    (ha : EvL (progOf o) vs as vs') (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs')
    (hl : (progOf o).lookup n = some body) (hs : strip vs'.length body = some b)
    (hb : GenR.R M φ encB o kf thms vs'.reverse b r)
    {ty : X} {ps : List Sh} {res : Sh} (hlo : o.lookup n = some (ty, body)) (hty' : sigTy ty = some (ps, res))
    {b0 : X} (hs0 : strip ps.length body = some b0) {ls : List Nat} {Mo z T s' : X} {fi : Nat}
    (hbeq : b0 = ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s'])
    (hhd : ps.reverse[fi]? = some .nt) (hzn : noNC z = true) (hsn : noNC s' = true)
    (hzx : xsh (sigOf o) kf ps.reverse z = some res) (hsx : xsh (sigOf o) kf (.nt :: ps.reverse) s' = some res)
    (hzs : sc ps.length (N (trName n) (loopZPos ls Mo fi) ps.reverse z) = true)
    (hss : sc (ps.length + 1) (N (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s') = true) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n []) as) r := by
  have hn := not_res hps hl
  have hpc : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := ⟨fun h => hn (by simp [resNames, h]), fun h => hn (by simp [resNames, h])⟩
  have hnc0 : n ≠ "Nat.casesOn" := fun h => hn (by simp [resNames, h])
  refine R_call_intro hnc0 (fun hfl sh hnc hx dd ii haux ρ => ?_)
  rw [noNC_apps] at hnc
  simp only [noNC, Bool.and_eq_true] at hnc
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps', hm, hsig | ⟨hsig0, -⟩⟩ := xshApp_call hn hx
    · have hsigo : sigOf o n = some (ps, res) := by simp [sigOf, hlo, hty']
      rw [hsigo] at hsig; simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      have hvs : vs'.map valSh = ps := evL_sh hps ha k ps hm
      have hlen : vs'.length = ps.length := by rw [← hvs]; simp
      have hfv : ∀ v ∈ vs', flatSh (valSh v) = true := flat_of_sh hvs (hsf n ps res hsigo).1
      have hauxa : ∀ q ∈ spArgs ii (.c n []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq t ht
        apply haux t
        rw [auxEqs_spine_eq hpc as (.c n []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c n [])) hpw hnc.2 hm hauxa
      have hbb : b = b0 := by rw [hlen] at hs; rw [hs] at hs0; cases hs0; rfl
      subst hbb
      subst hbeq
      -- the counter is at place `c` of the parameters and of the arguments
      obtain ⟨hps, hc⟩ := Gen.at_place hhd
      generalize Gen.placeOf ps fi = c at hps hc
      generalize ps.eraseIdx c = rest at hps hc
      obtain ⟨hz0, hs0', hauxz, hauxs⟩ :=
        defEqs_loop (sig := sigOf o) (k := k + 1) (n := n) hty' hs0 hps hc
      have hin := hprog.defsIn _ (lookup_mem hlo)
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨v0, rest', rfl, hr⟩ : ∃ v0 rest', vs' = mv c (v0 :: rest') ∧ rest'.map valSh = rest := by
        have hlc : c < vs'.length := by rw [hlen, hps, mv_length]; simp; omega
        have h1 := mv_fr c vs'
        cases hf : fr c vs' with
        | nil => rw [hf] at h1; rw [← h1] at hlc; simp [mv] at hlc
        | cons v0 rest' =>
          rw [hf] at h1
          refine ⟨v0, rest', h1.symm, ?_⟩
          have h2 := congrArg (fr c) hvs
          rw [hps, fr_mv, fr_map, hf] at h2
          exact (List.cons.inj h2).2
      subst hr
      simp only [List.length_map] at hc
      have hci : c ≤ rest'.length := by omega
      have hfl' : fi ≤ rest'.length := by omega
      have hfr : ∀ v ∈ rest', flatSh (valSh v) = true := fun v hv => hfv v (mv_mem.2 (List.mem_cons_of_mem _ hv))
      have hrevget : (mv c (v0 :: rest')).reverse[fi]? = some v0 := Gen.mv_rev_get hc
      have hb' : ((mv c (v0 :: rest')).reverse[fi]? = some (.n 0) ∧ GenR.R M φ encB o (k + 1) thms (mv c (v0 :: rest')).reverse z r) ∨
          (∃ k', (mv c (v0 :: rest')).reverse[fi]? = some (.n (k' + 1)) ∧
            GenR.R M φ encB o (k + 1) thms (.n k' :: (mv c (v0 :: rest')).reverse) s' r) := hb
      rw [hrevget] at hb'
      have hA : ((rest'.map (encV encB)).reverse).length = rest'.length := by simp
      have hrevm : ∀ v, ((mv c (v :: rest')).reverse).map (encV encB) = mv fi (encV encB v :: (rest'.map (encV encB)).reverse) := fun v => by
        rw [Gen.mv_reverse hc, ← mv_map, List.map_cons, List.map_reverse]
      have hshr : ∀ v, valSh v = .nt → ((mv c (v :: rest')).reverse).map valSh = ps.reverse := fun v hv => by
        rw [List.map_reverse, ← mv_map, List.map_cons, hv, ← hps]
      rcases hb' with ⟨h0', hz⟩ | ⟨k', h0', hsR⟩
      · -- fuel 0
        simp only [Option.some.injEq] at h0'; subst h0'
        have ci := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (as := rest'.map (encV encB))
          (hin _ hz0) (by simp only [List.map_map]; exact argsC_enc hty rest' hfr)
        obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 ci
        have hbm := R_main hzn hz (fun v hv => hfv v (List.mem_reverse.1 hv)) res (by rw [hshr _ rfl]; exact hzx) (trName n) (loopZPos ls Mo fi)
          (by intro t ht; rw [hshr _ rfl] at ht; exact hin t (hauxz t ht))
        obtain ⟨Y, dY1, dY2⟩ := hbm ρ
        simp only at d2
        rw [substB_comp hzs (by simp [ctrSub, hps, mv_length])] at d2
        have hsub : (ctrSub fi (rest'.map valSh).length (.lit (.natVal 0))).map (substB (rest'.map (encV encB)).reverse) =
            ((mv c (ExprSpec.V.n 0 :: rest')).reverse).map (encV encB) := by
          rw [hrevm, ctrSub, ← mv_map, List.map_cons, List.map_map, List.length_map]
          rw [show (substB (List.map (encV encB) rest').reverse ∘ Expr.bvar) =
              (fun j => substB (rest'.map (encV encB)).reverse (.bvar j)) from rfl]
          rw [range_subst _ (by simp), List.take_of_length_le (by simp)]; rfl
        rw [hsub] at d2
        rw [hshr _ rfl] at dY1
        obtain rfl := Denotes_functional d2 dY1
        refine ⟨X, ?_, dY2⟩
        simp only at d1
        rw [substB_apps, ← mv_map, List.map_cons, List.length_map,
          show rest'.length = ((rest'.map (encV encB)).reverse).length by simp, bvarsE_subst,
          List.reverse_reverse] at d1
        rw [N_call hpc, substB_apps, List.map_map]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        have denc' : DenL M φ ρ (mv c (substB (rest'.map (encV encB)).reverse (.lit (.natVal 0)) :: rest'.map (encV encB))) xs := by
          rw [← mv_map, List.map_cons] at denc; exact denc
        obtain rfl := DenL.functional' dys denc'
        exact den_apps dF dterm
      · -- fuel k'+1
        simp only [Option.some.injEq] at h0'; subst h0'
        have ci := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := [])
          (as := (ExprSpec.V.n k' :: rest').map (encV encB))
          (hin _ hs0') (by simp only [List.map_cons, List.map_map]; exact argsC_enc hty (.n k' :: rest') (List.forall_mem_cons.2 ⟨rfl, hfr⟩))
        obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 ci
        have hshr' : (ExprSpec.V.n k' :: (mv c (ExprSpec.V.n (k' + 1) :: rest')).reverse).map valSh = .nt :: ps.reverse := by
          rw [List.map_cons, hshr _ rfl]; rfl
        have hbm := R_main hsn hsR (List.forall_mem_cons.2 ⟨rfl, fun v hv => hfv v (List.mem_reverse.1 hv)⟩) res (by rw [hshr']; exact hsx) (trName n) (loopSPos ls Mo fi z T)
          (by intro t ht; rw [hshr'] at ht; exact hin t (hauxs t ht))
        obtain ⟨Y, dY1, dY2⟩ := hbm ρ
        simp only at d2
        have hlps : ps.length = rest'.length + 1 := by rw [hps, mv_length]; simp
        rw [substB_comp hss (by simp [loopSub, ctrSub, mv_length, hlps])] at d2
        have hlast : substB ((ExprSpec.V.n k' :: rest').map (encV encB)).reverse (.bvar rest'.length) = encV encB (.n k') := by
          simp [substB, List.getD_eq_getElem?_getD]
        -- the substituted lists agree up to `succ (lit k') ≡ lit (k'+1)`
        have hL1 : (loopSub fi (rest'.map valSh).length).map
            (substB ((ExprSpec.V.n k' :: rest').map (encV encB)).reverse) =
            encV encB (.n k') :: mv fi (.app Tiny.succC (encV encB (.n k')) :: (rest'.map (encV encB)).reverse) := by
          simp only [loopSub, ctrSub, List.length_map, List.map_cons]
          rw [← mv_map, List.map_cons, List.map_map]
          rw [show (substB (encV encB (ExprSpec.V.n k') :: List.map (encV encB) rest').reverse ∘ Expr.bvar) =
              (fun j => substB (encV encB (ExprSpec.V.n k') :: List.map (encV encB) rest').reverse (.bvar j)) from rfl,
            range_subst _ (by simp)]
          have h1 : substB (encV encB (ExprSpec.V.n k') :: List.map (encV encB) rest').reverse (.bvar rest'.length) = encV encB (.n k') := hlast
          have h2 : substB (encV encB (ExprSpec.V.n k') :: List.map (encV encB) rest').reverse (.app Tiny.succC (.bvar rest'.length)) =
              .app Tiny.succC (encV encB (.n k')) := congrArg (Expr.app Tiny.succC) h1
          rw [h1, h2]; simp
        rw [hL1] at d2
        have hcg : ∀ Z, Denotes M.cval env φ ρ (.app Tiny.succC (encV encB (.n k'))) Z → Denotes M.cval env φ ρ (encV encB (.n (k' + 1))) Z :=
          fun Z h => by simpa [encV, Bridge.Real.NanoLDen.litC] using (den_litS.mpr h)
        have hcg' : ∀ Z, Denotes M.cval env φ ρ (encV encB (.n (k' + 1))) Z → Denotes M.cval env φ ρ (.app Tiny.succC (encV encB (.n k'))) Z :=
          fun Z h => by
            have h' : Denotes M.cval env φ ρ (.lit (.natVal (k' + 1))) Z := by simpa [encV, Bridge.Real.NanoLDen.litC] using h
            simpa [encV, Bridge.Real.NanoLDen.litC] using den_litS.mp h'
        have d2' := den_substB_ctr (by simp; omega) hcg hss (by simp [hlps]) d2
        rw [← hrevm, ← List.map_cons] at d2'
        rw [hshr'] at dY1
        obtain rfl := Denotes_functional d2' dY1
        refine ⟨X, ?_, dY2⟩
        simp only at d1
        rw [substB_apps, ← mv_map] at d1
        simp only [List.map_cons] at d1
        have hrest : (bvarsE (rest'.map valSh).length).map
            (substB (encV encB (.n k') :: rest'.map (encV encB)).reverse) = rest'.map (encV encB) := by
          simp only [List.length_map]
          rw [bvarsE_take _ (by simp)]
          simp
        rw [hrest] at d1
        rw [N_call hpc, substB_apps, List.map_map]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        rw [← mv_map, List.map_cons] at denc
        have hS : substB (encV encB (.n k') :: rest'.map (encV encB)).reverse (.app Tiny.succC (.bvar (rest'.map valSh).length)) =
            .app Tiny.succC (encV encB (.n k')) := by rw [List.length_map]; exact congrArg (Expr.app Tiny.succC) hlast
        rw [hS] at dys
        obtain rfl := DenL.functional' dys (DenL.ctr hcg' denc)
        exact den_apps dF dterm
    · have hsigo : sigOf o n = some (ps, res) := by simp [sigOf, hlo, hty']
      rw [hsigo] at hsig0; cases hsig0

/-- **the `call` field** -/
theorem case_call (hprog : ProgOk o kf thms) {vs : List ExprSpec.V} {n : String} {as : List X}
    {vs' : List ExprSpec.V} {body b : X} {r : ExprSpec.V}
    (ha : EvL (progOf o) vs as vs') (hpw : Pw (GenR.R M φ encB o kf thms vs) as vs')
    (hl : (progOf o).lookup n = some body) (hs : strip vs'.length body = some b)
    (hb : GenR.R M φ encB o kf thms vs'.reverse b r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n []) as) r := by
  obtain ⟨ty, hlo⟩ := lookup_progOf hl
  obtain ⟨ps, res, b0, hty', hs0, hbody⟩ := hprog.bodies n ty body hlo
  rcases hbody with hpl | ⟨ls, Mo, fi, z, T, s', hbeq, hhd, hzn, hsn, hzx, hsx, hzs, hss⟩
  · exact call_plain acc hP hnat htab heqs hthms hty hps hsf hprog ha hpw hl hs hb hlo hty' hs0 hpl
  · exact call_loop acc hP hnat htab heqs hthms hty hps hsf hprog ha hpw hl hs hb hlo hty' hs0 hbeq hhd hzn hsn
      hzx hsx hzs hss

omit hty hps hsf in
theorem case_litU (hlit : Bridge.Real.NanoLDen.lit64 ∈ thms) {vs : List ExprSpec.V} {ls : List Nat} {k : Nat} {i : X} :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (.w (UInt64.ofNat k)) := by
  refine R_spine_intro (by decide) (fun _ sh _ hx dd ii _ ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ kk =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c] at hx
    obtain ⟨⟨rfl, rfl, hk⟩, -⟩ := hx
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat k, .app (.c "UInt64.instOfNat" []) (.nat k)])) =
          Bridge.Real.NanoRDen.litUC k := by
        rw [N_spine (n := "OfNat.ofNat") (by decide) _ _ rfl]
        simp [N, spArgs, size, trName_ofNat, trName_u64, trName_u64inst, trLevel, substB, Engine.apps,
          Bridge.Real.NanoRDen.litUC, NanoDen.ofNatC, NanoDen.u64C, NanoDen.nm, NanoDen.nm2]
      rw [hN]
      have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := Bridge.Real.NanoLDen.lit64)
        (as := [.lit (.natVal k)]) hlit (.cons .lit .nil)
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
      refine ⟨X, by simpa [Bridge.Real.NanoLDen.lit64, substB, Engine.apps, Bridge.Real.NanoRDen.litUC,
        NanoDen.ofNatC, NanoDen.u64C] using d1, ?_⟩
      have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
      have e : encV encB (.w (UInt64.ofNat k)) = substB [.lit (.natVal k)] Bridge.Real.NanoLDen.lit64.rhs := by
        simp [encV, hk', Bridge.Real.NanoLDen.lit64, substB, Bridge.Real.NanoLDen.litC, Bridge.Real.NanoLDen.u64ofC]
      rw [e]; exact d2

omit hty hps hsf in
theorem case_litN (hlit : NanoDen.brLitN ∈ thms) {vs : List ExprSpec.V} {ls : List Nat} {k : Nat} {i : X} :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i]) (.n k) := by
  refine R_spine_intro (by decide) (fun _ sh _ hx dd ii _ ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ kk =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c] at hx
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hx
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "Nat" [], .nat k, .app (.c "instOfNatNat" []) (.nat k)])) =
          NanoDen.ofNatNatC (.lit (.natVal k)) := by
        rw [N_spine (n := "OfNat.ofNat") (by decide) _ _ rfl]
        simp [N, spArgs, size, trName_ofNat, trName_nat, trName_natinst, trLevel, substB, Engine.apps,
          NanoDen.ofNatNatC, NanoDen.ofNatC, Tiny.natC, NanoDen.nm, NanoDen.nm2, natName]
      rw [hN]
      have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := NanoDen.brLitN)
        (as := [.lit (.natVal k)]) hlit (.cons .lit .nil)
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
      exact ⟨X, by simpa [NanoDen.brLitN, substB, Engine.apps, NanoDen.ofNatNatC, NanoDen.ofNatC, Tiny.natC] using d1,
        by simpa [encV, NanoDen.brLitN, substB, Bridge.Real.NanoLDen.litC] using d2⟩

end sem

end Bridge.GenCases
