/- Bridge.Close.Prefix (PROGCK-ALT-B): the fold's prefix tables from the FULL table.

`allSuf` asks `kindB` of each record at `tabB tabF suffix` (the full table without the names not yet added).
`infer` reads the table only at the head constant of each spine, so a term that mentions no name of a set `L`
infers the same type at `tabF` and at `tabOff tabF L` (`infer_ag`). Hence a record checked at the FULL table
(where the generic typing lemmas `inferN` live) is checked at its prefix table as soon as it mentions no name
of its own suffix (`auxStepB_off`, `csB_off`): the one structural invariant is DEPS-FIRST ORDER. -/
import Bridge.Close.Lists

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem avoidC_spine : ∀ {e : Expr}, avoidC L e = true → avoidC L (spine e).1 = true ∧ ∀ a ∈ (spine e).2, avoidC L a = true := by
  intro e h
  rw [spine_apps e] at h
  exact avoidC_apps h

mutual
theorem infer_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} :
    ∀ (k : Nat) (e : Expr), avoidC L e = true → infer tab' eqs Γ k e = infer tab eqs Γ k e
  | 0, _, _ => by simp [infer]
  | k + 1, e, ha => by
    unfold infer
    split
    · rfl
    · rfl
    · rfl
    · obtain ⟨hh, has⟩ := avoidC_spine ha
      split
      · rename_i n us as hsp
        rw [hsp] at hh has
        simp only [avoidC, Bool.not_eq_true'] at hh
        rw [hag n hh]
        split
        · rename_i hd _
          rw [chkArgs_ag hag k _ _ _ as [] has]
        · rfl
      · rfl
theorem chkArgs_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr), (∀ a ∈ as, avoidC L a = true) →
      chkArgs tab' eqs Γ k ps us Ts as done = chkArgs tab eqs Γ k ps us Ts as done
  | 0, _, _, _, _, _, _ => by simp [chkArgs]
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs]
    rw [infer_ag hag k a (h a List.mem_cons_self),
      chkArgs_ag hag k ps us Ts as (a :: done) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
  | _ + 1, _, _, [], _ :: _, _, _ | _ + 1, _, _, _ :: _, [], _, _ => by simp [chkArgs]
end

theorem tyOk_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {k : Nat} {e S : Expr}
    (ha : avoidC L e = true) : tyOk tab' eqs Γ k e S = tyOk tab eqs Γ k e S := by
  unfold tyOk; rw [infer_ag hag k e ha]

theorem sortTyB_ag (hag : ∀ n, L n = false → tab' n = tab n) {k : Nat} {T : Expr}
    (ha : avoidC L T = true) : sortTyB tab' eqs k T = sortTyB tab eqs k T := by
  unfold sortTyB; rw [infer_ag hag k T ha]

end

/-! ## the aux kind -/

/-- the terms of an aux record -/
def Thm.cts (t : Thm) : List Expr := t.S :: t.rhs :: t.Ts

theorem auxStepB_ag {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}
    (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {t : Thm} {k : Name}
    (ha : ∀ e ∈ t.cts, avoidC L e = true) (hE : L eqName = false) :
    auxStepB tab' eqs K t k = auxStepB tab eqs K t k := by
  have hS := ha _ List.mem_cons_self
  have hr := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hT : ∀ T ∈ t.Ts, avoidC L T = true := fun T hT => ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hT))
  have hall : (t.Ts.all fun T => EngineLam.wfk 0 T && sortTyB tab' eqs K T) =
      (t.Ts.all fun T => EngineLam.wfk 0 T && sortTyB tab eqs K T) :=
    List.all_congr rfl fun T hT' => by rw [sortTyB_ag hag (hT T hT')]
  unfold auxStepB
  rw [tyOk_ag hag hS, tyOk_ag hag hr, hag _ hE, hall]

/-! ## the cases kind -/

/-- the terms of a cases record -/
def csCts (envTs : List Expr) (A B S rhs a0 b0 : Expr) : List Expr := A :: B :: a0 :: b0 :: S :: rhs :: envTs

theorem csB_ag {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}
    (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {envTs : List Expr} {A B S rhs a0 b0 : Expr} {k n : Name}
    (ha : ∀ e ∈ csCts envTs A B S rhs a0 b0, avoidC L e = true)
    (hP : L (nm "Prod") = false) (hM : L (nm2 "Prod" "mk") = false) :
    csB tab' eqs K envTs A B S rhs a0 b0 k n = csB tab eqs K envTs A B S rhs a0 b0 k n := by
  simp only [csCts, List.mem_cons, forall_eq_or_imp] at ha
  obtain ⟨hA, hB, ha0, hb0, hS, hr, hT⟩ := ha
  have hall : (envTs ++ [A, B]).all (sortTyB tab' eqs K) = (envTs ++ [A, B]).all (sortTyB tab eqs K) :=
    List.all_congr rfl fun T hT' => by
      rcases List.mem_append.mp hT' with h | h
      · rw [sortTyB_ag hag (hT T h)]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rw [sortTyB_ag hag hA]
        · rw [sortTyB_ag hag hB]
  unfold csB
  rw [hag _ hP, hag _ hM, hall, tyOk_ag hag hA, tyOk_ag hag hB, tyOk_ag hag ha0, tyOk_ag hag hb0, tyOk_ag hag hS,
    tyOk_ag hag hS, tyOk_ag hag hr]

/-! ## the per-node check `nok` -/

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- the terms `nok` infers (same recursion as `nok`) -/
def nokTs (sig : String → Option (List Sh × Sh)) (kf : Nat) : List Sh → X → List Expr
  | _, .bv _ | _, .c _ _ | _, .nat _ | _, .lam _ _ | _, .pi _ _ => []
  | Γ, .lt _ _ v b => match xsh sig kf Γ v with
    | some sv => match xsh sig kf (sv :: Γ) b with
      | some _ => N Γ v :: N (sv :: Γ) b :: (nokTs sig kf Γ v ++ nokTs sig kf (sv :: Γ) b)
      | none => []
    | none => []
  | Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) v) (.lam _ (.lam _ body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => N Γ v :: N (r :: l :: Γ) body :: trS sb ::
          (nokTs sig kf Γ v ++ nokTs sig kf (r :: l :: Γ) body)
      | none => []
    | _ => []
  | Γ, .app (.app (.app (.app (.app (.c "ite" _) _) c) d) t) f =>
    N Γ c :: N Γ d :: (nokTs sig kf Γ c ++ nokTs sig kf Γ d ++ nokTs sig kf Γ t ++ nokTs sig kf Γ f)
  | Γ, .app f a => nokTs sig kf Γ f ++ nokTs sig kf Γ a

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem deqOk_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {K : Nat} {nc nd : Expr}
    (hc : avoidC L nc = true) : deqOk tab' eqs Γ K nc nd = deqOk tab eqs Γ K nc nd := by
  unfold deqOk
  split
  · rename_i T na nb _ _ _ _ _ _
    simp only [avoidC, Bool.and_eq_true] at hc
    rw [tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.1.2, tyOk_ag hag hc.1.2.1.2]
  · rfl

theorem decOk_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {K : Nat} {nc nd : Expr}
    (hc : avoidC L nc = true) : decOk tab' eqs Γ K nc nd = decOk tab eqs Γ K nc nd := by
  unfold decOk; rw [deqOk_ag hag hc]

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
theorem nok_ag (hag : ∀ n, L n = false → tab' n = tab n) (sig : String → Option (List Sh × Sh)) (kf K : Nat) :
    ∀ (Γ : List Sh) (x : X), (∀ e ∈ nokTs sig kf Γ x, avoidC L e = true) →
      nok sig kf K tab' eqs Γ x = nok sig kf K tab eqs Γ x
  | _, .bv _, _ | _, .c _ _, _ | _, .nat _, _ | _, .lam _ _, _ | _, .pi _ _, _ => by simp [nok]
  | Γ, .lt bb t v b, ha => by
    simp only [nok, nokTs] at ha ⊢
    split
    · rename_i sv hsv
      rw [hsv] at ha
      split
      · rename_i sb hsb
        rw [hsb] at ha
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
        obtain ⟨h1, h2, h3⟩ := ha
        rw [nok_ag hag sig kf K Γ v (fun e he => h3 e (.inl he)),
          nok_ag hag sig kf K (sv :: Γ) b (fun e he => h3 e (.inr he)), tyOk_ag hag h1, tyOk_ag hag h2]
      · rfl
    · rfl
  | Γ, .app f a, ha => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [nok.eq_9 _ _ _ _ _ _ _ _ hc hi, nok.eq_9 _ _ _ _ _ _ _ _ hc hi]
        rw [nokTs.eq_9 _ _ _ _ _ hc hi] at ha
        simp only [List.mem_append] at ha
        rw [nok_ag hag sig kf K Γ f (fun e he => ha e (.inl he)), nok_ag hag sig kf K Γ a (fun e he => ha e (.inr he))]
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, d, t, hf, -⟩ := hi; subst hf
        rw [nok.eq_8, nok.eq_8]
        rw [nokTs.eq_8] at ha
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
        obtain ⟨h1, -, h3⟩ := ha
        rw [decOk_ag hag h1, nok_ag hag sig kf K Γ c (fun e he => h3 e (.inl (.inl (.inl he)))),
          nok_ag hag sig kf K Γ d (fun e he => h3 e (.inl (.inl (.inr he)))),
          nok_ag hag sig kf K Γ t (fun e he => h3 e (.inl (.inr he))),
          nok_ag hag sig kf K Γ a (fun e he => h3 e (.inr he))]
    · simp only [Classical.not_forall, Classical.not_imp] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [nok.eq_7, nok.eq_7]
      rw [nokTs.eq_7] at ha
      split
      · rename_i l r hlr
        rw [hlr] at ha
        split
        · rename_i sb hsb
          rw [hsb] at ha
          simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
          obtain ⟨h1, h2, h3, h4⟩ := ha
          rw [nok_ag hag sig kf K Γ v (fun e he => h4 e (.inl he)),
            nok_ag hag sig kf K (r :: l :: Γ) b (fun e he => h4 e (.inr he)), tyOk_ag hag h1, tyOk_ag hag h2,
            tyOk_ag hag h3]
        · rfl
      · rfl
end

/-! ## the def kind, the `ite` kind, and every kind -/

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

/-- the fixed `==` terms avoid `L` -/
def DeqAv (L : Name → Bool) : Prop := ∀ t ∈ deqThms, avoidC L t.S = true ∧ avoidC L t.lhs = true ∧ avoidC L t.rhs = true

theorem deqB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} (hd : DeqAv L) :
    deqB tab' eqs K = deqB tab eqs K := by
  unfold deqB
  exact List.all_congr rfl fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hd t ht
    rw [tyOk_ag hag h1, tyOk_ag hag h2, tyOk_ag hag h3]

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- what `pdB` reads of the table avoids `L` -/
structure PdAv (L : Name → Bool) (sig : String → Option (List Sh × Sh)) (kf : Nat) (ps : List Sh) (res : Sh) (b : X) :
    Prop where
  prod : L (nm "Prod") = false
  deq : DeqAv L
  nok : ∀ e ∈ nokTs sig kf ps.reverse b, avoidC L e = true
  aux : ∀ p ∈ auxRecs sig kf ps.reverse b, L p.1 = false
  body : avoidC L (N ps.reverse b) = true
  ps : ∀ s ∈ ps, avoidC L (trS s) = true
  res : avoidC L (trS res) = true

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
theorem pdB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} {ps : List Sh} {res : Sh} {b : X} {n en : Name} (ha : PdAv L sig kf ps res b) :
    pdB tab' eqs K sig kf L0 ps res b n en = pdB tab eqs K sig kf L0 ps res b n en := by
  have hA : (auxRecs sig kf ps.reverse b).all (fun p => p.1 != n &&
      (match tab' p.1 with | some h => h.ps.isEmpty | none => false) && L0.any (fun g => (defsOf g).contains p)) =
      (auxRecs sig kf ps.reverse b).all (fun p => p.1 != n &&
      (match tab p.1 with | some h => h.ps.isEmpty | none => false) && L0.any (fun g => (defsOf g).contains p)) :=
    List.all_congr rfl fun p hp => by rw [hag _ (ha.aux p hp)]
  have hP : ps.all (fun s => tyOk tab' eqs [] K (trS s) (.sort L1)) = ps.all (fun s => tyOk tab eqs [] K (trS s) (.sort L1)) :=
    List.all_congr rfl fun s hs => by rw [tyOk_ag hag (ha.ps s hs)]
  unfold pdB
  rw [hag _ ha.prod, deqB_ag hag ha.deq, nok_ag hag sig kf K _ _ ha.nok, hA, tyOk_ag hag ha.body, hP, tyOk_ag hag ha.res]

theorem itB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {s : Sh} (hd : DeqAv L)
    (hU : L (nm2 "UInt64" "ofNat") = false) (hs : avoidC L (trS s) = true) :
    itB tab' eqs K s = itB tab eqs K s := by
  unfold itB
  rw [deqB_ag hag hd, hag _ hU, tyOk_ag hag hs]

/-- what `kindB` reads of the table avoids `L` -/
def RK.Av (L : Name → Bool) (sig : String → Option (List Sh × Sh)) (kf : Nat) : RK → Prop
  | .aux t _ _ => (∀ e ∈ t.cts, avoidC L e = true) ∧ L eqName = false
  | .cs envTs A B S rhs a0 b0 _ _ _ => (∀ e ∈ csCts envTs A B S rhs a0 b0, avoidC L e = true) ∧
      L (nm "Prod") = false ∧ L (nm2 "Prod" "mk") = false
  | .pd ps res b _ _ _ => PdAv L sig kf ps res b
  | .it s => DeqAv L ∧ L (nm2 "UInt64" "ofNat") = false ∧ avoidC L (trS s) = true

theorem kindB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} : ∀ {x : RK}, x.Av L sig kf → kindB tab' eqs K sig kf L0 x = kindB tab eqs K sig kf L0 x
  | .aux _ _ _, ⟨h1, h2⟩ => auxStepB_ag hag h1 h2
  | .cs .., ⟨h1, h2, h3⟩ => csB_ag hag h1 h2 h3
  | .pd .., h => pdB_ag hag h
  | .it _, ⟨h1, h2, h3⟩ => itB_ag hag h1 h2 h3

end

/-! ## the fold's check from the full table -/

/-- **`allSuf` from the full table**: every record passes `kindB` at the FULL table, and reads nothing of the
table at a name of its own suffix (deps-first order) -/
theorem allSuf_of_full {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} :
    ∀ (xs : List RK), (∀ x ∈ xs, kindB tabF eqs K sig kf R x = true) →
      (∀ x S, (x :: S) <:+ xs → x.Av (fun n => (recNames ((x :: S).map RK.toG)).contains n) sig kf) →
      allSuf tabF eqs K sig kf R xs = true
  | [], _, _ => rfl
  | x :: xs, hk, hav => by
    simp only [allSuf, Bool.and_eq_true]
    refine ⟨?_, allSuf_of_full xs (fun y hy => hk y (List.mem_cons_of_mem _ hy))
      (fun y S h => hav y S (h.trans (List.suffix_cons _ _)))⟩
    rw [tabB, kindB_ag (tabOff_ag _ _) (hav x xs (List.suffix_refl _))]
    exact hk x List.mem_cons_self

/-! ## what the normal form mentions -/

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- the user constants of `x` (anywhere) -/
def xcs : X → List String
  | .c n _ => [n]
  | .app f a | .lam f a | .pi f a => xcs f ++ xcs a
  | .lt _ t v b => xcs t ++ xcs v ++ xcs b
  | _ => []

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- the aux names `N Γ x` calls (the nodes at the top layer: `N` does not enter let/case bodies or ite branches) -/
def topK (Γ : List Sh) : X → List Name
  | e@(.lt _ _ v _) => kname Γ e :: topK Γ v
  | e@(.app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) v) (.lam _ (.lam _ _))) => kname Γ e :: topK Γ v
  | e@(.app (.app (.app (.app (.app (.c "ite" _) _) c) d) _) _) =>
    kbname Γ e true :: kbname Γ e false :: (topK Γ c ++ topK Γ d)
  | .app f a => topK Γ f ++ topK Γ a
  | _ => []

theorem avoidC_tr {L : Name → Bool} : ∀ {x : ExprSpec.X}, (∀ n ∈ xcs x, L (trName n) = false) → avoidC L (tr x) = true
  | .bv _, _ | .nat _, _ => rfl
  | .c n _, h => by simp [tr, avoidC, h n (by simp [xcs])]
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [xcs, List.mem_append] at h
    simp only [tr, avoidC, Bool.and_eq_true]
    exact ⟨avoidC_tr fun n hn => h n (.inl hn), avoidC_tr fun n hn => h n (.inr hn)⟩
  | .lt _ t v b, h => by
    simp only [xcs, List.mem_append] at h
    simp only [tr, avoidC, Bool.and_eq_true]
    exact ⟨⟨avoidC_tr fun n hn => h n (.inl (.inl hn)), avoidC_tr fun n hn => h n (.inr hn)⟩,
      avoidC_tr fun n hn => h n (.inl (.inr hn))⟩

theorem avoidC_apps' {L : Name → Bool} : ∀ {f : Expr} {as : List Expr}, avoidC L f = true →
    (∀ a ∈ as, avoidC L a = true) → avoidC L (apps f as) = true
  | _, [], hf, _ => hf
  | f, a :: as, hf, ha => avoidC_apps' (f := .app f a) (by simp [avoidC, hf, ha a List.mem_cons_self])
      fun b hb => ha b (List.mem_cons_of_mem _ hb)

theorem avoidC_bvarsE {L : Name → Bool} : ∀ n, ∀ a ∈ GenNorm.bvarsE n, avoidC L a = true
  | 0 => by simp [GenNorm.bvarsE]
  | n + 1 => by
    intro a ha
    simp only [GenNorm.bvarsE, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rfl
    · exact avoidC_bvarsE n a ha

theorem avoidC_decOf {L : Name → Bool} {nc nd : Expr} (hc : avoidC L nc = true) (hd : avoidC L nd = true)
    (hu : L (nm2 "deq" "u64") = false) (hn : L (nm2 "deq" "nat") = false) : avoidC L (GenNorm.decOf nc nd) = true := by
  unfold GenNorm.decOf
  split
  · simp only [avoidC, Bool.and_eq_true] at hc hd ⊢
    exact ⟨⟨hd.1.1, hc.1.2⟩, hc.2⟩
  · simp only [avoidC, Bool.and_eq_true] at hc ⊢
    refine ⟨⟨?_, hc.1.2.1.2⟩, hc.1.2.2⟩
    split <;> simp [hu, hn]
  · exact hd

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- **the normal form mentions only the user constants, its top-layer aux names and the fixed `ite`/`deq` names** -/
theorem N_av {L : Name → Bool} (hite : L (trName "ite") = false) (hu : L (nm2 "deq" "u64") = false)
    (hn : L (nm2 "deq" "nat") = false) :
    ∀ (Γ : List Sh) (x : X), (∀ n ∈ xcs x, L (trName n) = false) → (∀ k ∈ topK Γ x, L k = false) →
      avoidC L (N Γ x) = true
  | _, .bv _, _, _ | _, .nat _, _, _ => rfl
  | _, .c n _, hc, _ => by simp [N, avoidC, hc n (by simp [xcs])]
  | _, .lam t b, hc, _ => by
    simp only [N]; exact avoidC_tr (x := .lam t b) hc
  | _, .pi t b, hc, _ => by
    simp only [N]; exact avoidC_tr (x := .pi t b) hc
  | Γ, .lt bb t v b, hc, hk => by
    simp only [N]
    simp only [topK, List.mem_cons, forall_eq_or_imp] at hk
    simp only [xcs, List.mem_append] at hc
    refine avoidC_apps' (by simp [avoidC, hk.1]) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact avoidC_bvarsE _ a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      exact N_av hite hu hn Γ v (fun n h => hc n (.inl (.inr h))) hk.2
  | Γ, .app f a, hc, hk => by
    by_cases hcs : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [N.eq_9 _ _ _ hcs hi]
        rw [topK.eq_4 _ _ _ hcs hi] at hk
        simp only [xcs, List.mem_append] at hc hk
        simp only [avoidC, Bool.and_eq_true]
        exact ⟨N_av hite hu hn Γ f (fun n h => hc n (.inl h)) (fun k h => hk k (.inl h)),
          N_av hite hu hn Γ a (fun n h => hc n (.inr h)) (fun k h => hk k (.inr h))⟩
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, d, t, hf, -⟩ := hi; subst hf
        rw [N.eq_8]
        rw [topK.eq_3] at hk
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at hk
        simp only [xcs, List.mem_append] at hc
        obtain ⟨hk1, hk2, hk3⟩ := hk
        have hC := N_av hite hu hn Γ c (fun n h => hc n (.inl (.inl (.inl (.inl (.inr h)))))) (fun k h => hk3 k (.inl h))
        have hD := N_av hite hu hn Γ d (fun n h => hc n (.inl (.inl (.inl (.inr h))))) (fun k h => hk3 k (.inr h))
        refine avoidC_apps' (by simp [avoidC, hite]) fun z hz => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact avoidC_tr fun n h => hc n (.inl (.inl (.inl (.inl (.inl (.inr h))))))
        · exact hC
        · exact avoidC_decOf hC hD hu hn
        · exact avoidC_apps' (by simp [avoidC, hk1]) (avoidC_bvarsE _)
        · exact avoidC_apps' (by simp [avoidC, hk2]) (avoidC_bvarsE _)
    · simp only [Classical.not_forall, Classical.not_imp] at hcs
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hcs; subst hf ha'
      rw [N.eq_7]
      rw [topK.eq_2] at hk
      simp only [List.mem_cons, forall_eq_or_imp] at hk
      simp only [xcs, List.mem_append] at hc
      refine avoidC_apps' (by simp [avoidC, hk.1]) fun z hz => ?_
      rcases List.mem_append.mp hz with hz | hz
      · exact avoidC_bvarsE _ z hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz
        exact N_av hite hu hn Γ v (fun n h => hc n (.inl (.inr h))) hk.2

/-! ## deps-first: a name of an earlier record is not in the suffix -/

theorem recNames_append (P S : List (List Ent)) : recNames (P ++ S) = recNames P ++ recNames S := by
  simp [recNames, List.flatMap_append]

/-- with distinct record names, a name of the prefix `P` (or a name no record has) is off the suffix's table cut -/
theorem off_suffix {P S : List (List Ent)} (hnd : (recNames (P ++ S)).Nodup) {n : Name}
    (hn : n ∈ recNames P ∨ n ∉ recNames (P ++ S)) : (recNames S).contains n = false := by
  rw [recNames_append] at hnd hn
  cases hc : (recNames S).contains n with
  | false => rfl
  | true =>
    have hm := List.contains_iff_mem.mp hc
    rcases hn with hn | hn
    · exact absurd hm (List.disjoint_of_nodup_append hnd hn)
    · exact absurd (List.mem_append_right _ hm) hn

end Bridge.Close
