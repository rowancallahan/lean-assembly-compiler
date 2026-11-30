/- Bridge.Close.Prefix (PROGCK-ALT-B): the fold's prefix tables from the FULL table.

`allSuf` asks `kindB` of each record at `tabB tabF suffix` (the full table without the names not yet added).
`infer` reads the table only at the head constant of each spine, so a term that mentions no name of a set `L`
infers the same type at `tabF` and at `tabOff tabF L` (`infer_ag`). Hence a record checked at the FULL table
(where the generic typing lemmas `inferN` live) is checked at its prefix table as soon as it mentions no name
of its own suffix (`auxStepB_off`, `csB_off`): the one structural invariant is DEPS-FIRST ORDER. -/
import Bridge.Close.Lists
import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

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
    (ha : avoidC L e = true) : Engine.tyOk tab' eqs Γ k e S = Engine.tyOk tab eqs Γ k e S := by
  unfold Engine.tyOk; rw [infer_ag hag k e ha]

theorem sortTyB_ag (hag : ∀ n, L n = false → tab' n = tab n) {k : Nat} {T : Expr}
    (ha : avoidC L T = true) : sortTyB tab' eqs k T = sortTyB tab eqs k T := by
  unfold sortTyB; rw [infer_ag hag k T ha]

end

/-! ## the aux kind -/

/-- the terms of an aux record -/
def thmCts (t : Thm) : List Expr := t.S :: t.rhs :: t.Ts

theorem auxStepB_ag {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}
    (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {t : Thm} {k : Name}
    (ha : ∀ e ∈ thmCts t, avoidC L e = true) (hE : L eqName = false) :
    auxStepB tab' eqs K t k = auxStepB tab eqs K t k := by
  have hS := ha _ List.mem_cons_self
  have hr := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hT : ∀ T ∈ t.Ts, avoidC L T = true := fun T hT => ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hT))
  have hall : (t.Ts.all fun T => EngineLam.wfk 0 T && sortTyB tab' eqs K T) =
      (t.Ts.all fun T => EngineLam.wfk 0 T && sortTyB tab eqs K T) :=
    all_congr_mem fun T hT' => by rw [sortTyB_ag hag (hT T hT')]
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
    all_congr_mem fun T hT' => by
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

/-- the terms `nok` infers (same recursion as `nok`); of an `ite`'s condition pair only the condition is inferred -/
def nokTs (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) : Nat → List Sh → X → List Expr
  | _, _, .bv _ | _, _, .c _ _ | _, _, .nat _ | _, _, .lam _ _ | _, _, .pi _ _ => []
  | i, Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => match xsh sig kf (sv :: Γ) b with
      | some _ => N d (i + 1 + size t) Γ v :: N d (i + 1 + size t + size v) (sv :: Γ) b ::
          (nokTs sig kf d (i + 1 + size t) Γ v ++ nokTs sig kf d (i + 1 + size t + size v) (sv :: Γ) b)
      | none => []
    | none => []
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => N d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ::
          N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body :: trS sb ::
          (nokTs sig kf d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ++
            nokTs sig kf d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body)
      | none => []
    | _ => []
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    N d (i + 4 + size (.app (.c "ite" ls) T)) Γ c ::
      (nokTs sig kf d (i + 4 + size (.app (.c "ite" ls) T)) Γ c ++
        nokTs sig kf d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t ++
        nokTs sig kf d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)
  | i, Γ, .app f a => nokTs sig kf d (i + 1) Γ f ++ nokTs sig kf d (i + 1 + size f) Γ a

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem deqOk_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {K : Nat} {nc nd : Expr}
    (hc : avoidC L nc = true) : deqOk tab' eqs Γ K nc nd = deqOk tab eqs Γ K nc nd := by
  unfold deqOk
  split
  · simp only [avoidC, Bool.and_eq_true] at hc
    rw [tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.1.2, tyOk_ag hag hc.1.2.1.2]
  · rfl

theorem decX_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {K : Nat} {Lc : List (Expr × Expr)}
    {nc nd td : Expr} (hc : avoidC L nc = true) : decX tab' eqs Γ K Lc nc nd td = decX tab eqs Γ K Lc nc nd td := by
  unfold decX
  split
  · simp only [avoidC, Bool.and_eq_true] at hc
    rw [tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.2, tyOk_ag hag hc.1.2.1.2, tyOk_ag hag hc.1.2.1.2]
  · rfl

theorem decOk_ag (hag : ∀ n, L n = false → tab' n = tab n) {Γ : List Expr} {K : Nat} {nc nd : Expr}
    (hc : avoidC L nc = true) : decOk tab' eqs Γ K nc nd = decOk tab eqs Γ K nc nd := by
  unfold decOk; rw [deqOk_ag hag hc]

theorem nok_ag (hag : ∀ n, L n = false → tab' n = tab n) (sig : String → Option (List Sh × Sh)) (kf K : Nat)
    (d : Name) : ∀ (i : Nat) (Γ : List Sh) (x : X), (∀ e ∈ nokTs sig kf d i Γ x, avoidC L e = true) →
      nok sig kf K tab' eqs d i Γ x = nok sig kf K tab eqs d i Γ x
  | _, _, .bv _, _ | _, _, .c _ _, _ | _, _, .nat _, _ | _, _, .lam _ _, _ | _, _, .pi _ _, _ => by simp [nok]
  | i, Γ, .lt bb t v b, ha => by
    simp only [nok, nokTs] at ha ⊢
    split
    · rename_i sv hsv
      simp only [hsv] at ha
      split
      · rename_i sb hsb
        simp only [hsb] at ha
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
        obtain ⟨h1, h2, h3⟩ := ha
        rw [nok_ag hag sig kf K d _ Γ v (fun e he => h3 e (.inl he)),
          nok_ag hag sig kf K d _ (sv :: Γ) b (fun e he => h3 e (.inr he)), tyOk_ag hag h1, tyOk_ag hag h2]
      · rfl
    · rfl
  | i, Γ, .app f a, ha => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [nok.eq_9 _ _ _ _ _ _ _ _ _ _ hc hi, nok.eq_9 _ _ _ _ _ _ _ _ _ _ hc hi]
        rw [nokTs.eq_9 _ _ _ _ _ _ _ hc hi] at ha
        simp only [List.mem_append] at ha
        rw [nok_ag hag sig kf K d _ Γ f (fun e he => ha e (.inl he)),
          nok_ag hag sig kf K d _ Γ a (fun e he => ha e (.inr he))]
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dd, t, hf, -⟩ := hi; subst hf
        rw [nok.eq_8, nok.eq_8]
        rw [nokTs.eq_8] at ha
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
        obtain ⟨h1, h3⟩ := ha
        rw [decX_ag hag h1, nok_ag hag sig kf K d _ Γ c (fun e he => h3 e (.inl (.inl he))),
          nok_ag hag sig kf K d _ Γ t (fun e he => h3 e (.inl (.inr he))),
          nok_ag hag sig kf K d _ Γ a (fun e he => h3 e (.inr he))]
    · simp only [Classical.not_forall] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [nok.eq_7, nok.eq_7]
      rw [nokTs.eq_7] at ha
      split
      · rename_i l r hlr
        simp only [hlr] at ha
        split
        · rename_i sb hsb
          simp only [hsb] at ha
          simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at ha
          obtain ⟨h1, h2, h3, h4⟩ := ha
          rw [nok_ag hag sig kf K d _ Γ v (fun e he => h4 e (.inl he)),
            nok_ag hag sig kf K d _ (r :: l :: Γ) b (fun e he => h4 e (.inr he)), tyOk_ag hag h1, tyOk_ag hag h2,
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
  exact all_congr_mem fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hd t ht
    rw [tyOk_ag hag h1, tyOk_ag hag h2, tyOk_ag hag h3]

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
/-- what `pdB` reads of the table avoids `L` -/
structure PdAv (L : Name → Bool) (sig : String → Option (List Sh × Sh)) (kf : Nat) (ps : List Sh) (res : Sh) (b : X)
    (n : Name) :
    Prop where
  prod : L (nm "Prod") = false
  deq : DeqAv L
  nok : ∀ e ∈ nokTs sig kf n 0 ps.reverse b, avoidC L e = true
  aux : ∀ p ∈ auxRecs sig kf n 0 ps.reverse b, L p.1 = false
  body : avoidC L (N n 0 ps.reverse b) = true
  ps : ∀ s ∈ ps, avoidC L (trS s) = true
  res : avoidC L (trS res) = true

open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm in
theorem pdB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} {ps : List Sh} {res : Sh} {b : X} {n en : Name} (ha : PdAv L sig kf ps res b n) :
    pdB tab' eqs K sig kf L0 ps res b n en = pdB tab eqs K sig kf L0 ps res b n en := by
  have hP : ps.all (fun s => Engine.tyOk tab' eqs [] K (trS s) (.sort L1)) = ps.all (fun s => Engine.tyOk tab eqs [] K (trS s) (.sort L1)) :=
    all_congr_mem fun s hs => by rw [tyOk_ag hag (ha.ps s hs)]
  unfold pdB
  rw [hag _ ha.prod, deqB_ag hag ha.deq, nok_ag hag sig kf K n 0 _ _ ha.nok, tyOk_ag hag ha.body, hP, tyOk_ag hag ha.res]
  iterate 11 congr 1
  apply all_congr_mem
  intro p hp
  rw [hag _ (ha.aux p hp)]

theorem itB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {s : Sh} (hd : DeqAv L)
    (hU : L (nm2 "UInt64" "ofNat") = false) (hs : avoidC L (trS s) = true) :
    itB tab' eqs K s = itB tab eqs K s := by
  unfold itB
  rw [deqB_ag hag hd, hag _ hU, tyOk_ag hag hs]

/-- what `kindB` reads of the table avoids `L` -/
def RK.Av (L : Name → Bool) (sig : String → Option (List Sh × Sh)) (kf : Nat) : RK → Prop
  | .aux t _ _ => (∀ e ∈ thmCts t, avoidC L e = true) ∧ L eqName = false
  | .cs envTs A B S rhs a0 b0 _ _ _ => (∀ e ∈ csCts envTs A B S rhs a0 b0, avoidC L e = true) ∧
      L (nm "Prod") = false ∧ L (nm2 "Prod" "mk") = false
  | .pd ps res b n _ _ => PdAv L sig kf ps res b n
  | .it s => DeqAv L ∧ L (nm2 "UInt64" "ofNat") = false ∧ avoidC L (trS s) = true
  | .lp .. => True

theorem kindB_ag (hag : ∀ n, L n = false → tab' n = tab n) {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} : ∀ {x : RK}, x.Av L sig kf → kindB tab' eqs K sig kf L0 x = kindB tab eqs K sig kf L0 x
  | .aux _ _ _, ⟨h1, h2⟩ => auxStepB_ag hag h1 h2
  | .cs .., ⟨h1, h2, h3⟩ => csB_ag hag h1 h2 h3
  | .pd .., h => pdB_ag hag h
  | .it _, ⟨h1, h2, h3⟩ => itB_ag hag h1 h2 h3
  | .lp .., _ => rfl

end

/-! ## the fold's check from the full table -/

/-- a loop group (checked by `lpB` at the table without its suffix, `Close.LoopGroup`) -/
def RK.isLp : RK → Bool
  | .lp .. => true
  | _ => false

/-- the `allSuf` entry of a loop group (`true` for the other kinds) -/
def lpAt (tabF : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (R : List (List Ent)) (x : RK) (S : List RK) : Bool :=
  match x with
  | .lp nS rest res z s iz isu sAux hint => lpB (tabB tabF (S.map RK.toG)) eqs K sig kf R nS rest res z s iz isu sAux hint
  | _ => true

/-- the `allSuf` entry of a record at the head of a suffix -/
theorem allSuf_cons {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} {x : RK} {xs : List RK} (hx : x.isLp = false)
    (h : kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x = true) (hr : allSuf tabF eqs K sig kf R xs = true) :
    allSuf tabF eqs K sig kf R (x :: xs) = true := by
  cases x with
  | lp => cases hx
  | _ => simp only [allSuf, Bool.and_eq_true]; exact ⟨h, hr⟩

/-- **`allSuf` from the full table**: every non-loop record passes `kindB` at the FULL table and reads nothing of the
table at a name of its own suffix (deps-first order); a loop group passes `lpB` at its own table (`hlp`) -/
theorem allSuf_of_full {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} :
    ∀ (xs : List RK), (∀ x ∈ xs, x.isLp = false → kindB tabF eqs K sig kf R x = true) →
      (∀ x S, (x :: S) <:+ xs → x.Av (fun n => (recNames ((x :: S).map RK.toG)).contains n) sig kf) →
      (∀ x S, (x :: S) <:+ xs → lpAt tabF eqs K sig kf R x S = true) →
      allSuf tabF eqs K sig kf R xs = true
  | [], _, _, _ => rfl
  | x :: xs, hk, hav, hlp => by
    have hr := allSuf_of_full xs (fun y hy => hk y (List.mem_cons_of_mem _ hy))
      (fun y S h => hav y S (h.trans (List.suffix_cons _ _))) (fun y S h => hlp y S (h.trans (List.suffix_cons _ _)))
    cases hx : x.isLp with
    | false =>
      refine allSuf_cons hx ?_ hr
      rw [tabB, kindB_ag (tabOff_ag _ _) (hav x xs (List.suffix_refl _))]
      exact hk x List.mem_cons_self hx
    | true =>
      have h := hlp x xs (List.suffix_refl _)
      cases x with
      | lp =>
        simp only [allSuf, Bool.and_eq_true]
        exact ⟨h, hr⟩
      | _ => cases hx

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
    · exact absurd rfl ((List.nodup_append.mp hnd).2.2 n hn n hm)
    · exact absurd (List.mem_append_right _ hm) hn

/-! ## deps-first lists (naming-independent)

`DF ext reads keys l`: every name an element reads is external (`ext`) or a key of an earlier element. It composes
over `++` (`df_append`) and gives the suffix avoidance `allSuf_of_full` asks for (`df_suffix`). -/

def DF {α : Type} (ext : Name → Prop) (reads keys : α → List Name) : List α → Prop
  | [] => True
  | x :: l => (∀ n ∈ reads x, ext n) ∧ DF (fun n => ext n ∨ n ∈ keys x) reads keys l

theorem df_mono {α : Type} {reads keys : α → List Name} :
    ∀ {l : List α} {ext ext' : Name → Prop}, (∀ n, ext n → ext' n) → DF ext reads keys l → DF ext' reads keys l
  | [], _, _, _, _ => trivial
  | _ :: l, _, _, h, ⟨h1, h2⟩ => ⟨fun n hn => h n (h1 n hn), df_mono (l := l) (fun n => Or.imp_left (h n)) h2⟩

theorem df_append {α : Type} {reads keys : α → List Name} :
    ∀ {l1 l2 : List α} {ext : Name → Prop}, DF ext reads keys l1 →
      DF (fun n => ext n ∨ n ∈ l1.flatMap keys) reads keys l2 → DF ext reads keys (l1 ++ l2)
  | [], l2, ext, _, h2 => df_mono (fun n h => h.elim id (fun h => by simp at h)) h2
  | x :: l1, l2, ext, ⟨h1, h1'⟩, h2 => ⟨h1, df_append h1' (df_mono (fun n h => by
      simp only [List.flatMap_cons, List.mem_append] at h
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h) h2)⟩

/-- **deps-first gives suffix avoidance**: with distinct keys and external names off the keys, no element reads a
key of its own suffix -/
theorem df_suffix {α : Type} {reads keys : α → List Name} :
    ∀ {l : List α} {ext : Name → Prop}, DF ext reads keys l → (l.flatMap keys).Nodup →
      (∀ n, ext n → n ∉ l.flatMap keys) →
      ∀ x S, (x :: S) <:+ l → ∀ n ∈ reads x, n ∉ (x :: S).flatMap keys
  | [], _, _, _, _, x, S, h => by simp at h
  | y :: l, ext, ⟨h1, h2⟩, hnd, hext, x, S, h => by
    rw [List.flatMap_cons] at hnd
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h
      intro n hn
      exact hext n (h1 n hn)
    · refine df_suffix h2 (List.nodup_append.mp hnd).2.1 (fun n hn hm => ?_) x S h
      rcases hn with hn | hn
      · exact hext n hn (by rw [List.flatMap_cons]; exact List.mem_append_right _ hm)
      · exact (List.nodup_append.mp hnd).2.2 n hn n hm rfl

/-- **`allSuf` with no prefix tables and no order Bool**: full-table `kindB`, a read-set `reads` that bounds what
`kindB` reads of the table (`hrd`), deps-first order of the records, distinct record names, and external names
(the prelude's) off the record names -/
theorem allSuf_of_df {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} (xs : List RK) (reads : RK → List Name) (ext : Name → Prop)
    (hk : ∀ x ∈ xs, x.isLp = false → kindB tabF eqs K sig kf R x = true)
    (hlp : ∀ x S, (x :: S) <:+ xs → lpAt tabF eqs K sig kf R x S = true)
    (hrd : ∀ x ∈ xs, ∀ L : Name → Bool, (∀ n ∈ reads x, L n = false) → x.Av L sig kf)
    (hdf : DF ext reads (fun x => gNames x.toG) xs) (hnd : (recNames (xs.map RK.toG)).Nodup)
    (hext : ∀ n, ext n → n ∉ recNames (xs.map RK.toG)) :
    allSuf tabF eqs K sig kf R xs = true := by
  have e : ∀ l : List RK, recNames (l.map RK.toG) = l.flatMap fun x => gNames x.toG := fun l => by
    simp [recNames, List.flatMap_map]
  rw [e] at hnd hext
  refine allSuf_of_full xs hk (fun x S h => hrd x (h.mem List.mem_cons_self) _ fun n hn => ?_) hlp
  have := df_suffix hdf hnd hext x S h n hn
  rw [e]
  simpa using this

/-! ## the read-set of a record -/

/-- the constants of a term (those `avoidC` looks at) -/
def cnsts : Expr → List Name
  | .const n _ => [n]
  | .app f a | .lam f a _ | .forallE f a _ => cnsts f ++ cnsts a
  | _ => []

theorem avoidC_of_cnsts {L : Name → Bool} : ∀ {e : Expr}, (∀ n ∈ cnsts e, L n = false) → avoidC L e = true
  | .const n _, h => by simp [avoidC, h n (by simp [cnsts])]
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [cnsts, List.mem_append] at h
    simp only [avoidC, Bool.and_eq_true]
    exact ⟨avoidC_of_cnsts fun n hn => h n (.inl hn), avoidC_of_cnsts fun n hn => h n (.inr hn)⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ | .letE _ _ _, _ | .proj _ _ _, _ => by
    simp [avoidC]

def cnstsL (es : List Expr) : List Name := es.flatMap cnsts

theorem avoidC_of_cnstsL {L : Name → Bool} {es : List Expr} (h : ∀ n ∈ cnstsL es, L n = false) :
    ∀ e ∈ es, avoidC L e = true := fun e he =>
  avoidC_of_cnsts fun n hn => h n (List.mem_flatMap.mpr ⟨e, he, hn⟩)

/-- the `==` terms' constants -/
def deqCs : List Name := cnstsL (deqThms.flatMap fun t => [t.S, t.lhs, t.rhs])

theorem deqAv_of {L : Name → Bool} (h : ∀ n ∈ deqCs, L n = false) : DeqAv L := fun t ht => by
  have := avoidC_of_cnstsL h
  exact ⟨this _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩), this _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
    this _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩

/-- **everything `kindB` reads of the table**, as names -/
def RK.reads (sig : String → Option (List Sh × Sh)) (kf : Nat) : RK → List Name
  | .aux t _ _ => eqName :: cnstsL (thmCts t)
  | .cs envTs A B S rhs a0 b0 _ _ _ => nm "Prod" :: nm2 "Prod" "mk" :: cnstsL (csCts envTs A B S rhs a0 b0)
  | .pd ps res b n _ _ => nm "Prod" :: deqCs ++ cnstsL (nokTs sig kf n 0 ps.reverse b) ++
      (auxRecs sig kf n 0 ps.reverse b).map (·.1) ++ cnstsL (N n 0 ps.reverse b :: trS res :: ps.map trS)
  | .it s => nm2 "UInt64" "ofNat" :: deqCs ++ cnsts (trS s)
  | .lp .. => []

theorem RK.av_of_reads {sig : String → Option (List Sh × Sh)} {kf : Nat} {L : Name → Bool} :
    ∀ (x : RK), (∀ n ∈ x.reads sig kf, L n = false) → x.Av L sig kf
  | .aux t _ _, h => by
    simp only [RK.reads, List.mem_cons, forall_eq_or_imp] at h
    exact ⟨avoidC_of_cnstsL h.2, h.1⟩
  | .cs .., h => by
    simp only [RK.reads, List.mem_cons, forall_eq_or_imp] at h
    exact ⟨avoidC_of_cnstsL h.2.2, h.1, h.2.1⟩
  | .pd ps res b dn _ _, h => by
    have g : ∀ n, (n = nm "Prod" ∨ n ∈ deqCs ∨ n ∈ cnstsL (nokTs sig kf dn 0 ps.reverse b) ∨
        n ∈ (auxRecs sig kf dn 0 ps.reverse b).map (·.1) ∨ n ∈ cnstsL (N dn 0 ps.reverse b :: trS res :: ps.map trS)) →
        L n = false := fun n hn => h n (by simp only [RK.reads, List.mem_cons, List.mem_append, or_assoc]; exact hn)
    have hr := avoidC_of_cnstsL (L := L) (es := N dn 0 ps.reverse b :: trS res :: ps.map trS)
      fun n hn => g n (.inr (.inr (.inr (.inr hn))))
    exact ⟨g _ (.inl rfl), deqAv_of fun n hn => g n (.inr (.inl hn)),
      avoidC_of_cnstsL fun n hn => g n (.inr (.inr (.inl hn))),
      fun p hp => g p.1 (.inr (.inr (.inr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))))),
      hr _ List.mem_cons_self, fun s hs => hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))), hr _ (by simp)⟩
  | .it s, h => by
    have g : ∀ n, (n = nm2 "UInt64" "ofNat" ∨ n ∈ deqCs ∨ n ∈ cnsts (trS s)) → L n = false :=
      fun n hn => h n (by simp only [RK.reads, List.mem_cons, List.mem_append, or_assoc]; exact hn)
    exact ⟨deqAv_of fun n hn => g n (.inr (.inl hn)), g _ (.inl rfl), avoidC_of_cnsts fun n hn => g n (.inr (.inr hn))⟩
  | .lp .., _ => trivial

/-- **`allSuf` from full-table `kindB` and the deps-first order of the records' read-sets** -/
theorem allSuf_of_order {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} (xs : List RK) (ext : Name → Prop)
    (hk : ∀ x ∈ xs, x.isLp = false → kindB tabF eqs K sig kf R x = true)
    (hlp : ∀ x S, (x :: S) <:+ xs → lpAt tabF eqs K sig kf R x S = true)
    (hdf : DF ext (RK.reads sig kf) (fun x => gNames x.toG) xs) (hnd : (recNames (xs.map RK.toG)).Nodup)
    (hext : ∀ n, ext n → n ∉ recNames (xs.map RK.toG)) :
    allSuf tabF eqs K sig kf R xs = true :=
  allSuf_of_df xs (RK.reads sig kf) ext hk hlp (fun x _ _ h => x.av_of_reads h) hdf hnd hext

/-! ## `dedupRK` keeps deps-first order -/

/-- the fold step of `dedupRK` (a record whose group is already present is dropped) -/
def ddStep (acc : List RK) (x : RK) : List RK :=
  if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]

theorem dedupRK_eq (xs : List RK) : dedupRK xs = xs.foldl ddStep [] := rfl

theorem df_single {α : Type} {ext : Name → Prop} {reads keys : α → List Name} {x : α} (h : ∀ n ∈ reads x, ext n) :
    DF ext reads keys [x] := ⟨h, trivial⟩

theorem dd_df {ext : Name → Prop} {reads : RK → List Name} :
    ∀ (rest pre acc : List RK),
      DF ext reads (fun x => gNames x.toG) acc →
      DF (fun n => ext n ∨ n ∈ pre.flatMap fun x => gNames x.toG) reads (fun x => gNames x.toG) rest →
      (∀ y ∈ pre, ∃ z ∈ acc, z.toG = y.toG) →
      DF ext reads (fun x => gNames x.toG) (rest.foldl ddStep acc)
  | [], _, _, hacc, _, _ => hacc
  | x :: rest, pre, acc, hacc, ⟨hx, hr⟩, hw => by
    simp only [List.foldl_cons]
    have hr' : DF (fun n => ext n ∨ n ∈ (pre ++ [x]).flatMap fun x => gNames x.toG) reads (fun x => gNames x.toG) rest :=
      df_mono (fun n h => by
        rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (by rw [List.flatMap_append]; exact List.mem_append_left _ h)
        · exact .inr (by rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using h))) hr
    unfold ddStep
    split
    · rename_i hd
      obtain ⟨z, hz, hzk⟩ := List.any_eq_true.mp hd
      refine dd_df rest (pre ++ [x]) acc hacc hr' (fun y hy => ?_)
      rcases List.mem_append.mp hy with hy | hy
      · exact hw y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact ⟨z, hz, of_decide_eq_true hzk⟩
    · refine dd_df rest (pre ++ [x]) (acc ++ [x]) (df_append hacc (df_single fun n hn => ?_)) hr' (fun y hy => ?_)
      · rcases hx n hn with h | h
        · exact .inl h
        · obtain ⟨y, hy, hny⟩ := List.mem_flatMap.mp h
          obtain ⟨z, hz, hzk⟩ := hw y hy
          exact .inr (List.mem_flatMap.mpr ⟨z, hz, by rw [hzk]; exact hny⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨z, hz, e⟩ := hw y hy; exact ⟨z, List.mem_append_left _ hz, e⟩
        · simp only [List.mem_singleton] at hy; subst hy; exact ⟨y, by simp, rfl⟩

/-- **`dedupRK` keeps deps-first order** (it drops only records whose group is already present) -/
theorem df_dedupRK {ext : Name → Prop} {reads : RK → List Name} {xs : List RK}
    (hdf : DF ext reads (fun x => gNames x.toG) xs) : DF ext reads (fun x => gNames x.toG) (dedupRK xs) := by
  rw [dedupRK_eq]
  exact dd_df xs [] [] trivial (df_mono (fun n h => .inl h) hdf) (fun y hy => by simp at hy)


/-! ## (a), (b): what the normal form and `nok` read, by position

No shapes needed: the constants of `N d i Γ x` are user constants of `x`, the fixed names, or aux names of nodes at
positions in `[i, i + size x)` (`N_cnsts`). An engine-typed term has a table head for every constant
(`infer_heads`), so with the program table every such aux name has a record. -/

theorem cnsts_of_avoidC {L : Name → Bool} : ∀ {e : Expr}, avoidC L e = true → ∀ n ∈ cnsts e, L n = false
  | .const m _, h, n, hn => by
    simp only [cnsts, List.mem_singleton] at hn; subst hn; simpa [avoidC] using h
  | .app f a, h, n, hn | .lam f a _, h, n, hn | .forallE f a _, h, n, hn => by
    simp only [avoidC, Bool.and_eq_true] at h
    simp only [cnsts, List.mem_append] at hn
    exact hn.elim (cnsts_of_avoidC h.1 n) (cnsts_of_avoidC h.2 n)
  | .bvar _, _, _, hn | .fvar _ _, _, _, hn | .sort _, _, _, hn | .lit _, _, _, hn | .letE _ _ _, _, _, hn
  | .proj _ _ _, _, _, hn => by simp [cnsts] at hn

/-- the user constants of `x` (anywhere) -/
def xcs : X → List String
  | .c n _ => [n]
  | .app f a | .lam f a | .pi f a => xcs f ++ xcs a
  | .lt _ t v b => xcs t ++ xcs v ++ xcs b
  | _ => []

/-- the fixed names a normal form or `nok` may read: `ite`, the two `deq`s, the shape types -/
def fixedN : List Name :=
  [trName "ite", nm2 "deq" "u64", nm2 "deq" "nat", trName "UInt64", trName "Buf", trName "List", trName "UInt8",
    trName "Nat", trName "Prod"]

/-- `n` is the aux name of a node of def `d` at a position in `[i, i + m)` -/
def IsAux (d : Name) (i m : Nat) (n : Name) : Prop :=
  ∃ j, i ≤ j ∧ j < i + m ∧ (n = kname d j ∨ n = kbname d j true ∨ n = kbname d j false)

/-- **the read-set of a subterm at position `i`** -/
def RDn (d : Name) (i : Nat) (x : X) (n : Name) : Prop := n ∈ (xcs x).map trName ∨ n ∈ fixedN ∨ IsAux d i (size x) n

theorem RDn.wk {d : Name} {i i' : Nat} {x y : X} {n : Name} (h : RDn d i' y n) (hx : ∀ s ∈ xcs y, s ∈ xcs x)
    (hi : i ≤ i') (hs : i' + size y ≤ i + size x) : RDn d i x n := by
  rcases h with h | h | ⟨j, h1, h2, h3⟩
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp h; exact .inl (List.mem_map_of_mem (hx s hs'))
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j, by omega, by omega, h3⟩)

theorem cnsts_apps : ∀ {f : Expr} {as : List Expr} {n : Name}, n ∈ cnsts (apps f as) → n ∈ cnsts f ∨ ∃ a ∈ as, n ∈ cnsts a
  | _, [], _, h => .inl h
  | f, a :: as, n, h => by
    rcases cnsts_apps (f := .app f a) h with h | ⟨b, hb, h⟩
    · simp only [cnsts, List.mem_append] at h
      exact h.elim .inl fun h => .inr ⟨a, List.mem_cons_self, h⟩
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem cnsts_bvarsE : ∀ m, ∀ a ∈ bvarsE m, cnsts a = []
  | 0 => by simp [bvarsE]
  | m + 1 => by
    intro a ha
    simp only [bvarsE, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rfl
    · exact cnsts_bvarsE m a ha

theorem cnsts_tr : ∀ {x : X} {n : Name}, n ∈ cnsts (tr x) → n ∈ (xcs x).map trName
  | .bv _, _, h | .nat _, _, h => by simp [tr, cnsts] at h
  | .c m _, n, h => by simp only [tr, cnsts, List.mem_singleton] at h; subst h; simp [xcs]
  | .app f a, n, h | .lam f a, n, h | .pi f a, n, h => by
    simp only [tr, cnsts, List.mem_append] at h
    simp only [xcs, List.map_append, List.mem_append]
    exact h.imp cnsts_tr cnsts_tr
  | .lt _ t v b, n, h => by
    simp only [tr, cnsts, List.mem_append] at h
    simp only [xcs, List.map_append, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (cnsts_tr h))
    · exact .inr (cnsts_tr h)
    · exact .inl (.inr (cnsts_tr h))

theorem cnsts_decOf {nc nd : Expr} {n : Name} (h : n ∈ cnsts (decOf nc nd)) :
    n ∈ cnsts nc ∨ n ∈ cnsts nd ∨ n = nm2 "deq" "u64" ∨ n = nm2 "deq" "nat" := by
  unfold decOf at h
  split at h
  · simp only [cnsts, List.mem_append] at h
    simp only [cnsts, List.mem_append]
    rcases h with (h | h) | h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
  · simp only [cnsts, List.mem_append, List.mem_singleton] at h
    simp only [cnsts, List.mem_append]
    rcases h with (h | h) | h
    · split at h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl h))
    · exact .inl (by simp [cnsts, h])
    · exact .inl (by simp [cnsts, h])
  · exact .inr (.inl h)

/-- **(a1) the constants of a normal form** -/
theorem N_cnsts (d : Name) : ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ n ∈ cnsts (N d i Γ x), RDn d i x n
  | _, _, .bv _, _, h | _, _, .nat _, _, h => by simp [N, cnsts] at h
  | _, _, .c m _, n, h => by simp only [N, cnsts, List.mem_singleton] at h; subst h; exact .inl (by simp [xcs])
  | _, _, .lam t b, n, h => by simp only [N] at h; exact .inl (cnsts_tr (x := .lam t b) h)
  | _, _, .pi t b, n, h => by simp only [N] at h; exact .inl (cnsts_tr (x := .pi t b) h)
  | i, Γ, .lt bb t v b, n, h => by
    simp only [N] at h
    rcases cnsts_apps h with h | ⟨a, ha, h⟩
    · simp only [cnsts, List.mem_singleton] at h; subst h
      exact .inr (.inr ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩)
    · rcases List.mem_append.mp ha with ha | ha
      · rw [cnsts_bvarsE _ a ha] at h; cases h
      · simp only [List.mem_singleton] at ha; subst ha
        exact (N_cnsts d _ Γ v n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
  | i, Γ, .app f a, n, h => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [N.eq_9 _ _ _ _ _ hc hi] at h
        simp only [cnsts, List.mem_append] at h
        rcases h with h | h
        · exact (N_cnsts d _ Γ f n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
        · exact (N_cnsts d _ Γ a n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dd, t, hf, -⟩ := hi; subst hf
        rw [N.eq_8] at h
        rcases cnsts_apps h with h | ⟨z, hz, h⟩
        · simp only [cnsts, List.mem_singleton] at h; subst h; exact .inr (.inl (by simp [fixedN]))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact .inl (by
              have := cnsts_tr h
              simp only [List.mem_map] at this ⊢
              obtain ⟨s, hs, e⟩ := this
              exact ⟨s, by simp [xcs, hs], e⟩)
          · exact (N_cnsts d _ Γ c n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
          · rcases cnsts_decOf h with h | h | h | h
            · exact (N_cnsts d _ Γ c n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
            · exact (N_cnsts d _ Γ dd n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
            · subst h; exact .inr (.inl (by simp [fixedN]))
            · subst h; exact .inr (.inl (by simp [fixedN]))
          · rcases cnsts_apps h with h | ⟨q, hq, h⟩
            · simp only [cnsts, List.mem_singleton] at h; subst h
              exact .inr (.inr ⟨i, Nat.le_refl _, by simp [size], .inr (.inl rfl)⟩)
            · rw [cnsts_bvarsE _ q hq] at h; cases h
          · rcases cnsts_apps h with h | ⟨q, hq, h⟩
            · simp only [cnsts, List.mem_singleton] at h; subst h
              exact .inr (.inr ⟨i, Nat.le_refl _, by simp [size], .inr (.inr rfl)⟩)
            · rw [cnsts_bvarsE _ q hq] at h; cases h
    · simp only [Classical.not_forall] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [N.eq_7] at h
      rcases cnsts_apps h with h | ⟨z, hz, h⟩
      · simp only [cnsts, List.mem_singleton] at h; subst h
        exact .inr (.inr ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩)
      · rcases List.mem_append.mp hz with hz | hz
        · rw [cnsts_bvarsE _ z hz] at h; cases h
        · simp only [List.mem_singleton] at hz; subst hz
          exact (N_cnsts d _ Γ v n h).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)

/-! ### (a2) an engine-typed term has a table head for each constant -/

theorem cnsts_spine {e : Expr} {n : Name} (h : n ∈ cnsts e) :
    n ∈ cnsts (spine e).1 ∨ ∃ a ∈ (spine e).2, n ∈ cnsts a := by
  rw [spine_apps e] at h; exact cnsts_apps h

section
variable {tab : Tab} {eqs : List (Expr × Expr)}
mutual
theorem infer_heads {Γ : List Expr} : ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T →
    ∀ n ∈ cnsts e, tab n ≠ none
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    intro n hn
    unfold infer at h
    split at h
    · simp [cnsts] at hn
    · simp [cnsts] at hn
    · simp [cnsts] at hn
    · split at h
      · rename_i m us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rcases cnsts_spine hn with hn | ⟨a, ha, hn⟩
            · rw [hsp] at hn; simp only [cnsts, List.mem_singleton] at hn; subst hn; rw [htn]; simp
            · rw [hsp] at ha; exact chkArgs_heads k _ _ _ _ _ hc.2 a ha n hn
          · cases h
        · cases h
      · cases h
theorem chkArgs_heads {Γ : List Expr} : ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → ∀ a ∈ as, ∀ n ∈ cnsts a, tab n ≠ none
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h
    intro b hb n hn
    rcases List.mem_cons.mp hb with rfl | hb
    · have h1 := h.1
      split at h1
      · rename_i Ta hTa; exact infer_heads k b Ta hTa n hn
      · cases h1
    · exact chkArgs_heads k ps us Ts as (a :: done) h.2 b hb n hn
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end

theorem tyOk_heads {Γ : List Expr} {k : Nat} {e S : Expr} (h : Engine.tyOk tab eqs Γ k e S = true) :
    ∀ n ∈ cnsts e, tab n ≠ none := by
  unfold Engine.tyOk at h
  split at h
  · rename_i T hT; exact infer_heads k e T hT
  · cases h
end

/-! ### (b) what `nok` reads -/

theorem cnsts_trS : ∀ (s : Sh), ∀ n ∈ cnsts (trS s), n ∈ fixedN
  | .uw, n, h | .bf, n, h | .nt, n, h => by
    simp [trS, shTy, ExprSpec.U, tr, cnsts] at h; subst h; simp [fixedN]
  | .ls, n, h => by
    simp only [trS, shTy, tr, cnsts, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [fixedN]
  | .p a b, n, h => by
    rw [show cnsts (trS (.p a b)) = ([trName "Prod"] ++ cnsts (trS a)) ++ cnsts (trS b) from rfl] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · simp [fixedN]
    · exact cnsts_trS a n h
    · exact cnsts_trS b n h

/-- **(b) the constants of the terms `nok` infers** -/
theorem nokTs_cnsts (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ e ∈ nokTs sig kf d i Γ x, ∀ n ∈ cnsts e, RDn d i x n
  | _, _, .bv _, _, h, _, _ | _, _, .c _ _, _, h, _, _ | _, _, .nat _, _, h, _, _ | _, _, .lam _ _, _, h, _, _
  | _, _, .pi _ _, _, h, _, _ => by simp [nokTs] at h
  | i, Γ, .lt bb t v b, e, he, n, hn => by
    simp only [nokTs] at he
    split at he
    · rename_i sv hsv
      split at he
      · simp only [List.mem_cons, List.mem_append] at he
        rcases he with rfl | rfl | he | he
        · exact (N_cnsts d _ Γ v n hn).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
        · exact (N_cnsts d _ _ b n hn).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ Γ v e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ _ b e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
      · simp at he
    · simp at he
  | i, Γ, .app f a, e, he, n, hn => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [nokTs.eq_9 _ _ _ _ _ _ _ hc hi] at he
        rcases List.mem_append.mp he with he | he
        · exact (nokTs_cnsts sig kf d _ Γ f e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ Γ a e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dd, t, hf, -⟩ := hi; subst hf
        rw [nokTs.eq_8] at he
        simp only [List.mem_cons, List.mem_append] at he
        rcases he with rfl | (he | he) | he
        · exact (N_cnsts d _ Γ c n hn).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ Γ c e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ Γ t e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
        · exact (nokTs_cnsts sig kf d _ Γ a e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
            (by simp [size]; omega)
    · simp only [Classical.not_forall] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [nokTs.eq_7] at he
      split at he
      · split at he
        · rename_i sb _
          simp only [List.mem_cons, List.mem_append] at he
          rcases he with rfl | rfl | rfl | he | he
          · exact (N_cnsts d _ Γ v n hn).wk (fun s hs => by simp [xcs, hs]) (by omega) (by simp [size]; omega)
          · exact (N_cnsts d _ _ b n hn).wk (fun s hs => by simp [xcs, hs]) (by simp [casesBodyPos]; omega)
              (by simp [size, casesBodyPos]; omega)
          · exact .inr (.inl (cnsts_trS sb n hn))
          · exact (nokTs_cnsts sig kf d _ Γ v e he n hn).wk (fun s hs => by simp [xcs, hs]) (by omega)
              (by simp [size]; omega)
          · exact (nokTs_cnsts sig kf d _ _ b e he n hn).wk (fun s hs => by simp [xcs, hs])
              (by simp [casesBodyPos]; omega) (by simp [size, casesBodyPos]; omega)
        · simp at he
      · simp at he

/-! ## the loop group's check at a smaller table (`lpB_ag`) -/

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem auxInB_ag (hag : ∀ n, L n = false → tab' n = tab n) {R : List (List Ent)} {A : List (Name × Expr)}
    (h : ∀ p ∈ A, L p.1 = false) : auxInB tab' R A = auxInB tab R A := by
  unfold auxInB
  apply all_congr_mem
  intro p hp
  rw [hag _ (h p hp)]

theorem hdB_ag (hag : ∀ n, L n = false → tab' n = tab n) {e : Ent} (h : L e.name = false) : hdB tab' e = hdB tab e := by
  cases e with
  | d k T v hint => simp only [hdB]; rw [hag k h]
  | t n st pf => simp only [hdB]; rw [hag n h]

theorem tabOff_off_ag (T : Tab) (L Ls : Name → Bool) : ∀ n, L n = false → tabOff (tabOff T L) Ls n = tabOff T Ls n := by
  intro n h; simp [tabOff, h]

theorem allSufK_ag {T : Tab} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat} {R : List (List Ent)} :
    ∀ (xs : List RK), (∀ x ∈ xs, x.Av L sig kf) →
      allSufK (tabOff T L) eqs K sig kf R xs = allSufK T eqs K sig kf R xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allSufK]
    rw [allSufK_ag xs fun y hy => h y (List.mem_cons_of_mem _ hy), tabB, tabB,
      kindB_ag (tabOff_off_ag T L _) (h x List.mem_cons_self)]
end

/-- what `lpB` reads of its table avoids `L` -/
structure LpAv (L : Name → Bool) (sig : String → Option (List Sh × Sh)) (kf : Nat) (nS : String) (rest : List Sh)
    (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK) (hint : ReducibilityHint) : Prop where
  prod : L (nm "Prod") = false
  deq : DeqAv L
  shapes : ∀ sh ∈ res :: rest, avoidC L (trS sh) = true
  nokz : ∀ e ∈ nokTs sig kf (trName nS) iz (Sh.nt :: rest).reverse z, avoidC L e = true
  noks : ∀ e ∈ nokTs sig kf (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s, avoidC L e = true
  Nz : avoidC L (N (trName nS) iz (Sh.nt :: rest).reverse z) = true
  Ns : avoidC L (N (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s) = true
  auxz : ∀ p ∈ auxRecs sig kf (trName nS) iz (Sh.nt :: rest).reverse z, L p.1 = false
  auxs : ∀ p ∈ auxRecs sig kf (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s, L p.1 = false
  names : L (trName nS) = false ∧ L ((trName nS).str "zero") = false ∧ L ((trName nS).str "succ") = false
  sNames : ∀ g ∈ sAux.map RK.toG, ∀ e ∈ g, L e.name = false
  sAv : ∀ x ∈ sAux, x.Av L sig kf

theorem lpB_ag {T : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} {L : Name → Bool} {nS : String} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint} (ha : LpAv L sig kf nS rest res z s iz isu sAux hint) :
    lpB (tabOff T L) eqs K sig kf L0 nS rest res z s iz isu sAux hint =
      lpB T eqs K sig kf L0 nS rest res z s iz isu sAux hint := by
  have h2 := tabOff_ag T L
  have hA := tabOff_off_ag T L (fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m)
  have hr : ∀ (tb tb' : Tab), (∀ n, L n = false → tb' n = tb n) →
      rest.all (fun sh => Engine.tyOk tb' eqs [] K (trS sh) (.sort L1)) =
        rest.all (fun sh => Engine.tyOk tb eqs [] K (trS sh) (.sort L1)) := fun tb tb' hag =>
    all_congr_mem fun sh hsh => tyOk_ag hag (ha.shapes sh (List.mem_cons_of_mem _ hsh))
  have hR : (sAux.map RK.toG).all (fun g => g.all (hdB (tabOff T L))) = (sAux.map RK.toG).all (fun g => g.all (hdB T)) :=
    all_congr_mem fun g hg => all_congr_mem fun e he => hdB_ag h2 (ha.sNames g hg e he)
  have hres := ha.shapes res List.mem_cons_self
  unfold lpB
  simp only []
  rw [hA _ ha.prod, hr _ _ hA, tyOk_ag hA hres, nok_ag hA sig kf K _ _ _ _ ha.nokz, auxInB_ag hA ha.auxz, tyOk_ag hA ha.Nz,
    deqB_ag hA ha.deq, h2 _ ha.names.1, hR, allSufK_ag sAux ha.sAv, h2 _ ha.prod,
    nok_ag h2 sig kf K _ _ _ _ ha.noks, tyOk_ag h2 ha.Ns, auxInB_ag h2 ha.auxs, deqB_ag h2 ha.deq, hr _ _ h2,
    tyOk_ag h2 hres, nok_ag h2 sig kf K _ _ _ _ ha.nokz, tyOk_ag h2 ha.Nz, h2 _ ha.names.2.1, h2 _ ha.names.2.2]

/-- **a loop group's `allSuf` entry from the FULL table**: `lpB` at `tabF`, and what it reads is off the names of its
suffix (its own names are present at its table) -/
theorem lpAt_of_full {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} {nS : String} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint} {S : List RK}
    (hf : lpB tabF eqs K sig kf R nS rest res z s iz isu sAux hint = true)
    (ha : LpAv (fun n => (recNames (S.map RK.toG)).contains n) sig kf nS rest res z s iz isu sAux hint) :
    lpAt tabF eqs K sig kf R (.lp nS rest res z s iz isu sAux hint) S = true := by
  show lpB (tabB tabF (S.map RK.toG)) eqs K sig kf R nS rest res z s iz isu sAux hint = true
  rw [tabB, lpB_ag ha]; exact hf

/-! ## the loop group's `LpAv` from its read-sets -/

/-- the aux records of a subterm at position `i` are named at positions in `[i, i + size x)` -/
theorem auxRecs_keys (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ p ∈ auxRecs sig kf d i Γ x, IsAux d i (size x) p.1
  | _, _, .bv _, _, h | _, _, .c _ _, _, h | _, _, .nat _, _, h | _, _, .lam _ _, _, h
  | _, _, .pi _ _, _, h => by simp [auxRecs] at h
  | i, Γ, .lt bb t v b, p, h => by
    simp only [auxRecs] at h
    split at h
    · simp only [List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩
      · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ v p h
        exact ⟨j, by omega, by simp [size]; omega, h3⟩
      · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ _ b p h
        exact ⟨j, by omega, by simp [size]; omega, h3⟩
    · simp at h
  | i, Γ, .app f a, p, h => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [auxRecs.eq_4 _ _ _ _ _ _ _ hc hi] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ f p h
          exact ⟨j, by omega, by simp [size]; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ a p h
          exact ⟨j, by omega, by simp [size]; omega, h3⟩
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dd, t, hf, -⟩ := hi; subst hf
        rw [auxRecs.eq_3] at h
        simp only [List.mem_cons, List.mem_append] at h
        rcases h with rfl | rfl | (h | h) | h
        · exact ⟨i, Nat.le_refl _, by simp [size], .inr (.inl rfl)⟩
        · exact ⟨i, Nat.le_refl _, by simp [size], .inr (.inr rfl)⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ c p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ t p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ a p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
    · simp only [Classical.not_forall] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [auxRecs.eq_2] at h
      split at h
      · split at h
        · simp only [List.mem_cons, List.mem_append] at h
          rcases h with rfl | h | h
          · exact ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩
          · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ Γ v p h
            exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
          · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys sig kf d _ _ b p h
            exact ⟨j, by simp only [size, casesBodyPos] at h1 h2 ⊢; omega,
              by simp only [size, casesBodyPos] at h1 h2 ⊢; omega, h3⟩
        · simp at h
      · simp at h

/-- the prelude names a loop group reads besides its bodies' -/
def lpPre : List Name := nm "Prod" :: deqCs ++ fixedN

/-- **`LpAv` from read-set avoidance**: the loop group avoids `L` when `L` misses the read-sets of its zero body
(at `iz`) and succ body (at `isu`), the prelude names it reads, its own names and records, and each `sAux` record's
reads -/
theorem lpAv_of_reads {L : Name → Bool} {sig : String → Option (List Sh × Sh)} {kf : Nat} {nS : String}
    {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat} {sAux : List RK} {hint : ReducibilityHint}
    (hz : ∀ n, RDn (trName nS) iz z n → L n = false) (hs : ∀ n, RDn (trName nS) isu s n → L n = false)
    (hpre : ∀ n ∈ lpPre, L n = false)
    (hown : L (trName nS) = false ∧ L ((trName nS).str "zero") = false ∧ L ((trName nS).str "succ") = false)
    (hsN : ∀ g ∈ sAux.map RK.toG, ∀ e ∈ g, L e.name = false)
    (hsR : ∀ x ∈ sAux, ∀ n ∈ x.reads sig kf, L n = false) :
    LpAv L sig kf nS rest res z s iz isu sAux hint := by
  have hfix : ∀ n ∈ fixedN, L n = false := fun n hn => hpre n (by simp [lpPre, hn])
  exact {
    prod := hpre _ (by simp [lpPre])
    deq := deqAv_of fun n h => hpre n (by simp [lpPre, h])
    shapes := fun sh _ => avoidC_of_cnsts fun n h => hfix n (cnsts_trS sh n h)
    nokz := fun e he => avoidC_of_cnsts fun n h => hz n (nokTs_cnsts sig kf _ _ _ z e he n h)
    noks := fun e he => avoidC_of_cnsts fun n h => hs n (nokTs_cnsts sig kf _ _ _ s e he n h)
    Nz := avoidC_of_cnsts fun n h => hz n (N_cnsts _ _ _ z n h)
    Ns := avoidC_of_cnsts fun n h => hs n (N_cnsts _ _ _ s n h)
    auxz := fun p hp => hz _ (.inr (.inr (auxRecs_keys sig kf _ _ _ z p hp)))
    auxs := fun p hp => hs _ (.inr (.inr (auxRecs_keys sig kf _ _ _ s p hp)))
    names := hown
    sNames := hsN
    sAv := fun x hx => x.av_of_reads (hsR x hx) }

/-! ## distinct record names after `dedupRK` -/

theorem dd_nodup {L : List RK} (hg : ∀ r ∈ L, (gNames r.toG).Nodup)
    (hf : ∀ r1 ∈ L, ∀ r2 ∈ L, ∀ n ∈ gNames r1.toG, n ∈ gNames r2.toG → r1.toG = r2.toG) :
    ∀ (rest acc : List RK), (∀ r ∈ rest, r ∈ L) → (∀ r ∈ acc, r ∈ L) →
      (acc.flatMap fun x => gNames x.toG).Nodup →
      ((rest.foldl ddStep acc).flatMap fun x => gNames x.toG).Nodup
  | [], _, _, _, h => h
  | x :: rest, acc, hr, ha, hn => by
    simp only [List.foldl_cons]
    have hxL := hr x List.mem_cons_self
    have hr' : ∀ r ∈ rest, r ∈ L := fun r h => hr r (List.mem_cons_of_mem _ h)
    unfold ddStep
    split
    · exact dd_nodup hg hf rest acc hr' ha hn
    · rename_i hd
      refine dd_nodup hg hf rest (acc ++ [x]) hr' (fun r h => ?_) ?_
      · rcases List.mem_append.mp h with h | h
        · exact ha r h
        · simp only [List.mem_singleton] at h; subst h; exact hxL
      · rw [List.flatMap_append, List.flatMap_singleton]
        refine List.nodup_append.mpr ⟨hn, hg x hxL, fun a ha' b hb e => ?_⟩
        subst e
        obtain ⟨y, hy, hay⟩ := List.mem_flatMap.mp ha'
        have := hf y (ha y hy) x hxL a hay hb
        exact hd (List.any_eq_true.mpr ⟨y, hy, decide_eq_true this⟩)

/-- **distinct record names**: each group's names are distinct, and two records sharing a name have the same group
(`dedupRK` then keeps one) -/
theorem recNames_dedup_nodup {L : List RK} (hg : ∀ r ∈ L, (gNames r.toG).Nodup)
    (hf : ∀ r1 ∈ L, ∀ r2 ∈ L, ∀ n ∈ gNames r1.toG, n ∈ gNames r2.toG → r1.toG = r2.toG) :
    (recNames ((dedupRK L).map RK.toG)).Nodup := by
  have e : recNames ((dedupRK L).map RK.toG) = (dedupRK L).flatMap fun x => gNames x.toG := by
    simp [recNames, List.flatMap_map]
  rw [e, dedupRK_eq]
  exact dd_nodup hg hf L [] (fun r h => h) (fun r h => by simp at h) (by simp)

end Bridge.Close
