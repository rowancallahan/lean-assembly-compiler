/- Bridge.Close.Common: small facts used across `Close/` that have no better home: they speak only of the
definitions of `Close/Gen.lean` and below (names, constants of a term, argument spines, `itRK`, `closeTab`, the
dedup fold of `dedupRK`). One copy of each; a file that needs one imports this file. -/
import Bridge.Close.Gen
import Bridge.Close.Restrict
import Bridge.Close.RecFold

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-! ## names -/

theorem str_ne_self : ∀ (k : Name) (s : String), Name.str k s ≠ k
  | .anonymous, _, h => by cases h
  | .str k' s', s, h => by injection h with h1 _; exact str_ne_self k' s' h1
  | .num k' i, s, h => by cases h

/-- name depth -/
def ndep : Name → Nat
  | .anonymous => 0
  | .str p _ => ndep p + 1
  | .num p _ => ndep p + 1

theorem nameRoot_str (n : Name) (s : String) (h : n ≠ .anonymous) : nameRoot (n.str s) = nameRoot n := by
  cases n with
  | anonymous => exact absurd rfl h
  | str p s' => rfl
  | num p i => rfl

/-- a renamed def name -/
def DefNm (n : Name) : Prop := n = .str .anonymous "m" ∨ ∃ a, n = .str (.str .anonymous "nanoProg") a

/-- a name of aux shape (an aux def or its equation) -/
def auxLike (n : Name) : Bool := isAuxName n || (auxNameOf? n).isSome

theorem auxNameOf_eq {n k : Name} (h : auxNameOf? n = some k) : (n = k.str "eq") ∧ (isAuxName k = true) := by
  unfold auxNameOf? at h
  split at h
  · rename_i m
    split at h
    · cases h; rename_i hm; exact ⟨rfl, hm⟩
    · cases h
  · cases h

/-! ## constants of a term -/

/-- the constants of a term (those `avoidC` looks at) -/
def cnsts : Expr → List Name
  | .const n _ => [n]
  | .app f a | .lam f a | .forallE f a => cnsts f ++ cnsts a
  | _ => []

theorem avoidC_iff {L : Name → Bool} : ∀ {e : Expr}, avoidC L e = true ↔ ∀ n ∈ cnsts e, L n = false
  | .const n _ => by simp [avoidC, cnsts]
  | .app f a | .lam f a | .forallE f a => by
    simp only [avoidC, Bool.and_eq_true, cnsts, List.mem_append, avoidC_iff (e := f), avoidC_iff (e := a)]
    exact ⟨fun h n hn => hn.elim (h.1 n) (h.2 n), fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩⟩
  | .bvar _ | .fvar _ _ | .sort _ | .letE .. | .lit _ | .proj .. => by simp [avoidC, cnsts]

/-- every constant satisfies `P` (mirrors `noC`) -/
def allCE (P : Name → Bool) : Expr → Bool
  | .const m _ => P m
  | .app f a => allCE P f && allCE P a
  | .lam t b => allCE P t && allCE P b
  | .forallE t b => allCE P t && allCE P b
  | .proj _ _ e => allCE P e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

theorem noC_of_allC' {P : Name → Bool} {n : Name} (hn : P n = true) :
    ∀ (e : Expr), allCE (fun m => !P m) e = true → noC n e = true
  | .const m _, h => by
    simp only [allCE, Bool.not_eq_true'] at h
    simp only [noC, bne_iff_ne, ne_eq]
    rintro rfl; rw [hn] at h; cases h
  | .app f a, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn f h.1, noC_of_allC' hn a h.2⟩
  | .lam t b, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn t h.1, noC_of_allC' hn b h.2⟩
  | .forallE t b, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn t h.1, noC_of_allC' hn b h.2⟩
  | .proj _ _ e, h => by simp only [allCE] at h; simp only [noC]; exact noC_of_allC' hn e h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit (.natVal _), _ | .lit (.byteArrayVal _), _ => by simp [noC]
  | .lit (.strVal _), h => by simp [allCE] at h
  | .letE _ _ _, h => by simp [allCE] at h

/-! ## argument spines -/

theorem lastArg_apps_bvar : ∀ (l : List Expr) (f : Expr), (∀ a ∈ l, ∃ i, a = .bvar i) →
    (Gen.lastArg f = none ∨ ∃ i, Gen.lastArg f = some (.bvar i)) →
    (Gen.lastArg (Engine.apps f l) = none ∨ ∃ i, Gen.lastArg (Engine.apps f l) = some (.bvar i))
  | [], _, _, h => h
  | a :: l, f, h, _ => by
    obtain ⟨i, rfl⟩ := h a (by simp)
    exact lastArg_apps_bvar l (.app f (.bvar i)) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Or.inr ⟨i, rfl⟩)

theorem bvarsE_bvar : ∀ n, ∀ a ∈ bvarsE n, ∃ i, a = .bvar i
  | 0, a, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · exact bvarsE_bvar n a h

theorem lastArg_apps_append (f : Expr) (l : List Expr) (x : Expr) :
    Gen.lastArg (Engine.apps f (l ++ [x])) = some x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih (.app f a)

theorem shOfE_trS : ∀ (s : Sh), shOfE (trS s) = some (wSh s) := by
  intro s
  induction s with
  | uw => decide +kernel
  | b8 => decide +kernel
  | big => decide +kernel
  | w32 => decide +kernel
  | huge => decide +kernel
  | any => decide +kernel
  | nt => decide +kernel
  | ls => decide +kernel
  | bf => decide +kernel
  | p a b iha ihb =>
    simp only [trS, shTy] at *
    have : trName "Prod" = Real.NanoDen.nm "Prod" := by decide +kernel
    simp [ExprSpec.apps, Real.tr, shOfE, this, iha, ihb, wSh]

/-! ## records: `itRK`, the table, the dedup fold -/

theorem inhE_trS (s : Sh) : inhE (trS s) = inhS s := by simp [inhE, shOfE_trS, inhS_w]

theorem itRK_it {t : Thm} {r : RK} (h : itRK t = some r) : ∃ s, r = .it s := by
  unfold itRK at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- the full table answers a fixed-prefix name from the prefix -/
theorem closeTab_pre (ph : List (Name × Head)) {n : Name} {hd : Head}
    (h : (Gen.fragPre ++ deqHeads).lookup n = some hd) : closeTab ph n = some hd := by
  show List.lookup n ((Gen.fragPre ++ deqHeads) ++ ph) = some hd
  rw [List.lookup_append, h]; rfl

/-- the fold step of `dedupRK` (a record whose group is already present is dropped) -/
def ddStep (acc : List RK) (x : RK) : List RK :=
  if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]

theorem dedupRK_eq (xs : List RK) : dedupRK xs = xs.foldl ddStep [] := rfl

theorem dd_prefix : ∀ (F acc : List RK), acc <+: F.foldl ddStep acc
  | [], _ => List.prefix_refl _
  | f :: F, acc => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (dd_prefix F _)
    unfold ddStep; split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

theorem dd_mem : ∀ (F acc : List RK), ∀ y ∈ F.foldl ddStep acc, y ∈ acc ∨ y ∈ F
  | [], _, y, h => .inl h
  | f :: F, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases dd_mem F _ y h with h | h
    · unfold ddStep at h; split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem dd_cover : ∀ (F acc : List RK), ∀ y ∈ F, ∃ z ∈ F.foldl ddStep acc, z.toG = y.toG
  | [], _, y, h => by simp at h
  | f :: F, acc, y, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∃ z ∈ ddStep acc y, z.toG = y.toG := by
        unfold ddStep; split
        · rename_i hd; obtain ⟨z, hz, e⟩ := List.any_eq_true.mp hd; exact ⟨z, hz, of_decide_eq_true e⟩
        · exact ⟨y, by simp, rfl⟩
      obtain ⟨z, hz, e⟩ := this
      exact ⟨z, (dd_prefix F _).subset hz, e⟩
    · exact dd_cover F _ y h

theorem flat_names : ∀ (l : List RK), (l.map RK.toG).flatten.map Ent.name = l.flatMap fun x => gNames x.toG
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons, flat_names l]; rfl

/-- the fragment's stored equations mention no program (`closeName`) constant -/
theorem fragEqs_close : Gen.fragEqs.all (fun q => allCE (fun m => !closeName m) q.1) = true := by decide +kernel

end Bridge.Close
