/- Bridge.Close.AvoidDef (PROGCK-ALT-C): the within-def avoidance (`hW` of `avoidP_genClose`). A def's records are
its `ite` records, its aux records in reversed `auxEqs` order, then one closing record (`.pd`, or `.lp` for a loop's
zero arm). An aux record avoids the names of itself, of its def's later aux records (`auxEqs_ord`), and of the
closing record. -/
import Bridge.Close.AvoidGen
import Bridge.Close.AvoidShape

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- the constants `avoidC` looks at -/
def csE : Expr → List Name
  | .const n _ => [n]
  | .app f a | .lam f a _ | .forallE f a _ => csE f ++ csE a
  | _ => []

theorem avoidC_iff {L : Name → Bool} : ∀ {e : Expr}, avoidC L e = true ↔ ∀ n ∈ csE e, L n = false
  | .const n _ => by simp [avoidC, csE]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [avoidC, Bool.and_eq_true, csE, List.mem_append, avoidC_iff (e := f), avoidC_iff (e := a)]
    exact ⟨fun h n hn => hn.elim (h.1 n) (h.2 n), fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩⟩
  | .bvar _ | .fvar _ _ | .sort _ | .letE .. | .lit _ | .proj .. => by simp [avoidC, csE]

theorem append_split {α : Type} {l1 l2 A B : List α} {x : α} (h : l1 ++ l2 = A ++ x :: B) :
    (∃ P1 P2, l1 = P1 ++ x :: P2 ∧ B = P2 ++ l2) ∨ (∃ Q1, l2 = Q1 ++ x :: B) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact .inr ⟨a', h2⟩
  · cases c' with
    | nil => simp only [List.nil_append] at h2; exact .inr ⟨[], by simp [h2]⟩
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨A, c', h1, rfl⟩

theorem filterMap_split {α β : Type} (f : α → Option β) : ∀ (l : List α) (A : List β) (x : β) (B : List β),
    l.filterMap f = A ++ x :: B → ∃ l1 a l2, l = l1 ++ a :: l2 ∧ f a = some x ∧ B = l2.filterMap f
  | [], A, x, B, h => by cases A <;> simp at h
  | a :: l, A, x, B, h => by
    rw [List.filterMap_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨l1, a', l2, e, hf, hB⟩ := filterMap_split f l A x B h
      exact ⟨a :: l1, a', l2, by rw [e]; rfl, hf, hB⟩
    | some y =>
      rw [hfa] at h
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], a, l, rfl, hfa, rfl⟩
      | cons z A =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨l1, a', l2, e, hf, hB⟩ := filterMap_split f l A x B h.2
        exact ⟨a :: l1, a', l2, by rw [e]; rfl, hf, hB⟩

theorem itRK_it {t : Thm} {r : RK} (h : itRK t = some r) : ∃ s, r = .it s := by
  unfold itRK at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- an aux/cases record's avoidance from its shapes and its right side -/
theorem avoidP_of {L : Name → Bool} {r : RK} {rhs : Expr} (hS : ShapeAv L r) (hr : r.rhs? = some rhs)
    (hrhs : avoidC L rhs = true) : AvoidP L r := by
  cases r with
  | aux t k h => simp only [RK.rhs?, Option.some.injEq] at hr; subst hr; exact ⟨hS.1, hS.2, hrhs⟩
  | cs envTs A B S rhs' a0 b0 k n h =>
    simp only [RK.rhs?, Option.some.injEq] at hr; subst hr
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hrhs⟩
  | _ => simp [RK.rhs?] at hr

/-- **the within-def core**: `I` (the `ite` records), the aux records of `auxEqs` in reverse, then a closing record
`last` whose names every aux right side avoids, and which avoids its own names -/
theorem within_core (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (i : Nat) (Γ : List Sh) (b : X)
    (I : List RK) (last : RK) (hI : ∀ x ∈ I, ∃ s, x = .it s) (hb : avoidX auxLike b = true)
    (hcl : ∀ n ∈ recNames (((auxEqs sig kf d i Γ b).reverse.filterMap thmRK ++ [last]).map RK.toG), closeName n = true)
    (hlr : ∀ t ∈ auxEqs sig kf d i Γ b, auxNameOf? t.n ≠ none →
      avoidC (fun n => (gNames last.toG).contains n) t.rhs = true)
    (hlast : AvoidP (fun n => (gNames last.toG).contains n) last) :
    ∀ Aj x Bj, I ++ ((auxEqs sig kf d i Γ b).reverse.filterMap thmRK ++ [last]) = Aj ++ x :: Bj →
      AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x := by
  intro Aj x Bj h
  rcases append_split h with ⟨P1, P2, hI', -⟩ | ⟨Q1, hQ⟩
  · obtain ⟨s, rfl⟩ := hI x (hI' ▸ List.mem_append_right _ List.mem_cons_self)
    trivial
  rcases append_split hQ with ⟨P1, P2, hT, hB⟩ | ⟨Q2, hl⟩
  · -- an aux record
    obtain ⟨R1, t, R2, eR, ht, hP2⟩ := filterMap_split thmRK _ P1 x P2 hT
    have htm : t ∈ auxEqs sig kf d i Γ b := List.mem_reverse.mp (eR ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨k, hk, hr, hgn⟩ := thmRK_form ht
    have hNo : NoPre (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) := fun n hn => by
      refine hcl n ?_
      obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp (List.contains_iff_mem.mp hn)
      refine mem_recNames_map.mpr ⟨y, ?_, hny⟩
      rw [hQ]
      exact List.mem_append_right _ hy
    refine avoidP_of (thmRK_shapes hNo sig kf d i Γ b t htm x ht) hr (avoidC_iff.mpr fun n hn => ?_)
    -- `n` is a constant of `t.rhs`; it is no name of `x`, of the later aux records, or of `last`
    have hPW := auxEqs_ord sig kf d i Γ b hb
    have eA : auxEqs sig kf d i Γ b = R2.reverse ++ t :: R1.reverse := by
      have := congrArg List.reverse eR; simpa using this
    have hhn : auxNameOf? t.n ≠ none := by rw [hk]; simp
    have hav : ∀ t' ∈ t :: R2, auxNameOf? t'.n ≠ none → avoidC (recL t') t.rhs = true := by
      intro t' ht' hn'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact hPW.2 t' htm hn' hhn
      · have hp := hPW.1
        rw [eA] at hp
        exact (List.pairwise_append.mp hp).2.2 t' (List.mem_reverse.mpr ht') t List.mem_cons_self hn' hhn
    cases hc : (recNames ((x :: Bj).map RK.toG)).contains n
    · rfl
    · exfalso
      obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp (List.contains_iff_mem.mp hc)
      rw [hB, hP2] at hy
      -- `y` is `x`, a later aux record, or `last`
      have key : ∀ t' ∈ t :: R2, ∀ r, thmRK t' = some r → n ∈ gNames r.toG → False := by
        intro t' ht' r hr' hn'
        obtain ⟨k', hk', -, hg'⟩ := thmRK_form hr'
        have := avoidC_iff.mp (hav t' ht' (by rw [hk']; simp)) n hn
        rw [hg'] at hn'
        simp only [recL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, hk', Option.some.injEq] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'
        rcases hn' with rfl | rfl
        · exact this.2 rfl
        · exact this.1 rfl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact key t List.mem_cons_self y ht hny
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨t', ht', hr'⟩ := List.mem_filterMap.mp hy
        exact key t' (List.mem_cons_of_mem _ ht') y hr' hny
      · simp only [List.mem_singleton] at hy; subst hy
        have := avoidC_iff.mp (hlr t htm hhn) n hn
        rw [List.contains_iff_mem.mpr hny] at this; cases this
  · -- the closing record
    have : x = last ∧ Bj = [] := by
      cases Q2 with
      | nil => simp only [List.nil_append, List.cons.injEq] at hl; exact ⟨hl.1.symm, hl.2.symm⟩
      | cons y Q2 => simp at hl
    obtain ⟨rfl, rfl⟩ := this
    refine AvoidP.mono (fun n hn => ?_) hlast
    simpa [recNames] using hn

/-! ## the `.pd` closing record -/

/-- name depth -/
def ndep : Name → Nat
  | .anonymous => 0
  | .str p _ => ndep p + 1
  | .num p _ => ndep p + 1

/-- the program's name roots (`closeName`'s first case) -/
def ProgRoot (d : Name) : Prop := ∃ r, nameRoot d = some r ∧ ["nanoProg", "m", "k", "kb"].contains r = true

theorem progRoot_str {d : Name} (h : ProgRoot d) (s : String) : ProgRoot (d.str s) := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, ?_, hc⟩
  cases d with
  | anonymous => simp [nameRoot] at hr
  | str p s' => simpa [nameRoot] using hr
  | num p k => simpa [nameRoot] using hr

theorem closeName_of {d : Name} (h : ProgRoot d) : closeName d = true := by
  obtain ⟨r, hr, hc⟩ := h
  unfold closeName; rw [hr]; simp only [Bool.or_eq_true, hc, true_or]

theorem isAt_root {d : Name} (h : ProgRoot d) {j : Nat} {a : Name} (ha : IsAt d j a) : ProgRoot a := by
  rcases ha with rfl | rfl | rfl <;> exact progRoot_str (progRoot_str h _) _

/-- the closing record's names -/
def pdL (d : Name) (n : Name) : Bool := n == d || n == d.str "eq"

theorem pdL_isAt {d : Name} {j : Nat} {a : Name} (ha : IsAt d j a) : pdL d a = false ∧ pdL d (a.str "eq") = false := by
  have hd : ndep a = ndep d + 2 := by rcases ha with rfl | rfl | rfl <;> simp [kname, kbname, ndep]
  simp only [pdL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_, fun e => ?_⟩ <;>
    have := congrArg ndep e <;> (try simp only [ndep] at this) <;> omega

theorem fixOff_pdL {d : Name} (h : ProgRoot d) : FixOff (pdL d) := fun s hs => by
  have hf := List.all_eq_true.mp fixS_pre s hs
  simp only [pdL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor <;> intro e
  · rw [e, closeName_of h] at hf; cases hf
  · rw [e, closeName_of (progRoot_str h _)] at hf; cases hf

/-- the aux right sides avoid the closing record's names, when the body does not mention them -/
theorem auxRhs_pdL (sig : String → Option (List Sh × Sh)) (kf : Nat) {d : Name} (hd : ProgRoot d) {i : Nat}
    {Γ : List Sh} {b : X} (hb : avoidX (pdL d) b = true) :
    ∀ t ∈ auxEqs sig kf d i Γ b, auxNameOf? t.n ≠ none → avoidC (pdL d) t.rhs = true := by
  intro t ht hn
  obtain ⟨q, Γ', y, e, -, -, hy⟩ := auxEqs_rhs sig kf d i Γ b t ht hn
  rw [e]
  exact avoidC_N_from (fixOff_pdL hd) (fun p _ => ⟨(pdL_isAt (isAt_kname d p)).1,
    fun tg => (pdL_isAt (isAt_kbname d p tg)).1⟩) q Γ' y (Nat.le_refl _) (hy _ hb)

theorem pdL_eq (ps : List Sh) (res : Sh) (b : X) (d : Name) (h : ReducibilityHint) :
    (fun n => (gNames (RK.pd ps res b d (d.str "eq") h).toG).contains n) = pdL d := by
  funext n; simp only [RK.toG, gNames, Ent.name, pdL, List.map_cons, List.map_nil]
  by_cases h1 : n = d <;> by_cases h2 : n = d.str "eq" <;> simp_all

/-- **the within-def avoidance of a non-loop def** -/
theorem within_pd (sig : String → Option (List Sh × Sh)) (kf : Nat) {d : Name} (hd : ProgRoot d) (Γ : List Sh)
    (b : X) (ps : List Sh) (res : Sh) (hint : ReducibilityHint) (hb1 : avoidX auxLike b = true)
    (hb2 : avoidX (pdL d) b = true) :
    ∀ Aj x Bj, (auxEqs sig kf d 0 Γ b).filterMap itRK ++
        ((auxEqs sig kf d 0 Γ b).reverse.filterMap thmRK ++ [.pd ps res b d (d.str "eq") hint]) = Aj ++ x :: Bj →
      AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x := by
  have hR := (auxNames_spec sig kf d 0 Γ b).2
  refine within_core sig kf d 0 Γ b _ _ (fun x hx => by
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx; exact itRK_it ht) hb1 (fun n hn => ?_)
    (by rw [pdL_eq]; exact auxRhs_pdL sig kf hd hb2) (by
      rw [pdL_eq]
      exact ⟨hb2, fun j => ⟨(pdL_isAt (isAt_kname d j)).1, fun tg => (pdL_isAt (isAt_kbname d j tg)).1⟩⟩)
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hn
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t, ht, hr⟩ := List.mem_filterMap.mp hy
    obtain ⟨k, hk, -, hg⟩ := thmRK_form hr
    obtain ⟨j, -, -, hJ⟩ := hR k (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mp ht, hk⟩)
    have hkr := isAt_root hd hJ
    rw [hg] at hny
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hny
    rcases hny with rfl | rfl
    · exact closeName_of hkr
    · rw [(auxNameOf_some hk).1]; exact closeName_of (progRoot_str hkr _)
  · simp only [List.mem_singleton] at hy; subst hy
    simp only [RK.toG, gNames, Ent.name, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hny
    rcases hny with rfl | rfl
    · exact closeName_of hd
    · exact closeName_of (progRoot_str hd _)

/-- a fuel-loop body (`defRecs`' loop branch) -/
def IsLoopB (b : X) : Prop :=
  ∃ ls Mo fi z T0 s, b = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)

/-- **the within-def avoidance over `defRecs`** (`hW` of `avoidP_genClose`): for a non-loop def, from the body
mentioning no aux-shaped name and not the def's own names; a loop def's records (`hloop`) are ALT-B's -/
theorem within_defRecs (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X)
    (hd : ProgRoot (trName e.1))
    (hbody : ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → ¬ IsLoopB b →
      avoidX auxLike b = true ∧ avoidX (pdL (trName e.1)) b = true)
    (hloop : ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → IsLoopB b →
      ∀ Aj x Bj, defRecs sig kf e = Aj ++ x :: Bj →
        AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x) :
    ∀ Aj x Bj, defRecs sig kf e = Aj ++ x :: Bj →
      AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x := by
  intro Aj x Bj h
  cases hs : sigTy e.2.1 with
  | none => simp [defRecs, hs] at h
  | some p =>
    obtain ⟨ps, res⟩ := p
    cases hb : strip ps.length e.2.2 with
    | none => simp [defRecs, hs, hb] at h
    | some b =>
      by_cases hl : IsLoopB b
      · exact hloop ps res b hs hb hl Aj x Bj h
      · obtain ⟨hb1, hb2⟩ := hbody ps res b hs hb hl
        have e' : defRecs sig kf e = (auxEqs sig kf (trName e.1) 0 ps.reverse b).filterMap itRK ++
            ((auxEqs sig kf (trName e.1) 0 ps.reverse b).reverse.filterMap thmRK ++
              [.pd ps res b (trName e.1) ((trName e.1).str "eq") (.regular 1)]) := by
          unfold defRecs; rw [hs]; simp only; rw [hb]; simp only
          split
          · exact absurd ⟨_, _, _, _, _, _, rfl⟩ hl
          · simp only [List.append_assoc]
        rw [e'] at h
        exact within_pd sig kf hd _ b ps res _ hb1 hb2 Aj x Bj h

end Bridge.Close
