/- Bridge.Close.Stored (PROGCK-ALT-A): every program equation (`allEqs kf o`) is a prelude base `ite` equation or a
theorem record of `groupsOf kf o`, from `progOkB` alone. Replaces the `ProgCk` conjunct
`(allEqs kf o).all (basePreEqs.contains · || thmIn R ·)`. -/
import Bridge.Close.Orig

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- `x` stores the theorem `t` -/
def HasT (x : RK) (t : Thm) : Prop := ∃ pf, Ent.t t.n t.stmt pf ∈ x.toG

theorem apps_snoc : ∀ (as : List Expr) (f a : Expr), Engine.apps f (as ++ [a]) = .app (Engine.apps f as) a
  | [], _, _ => rfl
  | b :: as, f, a => apps_snoc as (.app f b) a

theorem bvarsE_last : ∀ n, ∃ L, bvarsE (n + 1) = L ++ [.bvar 0]
  | 0 => ⟨[], rfl⟩
  | n + 1 => by
    obtain ⟨L, hL⟩ := bvarsE_last n
    exact ⟨.bvar (n + 1) :: L, by rw [show bvarsE (n + 2) = .bvar (n + 1) :: bvarsE (n + 1) from rfl, hL]; rfl⟩

theorem pmk_aux (name : Name) : ∀ n, ((Gen.lastArg (Engine.apps (.const name []) (bvarsE n))).bind Gen.pmkArgs?) = none
  | 0 => rfl
  | n + 1 => by
    obtain ⟨L, hL⟩ := bvarsE_last n
    rw [hL, apps_snoc]; rfl

theorem thm_aux {name : Name} {a h : String} (hn : name = .str (.str .anonymous a) h) (ha : a = "k" ∨ a = "kb")
    (Ts : List Sh) (S : Sh) (rhs : Expr) : ∃ x, thmRK (auxThm name Ts S rhs) = some x ∧ HasT x (auxThm name Ts S rhs) := by
  have hk : Gen.auxName? (auxThm name Ts S rhs).n = some name := by
    subst hn; rcases ha with rfl | rfl <;> rfl
  have hp := pmk_aux name Ts.length
  unfold thmRK
  rw [hk]; simp only
  rw [show (auxThm name Ts S rhs).lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, hp]
  exact ⟨_, rfl, .bvar 0, by simp [RK.toG]⟩

theorem thm_cases {name : Name} {a h : String} (hn : name = .str (.str .anonymous a) h) (ha : a = "k")
    (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    ∃ x, thmRK (casesThm name Γ l r S rhs) = some x ∧ HasT x (casesThm name Γ l r S rhs) := by
  have hk : Gen.auxName? (casesThm name Γ l r S rhs).n = some name := by subst hn; subst ha; rfl
  have hp : (Gen.lastArg (casesThm name Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
      Gen.pmkArgs? = _
    rw [apps_snoc]; rfl
  unfold thmRK
  rw [hk]; simp only
  rw [hp]; simp only
  refine ⟨_, rfl, .bvar 0, ?_⟩
  have hT : (casesThm name Γ l r S rhs).Ts = (Γ.map trS).reverse ++ [trS l, trS r] := by
    simp [casesThm, List.map_cons, List.reverse_cons]
  have htake : (casesThm name Γ l r S rhs).Ts.take ((casesThm name Γ l r S rhs).Ts.length - 2) =
      (Γ.map trS).reverse := by
    rw [hT]; simp
  rw [htake]
  simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false]
  right
  have : csStmt (Γ.map trS).reverse (trS l) (trS r) (casesThm name Γ l r S rhs).S (casesThm name Γ l r S rhs).rhs
      name = (casesThm name Γ l r S rhs).stmt := by
    simp only [csStmt, Thm.stmt, hT, List.length_reverse, List.length_map]
    rfl
  rw [this]

/-- the aux equations: an `ite` instance whose `ite_lt` sibling is there too, or an aux / cases equation stored by
its `thmRK` record -/
def Q (L : List Thm) (t : Thm) : Prop :=
  (∃ s, t ∈ iteThms s ∧ iteLtT s ∈ L) ∨ ∃ x, thmRK t = some x ∧ HasT x t

theorem Q_mono {L L' : List Thm} (h : ∀ u ∈ L, u ∈ L') {t : Thm} : Q L t → Q L' t
  | .inl ⟨s, h1, h2⟩ => .inl ⟨s, h1, h _ h2⟩
  | .inr h' => .inr h'

theorem kname_form (Γ : List Sh) (e : X) : ∃ h, kname Γ e = .str (.str .anonymous "k") h := ⟨_, rfl⟩
theorem kbname_form (Γ : List Sh) (e : X) (tag : Bool) : ∃ h, kbname Γ e tag = .str (.str .anonymous "kb") h :=
  ⟨_, rfl⟩

theorem aux_cls (sig : String → Option (List Sh × Sh)) (k : Nat) :
    ∀ (Γ : List Sh) (e : X), ∀ t ∈ auxEqs sig k Γ e, Q (auxEqs sig k Γ e) t := by
  intro Γ e
  induction Γ, e using auxEqs.induct with
  | case1 Γ nd T v b ihv ihb =>
    intro t ht
    have sub : ∀ L : List Thm, ∀ u ∈ L, u ∈ auxEqs sig k Γ v ++ L := fun L u hu => List.mem_append_right _ hu
    rw [auxEqs] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · exact Q_mono (fun u hu => List.mem_append_left _ hu) (ihv t ht)
    · split at ht
      · rename_i sv hsv
        split at ht
        · rename_i sb hsb
          rcases List.mem_cons.mp ht with rfl | ht
          · obtain ⟨h, hh⟩ := kname_form Γ (.lt nd T v b)
            exact .inr (thm_aux hh (.inl rfl) _ _ _)
          · exact Q_mono (fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ hu)) (ihb sv t ht)
        · simp at ht
      · simp at ht
  | case2 Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro t ht
    rw [auxEqs] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · exact Q_mono (fun u hu => List.mem_append_left _ hu) (ihv t ht)
    · split at ht
      · rename_i l r hlr
        split at ht
        · rename_i sb hsb
          rcases List.mem_cons.mp ht with rfl | ht
          · obtain ⟨h, hh⟩ := kname_form Γ
              (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)))
            exact .inr (thm_cases hh rfl _ _ _ _ _)
          · exact Q_mono (fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ hu)) (ihb l r t ht)
        · simp at ht
      · simp at ht
  | case3 Γ ls A c d tt f ihc ihd iht ihf =>
    intro t ht
    rw [auxEqs] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact Q_mono (fun u hu => List.mem_append_left _ (List.mem_append_left _ hu)) (ihc t ht)
      · exact Q_mono (fun u hu => List.mem_append_left _ (List.mem_append_right _ hu)) (ihd t ht)
    · split at ht
      · rename_i s hs
        have lift : ∀ u, u ∈ iteThms s ++ auxEqs sig k Γ tt ++ auxEqs sig k Γ f →
            u ∈ auxEqs sig k Γ c ++ auxEqs sig k Γ d ++
              (auxThm (kbname Γ (.app (.app (.app (.app (.app (.c "ite" ls) A) c) d) tt) f) true) Γ s (N Γ tt) ::
               auxThm (kbname Γ (.app (.app (.app (.app (.app (.c "ite" ls) A) c) d) tt) f) false) Γ s (N Γ f) ::
               (iteThms s ++ auxEqs sig k Γ tt ++ auxEqs sig k Γ f)) :=
          fun u hu => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
        rcases List.mem_cons.mp ht with rfl | ht
        · obtain ⟨h, hh⟩ := kbname_form Γ (.app (.app (.app (.app (.app (.c "ite" ls) A) c) d) tt) f) true
          exact .inr (thm_aux hh (.inr rfl) _ _ _)
        rcases List.mem_cons.mp ht with rfl | ht
        · obtain ⟨h, hh⟩ := kbname_form Γ (.app (.app (.app (.app (.app (.c "ite" ls) A) c) d) tt) f) false
          exact .inr (thm_aux hh (.inr rfl) _ _ _)
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact .inl ⟨s, ht, lift _ (List.mem_append_left _ (List.mem_append_left _ (by simp [iteThms])))⟩
          · exact Q_mono (fun u hu => lift _ (List.mem_append_left _ (List.mem_append_right _ hu))) (iht t ht)
        · exact Q_mono (fun u hu => lift _ (List.mem_append_right _ hu)) (ihf t ht)
      · simp at ht
  | case4 Γ f a hnc hni ihf iha =>
    intro t ht
    have e : auxEqs sig k Γ (.app f a) = auxEqs sig k Γ f ++ auxEqs sig k Γ a := by
      rw [auxEqs] <;> assumption
    rw [e] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · exact Q_mono (fun u hu => List.mem_append_left _ hu) (ihf t ht)
    · exact Q_mono (fun u hu => List.mem_append_right _ hu) (iha t ht)
  | case5 e Γ h1 h2 h3 h4 =>
    intro t ht
    have : auxEqs sig k Γ e = [] := by
      rw [auxEqs] <;> assumption
    rw [this] at ht; simp at ht

/-! ## `ite` instances at a pair shape: the `.it` group -/

theorem trS_p (a b : Sh) : trS (.p a b) = Engine.apps (.const (trName "Prod") [.zero, .zero]) [trS a, trS b] := rfl

theorem shOfE_trS : ∀ s : Sh, shOfE (trS s) = some s
  | .uw => rfl
  | .nt => rfl
  | .ls => rfl
  | .bf => rfl
  | .p a b => by
    rw [trS_p]
    show shOfE (.app (.app (.const (trName "Prod") [.zero, .zero]) (trS a)) (trS b)) = _
    unfold shOfE
    simp only [shOfE_trS a, shOfE_trS b]
    rfl

theorem itRK_lt (a b : Sh) : itRK (iteLtT (.p a b)) = some (.it (.p a b)) := by
  unfold itRK
  show (match shOfE (iteLtT (.p a b)).S with
    | some (.p a b) => some (RK.it (.p a b))
    | _ => none) = _
  rw [show (iteLtT (.p a b)).S = trS (.p a b) from rfl, shOfE_trS]

theorem it_has {s : Sh} {t : Thm} (ht : t ∈ iteThms s) : HasT (.it s) t :=
  ⟨.bvar 0, by
    simp only [RK.toG, iteRecs, List.map_map, List.mem_map]
    exact ⟨t, ht, rfl⟩⟩

theorem base_or_it {s : Sh} {t : Thm} (ht : t ∈ iteThms s) :
    basePreEqs.contains t = true ∨ ∃ a b, s = .p a b := by
  cases s with
  | p a b => exact .inr ⟨a, b, rfl⟩
  | _ =>
    left; apply List.contains_iff_mem.mpr
    simp only [basePreEqs, List.mem_flatMap]
    exact ⟨_, by simp, ht⟩

/-! ## the main lemma -/

theorem lp_has {nS : String} {rest : List Sh} {res : Sh} {z s : X} {sAux : List RK} {hint : ReducibilityHint}
    {x : RK} (hx : x ∈ sAux) {t : Thm} (h : HasT x t) : HasT (.lp nS rest res z s sAux hint) t := by
  obtain ⟨pf, hm⟩ := h
  refine ⟨pf, ?_⟩
  simp only [RK.toG, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map]
  exact .inr (.inl ⟨_, ⟨x, hx, rfl⟩, hm⟩)

/-- a record list `D` holding the `.it` groups and the `thmRK` records of `auxEqs Γ b` stores every one of its
equations that is not a base `ite` equation -/
theorem aux_stored {sig : String → Option (List Sh × Sh)} {kf : Nat} {D : List RK} {Γ : List Sh} {b : X} {t : Thm}
    (ht : t ∈ auxEqs sig kf Γ b)
    (hit : ∀ a c, iteLtT (.p a c) ∈ auxEqs sig kf Γ b → RK.it (.p a c) ∈ D)
    (hthm : ∀ u ∈ auxEqs sig kf Γ b, ∀ x, thmRK u = some x → ∃ y ∈ D, (HasT x u → HasT y u)) :
    basePreEqs.contains t = true ∨ ∃ x ∈ D, HasT x t := by
  rcases aux_cls sig kf Γ b t ht with ⟨s, hts, hlt⟩ | ⟨x, hx, hh⟩
  · rcases base_or_it hts with h | ⟨a, c, rfl⟩
    · exact .inl h
    · exact .inr ⟨_, hit a c hlt, it_has hts⟩
  · obtain ⟨y, hy, hyh⟩ := hthm t ht x hx
    exact .inr ⟨y, hy, hyh hh⟩

/-- a def's records store each of its equations that is not a base `ite` equation -/
theorem def_stored (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X) :
    ∀ t ∈ defEqs sig kf (n, ty, val), basePreEqs.contains t = true ∨ ∃ x ∈ defRecs sig kf (n, ty, val), HasT x t := by
  intro t ht0
  have ht := ht0
  unfold defEqs at ht
  unfold defRecs
  simp only at ht ⊢
  cases hs : sigTy ty with
  | none => rw [hs] at ht; simp at ht
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at ht; simp only at ht ⊢
    cases hb : strip ps.length val with
    | none => rw [hb] at ht; simp at ht
    | some b =>
      rw [hb] at ht; simp only at ht ⊢
      split
      · rename_i ls Mo fi z T s
        split at ht
        rotate_left
        · rename_i hx; exact (hx _ _ _ _ _ _ rfl).elim
        rename_i heq
        cases heq
        by_cases hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt
        · rw [if_pos hc] at ht ⊢
          obtain ⟨hfi, hhd⟩ := hc
          cases ps with
          | nil => simp at hhd
          | cons p rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hfi
            subst hfi
            obtain ⟨tz, tsu, aux, hde, hzn, hsn, hzs, hss⟩ := defEqs_loop sig kf n ty val rest res ls Mo T z s hs hb
            have h2 := hde
            unfold defEqs at h2; simp only at h2; rw [hs] at h2; simp only at h2; rw [hb] at h2; simp only at h2
            rw [if_pos ⟨rfl, rfl⟩] at h2
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
            obtain ⟨-, -, ea⟩ := h2
            rw [hde] at ht0
            rcases List.mem_cons.mp ht0 with rfl | ht0
            · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, .bvar 0, by rw [hzn, hzs]; simp [RK.toG]⟩
            rcases List.mem_cons.mp ht0 with rfl | ht0
            · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, .bvar 0, by rw [hsn, hss]; simp [RK.toG]⟩
            rw [← ea] at ht0
            rcases List.mem_append.mp ht0 with ht' | ht'
            · exact aux_stored ht'
                (fun a c hl => List.mem_append_left _ (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨_, List.mem_append_left _ hl, itRK_lt a c⟩)))
                (fun u hu x hx => ⟨x, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_filterMap.mpr ⟨u, List.mem_reverse.mpr hu, hx⟩)), id⟩)
            · exact aux_stored ht'
                (fun a c hl => List.mem_append_left _ (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨_, List.mem_append_right _ hl, itRK_lt a c⟩)))
                (fun u hu x hx => ⟨_, List.mem_append_right _ List.mem_cons_self,
                  fun h => lp_has (List.mem_filterMap.mpr ⟨u, List.mem_reverse.mpr hu, hx⟩) h⟩)
        · rw [if_neg hc] at ht; simp at ht
      · rename_i hnl
        split at ht
        · exact absurd rfl (hnl _ _ _ _ _ _)
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, .bvar 0, by
              simp only [RK.toG, List.mem_cons]; right; left; rfl⟩
          · exact aux_stored ht
              (fun a c hl => List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, hl, itRK_lt a c⟩)))
              (fun u hu x hx => ⟨x, List.mem_append_left _ (List.mem_append_right _
                (List.mem_filterMap.mpr ⟨u, List.mem_reverse.mpr hu, hx⟩)), id⟩)

theorem thmIn_of {kf : Nat} {o : List (String × X × X)} {x : RK} (hx : x ∈ o.flatMap (defRecs (sigOf o) kf))
    {t : Thm} (h : HasT x t) : thmIn (groupsOf kf o) t = true := by
  obtain ⟨g, hg, rfl⟩ := gen_mem hx
  obtain ⟨pf, hm⟩ := h
  exact List.any_eq_true.mpr ⟨_, hg, List.any_eq_true.mpr ⟨_, hm, by simp⟩⟩

/-- **every program equation is stored** -/
theorem stored_rec {kf : Nat} {o : List (String × X × X)} :
    ∀ t ∈ allEqs kf o, (basePreEqs.contains t || thmIn (groupsOf kf o) t) = true := by
  intro t htm
  rw [Bool.or_eq_true]
  obtain ⟨⟨n, ty, val⟩, he, ht⟩ := List.mem_flatMap.mp htm
  rcases def_stored (sigOf o) kf n ty val t ht with h | ⟨x, hx, hh⟩
  · exact .inl h
  · exact .inr (thmIn_of (List.mem_flatMap.mpr ⟨_, he, hx⟩) hh)

end Bridge.Close
