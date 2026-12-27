/- Bridge.Close.FullLpSite: `lpCtx_ite` / `lpCtx_iteZ`: `AuxIte` of a loop's succ arm (`lpParts_ctx`'s `hite`) and zero arm. -/
import Bridge.Close.FullLpT

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Close.NokC Bridge.GenCases Bridge.GenR

section AuxIteSec
variable (sig : String → Option (List Sh × Sh)) (kf : Nat)

theorem auxIte_app {i : Nat} {Γ : List Sh} {g a : X} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") (hg : (ExprSpec.spine g).1 = .c n ls) :
    AuxIte sig kf i Γ (.app g a) = (AuxIte sig kf (i + 1) Γ g ∧ AuxIte sig kf (i + 1 + size g) Γ a) := by
  refine AuxIte.eq_4 sig kf i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

theorem auxIte_inert : ∀ (x : X) (i : Nat) (Γ : List Sh), inert x = true → AuxIte sig kf i Γ x
  | .bv _, _, _, _ => by simp [AuxIte]
  | .c _ _, _, _, _ => by simp [AuxIte]
  | .nat _, _, _, _ => by simp [AuxIte]
  | .lam _ _, _, _, _ => by simp [AuxIte]
  | .pi _ _, _, _, _ => by simp [AuxIte]
  | .lt .., _, _, h => by simp [inert] at h
  | .app f a, i, Γ, h => by
    simp only [inert, Bool.and_eq_true] at h
    rw [AuxIte.eq_4 _ _ _ _ _ _ (fun ls A B a1 v t t1 b hf _ => by subst hf; simp [inert] at h)
      (fun ls T c dd t hf => by subst hf; simp [inert] at h)]
    exact ⟨auxIte_inert f _ _ h.1, auxIte_inert a _ _ h.2⟩

theorem auxIte_spine {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite") :
    ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls → (∀ i, AuxIte sig kf i Γ g) →
      (∀ a ∈ as, ∀ i, AuxIte sig kf i Γ a) → ∀ i, AuxIte sig kf i Γ (ExprSpec.apps g as)
  | [], g, _, hg, _ => hg
  | a :: as, g, hg, hG, hA => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    refine auxIte_spine hn as (.app g a) hg' (fun i => ?_) (fun b hb => hA b (List.mem_cons_of_mem _ hb))
    rw [auxIte_app sig kf hn hg]
    exact ⟨hG _, hA a List.mem_cons_self _⟩

theorem auxIte_call {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (as : List X) (hA : ∀ a ∈ as, ∀ i, AuxIte sig kf i Γ a) : ∀ i, AuxIte sig kf i Γ (ExprSpec.apps (.c n ls) as) :=
  auxIte_spine sig kf hn as (.c n ls) rfl (fun i => by simp [AuxIte]) hA

/-- the recursion hypothesis of the main induction -/
def RecA (k : Nat) : Prop :=
  ∀ (i : Nat) (Γ : List Sh) (y : X) (s : Sh), xsh sig k Γ y = some s → noNC y = true → AuxIte sig kf i Γ y

theorem auxIte_cond {k : Nat} (rec : RecA sig kf k) {Γ : List Sh} {c dd : X}
    (hic : iteCond (xsh sig k Γ) c dd = true) (hnc : noNC c = true) : ∀ i, AuxIte sig kf i Γ c := by
  have he := GenIte.apps_spine c
  unfold iteCond at hic
  generalize hsp : ExprSpec.spine c = sp at hic he
  split at hic
  · rename_i ls T I a b
    subst he
    simp only [decide_eq_true_eq] at hic
    refine auxIte_call sig kf (by decide) _ ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hna : ∀ y ∈ [T, I, a, b], noNC y = true := fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
    rcases hic with ⟨-, rfl, rfl, -, h1, h2⟩ | ⟨-, rfl, rfl, -, h1, h2⟩ <;>
      rcases hx with rfl | rfl | rfl | rfl
    all_goals first
      | exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert, U])
      | exact fun i => rec i Γ _ _ h1 (hna _ (by simp))
      | exact fun i => rec i Γ _ _ h2 (hna _ (by simp))
  · rename_i ls Bo q tt
    subst he
    have hq := GenIte.apps_spine q
    generalize hsq : ExprSpec.spine q = sq at hic hq
    split at hic
    · rename_i ls' T I a b
      subst hq
      simp only [decide_eq_true_eq] at hic
      obtain ⟨-, rfl, rfl, -, -, hc2⟩ := hic
      have hna : ∀ y ∈ [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b], .c "Bool.true" []], noNC y = true :=
        fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
      have hqa : ∀ i, AuxIte sig kf i Γ (ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b]) := by
        have hnq := hna (ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b]) (by simp)
        refine auxIte_call sig kf (by decide) _ ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have hnb : ∀ y ∈ [T, I, a, b], noNC y = true := fun y hy => Bridge.Gen.InferN.noNC_arg hnq hy
        rcases hc2 with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ <;>
          rcases hx with rfl | rfl | rfl | rfl
        all_goals first
          | exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert, U, ExprSpec.apps, ExprSpec.beqInstU])
          | exact fun i => rec i Γ _ _ h1 (hnb _ (by simp))
          | exact fun i => rec i Γ _ _ h2 (hnb _ (by simp))
      refine auxIte_call sig kf (by decide) _ ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert])
      · exact hqa
      · exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert])
    · cases hic
  · cases hic

set_option maxHeartbeats 4000000 in
theorem auxIte_app_case (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) {k : Nat} (hk : k + 1 ≤ kf)
    (rec : RecA sig kf k) {i : Nat} {Γ : List Sh} {e : X} {s : Sh}
    (hxs : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) : AuxIte sig kf i Γ e := by
  have he := GenIte.apps_spine e
  unfold xshApp at hxs
  generalize hsp : ExprSpec.spine e = sp at hxs he
  split at hxs
  case h_1 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl, -⟩ := hc
      exact auxIte_call sig kf (by decide) _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert])) i
    · cases hxs
  case h_2 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact auxIte_call sig kf (by decide) _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert])) i
    · cases hxs
  case h_4 ls A B a b =>
    subst he
    split at hxs
    · rename_i sa sb ha' hb'
      split at hxs
      · rename_i hc; obtain ⟨rfl, rfl, rfl, -, -⟩ := hc
        have hna : ∀ y ∈ [shTy sa, shTy sb, a, b], noNC y = true := fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
        refine auxIte_call sig kf (by decide) _ ?_ i
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact fun i => auxIte_inert sig kf _ _ _ (inert_shTy _)
        · exact fun i => auxIte_inert sig kf _ _ _ (inert_shTy _)
        · exact fun i => rec i Γ _ _ ha' (hna _ (by simp))
        · exact fun i => rec i Γ _ _ hb' (hna _ (by simp))
      · cases hxs
    · cases hxs
  case h_5 ls A B Mo v T1 T2 body =>
    subst he
    split at hxs
    · rename_i l r hv
      split at hxs
      · rename_i hc
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le hxs kf (by omega)
        have hncv : noNC v = true := by simp [ExprSpec.apps, noNC] at hnc; simp [hnc]
        have hncb : noNC body = true := by simp [ExprSpec.apps, noNC] at hnc; simp [hnc]
        show AuxIte sig kf i Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)))
        rw [AuxIte.eq_2]
        simp only [hv', hb']
        exact ⟨rec _ Γ v _ hv hncv, rec _ _ body _ hxs hncb⟩
      · cases hxs
    · cases hxs
  case h_6 => subst he; simp [ExprSpec.apps, noNC, outside] at hnc
  case h_7 ls T =>
    subst he
    split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact auxIte_call sig kf (by decide) _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert])) i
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
      · rename_i t1 t2 t3 ins a b _ _ _ _ _ _ _
        split at hxs
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, ha', hb'⟩ := hc
          cases hxs
          have hna : ∀ y ∈ [U, U, U, ExprSpec.apps (.c i1 [0]) [U, .c j1 []], a, b], noNC y = true :=
            fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
          refine auxIte_call sig kf hn _ ?_ i
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert, U])
          · exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert, U])
          · exact fun i => auxIte_inert sig kf _ _ _ (by simp [inert, U])
          · exact fun i => auxIte_inert sig kf _ _ _ (binInst_inert hbi)
          · exact fun i => rec i Γ _ _ ha' (hna _ (by simp))
          · exact fun i => rec i Γ _ _ hb' (hna _ (by simp))
        · cases hxs
      · cases hxs
    | none =>
      rw [hbi] at hxs; dsimp only at hxs
      split at hxs
      · rename_i hls
        subst hls
        have hna : ∀ y ∈ as, noNC y = true := fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hxs; dsimp only at hxs
          split at hxs
          · rename_i hm
            have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
              constructor <;> (rintro rfl; simp [hres] at hs)
            refine auxIte_call sig kf hn _ (fun x hx => ?_) i
            obtain ⟨s', hs'⟩ := GenNorm.mapM_some hm x hx
            exact fun i => rec i Γ _ _ hs' (hna _ hx)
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
                constructor <;> (rintro rfl; simp [ExprSpec.primNames] at this)
              refine auxIte_call sig kf hn _ (fun x hx => ?_) i
              obtain ⟨s', hs'⟩ := GenNorm.mapM_some hm x hx
              exact fun i => rec i Γ _ _ hs' (hna _ hx)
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
        have hna : ∀ y ∈ [T, c, dd, t, f], noNC y = true := fun y hy => Bridge.Gen.InferN.noNC_arg hnc hy
        show AuxIte sig kf i Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f)
        rw [AuxIte.eq_3]
        exact ⟨⟨_, hta'⟩, auxIte_cond sig kf rec hic (hna _ (by simp)) _, rec _ Γ t _ hta (hna _ (by simp)),
          rec _ Γ f _ hfa (hna _ (by simp))⟩
      · cases hxs
    · cases hxs

theorem auxN (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) :
    ∀ (k : Nat) (i : Nat) (Γ : List Sh) (x : X) (s : Sh), k ≤ kf → xsh sig k Γ x = some s → noNC x = true →
      AuxIte sig kf i Γ x
  | 0, _, _, _, _, _, h, _ => by simp [xsh] at h
  | k + 1, i, Γ, .bv j, s, _, _, _ => by simp [AuxIte]
  | k + 1, i, Γ, .lt nd t v b, s, hk, h, hnc => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · rename_i htv
        have hncv : noNC v = true := by simp [noNC] at hnc; simp [hnc]
        have hncb : noNC b = true := by simp [noNC] at hnc; simp [hnc]
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le h kf (by omega)
        have e1 := auxN hres k (i + 1 + size t) Γ v sv (by omega) hv hncv
        have e2 := auxN hres k (i + 1 + size t + size v) (sv :: Γ) b s (by omega) h hncb
        simp only [AuxIte, hv']
        exact ⟨⟨_, hb'⟩, e1, e2⟩
      · cases h
    · cases h
  | k + 1, i, Γ, .c n ls, s, hk, h, hnc => by simp [AuxIte]
  | k + 1, i, Γ, .app f a, s, hk, h, hnc =>
    auxIte_app_case sig kf hres hk
      (fun p Γ' y s' h1 h2 => auxN hres k p Γ' y s' (by omega) h1 h2) h hnc
  | _ + 1, _, _, .lam _ _, _, _, h, _ | _ + 1, _, _, .pi _ _, _, _, h, _
  | _ + 1, _, _, .nat _, _, _, h, _ => by simp [xsh] at h

end AuxIteSec

theorem lpCtx_ite {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    AuxIte (sigOf (renameProg o)) kf (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s := by
  obtain ⟨⟨src, hsrc⟩, hprog, hmem, hsig, hbody, hfi, hhd⟩ := hc
  obtain ⟨n, ty, v⟩ := e
  have hsr := Gen.RenProg.emitXs_sig_res_ren hsrc
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog
    exact hprog.1.1.1 _ hmem
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName n) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hsig, hbody, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi', hhd', hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    exact auxN _ kf hsr kf _ _ s _ (Nat.le_refl _) hxs hncs


/-- the zero arm's `AuxIte` (as `FullLpSzX` takes it) -/
theorem lpCtx_iteZ {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    AuxIte (sigOf (renameProg o)) kf (loopZPos ls Mo fi) (mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).reverse z := by
  obtain ⟨⟨src, hsrc⟩, hprog, hmem, hsig, hbody, hfi, hhd⟩ := hc
  obtain ⟨n, ty, v⟩ := e
  have hsr := Gen.RenProg.emitXs_sig_res_ren hsrc
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog
    exact hprog.1.1.1 _ hmem
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName n) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hsig, hbody, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  cases ps with
  | nil => simp at hhd
  | cons a ps' =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi', hhd', hncz, hncs, hxz, hxs, -, -⟩
    · simp [ExprSpec.apps, noNC, outside] at hnc
    · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
      simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
      exact auxN _ kf hsr kf _ _ z _ (Nat.le_refl _) hxz hncz

end Bridge.Close
