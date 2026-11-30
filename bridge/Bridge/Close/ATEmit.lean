/- Bridge.Close.ATEmit (ENTRY-SRC): ALT-A's `AT` (Close/FullPdIt) for every body whose shape `xsh` computes:
`noNC x → xsh sig k Γ x = some s → k ≤ kf → AT sig kf Γ x` (sig without `ite` / `Prod.casesOn`). -/
import Bridge.Close.FullPdIt
import Bridge.Gen.RenProg
import Bridge.Gen.Ann

namespace Bridge.Close.ATEmit
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Close
open Bridge.Real.NanoTiny (spine_c)
open Bridge.GenR (noNC)

variable {sig : String → Option (List Sh × Sh)} {kf : Nat}

theorem AT_c (Γ : List Sh) (n : String) (ls : List Nat) : AT sig kf Γ (.c n ls) := by simp [AT]
theorem AT_bv (Γ : List Sh) (i : Nat) : AT sig kf Γ (.bv i) := by simp [AT]
theorem AT_nat (Γ : List Sh) (k : Nat) : AT sig kf Γ (.nat k) := by simp [AT]

theorem head_ne {n m : String} {ls ls' : List Nat} {as : List X} {f : X} (hn : n ≠ m)
    (h : apps (.c n ls) as = f) (hf : (spine f).1 = .c m ls') : False := by
  have := congrArg (fun x => (spine x).1) h
  simp only [spine_c] at this
  rw [← this] at hf; cases hf; exact hn rfl

/-- **a spine whose head is not `ite` / `Prod.casesOn`**: `AT` of all arguments -/
theorem AT_apps_gen {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "ite") (hn' : n ≠ "Prod.casesOn") :
    ∀ as : List X, (∀ a ∈ as, AT sig kf Γ a) → AT sig kf Γ (apps (.c n ls) as) := by
  intro as hall
  rw [← List.reverse_reverse as]
  have hall' : ∀ a ∈ as.reverse, AT sig kf Γ a := fun a ha => hall a (List.mem_reverse.1 ha)
  generalize as.reverse = rs at hall'
  induction rs with
  | nil => exact AT_c Γ n ls
  | cons a rs ih =>
    rw [List.reverse_cons, Bridge.Gen.RenProg.apps_append_one]
    have hf := ih fun x hx => hall' x (List.mem_cons_of_mem _ hx)
    have ha := hall' a List.mem_cons_self
    unfold AT
    split
    · rename_i heq; cases heq
    · rename_i heq
      injection heq with h1 _
      exact (head_ne hn' h1 rfl).elim
    · rename_i heq
      injection heq with h1 _
      exact (head_ne hn h1 rfl).elim
    · rename_i heq
      injection heq with h1 h2
      subst h1; subst h2
      exact ⟨hf, ha⟩
    · trivial

theorem AT_shTy (Γ : List Sh) : ∀ s : Sh, AT sig kf Γ (shTy s)
  | .uw | .nt | .bf => AT_c ..
  | .ls => AT_apps_gen (as := [.c "UInt8" []]) (n := "List") (ls := [0]) (by decide) (by decide) (by simp [AT_c])
  | .p a b => AT_apps_gen (as := [shTy a, shTy b]) (n := "Prod") (ls := [0, 0]) (by decide) (by decide)
      (by simp [AT_shTy Γ a, AT_shTy Γ b])

theorem AT_U (Γ : List Sh) : AT sig kf Γ U := AT_c ..

theorem binInst_ok {n i j : String} (h : binInst n = some (i, j)) :
    n ≠ "ite" ∧ n ≠ "Prod.casesOn" ∧ i ≠ "ite" ∧ i ≠ "Prod.casesOn" := by
  unfold binInst at h
  split at h <;> (cases h <;> decide)

theorem mapM_some {f : X → Option Sh} : ∀ {as : List X} {ss : List Sh}, as.mapM f = some ss →
    ∀ a ∈ as, ∃ s, f a = some s
  | [], _, _, a, ha => by cases ha
  | b :: as, ss, h, a, ha => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hb : f b with
    | none => rw [hb] at h; cases h
    | some sb =>
      rw [hb] at h
      simp only at h
      cases hr : as.mapM f with
      | none => rw [hr] at h; cases h
      | some sr =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨sb, hb⟩
        · exact mapM_some hr a ha

theorem noNC_args {n : String} {ls : List Nat} {as : List X} (h : noNC (apps (.c n ls) as) = true) :
    ∀ a ∈ as, noNC a = true := by
  rw [Bridge.GenCases.noNC_apps] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

section
variable {k0 : Nat} (IH : ∀ Γ y s, noNC y = true → xsh sig k0 Γ y = some s → AT sig kf Γ y)
include IH

theorem AT_of_iteCond {Γ : List Sh} {c d : X} (hnc : noNC c = true) (h : iteCond (xsh sig k0 Γ) c d = true) :
    AT sig kf Γ c := by
  have he := Bridge.Gen.RenProg.apps_spine c
  unfold iteCond at h
  split at h
  · rename_i ls T I a b heq
    rw [heq] at he
    have hn : noNC (apps (.c "LT.lt" ls) [T, I, a, b]) = true := by rw [he]; exact hnc
    simp only [Bridge.GenCases.noNC_apps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hn
    simp only [decide_eq_true_eq] at h
    rw [← he]
    apply AT_apps_gen (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases h with ⟨-, hT, hI, -, ha, hb⟩ | ⟨-, hT, hI, -, ha, hb⟩ <;>
      rcases hx with rfl | rfl | rfl | rfl
    all_goals first
      | (subst hT; exact AT_c ..) | (subst hI; exact AT_c ..)
      | exact IH _ _ _ hn.2.2.2.1 ha | exact IH _ _ _ hn.2.2.2.2 hb
  · rename_i ls Bo q tt heq
    rw [heq] at he
    have hn : noNC (apps (.c "Eq" ls) [Bo, q, tt]) = true := by rw [he]; exact hnc
    simp only [Bridge.GenCases.noNC_apps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hn
    split at h
    · rename_i ls' T I a b heq'
      have he' := Bridge.Gen.RenProg.apps_spine q
      rw [heq'] at he'
      have hq : noNC (apps (.c "BEq.beq" ls') [T, I, a, b]) = true := by rw [he']; exact hn.2.2.1
      simp only [Bridge.GenCases.noNC_apps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
      simp only [decide_eq_true_eq] at h
      obtain ⟨-, hBo, htt, -, -, h⟩ := h
      rw [← he]
      apply AT_apps_gen (by decide) (by decide)
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · subst hBo; exact AT_c ..
      · rw [← he']
        apply AT_apps_gen (by decide) (by decide)
        intro y hy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases h with ⟨hT, hI, ha, hb⟩ | ⟨hT, hI, ha, hb⟩ <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | (subst hT; exact AT_c ..)
          | (subst hI; exact AT_apps_gen (by decide) (by decide) _ (by simp [AT_c, AT_U]))
          | exact IH _ _ _ hq.2.2.2.1 ha | exact IH _ _ _ hq.2.2.2.2 hb
      · subst htt; exact AT_c ..
    · cases h
  · cases h

variable (hsI : sig "ite" = none) (hsC : sig "Prod.casesOn" = none) (hk : k0 ≤ kf)
include hsI hsC hk

theorem AT_of_xshApp {Γ : List Sh} {e : X} {s : Sh} (hnc : noNC e = true) (hx : xshApp sig (xsh sig k0) Γ e = some s) :
    AT sig kf Γ e := by
  have he := Bridge.Gen.RenProg.apps_spine e
  have mono : ∀ {Γ' y s'}, xsh sig k0 Γ' y = some s' → xsh sig kf Γ' y = some s' :=
    fun h => Bridge.Gen.XshOk.xsh_le h kf hk
  unfold xshApp at hx
  split at hx
  · -- OfNat UInt64
    rename_i ls k i heq
    rw [heq] at he; rw [← he]
    split at hx
    · rename_i hc
      obtain ⟨-, rfl, -⟩ := hc
      apply AT_apps_gen (by decide) (by decide)
      intro x hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact AT_c ..
      · exact AT_nat ..
      · exact AT_apps_gen (as := [.nat k]) (n := "UInt64.instOfNat") (ls := []) (by decide) (by decide)
          (by simp [AT_nat])
    · cases hx
  · -- OfNat Nat
    rename_i ls k i heq
    rw [heq] at he; rw [← he]
    split at hx
    · rename_i hc
      obtain ⟨-, rfl⟩ := hc
      apply AT_apps_gen (by decide) (by decide)
      intro x hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact AT_c ..
      · exact AT_nat ..
      · exact AT_apps_gen (as := [.nat k]) (n := "instOfNatNat") (ls := []) (by decide) (by decide)
          (by simp [AT_nat])
    · cases hx
  · -- ite
    rename_i ls T c d t f heq
    rw [heq] at he
    have hn := noNC_args (he ▸ hnc)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hn
    rw [← he]
    split at hx
    · rename_i a b ht hf
      split at hx
      · rename_i hc
        obtain ⟨-, -, -, -, hic⟩ := hc
        show AT sig kf Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) d) t) f)
        simp only [AT]
        refine ⟨by rw [mono ht]; rfl, AT_of_iteCond IH hn.2.1 hic, IH _ _ _ hn.2.2.2.1 ht, IH _ _ _ hn.2.2.2.2 hf⟩
      · cases hx
    · cases hx
  · -- Prod.mk
    rename_i ls A B a b heq
    rw [heq] at he
    have hn := noNC_args (he ▸ hnc)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hn
    rw [← he]
    split at hx
    · rename_i sa sb ha hb
      split at hx
      · rename_i hc
        obtain ⟨-, rfl, rfl, -⟩ := hc
        apply AT_apps_gen (by decide) (by decide)
        intro x hx'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl
        · exact AT_shTy Γ sa
        · exact AT_shTy Γ sb
        · exact IH _ _ _ hn.2.2.1 ha
        · exact IH _ _ _ hn.2.2.2 hb
      · cases hx
    · cases hx
  · -- Prod.casesOn
    rename_i ls A B M v T1 T2 body heq
    rw [heq] at he
    have hn := noNC_args (he ▸ hnc)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hn
    rw [← he]
    split at hx
    · rename_i l r hv
      split at hx
      · show AT sig kf Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) M) v) (.lam T1 (.lam T2 body)))
        have hb : noNC body = true := by
          have := hn.2.2.2.2; simp only [noNC, Bool.and_eq_true] at this; exact this.2.2
        simp only [AT, mono hv]
        exact ⟨by rw [mono hx]; rfl, IH _ _ _ hn.2.2.2.1 hv, IH _ _ _ hb hx⟩
      · cases hx
    · cases hx
  · -- Nat.casesOn
    rename_i ls Mo i z T sb heq
    rw [heq] at he
    rw [← he] at hnc
    simp [Bridge.GenCases.noNC_apps, noNC, Bridge.GenR.outside] at hnc
  · -- List.nil
    rename_i ls T heq
    rw [heq] at he; rw [← he]
    split at hx
    · rename_i hc
      obtain ⟨-, rfl⟩ := hc
      exact AT_apps_gen (by decide) (by decide) _ (by simp [AT_c])
    · cases hx
  · -- a call
    rename_i n ls as h1 h2 h3 h4 h5 h6 h7 heq
    rw [heq] at he
    have hn := noNC_args (he ▸ hnc)
    rw [← he]
    split at hx
    · rename_i i j hij
      obtain ⟨hn1, hn2, hi1, hi2⟩ := binInst_ok hij
      split at hx
      · rename_i t1 t2 t3 inst a b
        split at hx
        · rename_i hc
          obtain ⟨-, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
          apply AT_apps_gen hn1 hn2
          intro x hx'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
          rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact AT_U Γ
          · exact AT_U Γ
          · exact AT_U Γ
          · exact AT_apps_gen hi1 hi2 _ (by simp [AT_U, AT_c])
          · exact IH _ _ _ (hn _ (by simp)) ha
          · exact IH _ _ _ (hn _ (by simp)) hb
        · cases hx
      · cases hx
    · split at hx
      · have hargs : ∀ a ∈ as, AT sig kf Γ a := by
          split at hx
          · split at hx
            · rename_i hm
              intro a ha
              obtain ⟨sa, hsa⟩ := mapM_some hm a ha
              exact IH _ _ _ (hn a ha) hsa
            · cases hx
          · split at hx
            · split at hx
              · rename_i hm
                intro a ha
                obtain ⟨sa, hsa⟩ := mapM_some hm a ha
                exact IH _ _ _ (hn a ha) hsa
              · cases hx
            · cases hx
        have hni : n ≠ "ite" := by
          rintro rfl; rw [hsI] at hx; simp [Bridge.Real.VType.primSig] at hx
        have hnc' : n ≠ "Prod.casesOn" := by
          rintro rfl; rw [hsC] at hx; simp [Bridge.Real.VType.primSig] at hx
        exact AT_apps_gen hni hnc' as hargs
      · cases hx
  · cases hx

end

/-- **`AT` of every term whose shape `xsh` computes** (at a fuel `k ≤ kf`, no `Nat.casesOn`) -/
theorem AT_of_xsh (hsI : sig "ite" = none) (hsC : sig "Prod.casesOn" = none) :
    ∀ (k : Nat) (Γ : List Sh) (x : X) (s : Sh), noNC x = true → xsh sig k Γ x = some s → k ≤ kf → AT sig kf Γ x := by
  intro k
  induction k with
  | zero => intro Γ x s _ hx; simp [xsh] at hx
  | succ k0 ih =>
    intro Γ x s hnc hx hk
    have IH : ∀ Γ y s, noNC y = true → xsh sig k0 Γ y = some s → AT sig kf Γ y :=
      fun Γ y s h1 h2 => ih Γ y s h1 h2 (by omega)
    cases x with
    | bv i => exact AT_bv ..
    | c n ls => exact AT_c ..
    | nat k => exact AT_nat ..
    | lam t b => simp [xsh] at hx
    | pi t b => simp [xsh] at hx
    | lt nd t v b =>
      simp only [noNC, Bool.and_eq_true] at hnc
      simp only [xsh] at hx
      split at hx
      · rename_i sv hv
        split at hx
        · simp only [AT, Bridge.Gen.XshOk.xsh_le hv kf (by omega)]
          exact ⟨by rw [Bridge.Gen.XshOk.xsh_le hx kf (by omega)]; rfl, IH _ _ _ hnc.1.2 hv, IH _ _ _ hnc.2 hx⟩
        · cases hx
      · cases hx
    | app f a =>
      simp only [xsh] at hx
      exact AT_of_xshApp IH hsI hsC (by omega) hnc hx

/-- **per def**: a plain def of a program passing `progOkB kf` has `noNC` and `AT` at `kf` (kindB_pd's `hdef`) -/
theorem AT_def {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true)
    (hsI : sigOf o "ite" = none) (hsC : sigOf o "Prod.casesOn" = none) {n : String} {ty val : X}
    {ps : List Sh} {res : Sh} {b : X} (he : (n, ty, val) ∈ o) (hs : sigTy ty = some (ps, res))
    (hb : strip ps.length val = some b)
    (hl : ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) :
    noNC b = true ∧ AT (sigOf o) kf ps.reverse b := by
  unfold Gen.progOkB at hprog
  simp only [Bool.and_eq_true, List.all_eq_true] at hprog
  have hent := hprog.1.1.1 _ he
  unfold Gen.entryOkB at hent
  simp only [hs, hb, Bool.and_eq_true, beq_iff_eq] at hent
  obtain ⟨hx, hbody⟩ := hent
  unfold Gen.bodyOkB at hbody
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbody
  have hnc : noNC b = true := by
    rcases hbody with h | h
    · exact h.1
    · first
      | cases h
      | (split at h
         · rename_i ls Mo fi z T s'; exact absurd rfl (hl ls Mo fi z T s')
         · cases h)
  exact ⟨hnc, AT_of_xsh hsI hsC kf _ _ _ hnc hx (Nat.le_refl _)⟩

/-- **`AT` for every emitXs-accepted program** (renamed), at all large fuels -/
theorem emitXs_AT {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ kf0, ∀ kf, kf0 ≤ kf → ∀ (n : String) (ty val : X) (ps : List Sh) (res : Sh) (b : X),
      (n, ty, val) ∈ renameProg o → sigTy ty = some (ps, res) → strip ps.length val = some b →
      (∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) →
      noNC b = true ∧ AT (sigOf (renameProg o)) kf ps.reverse b := by
  obtain ⟨kf0, hp, -⟩ := Bridge.Gen.RenProg.emitXs_ren_prog h
  obtain ⟨hsC, hsI⟩ := Bridge.Gen.RenProg.emitXs_sig_res_ren h
  exact ⟨kf0, fun kf hkf n ty val ps res b he hs hb hl =>
    AT_def (Bridge.Gen.Ann.progOkB_mono hp hkf) hsI hsC he hs hb hl⟩

end Bridge.Close.ATEmit
