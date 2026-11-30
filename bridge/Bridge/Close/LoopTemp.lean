/- Bridge.Close.LoopTemp (CLOSE-B-LOOPS): **`SuccTyped` from CLOSE-B's record fold, run in a temp model.**

`Loop.SuccTyped` asks that the succ minor's body of a fuel loop be typed at every `ih`. Here it is derived:
for each `ih`, the loop name is added as a constant valued by `λ _ ∈ ⟦Nat⟧. ih` (`val_step`; NOT its δ-value), the
aux records of the succ body are added by `rec_fold` / `kind_step` (they are typed against the loop's HEAD only, so
they do not care), `succ_body` types the body there, and `den_restrict` + `den_back` bring its value back.

The temp model is used for typing only. It is not the model of the final theorem. -/
import Bridge.Close.Loop
import Bridge.Close.Lists

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC succC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem MemL.fwd {M : Model V env} {env' : Env} {M' : Model V env'} {φ : LevelParam → Nat}
    (htr : ∀ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x) {Ts : List Expr} {xs : List V}
    (hm : MemL M φ Ts xs) : MemL M' φ Ts xs := by
  induction hm with
  | nil => exact .nil
  | cons hA hx _ ih => exact .cons (fun ρ => htr _ _ _ (hA ρ)) hx ih

theorem find_extL_ne : ∀ (R : List Rec) (env : Env) {m : Name}, m ∉ recNames R →
    (extL env R).find? m = env.find? m
  | [], _, _, _ => rfl
  | r :: rs, env, m, h => by
    have hn : recNames (r :: rs) = r.k :: r.n :: recNames rs := by simp [recNames]
    rw [hn] at h
    simp only [List.mem_cons, not_or] at h
    show (extL (extR env r) rs).find? m = _
    rw [find_extL_ne rs _ h.2.2, find_extR_ne h.1 h.2.1]

theorem findProj_extL : ∀ (R : List Rec) (env : Env), (∀ m ∈ recNames R, env.find? m = none) →
    (recNames R).Nodup → ∀ T i, (extL env R).findProj? T i = env.findProj? T i
  | [], _, _, _, _, _ => rfl
  | r :: rs, env, hfr, hnd, T, i => by
    have hn : recNames (r :: rs) = r.k :: r.n :: recNames rs := by simp [recNames]
    rw [hn] at hfr hnd
    obtain ⟨hk_notin, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn_notin, hnd''⟩ := List.nodup_cons.mp hnd'
    have hkn : r.n ≠ r.k := fun e => hk_notin (e ▸ List.mem_cons_self)
    have hfk := hfr r.k List.mem_cons_self
    have hfn := hfr r.n (List.mem_cons_of_mem _ List.mem_cons_self)
    have hfr' : ∀ m ∈ recNames rs, (extR env r).find? m = none := by
      intro m hm
      have h1 : m ≠ r.n := fun e => hn_notin (e ▸ hm)
      have h2 : m ≠ r.k := fun e => hk_notin (List.mem_cons_of_mem _ (e ▸ hm))
      rw [find_extR_ne h2 h1]
      exact hfr m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    show (extL (extR env r) rs).findProj? T i = _
    rw [findProj_extL rs _ hfr' hnd'' T i]
    simp only [extR]
    rw [findProj_ext (c := r.tC) (by rw [find_ext_ne (show r.tC.name ≠ r.dC.name from hkn)]; exact hfn)
      (fun _ h => nomatch h), findProj_ext (c := r.dC) hfk (fun _ h => nomatch h)]

/-- **`SuccTyped` from the fold.** `Ls`: the record kinds of the succ body's aux defs, deps first; `tabF`: a table
holding the loop's head and theirs. All checks are Bool, at `tabF`. -/
theorem succTyped_fold {M : Model V env} {ds : Array Declaration} {eqs : List (Expr × Expr)} (tabF : Tab)
    {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat} {nS : String} {rest : List Sh} {res : Sh} {s : X}
    (v : Expr) (hint : ReducibilityHint) (Ls : List RK)
    (hb : Base eqs M) (hst : Stores ds env)
    (htab : TabOk M (tabOff tabF fun m => m == trName nS || (recNames (Ls.map RK.toRec)).contains m))
    (hhN : ∀ h, tabF (trName nS) = some h →
      h.ps = [] ∧ piV h.Ts h.B = piV ((Sh.nt :: rest).map trS) (trS res) ∧ headSc h = true)
    (hfn : env.find? (trName nS) = none) (hnF : trName nS ≠ falseName) (hnE : trName nS ≠ eqName)
    (hwT : EngineLam.wfk 0 (piV ((Sh.nt :: rest).map trS) (trS res)) = true)
    (heT : ecl (piV ((Sh.nt :: rest).map trS) (trS res)) = true)
    (hlT : letFree (piV ((Sh.nt :: rest).map trS) (trS res)) = true)
    (hnoC : ∀ p ∈ eqs, noC (trName nS) p.1 = true)
    (hfr : ∀ m ∈ recNames (Ls.map RK.toRec), env.find? m = none)
    (hnd : (trName nS :: recNames (Ls.map RK.toRec)).Nodup)
    (hhd : (Ls.map RK.toRec).all (hdB tabF) = true)
    (hall : allSuf tabF eqs K sig kf (Ls.map RK.toRec) Ls = true)
    (hPr : tabF (nm "Prod") = some GenIte.prodHead)
    (hoks : nok sig kf K tabF eqs (.nt :: (Sh.nt :: rest).reverse) s = true)
    (htys : tyOk tabF eqs ((.nt :: (Sh.nt :: rest).reverse).map trS) K (N (.nt :: (Sh.nt :: rest).reverse) s)
      (trS res) = true)
    (haux : (auxRecs sig kf (.nt :: (Sh.nt :: rest).reverse) s).all (fun p =>
      (match tabF p.1 with | some h => h.ps.isEmpty | none => false) &&
      (Ls.map RK.toRec).any (fun r => r.k == p.1 && r.v == p.2)) = true)
    (hws : EngineLam.wfk (rest.length + 1) (tr s) = true)
    (hnoN : noC (trName nS) (tr (sRemap nS rest.length s)) = true)
    (hnoR : noCs (fun m => (recNames (Ls.map RK.toRec)).contains m) (tr (sRemap nS rest.length s)) = true) :
    SuccTyped M nS rest res s := by
  refine succTyped_of_temp (sig := sig) (kf := kf) (K := K) hws (fun φ NV P RV ih hN hPi hR hih => ?_)
  let R := Ls.map RK.toRec
  let T := piV ((Sh.nt :: rest).map trS) (trS res)
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨hk_notin, hndR⟩ := List.nodup_cons.mp hnd
  -- the loop name, valued by `λ _. ih`
  have hXm : lamR 1 NV (fun _ => ih) ∈ˢ piR 1 NV (fun _ => P) := lamR_mem (fun _ _ => hih)
  have dT : Denotes M.cval env φ ρ0 T (piR 1 NV (fun _ => P)) := by
    have := Denotes.pi (m := ⟨.never⟩) (hN ρ0) (B := fun _ => P) (fun x _ => hPi (push x ρ0))
      (by rw [EngineLam.regime_never]; intro h; cases h)
    rwa [EngineLam.regime_never] at this
  obtain ⟨M1, hP1, hnat1, htab1, heqs1, hcv1, htr1, hk1, hback1⟩ := val_step hb.hP hb.hnat htab hb.heqs (trName nS)
    T v hint hfn hnF hnE hwT heT hnoC (lamR 1 NV (fun _ => ih)) ⟨_, den_phi hb.hP dT heT, hXm⟩
  have hst1 : Stores (ds.push (.defnDecl ⟨trName nS, [], T⟩ v hint)) (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) :=
    stores_ext hst (c := .defnInfo ⟨trName nS, [], T⟩ v hint) hfn (pd := .defnDecl ⟨trName nS, [], T⟩ v hint)
      (fun cv hcv => by
        simp only [Cached.Declaration.Declares] at hcv; subst hcv
        exact ⟨rfl, rfl, annotOf_self hlT⟩)
  have hne : ∀ m ∈ recNames R, m ≠ trName nS := fun m hm e => hk_notin (e ▸ hm)
  have hfr1 : ∀ m ∈ recNames R, (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)).find? m = none := fun m hm => by
    rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (hne m hm)]; exact hfr m hm
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  have hB1 : BB eqs R M1 :=
    ⟨⟨hP1, hnat1, heqs1,
      ⟨cC, by rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (ne_found hfC hfn)]; exact hfC, hrC, hlC⟩,
      ⟨cM, by rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (ne_found hfM hfn)]; exact hfM, hrM⟩,
      fun φ' ρ' => (hb.hEq φ' ρ').elim fun E h => ⟨E, htr1 φ' ρ' _ _ h⟩⟩,
     fun r hr hf => absurd (hfr1 r.k (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)) hf⟩
  have htabS : TabOk M1 (tabB tabF R) := by
    intro m hd hm
    simp only [tabB, tabOff] at hm
    split at hm
    · cases hm
    · rename_i hc
      by_cases e : m = trName nS
      · subst e
        obtain ⟨hps, hT, hsc⟩ := hhN hd hm
        refine headSem_defn hst1 M1 ⟨v, hint, ?_⟩ hsc
        rw [hps, hT]; exact Array.mem_push_self
      · refine htab1 m hd ?_
        have e' : (m == trName nS) = false := by simpa [beq_iff_eq] using e
        show (if (m == trName nS || (recNames (Ls.map RK.toRec)).contains m) = true then none else tabF m) = some hd
        rw [e', Bool.false_or, if_neg hc]; exact hm
  -- the aux records of `s`
  have hku := key_uniq hndR
  obtain ⟨M', -, hB', htab', hsame', htr', -⟩ := rec_fold tabF (BB eqs R) R
    (fun r rs hsuf env M hB htab hk hn => by
      obtain ⟨S, hS, e⟩ := suffix_map RK.toRec hsuf
      match S, hS, e with
      | x :: xs, hS, e =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hx := allSuf_at hall hS
        exact bb_step hku.1 hku.2 (hsuf.mem List.mem_cons_self) hB hk hn
          (kind_step x hx hB (by simpa using htab) hk hn))
    (fun r hr => by
      have h := List.all_eq_true.mp hhd r hr
      simp only [hdB, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨fun hd ht => ?_, h.1.1.2, h.1.2, h.2⟩
      have h1 := h.1.1.1
      rw [ht] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩)
    R (List.suffix_refl _) M1 hst1 hB1 htabS hfr1 hndR
  have eT : tabB tabF [] = tabF := by funext n; simp [tabB, tabOff, recNames]
  rw [eT] at htab'
  obtain ⟨hb', hd'⟩ := hB'
  obtain ⟨cC', hfC', -, hlC'⟩ := hb'.fC
  obtain ⟨NV', Z0, SU, hN'⟩ := natSem hb'.hP hb'.hnat
  obtain rfl := Denotes_functional ((hN' φ).dN ρ0) (htr' φ ρ0 _ _ (htr1 φ ρ0 _ _ (hN ρ0)))
  have hadel : ADel M' sig kf (.nt :: (Sh.nt :: rest).reverse) s := by
    intro p hp
    have hh := List.all_eq_true.mp haux p hp
    simp only [Bool.and_eq_true] at hh
    obtain ⟨hh, hr⟩ := hh
    cases ht : tabF p.1 with
    | none => rw [ht] at hh; cases hh
    | some h =>
      rw [ht] at hh
      have hps : h.ps = [] := List.isEmpty_iff.mp hh
      have hs := htab' _ _ ht
      have dC : ∀ φ ρ, Denotes M'.cval _ φ ρ (.const p.1 []) (M'.cval p.1 φ) := fun φ ρ => by
        have := hs.den φ ρ [] (by rw [hps]; rfl)
        rwa [hps] at this
      obtain ⟨r, hrL, hre⟩ := List.any_eq_true.mp hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hre
      refine ⟨dC, fun φ ρ => ?_⟩
      rw [← hre.1, ← hre.2]
      exact hd' r hrL (by rw [hre.1]; exact const_found (dC φ ρ)) φ ρ
  have hzs : (recNames R).contains natZeroName = false ∧ (recNames R).contains natSuccName = false := by
    have hn := hnat1
    unfold natLitSupported at hn
    simp only [Bool.and_eq_true] at hn
    obtain ⟨⟨-, h2⟩, h3⟩ := hn
    constructor
    · cases hc : (recNames R).contains natZeroName with
      | false => rfl
      | true => rw [hfr1 _ (by simpa using hc)] at h2; cases h2
    · cases hc : (recNames R).contains natSuccName with
      | false => rfl
      | true => rw [hfr1 _ (by simpa using hc)] at h3; cases h3
  refine ⟨_, M', tabF, eqs, cC', lamR 1 NV' (fun _ => ih), Z0, SU, hb'.hP, hb'.hnat, htab', hb'.heqs, hPr, hfC', hlC',
    hoks, hadel, htys, hN' φ, fun ρ => htr' φ ρ _ _ (htr1 φ ρ _ _ (hR ρ)),
    fun ρ Yc hY => Denotes_functional hY (htr' φ ρ _ _ (hk1 φ ρ)), fun k hk => app_lamR_pos Nat.one_ne_zero hk,
    fun xs hm => MemL.fwd (fun ρ e x h => htr' φ ρ e x (htr1 φ ρ e x h)) hm, fun ρ Y h => ?_⟩
  refine hback1 φ ρ _ _ hnoN (den_restrict (fun m => (recNames R).contains m)
    (fun m hm => find_extL_ne R _ (by simpa using hm)) (fun m hm => hsame' m (by simpa using hm))
    (findProj_extL R _ hfr1 hndR) hzs.1 hzs.2 h hnoR)

end Bridge.Close
