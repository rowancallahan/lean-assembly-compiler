/- Nano/SelfHost/Bridge/MainShift4: shift invariance, layer 4 — defs, the program (`semAtF` by strong induction), and
E's `ShiftInv`: whether C's main run runs out of room does not depend on where the 8-aligned work block lies. -/
import Nano.SelfHost.Bridge.MainShift3
import Nano.Run.RunsShift
import Nano.SelfHost.Bridge.GenP

namespace NanoMain
open Templates

/-! ## `svF` does not read the `fs` field -/
mutual
theorem wd_fs (K : SC) (f) : ∀ e : ParSpec.Nd, wd { K with fs := f } e = wd K e
  | .ite _ _ _ t _ => by simp only [wd]; rw [wd_fs K f t]
  | .letE _ _ _ b => by simp only [wd]; rw [wd_fs K f b]
  | .pair cs => by simp only [wd]; rw [wdL_fs K f cs]
  | .const _ | .loc _ _ | .bin _ _ _ | .call _ _ | .prim _ _ | .loop _ _ | .cont _ => by simp only [wd]
theorem wdL_fs (K : SC) (f) : ∀ cs : List ParSpec.Nd, wdL { K with fs := f } cs = wdL K cs
  | [] => by simp only [wdL]
  | c :: cs => by simp only [wdL]; rw [wd_fs K f c, wdL_fs K f cs]
end

mutual
theorem svF_fs (K : SC) (fsX : Nat → SemDX) (f) : ∀ e : ParSpec.Nd, svF { K with fs := f } fsX e = svF K fsX e
  | .const _ => by simp only [svF]
  | .loc _ _ => by simp only [svF]
  | .bin op a b => by simp only [svF]; rw [svF_fs K fsX f a, svF_fs K fsX f b]
  | .ite c a b t e => by simp only [svF]; rw [svF_fs K fsX f a, svF_fs K fsX f b, svF_fs K fsX f t, svF_fs K fsX f e]
  | .letE s w v b => by simp only [svF]; rw [svF_fs K fsX f v, svF_fs K fsX f b]
  | .pair cs => by simp only [svF]; rw [svLF_fs K fsX f cs]
  | .call id as => by simp only [svF]; rw [svLF_fs K fsX f as]
  | .prim pn as => by simp only [svF]; rw [svLF_fs K fsX f as]; rfl
  | .loop z s => by simp only [svF]; rw [stF_fs K fsX f z, stF_fs K fsX f s]
  | .cont _ => by simp only [svF]
theorem stF_fs (K : SC) (fsX : Nat → SemDX) (f) : ∀ e : ParSpec.Nd, stF { K with fs := f } fsX e = stF K fsX e
  | .ite c a b t e => by simp only [stF]; rw [svF_fs K fsX f a, svF_fs K fsX f b, stF_fs K fsX f t, stF_fs K fsX f e]
  | .letE s w v b => by simp only [stF]; rw [svF_fs K fsX f v, stF_fs K fsX f b]
  | .cont e => by simp only [stF]; rw [svF_fs K fsX f e]
  | .const _ => by simp only [stF]; rw [svF_fs K fsX f (.const _)]
  | .loc _ _ => by simp only [stF]; rw [svF_fs K fsX f (.loc _ _)]
  | .bin op a b => by simp only [stF]; rw [svF_fs K fsX f (.bin op a b)]
  | .pair cs => by simp only [stF]; rw [svF_fs K fsX f (.pair cs)]
  | .call id as => by simp only [stF]; rw [svF_fs K fsX f (.call id as)]
  | .prim pn as => by simp only [stF]; rw [svF_fs K fsX f (.prim pn as)]
  | .loop z s => by simp only [stF]; rw [svF_fs K fsX f (.loop z s)]
theorem svLF_fs (K : SC) (fsX : Nat → SemDX) (f) : ∀ cs : List ParSpec.Nd, svLF { K with fs := f } fsX cs = svLF K fsX cs
  | [] => by simp only [svLF]
  | c :: cs => by simp only [svLF]; rw [svF_fs K fsX f c, svLF_fs K fsX f cs, wd_fs K f c]
end

/-! ## a def -/
theorem def_sh {δ : Nat} (K : SC) {D : List Sig} {fsX fsX' : Nat → SemDX} (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32)
    (hC : CallSh δ K.hb D G fsX fsX') (d : ParSpec.DefA) (sg : Sig) (hTy : TyGDef D G True d sg) (hp : K.p = d.npw) :
    SimD δ K.hb sg.1 sg.2 (defSF d.npw d.nslots (svF K fsX d.body))
      (defSF d.npw d.nslots (svF { K with hb := K.hb + δ } fsX' d.body)) := by
  obtain ⟨t1, -, -, t4⟩ := hTy
  refine defSF_sim (RE0 := ER δ (sg.1.map some ++ List.replicate (d.nslots - d.npw) none)) ?_
    (fun args args' h => by rw [t1]; exact er_arg h)
  generalize d.body = body at t4 ⊢
  cases t4 with
  | plain tb => exact sv_sh K hδ8 hδ hC tb
  | loop hΓ tz ts =>
    rename_i z s sk n
    rw [hΓ] at tz ts ⊢
    have h0 : ∀ env env', ER δ (some Kd.w :: sk.map some ++ List.replicate n none) env env' → env' 0 = env 0 :=
      fun env env' he => he 0 .w rfl
    have hdec : ∀ env env', ER δ (some Kd.w :: sk.map some ++ List.replicate n none) env env' →
        ER δ (some Kd.w :: sk.map some ++ List.replicate n none) (decE env) (decE env') := by
      intro env env' he k o hk
      simp only [decE]
      by_cases k0 : k = 0
      · subst k0; simp at hk; subst hk; simp only [WR]; rw [h0 env env' he]
      · rw [ite_eq_right k0, ite_eq_right k0]; exact he k o hk
    have hsl : sk.length + 1 = K.p := by
      have hf : ∀ l : List Kd, ((l.map some).filter Option.isSome).length = l.length := by
        intro l; induction l <;> simp [*]
      have := congrArg (fun l => (l.filter Option.isSome).length) hΓ
      simp [List.filter_append] at this
      rw [hf, hf] at this
      rw [hp, t1]; omega
    have hset : ∀ env env' st st', ER δ (some Kd.w :: sk.map some ++ List.replicate n none) env env' →
        LR δ sk st st' → ER δ (some Kd.w :: sk.map some ++ List.replicate n none) (setW env 1 (K.p - 1) st)
          (setW env' 1 (K.p - 1) st') := by
      intro env env' st st' he hr
      have := er_set (s := 1) he hr (by simp; omega)
      rw [show K.p - 1 = sk.length by omega]
      have e : setK (some Kd.w :: sk.map some ++ List.replicate n none) 1 sk =
          some Kd.w :: sk.map some ++ List.replicate n none := by
        simp only [setK]
        rw [show 1 + sk.length = sk.length + 1 by omega, List.cons_append, List.drop_succ_cons,
          List.drop_left' (by simp)]
        simp
      rw [e] at this; exact this
    intro env env' sp sp' H H' he hH hB hS
    simp only [svF, loopF]
    rw [h0 env env' he]
    exact loopGoF_sim (stz_sh K hδ8 hδ hC tz) (st_sh K hδ8 hδ hC ts) h0 hdec hset _ env env' sp sp' H H' he hH hB hS

/-! ## the program -/
/-- a loop def's first parameter is the fuel word -/
theorem loop_fuel_first {D : List Sig} {d : ParSpec.DefA} {sg : Sig} {z s : ParSpec.Nd} (hTy : TyGDef D G g d sg)
    (hb : d.body = .loop z s) : ∃ ks, sg.1 = .w :: ks := by
  obtain ⟨-, -, -, t4⟩ := hTy
  rw [hb] at t4
  cases t4 with
  | plain tb => cases tb
  | loop hΓ tz ts =>
    cases h1 : sg.1 with
    | nil =>
      rw [h1] at hΓ
      cases h2 : d.nslots - d.npw with
      | zero => rw [h2] at hΓ; simp at hΓ
      | succ m => rw [h2] at hΓ; simp [List.replicate_succ] at hΓ
    | cons k0 ks => rw [h1] at hΓ; simp at hΓ; exact ⟨ks, by rw [hΓ.1]⟩

/-- G5: related arguments ask the same self-call depth (a loop's fuel word is unshifted) -/
theorem depthUD_LR {δ : Nat} {D : List Sig} {d : ParSpec.DefA} {sg : Sig} {args args' : List UInt64}
    (hTy : TyGDef D G g d sg) (h : LR δ sg.1 args args') : depthUD d args' = depthUD d args := by
  unfold depthUD
  cases hb : d.body with
  | loop z s =>
    simp only
    obtain ⟨ks, hks⟩ := loop_fuel_first hTy hb
    rw [hks] at h
    cases args with
    | nil => simp [LR] at h
    | cons a r =>
      cases args' with
      | nil => simp [LR] at h
      | cons a' r' => simp only [LR, WR] at h; simp [depthU, h.1]
  | _ => rfl

theorem dfltF_sh {δ hb : Nat} {ps rs : List Kd} : SimD δ hb ps rs dfltF dfltF := by
  intro args args' sp sp' H H' _ _ _ _; simp [dfltF, OutR]

/-- the routines do the same wherever the heap lies -/
def OvSh (ov : Nat → Option HandRun) (sigs : List Sig) : Prop :=
  ∀ k g, ov k = some g → ∀ hb δ, δ % 8 = 0 → δ ≤ 2 ^ 32 → SimD δ hb (sigs.getD k ([], [])).1 (sigs.getD k ([], [])).2 (g.run hb) (g.run (hb + δ))
/-- the same for some types of the defs of `p` -/
def OvShT (ov : Nat → Option HandRun) (p : List ParSpec.DefA) : Prop := ∃ sigs G, TyGProg p sigs G ∧ OvSh ov sigs

theorem OvSh.none {sigs} : OvSh (fun _ => none) sigs := fun _ _ h => nomatch h
theorem OvShT.none {p} (hp : GenP p) : OvShT (fun _ => none) p := by obtain ⟨sigs, G, h⟩ := hp.ty; exact ⟨sigs, G, h, OvSh.none⟩

theorem semAtF_sh {δ : Nat} (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (hTy : TyGProg ds sigs G)
    (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) (hvs : OvSh P.ov sigs) :
    ∀ k sg, G k → sigs[k]? = some sg → SimD δ P.hb sg.1 sg.2 (semAtF P ds k) (semAtF { P with hb := P.hb + δ } ds k) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro sg hgk hsg
    obtain ⟨hsl, hts, -⟩ := hTy
    have hk : k < ds.length := by rw [← hsl]; exact (List.getElem?_eq_some_iff.1 hsg).1
    have hd : ds[k]? = some (dA ds k) := by
      simp [dA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hT := (hts k (dA ds k) sg hd hsg).tru hgk
    have hsk : (sigs.take (k + 1))[k]? = some sg := by rw [List.getElem?_take_of_lt (by omega)]; exact hsg
    -- the callees: below k by `ih`, k itself (self-calls) by `hself`
    have callee : ∀ (g g' : SemDX), SimD δ P.hb sg.1 sg.2 g g' →
        CallSh δ P.hb (sigs.take (k + 1)) G (fun n => if _h : n < k then semAtF P ds n else if n = k then g else dfltF)
          (fun n => if _h : n < k then semAtF { P with hb := P.hb + δ } ds n else if n = k then g' else dfltF) := by
      intro g g' hg i ps rs hgi hi
      by_cases hik : i < k
      · rw [List.getElem?_take_of_lt (by omega)] at hi
        simp only [dite_eq_left hik]
        exact ih i hik (ps, rs) hgi hi
      · have hik' : i = k := by have := (List.getElem?_eq_some_iff.1 hi).1; simp at this; omega
        subst hik'
        rw [hsk] at hi; cases hi
        simp only [dite_eq_right hik, ite_true]; exact hg
    have hD : ∀ j, SimD δ P.hb sg.1 sg.2 (semAtDF P ds k j) (semAtDF { P with hb := P.hb + δ } ds k j) := by
      intro j
      induction j with
      | zero =>
        rw [semAtDF, semAtDF]
        have e2 : ∀ f, svF (scAt { P with hb := P.hb + δ } ds k) f = svF { scAt P ds k with hb := P.hb + δ } f :=
          fun f => funext fun b => svF_fs { scAt P ds k with hb := P.hb + δ } f (scAt { P with hb := P.hb + δ } ds k).fs b
        rw [e2]
        refine def_sh (scAt P ds k) hδ8 hδ ?_ (dA ds k) sg hT rfl
        intro i ps rs hgi hi
        by_cases hik : i < k
        · rw [List.getElem?_take_of_lt (by omega)] at hi
          simp only [dite_eq_left hik]; exact ih i hik (ps, rs) hgi hi
        · simp only [dite_eq_right hik]; exact dfltF_sh
      | succ j ihj =>
        rw [semAtDF, semAtDF]
        have e2 : ∀ f, svF (scW { P with hb := P.hb + δ } ds k
              (fun n => if _h : n < k then semAt { P with hb := P.hb + δ } ds n else dflt)
              (semAtD { P with hb := P.hb + δ } ds k j)) f =
            svF { scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j) with
              hb := P.hb + δ } f :=
          fun f => funext fun b => svF_fs { scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt)
            (semAtD P ds k j) with hb := P.hb + δ } f
            (scW { P with hb := P.hb + δ } ds k (fun n => if _h : n < k then semAt { P with hb := P.hb + δ } ds n else dflt)
              (semAtD { P with hb := P.hb + δ } ds k j)).fs b
        rw [e2]
        exact def_sh (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) hδ8 hδ
          (callee _ _ ihj) (dA ds k) sg hT rfl
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho, semAtF_ov { P with hb := P.hb + δ } ds ho]; have := hvs k g ho P.hb δ hδ8 hδ; rwa [show sigs.getD k ([], []) = sg by simp [List.getD_eq_getElem?_getD, hsg]] at this
    | none =>
    intro args args' sp sp' H H' hL hH hB hS
    rw [semAtF_eq P ds ho, semAtF_eq { P with hb := P.hb + δ } ds ho, depthUD_LR hT hL]
    exact hD _ args args' sp sp' H H' hL hH hB hS

/-- C's main run at `hb` and at `hb + δ` reach the same failure, or both succeed -/
theorem rs_out {ov : Nat → Option HandRun} {p : List ParSpec.DefA} (hv : OvShT ov p) (x : List UInt8) (T : Buf)
    (hb δ u : Nat) (h8 : hb % 8 = 0) (hδ8 : δ % 8 = 0) (h31 : 2 ^ 31 ≤ hb) (hu : hb + δ + u ≤ 2 ^ 32) :
    OutR (LR δ [.b]) δ hb (startH hb) (RSV ov p x T hb u) (RSV ov p x T (hb + δ) u) := by
  rcases Nat.lt_or_ge u 224 with h | h7
  · unfold RSV; rw [semAtF_low _ _ _ _ (by show hb + u < hb + 8 * nSizes + 8; unfold nSizes; omega), semAtF_low _ _ _ _ (by show hb + δ + u < hb + δ + 8 * nSizes + 8; unfold nSizes; omega)]; rfl
  obtain ⟨sigs, G, hTy, hv⟩ := hv
  have hlast := hTy.2.2.1
  have hsl := hTy.1
  have hk : sigs[p.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  have hP : (pcOf κC hb (UInt64.ofNat x.length) (inpW x) T ov).hb = hb := rfl
  have := semAtF_sh (δ := δ) (pcOf κC hb (UInt64.ofNat x.length) (inpW x) T ov) p sigs hTy hδ8 (by omega) hv
    (p.length - 1) _ hTy.2.2.2 hk [] [] (hb + u) (hb + δ + u) (startH hb) (startH (hb + δ)) trivial
    ⟨by show hb + δ + 8 * nSizes + 8 = hb + 8 * nSizes + 8 + δ; omega, fun a _ => by
      simp only [startH, show (a + δ = hb + δ + 8 * nSizes) = (a = hb + 8 * nSizes) from propext (by omega),
        show (hb + δ ≤ a + δ ∧ a + δ < hb + δ + 8 * nSizes ∧ (a + δ - (hb + δ)) % 8 = 0) = (hb ≤ a ∧ a < hb + 8 * nSizes ∧ (a - hb) % 8 = 0) from propext (by omega)]⟩
    ⟨by rw [hP]; omega, by show hb ≤ hb + 8 * nSizes + 8; omega, by show hb + 8 * nSizes + 8 ≤ 2 ^ 32; unfold nSizes; omega⟩ (.inl ⟨by omega, by omega⟩)
  exact this

/-- **E's shift invariance**: running out of room does not depend on where the 8-aligned work block lies -/
theorem shiftInv {ov : Nat → Option HandRun} {p : List ParSpec.DefA} (hv : OvShT ov p) : ShiftInv ov p := by
  intro x hx T hb hb' u h8 h8' h31 h31' hu hu'
  have key : ∀ a δ, a % 8 = 0 → δ % 8 = 0 → 2 ^ 31 ≤ a → a + δ + u ≤ 2 ^ 32 →
      (RSV ov p x T a u = .error .room ↔ RSV ov p x T (a + δ) u = .error .room) := by
    intro a δ ha hδ h1 h2
    have ho := rs_out hv x T a δ u ha hδ h1 h2
    revert ho
    cases RSV ov p x T a u with
    | error f =>
      cases RSV ov p x T (a + δ) u with
      | error f' => intro ho; simp only [OutR] at ho; subst ho; exact Iff.rfl
      | ok r' => intro ho; simp [OutR] at ho
    | ok r =>
      cases RSV ov p x T (a + δ) u with
      | error f' => intro ho; obtain ⟨_, _⟩ := r; simp [OutR] at ho
      | ok r' => intro _; constructor <;> intro h <;> cases h
  rcases Nat.le_total hb hb' with h | h
  · obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key hb δ h8 (by omega) h31 (by omega)
  · obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (key hb' δ h8' (by omega) h31' (by omega)).symm

end NanoMain
