/- Defs and the program, all outcomes (`defRunO`, `progRunO`, `gen_defs_runO`): every def k satisfies `DefO` — the
success contract `DefXS` for `semAt`, and for every failure kind of `semAtF` (cap, room) a safe run to that kind's
stub with `IG`.  One strong induction on k (callee first). -/
import Nano.Run.CapNode
import Nano.Run.EVSProg
import Nano.Run.NdFs
namespace Templates
open CallProbe SimW SafeRun ParSpec

/-- one def, all outcomes: its template at word `f` meets the def contract and, for every failure kind, reaches
that kind's stub -/
theorem defRunO {S : SC} {C : List J} {IG : St → Prop} {E0 : Nat} {c28 : UInt64} {KL : LayW} {fsX : Nat → SemDX}
    (X : RunCxS S C IG E0 c28 KL) (Y0 : OCx S C IG E0 fsX KL) {e : Nd} {f q : Nat} (ok : OkV S e) (hop : OpV e)
    (hw : wd S e = q) (hdp : Dp S e ≤ 250) (hkeep : ∀ id xs sp H r, fsX id xs sp H = .ok r → Kept sp H r.2) (hR : ∀ k, rd e k → k < S.p) (hpn : S.p ≤ S.nl) (hq : q < 251) (hC : At C f (defT S e f q)) :
    DefO KL C f S.p q IG S.hb E0 (defS S.p S.nl (sv S e)) (defSF S.p S.nl (svF S fsX e)) := by
  have hl := At.len hC (defT_ne S e f q)
  obtain ⟨hP, hB, hE⟩ := At.mid hC
  have lp : (proA 1 f (S.nl - S.p)).length = 7 := rfl
  rw [lp] at hB hE; rw [tm_len] at hE
  have le : 1 ≤ (epi S.p q).length := by simp [epi]
  simp only [defT, List.length_append, lp, tm_len] at hl
  have r := runVO X Y0 e (f + 7) ok hop hB (by omega)
  refine ⟨defXS X.ig hP (r.ok.wid hw) hE hpn hR X.nl251 (by omega), fun fk hk => ?_⟩
  have Y := Y0.cx fk hk
  rw [← def_open (op_sv S hkeep e 0 (by omega))]
  exact defCapK X.ig hP (r.fail fk hk) Y.t1 Y.hb2k (by have := Y.h6; omega) X.c18 (by omega) hpn hR X.nl251

/-- what a def with this body leaves (for any body: at most 250 words open is not needed here) -/
theorem keep_sv {K : SC} {fsX : Nat → SemDX} (hf : ∀ id xs sp H r, fsX id xs sp H = .ok r → Kept sp H r.2) {e : Nd} (h : Dp K e ≤ 250) {p nl : Nat}
    {xs : List UInt64} {sp : Nat} {H : Hp} {r : List UInt64 × Hp} (q : defSF p nl (svF K fsX e) xs sp H = .ok r) : Kept sp H r.2 :=
  keep_def (op_sv K hf e 0 (by omega)) q
theorem keep_dflt {xs : List UInt64} {sp : Nat} {H : Hp} {r : List UInt64 × Hp} (q : dfltF xs sp H = .ok r) : Kept sp H r.2 := by cases q

/-- **every def keeps the room** -/
theorem keep_semAt (P : PC) (ds : List DefA) (n : Nat) (hd : ∀ k, k < n → P.ov k = none → Dp (scAt P ds k) (dA ds k).body ≤ 250) :
    ∀ k, k < n → (∀ xs sp H r, semAtF P ds k xs sp H = .ok r → Kept sp H r.2) ∧ (P.ov k = none → ∀ j xs sp H r, semAtDF P ds k j xs sp H = .ok r → Kept sp H r.2) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have hD : P.ov k = none → ∀ j xs sp H r, semAtDF P ds k j xs sp H = .ok r → Kept sp H r.2 := by
      intro ho j
      induction j with
      | zero =>
        intro xs sp H r q; rw [semAtDF] at q
        refine keep_sv (fun id xs sp H r q => ?_) (hd k hk ho) q
        split at q
        · rename_i h; exact (ih id h (by omega)).1 _ _ _ _ q
        · exact keep_dflt q
      | succ j ihj =>
        intro xs sp H r q; rw [semAtDF] at q
        have e := Dp_fs (scAt P ds k) (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)).fs (dA ds k).body
        refine keep_sv (fun id xs sp H r q => ?_) (Nat.le_trans (Nat.le_of_eq e) (hd k hk ho)) q
        split at q
        · rename_i h; exact (ih id h (by omega)).1 _ _ _ _ q
        split at q
        · exact ihj _ _ _ _ q
        · exact keep_dflt q
    refine ⟨fun xs sp H r q => ?_, hD⟩
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho] at q; exact g.keep _ _ _ _ _ q
    | none => rw [semAtF_eq P ds ho] at q; exact hD ho _ _ _ _ _ q

/-- the callee table of def k with self entry `selfX` (kinded) -/
def fsXk (P : PC) (ds : List DefA) (k : Nat) (selfX : SemDX) : Nat → SemDX :=
  fun n => if _h : n < k then semAtF P ds n else if n = k then selfX else dfltF

/-- one def k given its callees below k and a self entry with its contracts (G5): its template meets `DefO` for the
semantics whose self-calls go to `self` / `selfX` -/
theorem defRunSelf (P : PC) (ds : List DefA) (C : List J) (IG : St → Prop) (E0 : Nat) (c28 : UInt64) (KL : LayW)
    (hig : IGOK P.hb E0 IG) (he : E0 < 2 ^ 62) (hcb : ∀ s, IG s → LinkOK C s)
    (hinp : InpOK IG c28 P.c29 P.inp) (hinw : InpW KL IG) (hc18 : C.length < 2 ^ 18) (h6 : 6 < C.length) (hal : Routines C)
    (kap : P.κ < 2 ^ 40) (hb2k : 2048 ≤ P.hb) (k : Nat) (D : DefOKS P ds C k)
    (ih : ∀ n, n < k → DefO KL C (P.T n) (dA ds n).npw (dA ds n).nres IG P.hb E0 (semAt P ds n) (semAtF P ds n))
    (hkp : ∀ n, n < k → ∀ xs sp H r, semAtF P ds n xs sp H = .ok r → Kept sp H r.2) (htl : ∀ n, n < k → P.T n < C.length)
    (self : SemD) (selfX : SemDX) (hso : self = oD selfX) (hks : ∀ xs sp H r, selfX xs sp H = .ok r → Kept sp H r.2)
    (hS : DefXS KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 self)
    (hSX : ∀ fk, fk ≠ .stuck → CapD fk (stubW fk) KL C (P.T k) (dA ds k).npw IG P.hb E0 selfX) :
    DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0
      (defS (dA ds k).npw (dA ds k).nslots
        (sv (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (dA ds k).body))
      (defSF (dA ds k).npw (dA ds k).nslots
        (svF (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (fsXk P ds k selfX)
          (dA ds k).body)) := by
  have htk : P.T k < C.length := by
    have := At.len D.base.at_ (defT_ne _ _ _ _)
    have : 0 < (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres).length :=
      List.length_pos_iff.mpr (defT_ne _ _ _ _)
    omega
  let F : Nat → List UInt64 → Nat → Hp → Option (List UInt64 × Hp) := fun n =>
    if n < k then (if _h : n < k then semAt P ds n else dflt) else if n = k then self else dflt
  have hK : scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self = { scAt P ds k with fs := F } := rfl
  have X : RunCxS (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) C IG E0 c28 KL := {
    ig := hig, e62 := he, cb := hcb, p20 := D.base.p20, inp := hinp, inw := hinw, nl251 := D.nl, c18 := hc18, al := hal,
    defs := fun n hn => by
      show DefXS KL C (P.T n) (dA ds n).npw (dA ds n).nres IG P.hb E0
        (if n < k then (if _h : n < k then semAt P ds n else dflt) else if n = k then self else dflt)
      have hn' : n < k + 1 := hn
      by_cases h : n < k
      · rw [ite_eq_left h, dite_eq_left h]; exact (ih n h).ok
      · have e : n = k := by omega
        subst e; rw [ite_eq_right h, ite_eq_left rfl]; exact hS
    tl := fun n hn => by
      have hn' : n < k + 1 := hn
      by_cases h : n < k
      · exact htl n h
      · have e : n = k := by omega
        subst e; exact htk }
  have Y0 : OCx (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) C IG E0 (fsXk P ds k selfX) KL := {
    hf := fun n => by
      show (if n < k then (if _h : n < k then semAt P ds n else dflt) else if n = k then self else dflt) =
        oD (fsXk P ds k selfX n)
      unfold fsXk
      by_cases h : n < k
      · rw [ite_eq_left h, dite_eq_left h, dite_eq_left h]; exact (oD_semAt P ds n).symm
      · rw [ite_eq_right h, dite_eq_right h]
        by_cases e : n = k
        · rw [ite_eq_left e, ite_eq_left e, hso]
        · rw [ite_eq_right e, ite_eq_right e]; rfl
    defs := fun n hn fk hfk => by
      have hn' : n < k + 1 := hn
      show CapD fk (stubW fk) KL C (P.T n) (dA ds n).npw IG P.hb E0 (fsXk P ds k selfX n)
      unfold fsXk
      by_cases h : n < k
      · rw [dite_eq_left h]; exact (ih n h).fail fk hfk
      · have e : n = k := by omega
        subst e; rw [dite_eq_right h, ite_eq_left rfl]; exact hSX fk hfk
    h6 := h6, kap := kap, hb2k := hb2k }
  have hok : OkV (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (dA ds k).body := by
    rw [hK, OkV_fs]; exact D.base.ok
  have hwd : wd (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (dA ds k).body = (dA ds k).nres := by
    rw [hK, wd_fs]; exact D.base.wd
  have hat : At C (P.T k) (defT (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (dA ds k).body
      (P.T k) (dA ds k).nres) := by
    rw [hK, defT_fs]; exact D.base.at_
  have hdp : Dp (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) self) (dA ds k).body ≤ 250 := by rw [hK, Dp_fs]; exact D.dp
  refine defRunO X Y0 hok D.op hwd hdp (fun id xs sp H r q => ?_) D.base.rd D.base.pn D.q hat
  unfold fsXk at q; split at q
  · rename_i h; exact hkp id h _ _ _ _ q
  split at q
  · exact hks _ _ _ _ q
  · exact keep_dflt q

theorem defXS_dflt {KL C f p q IG hb E0} : DefXS KL C f p q IG hb E0 dflt :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h⟩

theorem capD_dfltF {fk tg KL C f p IG hb E0} (hk : fk ≠ .stuck) : CapD fk tg KL C f p IG hb E0 dfltF :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dfltF] at h; exact absurd h.symm hk⟩

/-- **program level, all outcomes**: every def k < N satisfies `DefO` (strong induction on k = call-graph order; G5: an
inner induction on the self-call depth) -/
theorem progRunO (P : PC) (ds : List DefA) (C : List J) (IG : St → Prop) (E0 : Nat) (c28 : UInt64) (KL : LayW)
    (hig : IGOK P.hb E0 IG) (he : E0 < 2 ^ 62) (hcb : ∀ s, IG s → LinkOK C s)
    (hinp : InpOK IG c28 P.c29 P.inp) (hinw : InpW KL IG) (hc18 : C.length < 2 ^ 18) (h6 : 6 < C.length) (hal : Routines C)
    (kap : P.κ < 2 ^ 40) (hb2k : 2048 ≤ P.hb) (N : Nat) (hd : ∀ k, k < N → P.ov k = none → DefOKS P ds C k) (htl0 : ∀ k, k < N → P.T k < C.length)
    (hov : ∀ k g, k < N → P.ov k = some g → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (oD (g.run P.hb)) (g.run P.hb)) :
    ∀ k, k < N → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (semAt P ds k) (semAtF P ds k) := by
  have KP := keep_semAt P ds N fun k hk ho => (hd k hk ho).dp
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    cases ho : P.ov k with
    | some g => rw [semAt_ov P ds ho, semAtF_ov P ds ho]; exact hov k g hk ho
    | none =>
    have D := hd k hk ho
    have ih' := fun n (h : n < k) => ih n h (by omega)
    have htl : ∀ n, n < k → P.T n < C.length := fun n hn => htl0 n (by omega)
    have hj : ∀ j, DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (semAtD P ds k j) (semAtDF P ds k j) := by
      intro j
      induction j with
      | zero =>
        have r := defRunSelf P ds C IG E0 c28 KL hig he hcb hinp hinw hc18 h6 hal kap hb2k k D ih' (fun n h => (KP n (by omega)).1) htl dflt dfltF rfl (fun _ _ _ _ q => keep_dflt q)
          defXS_dflt (fun _ hk => capD_dfltF hk)
        have e : fsXk P ds k dfltF = fun n => if _h : n < k then semAtF P ds n else dfltF := by
          funext n; unfold fsXk; split
          · rfl
          · split <;> rfl
        rw [e] at r
        rw [semAtD_zero, semAtDF]; exact r
      | succ j ihj =>
        have r := defRunSelf P ds C IG E0 c28 KL hig he hcb hinp hinw hc18 h6 hal kap hb2k k D ih' (fun n h => (KP n (by omega)).1) htl
          (semAtD P ds k j) (semAtDF P ds k j) (oD_semAtD P ds k j).symm ((KP k hk).2 ho j) ihj.ok ihj.fail
        rw [semAtD_succ, semAtDF]; exact r
    refine ⟨⟨fun s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩, fun fk hk =>
      ⟨fun s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_⟩⟩
    · rw [semAt_eq P ds ho] at a15
      exact (hj (depthUD (dA ds k) args)).ok.run s args H vs H' ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    · rw [semAtF_eq P ds ho] at a15
      exact ((hj (depthUD (dA ds k) args)).fail fk hk).cap s args H ret a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15

/-- on any J program that holds Gen's template of every def at its word, or, for a def in `P.ov`, a routine that does what `P.ov` says: every def, all
outcomes -/
theorem gen_defs_runV (P : PC) (ds : List DefA) (C : List J) (IG : St → Prop) (E0 : Nat) (c28 : UInt64)
    (KL : LayW) (n : Nat)
    (hig : IGOK P.hb E0 IG) (he : E0 < 2 ^ 62) (hcb : ∀ s, IG s → LinkOK C s)
    (hinp : InpOK IG c28 P.c29 P.inp) (hinw : InpW KL IG) (hc18 : C.length < 2 ^ 18) (h6 : 6 < C.length) (hal : Routines C)
    (kap : P.κ < 2 ^ 40) (hb2k : 2048 ≤ P.hb) (htl : ∀ k, k < n → P.T k < C.length)
    (hC : ∀ k, k < n → P.ov k = none → At C (P.T k) (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres))
    (hov : ∀ k g, k < n → P.ov k = some g → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (oD (g.run P.hb)) (g.run P.hb))
    (hd : ∀ k, k < n → (dA ds k).npw < 2 ^ 20 ∧ (dA ds k).npw ≤ (dA ds k).nslots ∧ OkV (scAt P ds k) (dA ds k).body ∧
      wd (scAt P ds k) (dA ds k).body = (dA ds k).nres ∧ (∀ j, rd (dA ds k).body j → j < (dA ds k).npw) ∧
      OpV (dA ds k).body ∧ (dA ds k).nslots < 251 ∧ (dA ds k).nres < 251 ∧ Dp (scAt P ds k) (dA ds k).body ≤ 250) :
    ∀ k, k < n → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (semAt P ds k) (semAtF P ds k) := by
  refine progRunO P ds C IG E0 c28 KL hig he hcb hinp hinw hc18 h6 hal kap hb2k n (fun k hk ho => ?_) htl hov
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hd k hk
  exact ⟨⟨a1, a2, a3, a4, a5, hC k hk ho⟩, a6, a7, a8, a9⟩

/-- on any J program holding Gen's def templates: every def, all outcomes -/
theorem gen_defs_runO (P : PC) (ds : List DefA) (C : List J) (IG : St → Prop) (E0 : Nat) (c28 : UInt64)
    (KL : LayW) (n h : Nat)
    (hig : IGOK P.hb E0 IG) (he : E0 < 2 ^ 62) (hcb : ∀ s, IG s → LinkOK C s)
    (hinp : InpOK IG c28 P.c29 P.inp) (hinw : InpW KL IG) (hc18 : C.length < 2 ^ 18) (h6 : 6 < C.length) (hal : Routines C)
    (kap : P.κ < 2 ^ 40) (hb2k : 2048 ≤ P.hb) (hn : ∀ k, P.ov k = none) (hC : At C h (defsJ P ds 0 n))
    (hT : ∀ j, j < n → P.T j = h + (defsJ P ds 0 j).length)
    (hd : ∀ k, k < n → (dA ds k).npw < 2 ^ 20 ∧ (dA ds k).npw ≤ (dA ds k).nslots ∧ OkV (scAt P ds k) (dA ds k).body ∧
      wd (scAt P ds k) (dA ds k).body = (dA ds k).nres ∧ (∀ j, rd (dA ds k).body j → j < (dA ds k).npw) ∧
      OpV (dA ds k).body ∧ (dA ds k).nslots < 251 ∧ (dA ds k).nres < 251 ∧ Dp (scAt P ds k) (dA ds k).body ≤ 250) :
    ∀ k, k < n → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (semAt P ds k) (semAtF P ds k) := by
  have at_ : ∀ k, k < n → At C (P.T k) (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres) := fun k hk => by
    have := At_defsJ n 0 h hC (fun j hj => by rw [Nat.zero_add]; exact hT j hj) k hk
    rwa [Nat.zero_add] at this
  refine gen_defs_runV P ds C IG E0 c28 KL n hig he hcb hinp hinw hc18 h6 hal kap hb2k (fun k hk => ?_) (fun k hk _ => at_ k hk)
    (fun k g _ e => by rw [hn k] at e; cases e) hd
  have := At.len (at_ k hk) (defT_ne _ _ _ _)
  have : 0 < (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres).length := List.length_pos_iff.mpr (defT_ne _ _ _ _)
  omega

end Templates
