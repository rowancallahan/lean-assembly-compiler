/- Nano/SelfHost/Bridge/MainConvF: the failure kinds, forward (at any stack room), and the converse in E's GenStage vocabulary.
(one file for the former MainConvF2 … MainConvF7 and MainConvG; each part keeps its header, marked [name].) -/
import Nano.SelfHost.Bridge.MainConvX
import Nano.SelfHost.Bridge.MainSelfGuard
import Nano.SelfHost.Bridge.GenP
import Nano.Run.NdTop

/- [MainConvF2] the failure kinds, forward — at ANY stack room, if E's kinded semantics fails, the
failure is `room`, or it is `cap` and `SemF` stops with `cap` there too.  Never `stuck`.  The successful prefix of a run
is the forward bridge (`NodeOK`); the failing step is checked per node. -/
namespace NanoMain
open Templates

/-- an E failure is a room failure, or a stop that `SemF` has, too -/
def FailOK {α : Type} (f : Fail) (r : Except Stop α) : Prop := f = .room ∨ ∃ xk : EStop, f = xk.f ∧ r = .error xk.s

theorem bind_err {α β : Type} {x : Except Fail α} {g : α → Except Fail β} {f : Fail} (h : x.bind g = .error f) :
    x = .error f ∨ ∃ r, x = .ok r ∧ g r = .error f := by
  cases x with
  | error e => left; cases h; rfl
  | ok r => right; exact ⟨r, rfl, h⟩

theorem map_err {α β : Type} {x : Except Fail α} {g : α → β} {f : Fail} (h : x.map g = .error f) : x = .error f := by
  cases x with
  | error e => cases h; rfl
  | ok r => cases h

/-- the value-mode failure claim -/
def CkFail (ck : List Bool → Option (List Bool × List Nat)) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ sp H f, TyG D G True Γ none e ks →
    ck F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → svF K fsX e ew sp H = .error f → FailOK f (evF cx e env)
def NodeFail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop := CkFail (OwnSpec.chk oc e) cx K fsX oc D G e

theorem fail_const (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (c : UInt64) :
    NodeFail cx K fsX oc D G (.const c) := by
  intro _ _ Γ ks F F' es env ew σ sp H f _ _ _ _ _ _ _ h
  simp only [svF, leafF] at h; split at h
  · cases h
  · cases h; exact .inl rfl

theorem localF_fail : ∀ (w k : Nat) (env : Env) (sp : Nat) (H : Hp) (f : Fail), localF k w env sp H = .error f → f = .room
  | 0, _, _, _, _, _, h => by simp [localF, nilF] at h
  | w + 1, k, env, sp, H, f, h => by
    simp only [localF, pairF] at h
    rcases bind_err h with h1 | ⟨r1, h1, h2⟩
    · simp only [leafF] at h1; split at h1
      · cases h1
      · cases h1; rfl
    · rcases bind_err h2 with h3 | ⟨r2, -, h4⟩
      · exact localF_fail w (k + 1) env _ _ f h3
      · cases h4

theorem fail_loc (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (s w : Nat) :
    NodeFail cx K fsX oc D G (.loc s w) := by
  intro _ _ Γ ks F F' es env ew σ sp H f _ _ _ _ _ _ _ h
  simp only [svF] at h
  exact .inl (localF_fail w s ew sp H f h)

theorem pairF_fail {wa : Nat} {SA SB : SemWX} {env : Env} {sp : Nat} {H : Hp} {f : Fail}
    (h : pairF wa SA SB env sp H = .error f) :
    SA env sp H = .error f ∨ ∃ r1, SA env sp H = .ok r1 ∧ SB env (sp - 8 * wa) r1.2 = .error f := by
  simp only [pairF] at h
  rcases bind_err h with h1 | ⟨r1, h1, h2⟩
  · exact .inl h1
  · rcases bind_err h2 with h3 | ⟨r2, -, h4⟩
    · exact .inr ⟨r1, h1, h3⟩
    · cases h4

/-- a right operand brought to a register fails only as its pushing semantics does -/
theorem rightF_fail {b : ParSpec.Nd} {S : SemWX} {env : Env} {sp : Nat} {H : Hp} {f : Fail}
    (h : rightF b S env sp H = .error f) : S env sp H = .error f := by
  cases hl : leafR b with
  | none => rwa [rightF_none hl] at h
  | some V => rw [rightF_some hl] at h; cases h

/-- `RsX`, and the call of an identity def fails only by room -/
structure RsF (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) : Prop where
  x : RsX cx K oc D
  room : ∀ i, oc.ids.getD i false = true → ∀ ws sp H f, fsX i ws sp H = .error f → f = .room
instance {cx : Ctx} {K : SC} {fsX : Nat → SemDX} {oc : OwnSpec.Cx} {D : List Sig} : CoeOut (RsF cx K fsX oc D) (RsX cx K oc D) := ⟨RsF.x⟩

/-- the operand pair of BIN / IF fails only as one of its operands does -/
theorem operands_fail {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx}
    {D : List Sig} {a b : ParSpec.Nd}
    (hNa : NodeOK cx K oc D G a) (hFa : NodeFail cx K fsX oc D G a) (hFb : NodeFail cx K fsX oc D G b)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsF cx K fsX oc D)
    {Γ : List (Option Kd)} {F : List Bool} {env : List W} {ew : Env} {σ : AH} {sp : Nat} {H : Hp} {f : Fail}
    (ta : TyG D G True Γ none a [.w]) (tb : TyG D G True Γ none b [.w]) {a0 b0 : List Bool × List Nat}
    (hca : OwnSpec.chk oc a F = some a0) (hcb : OwnSpec.chk oc b a0.1 = some b0)
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F)
    (h : pairF 1 (svF K fsX a) (rightF b (svF K fsX b)) ew sp H = .error f) :
    f = .room ∨ ∃ xk : EStop, f = xk.f ∧ (val (evF cx a env) = .error xk.s ∨
      ∃ va, val (evF cx a env) = .ok va ∧ val (evF cx b env) = .error xk.s) := by
  rcases pairF_fail h with h1 | ⟨r1, h1, h2⟩
  · rcases hFa hC hK2 Γ _ F _ _ env ew σ sp H f ta hca hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨xk, rfl, .inl (by rw [he]; rfl)⟩
  · have h1' : sv K a ew sp H = some r1 := by rw [← svF_eq K fsX hf, h1]; rfl
    obtain ⟨σ1, v1, eva, hA1, -, hE1, -, -, h81, hb1, -, -⟩ :=
      hNa hC hK2 Γ _ F _ _ env ew σ sp H r1.1 r1.2 ta hca hE hA h8 hhb hr h1'
    rcases hFb hC hK2 Γ _ _ _ _ env ew σ1 _ r1.2 f tb hcb hE1 hA1 h81 hb1
        (hr.keep (chk_keep hK2 hW ta rfl _ _ _ hca).1) (rightF_fail h2) with h | ⟨xk, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨xk, rfl, .inr ⟨v1, by rw [eva]; rfl, by rw [he]; rfl⟩⟩

theorem fail_bin (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (op : Nat) (a b : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b)
    (hFa : NodeFail cx K fsX oc D G a) (hFb : NodeFail cx K fsX oc D G b) : NodeFail cx K fsX oc D G (.bin op a b) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | bin o1 ta tb =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, -⟩ := hc
    simp only [svF, fin2F] at h
    rcases bind_err h with h1 | ⟨r, h1, h2⟩
    · rcases operands_fail hf hNa hFa hFb hC hK2 hW ta tb hca hcb hE hA h8 hhb hr h1 with h | ⟨xk, rfl, ea | ⟨va, ea, eb⟩⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by simp [evF, ea, bind, Except.bind]⟩
      · exact .inr ⟨xk, rfl, by simp [evF, ea, eb, bind, Except.bind]⟩
    · have h1' : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r.1, r.2) := by rw [← pairF_eq K fsX hf, h1]; rfl
      obtain ⟨σ2, x1, x2, -, -, hu, -⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy hE hA h8 hhb hr h1'
      rw [hu] at h2
      simp [aluF2, ofO] at h2; cases h2

theorem fail_ite (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b)
    (hFa : NodeFail cx K fsX oc D G a) (hFb : NodeFail cx K fsX oc D G b) (hFt : NodeFail cx K fsX oc D G t)
    (hFe : NodeFail cx K fsX oc D G e) : NodeFail cx K fsX oc D G (.ite c a b t e) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    cases hsig : sigS c a b with
    | some q =>
    obtain ⟨s, s'⟩ := q
    obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
    simp only [svF, hsig] at h
    by_cases c1 : H.top + 8 ≤ sp
    · rw [ifF_ok (sig_blk s s' ew sp H c1)] at h
      obtain ⟨fa, -, -, wa⟩ := chk_sigop hca
      obtain ⟨fb, -, -, wb⟩ := chk_sigop hcb
      have fy : y.1 = F := by rw [(two_spec hy).1, fb, fa]
      rw [fy] at h1 h3 hry
      have eva := sigop_val (cx := cx) hK2 hE ta wa
      have evb := sigop_val (cx := cx) hK2 hE tb wb
      have hev : evF cx (ParSpec.Nd.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
          (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) env =
          (if ew s + 9223372036854775808 < ew s' + 9223372036854775808 then evF cx t env else evF cx e env) := by
        generalize ParSpec.Nd.bin 1 (.loc s 1) (.const 9223372036854775808) = A at eva ⊢
        generalize ParSpec.Nd.bin 1 (.loc s' 1) (.const 9223372036854775808) = B at evb ⊢
        simp [evF, eva, evb, val, bind, Except.bind]
      have hcm : cmpF 3 (ew s) (ew s') ↔ ew s + 9223372036854775808 < ew s' + 9223372036854775808 := by
        unfold cmpF; simp [UInt64.lt_iff_toNat_lt]
      rw [hev]
      by_cases hcmp : cmpF 3 (ew s) (ew s')
      · rw [ite_eq_left (hcm.1 hcmp)]; rw [ite_eq_left hcmp] at h
        exact hFt hC hK2 Γ ks _ _ _ env ew σ sp H f tt h1 hE hA h8 hhb hry h
      · rw [ite_eq_right (fun q => hcmp (hcm.2 q))]; rw [ite_eq_right hcmp] at h
        exact hFe hC hK2 Γ ks _ _ _ env ew σ sp H f te h3 hE hA h8 hhb hry h
    · rw [ifF_err (sig_blk_room s s' ew sp H c1)] at h; injection h with h; exact .inl h.symm
    | none =>
    simp only [svF, hsig, ifF] at h
    rcases bind_err h with hp | ⟨r, hp, hq⟩
    · rcases operands_fail hf hNa hFa hFb hC hK2 hW ta tb hca hcb hE hA h8 hhb hr hp with h | ⟨xk, rfl, ea | ⟨va, ea, eb⟩⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by simp [evF, ea, bind, Except.bind]⟩
      · exact .inr ⟨xk, rfl, by simp [evF, ea, eb, bind, Except.bind]⟩
    · have hp' : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r.1, r.2) := by rw [← pairF_eq K fsX hf, hp]; rfl
      obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
        hE hA h8 hhb hr hp'
      have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
        evF_ite_w hc12 eva evb
      rw [hev']
      rw [hu] at hq
      simp only at hq
      by_cases hcmp : cmpF c x1 x2
      · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)]
        simp only [hcmp, ite_true] at hq
        exact hFt hC hK2 Γ ks _ _ _ env ew σ2 sp r.2 f tt h1 hE2 hA2 h82 hb2 hry hq
      · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))]
        simp only [hcmp] at hq
        exact hFe hC hK2 Γ ks _ _ _ env ew σ2 sp r.2 f te h3 hE2 hA2 h82 hb2 hry hq

theorem hd_fail {cx : Ctx} {K : SC} {fsX : Nat → SemDX} {oc : OwnSpec.Cx} {D : List Sig} {v : ParSpec.Nd} (h : ∀ ds, CkFail (OwnSpec.chkV oc ds v) cx K fsX oc D G v) {w : Nat} {ds : List Nat}
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {Γ ks F F' es env ew σ sp H f} (hT : TyGH D G True Γ v ks) (hw : ks.length = w) (hc : OwnSpec.chkV oc ds v F = some (F', es))
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F)
    (hs : letVF K.hb (frV w v) (svF K fsX v) ew sp H = .error f) : FailOK f (evF cx v env) := by
  cases hT with
  | val hT => rw [hT.frV w] at hs; exact h ds hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr hs
  | free hj hb =>
    cases hb trivial
    subst hw; obtain ⟨H', e⟩ := (free_ok (cx := cx) (sp := sp) hK2 hj hc hE hA).1
    simp [letVF, frV, e, ofO] at hs

theorem fail_let (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (hFv : ∀ ds, CkFail (OwnSpec.chkV oc ds v) cx K fsX oc D G v)
    (hFb : NodeFail cx K fsX oc D G b) : NodeFail cx K fsX oc D G (.letE s w v b) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | letE hv htv hsl hfr hb =>
    rename_i tv
    rw [OwnSpec.chk_let] at hc
    simp only [Option.bind_eq_some_iff] at hc
    obtain ⟨v0, hcv, v1, htr, hc⟩ := hc
    split at hc
    · rename_i hcond
      obtain ⟨-, hsK, hv12, -⟩ := hcond
      obtain ⟨b0, hcb, htr2⟩ := Option.bind_eq_some_iff.1 hc
      simp only [svF, letF] at h
      rcases bind_err h with h1 | ⟨r1, hs1, h2⟩
      · rcases hd_fail hFv hC hK2 hv htv hcv hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, val, bind, Except.bind]⟩
      · have hs1' : letV K.hb (frV w v) (sv K v) ew sp H = some r1 := by rw [← letVF_eq K fsX hf, hs1]; rfl
        obtain ⟨σ1, x, evx, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
          hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1'
        obtain ⟨m2, hR2, r2, ro, hrv⟩ := trR_spec hK2 _ x r1.1 _ _ _ hR1 hE1 hsh1 ((chkV_keep hK2 hW hv _ _ _ hcv).imp_left hr.keep) htr
        obtain ⟨-, kv, -⟩ := evFH_ok hC hv env hE.ty
        have hk := kv x evx
        have hxl : x.length = w := by rw [← kOf_length, hk, htv]
        have hel := hE.len
        have hss : setSlots env s x = .ok (env.take s ++ x ++ env.drop (s + x.length)) := by
          simp only [setSlots]; rw [ite_eq_left (by omega)]
        obtain ⟨env1, e1, he1⟩ := setSlots_ok (vs := x) (s := s) hE.ty (by omega)
        rw [hss] at e1; cases e1
        rw [hk] at he1
        have hEb' := let_envI (r := r1.1) (hE1.mono m2) hR2 hv12 r2 ro hrv hxl hsK htv hsl he1
        have hle : evF cx (ParSpec.Nd.letE s w v b) env = evF cx b (env.take s ++ x ++ env.drop (s + x.length)) := by
          simp only [evF, evx, val, bind, Except.bind]; rw [ite_eq_left hxl]; simp only [hss]
        rw [hle]
        exact hFb hC hK2 _ ks _ _ _ _ _ σ1 sp r1.2 f hb hcb hEb' hA1 h81 hb1 hrv h2
    · cases hc

/-- argument lists -/
def ClaimFail (K : SC) (oc : OwnSpec.Cx) (T : List (Option Kd) → List Kd → Prop) (cs : List ParSpec.Nd)
    (E : List W → Except Stop (List W)) (S : SemWX) : Prop :=
    ∀ {Γ ks ds F F1 es0 esA env ew σ sp H f}, T Γ ks → OwnSpec.lstA oc cs ds F es0 = some (F1, esA) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    S ew sp H = .error f → FailOK f (E env)
def LstFail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (cs : List ParSpec.Nd) : Prop :=
  ClaimFail K oc (fun Γ ks => TyGL D G True Γ cs ks) cs (evFL cx cs) (svLF K fsX cs)
def ItemFail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (n : ParSpec.Nd) : Prop :=
  ClaimFail K oc (fun Γ ks => TyG D G True Γ none n ks) [n] (fun env => val (evF cx n env)) (svF K fsX n)

theorem lst_fail2 (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsF cx K fsX oc D) :
    (∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) → LstFail cx K fsX oc D G cs) ∧
    ∀ n, (∀ m ∈ flat oc.ids [n], NodeOK cx K oc D G m ∧ NodeFail cx K fsX oc D G m) → ItemFail cx K fsX oc D G n := by
  refine flat_ind ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [svLF, nilF] at h
  · intro n r hN hn ih Γ ks ds F F1 es0 esA env ew σ sp H f hT hl hE hA h8 hb hr h
    cases hT with
    | cons tn tr _ =>
      rw [OwnSpec.lstA_split] at hl
      obtain ⟨x, hcn, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [svLF] at h
      rcases pairF_fail h with h1 | ⟨r1, h1, h2⟩
      · rcases hn tn hcn hE hA h8 hb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evFL, he, bind, Except.bind]⟩
      · have h1' : sv K n ew sp H = some (r1.1, r1.2) := by rw [← svF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v1, -, -, evn, hA1, -, hE1, -, -, h81, hb1, -, -⟩ := (lst_ok2 cx K oc D hC hK2 hW).2 n (fun m hm => (hN m hm).1)
          tn hcn hE hA h8 hb hr h1'
        rcases ih tr hl hE1 hA1 h81 hb1 (hr.keep (item_keep hK2 hW tn hcn).1) h2 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evFL, evn, he, bind, Except.bind]⟩
  · intro cs ih Γ ks ds F F1 es0 esA env ew σ sp H f hT hl hE hA h8 hb hr h
    cases hT with
    | pair tl =>
      rw [OwnSpec.lstA_pair] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      rw [svF] at h
      rcases ih tl hx hE hA h8 hb hr h with h | ⟨xk, rfl, he⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by simp [evF, he, val, bind, Except.bind]⟩
  · intro i as hi hN ih Γ ks ds F F1 es0 esA env ew σ sp H f hT hl hE hA h8 hb hr h
    cases hT with
    | call tl hd hgi =>
      rw [OwnSpec.lstA_id _ hi] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      rw [svF] at h
      rcases bind_err h with h | ⟨r1, -, h⟩
      · rcases ih tl hx hE hA h8 hb hr h with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, val, bind, Except.bind]⟩
      · exact .inl (hW.room _ (by simp only [OwnSpec.idc, Bool.and_eq_true] at hi; exact hi.2) _ _ _ _ h)
  · intro n hp hi hN Γ ks ds F F1 es0 esA env ew σ sp H f tn hl hE hA h8 hb hr h
    rw [OwnSpec.lstA_cons _ hp hi] at hl
    obtain ⟨x, hcn, -⟩ := Option.bind_eq_some_iff.1 hl
    rcases hN.2 hC hK2 Γ _ F _ _ env ew σ sp H f tn hcn hE hA h8 hb hr h with h | ⟨xk, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨xk, rfl, by simp only [he]; rfl⟩

theorem lst_fail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsF cx K fsX oc D) :
    ∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) → LstFail cx K fsX oc D G cs :=
  (lst_fail2 cx K fsX hf oc D hC hK2 hW).1

theorem fail_pair (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (cs : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) :
    NodeFail cx K fsX oc D G (.pair cs) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | pair tl =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := hc
    simp only [svF] at h
    rcases lst_fail cx K fsX hf oc D hC hK2 hW cs hN tl hl hE hA h8 hhb hr h with h | ⟨xk, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩

/-- the value of a `let` (`letv_ok`) -/
theorem letv_fail {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx} {D : List Sig}
    (hW : RsF cx K fsX oc D) {v : ParSpec.Nd} (h1 : NodeFail cx K fsX oc D G v)
    (h2 : ∀ cs, v = .pair cs → ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) (ds : List Nat) :
    CkFail (OwnSpec.chkV oc ds v) cx K fsX oc D G v := by
  cases v with
  | pair cs =>
    intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
    cases hT with
    | pair tl =>
      simp only [svF] at h
      rcases lst_fail cx K fsX hf oc D hC hK2 hW cs (h2 cs rfl) tl hc hE hA h8 hhb hr h with h | ⟨xk, rfl, he⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
  | _ => exact h1

/- [MainConvF3] the failure kinds forward — prims (only a full buffer's push gives `cap`, never `stuck`)
and calls. -/
/-- `NodeFail` for a given kinded semantics `S` of the node -/
def NodeFailS (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) (S : SemWX) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ sp H f, TyG D G True Γ none e ks →
    OwnSpec.chk oc e F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → S ew sp H = .error f → FailOK f (evF cx e env)

/-- a PRIM's failure kinds on `primSF` -/
theorem fail_prim0 (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (hX : CtxR cx K) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) :
    NodeFailS cx K oc D G (.prim p as) (primSF K p (svLF K fsX as)) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | prim tl hpk hnil =>
    rename_i ps
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, ⟨yF, yE⟩, hfn, -⟩ := hc
    obtain ⟨-, hk⟩ := evFL_ok hC tl env hE.ty
    obtain ⟨-, hfc, hfb⟩ := fin_some (OwnSpec.finP_fin hfn)
    have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
    have hNF := hN
    by_cases h10 : 10 < p
    · -- `+ - *` on Nats
      obtain ⟨hp3, rfl, rfl⟩ := nat_kinds h10 hpk
      rw [primSF_nat K h10] at h
      unfold fin2F at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        obtain ⟨a, b, hu, rfl, rfl⟩ := nat_args hp3 hR1 hE1 (hk v' evl') hok hfc
        rw [hu] at h2; simp only at h2
        cases hw : natW p a b with
        | some w => rw [hw] at h2; cases h2
        | none => rw [hw] at h2; cases h2; exact .inr ⟨.big, rfl, by simp [evF, evl', primF_nat cx hp3, hw, bind, Except.bind, EStop.s]⟩
    rcases kinds_cases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left 9
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, leafF] at h
      split at h
      · cases h
      · cases h; exact .inl rfl
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, fin1F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨x, rfl⟩ := kOf_w kv
        obtain ⟨u0, hu⟩ := List.length_eq_one_iff.1 (show r1.1.length = 1 by simp at ln; omega)
        rw [hu] at h2; simp [primF1, rdF1, ofO] at h2; try cases h2
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, leafF] at h
      split at h
      · cases h
      · cases h; exact .inl rfl
    · simp (config := { decide := true }) only [primSF, ite_false, fin2F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨l, x, rfl⟩ := kOf_bw kv
        obtain ⟨a, xw, hu⟩ := len2 (show r1.1.length = 2 by simp at ln; omega)
        obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have hd : OwnSpec.dest (some (OwnSpec.dsP 4)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
        obtain ⟨hσ, -, -⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl (by rw [hu]; rfl) hG
        rw [hu] at h2
        simp (config := { decide := true }) only [primF2F, ite_false] at h2
        rcases Nat.lt_or_ge l.length K.κ with hlt | hge
        · rcases hA1.push_fail hσ (map_err h2) with rfl | ⟨-, q⟩
          · exact .inl rfl
          · omega
        · rw [hA1.push_cap hσ hge] at h2
          cases h2
          refine .inr ⟨.cap, rfl, ?_⟩
          have hge' : ¬ l.length < cx.κ := by rw [← hX.κ]; omega
          simp [evF, evl', primF, prim, push, hge', EStop.s, bind, Except.bind]
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, oneF] at h
      exact .inl (hA.take_fail ini_lt (map_err h))
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, fin1F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨l, rfl⟩ := kOf_b kv
        obtain ⟨a, hu⟩ := List.length_eq_one_iff.1 (show r1.1.length = 1 by simp at ln; omega)
        obtain ⟨e0, rfl⟩ := List.length_eq_one_iff.1 (show x2.length = 1 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.add_zero] at hG
        have := finC_none1 _ _ _ _ (fun i hi => by simp at hi; subst hi; simp [OwnSpec.dest, OwnSpec.dsP]) hfc; subst this
        have hσ := arg_buf hR1 hE1 hr1 (i := 0) rfl rfl (by rw [hu]; rfl) hG
          (fun ho => finB_own2 0 _ hfb 0 e0 rfl ho (by simp [OwnSpec.dest, OwnSpec.dsP]))
        rw [hu] at h2; simp (config := { decide := true }) [primF1, bsize_at (bufAt_of hA1 hσ), ofO] at h2; try cases h2
    · simp (config := { decide := true }) only [primSF, ite_false, fin2F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨l, i, rfl⟩ := kOf_bw kv
        obtain ⟨a, iw, hu⟩ := len2 (show r1.1.length = 2 by simp at ln; omega)
        obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have := finC_none1 _ _ _ _ (fun j hi => by
          simp at hi; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [OwnSpec.dest, OwnSpec.dsP]) hfc
        subst this
        have hσ := arg_buf hR1 hE1 hr1 (i := 0) rfl rfl (by rw [hu]; rfl) hG
          (fun ho => finB_own2 0 _ hfb 0 e0 rfl ho (by simp [OwnSpec.dest, OwnSpec.dsP]))
        rw [hu] at h2; simp (config := { decide := true }) [primF2F, bget_at (bufAt_of hA1 hσ), ofO] at h2; try cases h2
    · simp (config := { decide := true }) only [primSF, ite_true, ite_false, fin3F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨l, i, x, rfl⟩ := kOf_bww kv
        obtain ⟨a, iw, xw, hu⟩ := len3 (show r1.1.length = 3 by simp at ln; omega)
        obtain ⟨e0, e1, e2, rfl⟩ := len3 (show x2.length = 3 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have hd : OwnSpec.dest (some (OwnSpec.dsP 8)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
        obtain ⟨hσ, -, -⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl (by rw [hu]; rfl) hG
        obtain ⟨H2, hp, -⟩ := bset_at (bufAt_of hA1 hσ) iw xw 0
        rw [hu] at h2
        simp only at h2
        rw [show (bsetF K.hb a iw xw (sp - 24) r1.2) = bsetF K.hb a iw xw 0 r1.2 from rfl, hp] at h2
        simp [ofO] at h2; try cases h2
    · simp (config := { decide := true }) only [primSF, ite_false, fin2F] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hNF tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have kv := hk v' evl'
        have ln := hR1.len
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨l, x, rfl⟩ := kOf_bw kv
        obtain ⟨a, xw, hu⟩ := len2 (show r1.1.length = 2 by simp at ln; omega)
        obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have hd : OwnSpec.dest (some (OwnSpec.dsP 9)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
        obtain ⟨hσ, -, -⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl (by rw [hu]; rfl) hG
        rw [hu] at h2
        simp (config := { decide := true }) only [primF2F, ite_false] at h2
        rcases Nat.lt_or_ge l.length K.κ with hlt | hge
        · rcases hA1.push_fail hσ (map_err h2) with rfl | ⟨-, q⟩
          · exact .inl rfl
          · omega
        · rw [hA1.push_cap hσ hge] at h2
          cases h2
          refine .inr ⟨.cap, rfl, ?_⟩
          have hge' : ¬ l.length < cx.κ := by rw [← hX.κ]; omega
          simp [evF, evl', primF, prim, push, hge', EStop.s, bind, Except.bind]

theorem fail_prim (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (hX : CtxR cx K) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) : NodeFail cx K fsX oc D G (.prim p as) := by
  have h0 := fail_prim0 cx K fsX hf oc D hW hX p as hN
  show NodeFailS cx K oc D G (.prim p as) (svF K fsX (.prim p as))
  simp only [svF]; exact h0

/-- a def's failure contract: on related arguments, E's kinded def fails only by room, or by cap when `SemF`'s does -/
def DefFail (hb κ : Nat) (Pk : List Kd) (P : List Nat) (f : List W → Except Stop (List W)) (g : SemDX) : Prop :=
  ∀ σ args ws sp H fl, AHeap hb κ H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws →
    g ws sp H = .error fl → FailOK fl (f args)

def CallFail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) : Prop :=
  ∀ (i : Nat) P R, oc.ps[i]? = some P → oc.rs[i]? = some R → ∃ f, cx.defs[i]? = some f ∧
    (G i → ∀ sg, D[i]? = some sg → DefFail K.hb K.κ sg.1 P f (fsX i))

theorem fail_call (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx)
    (D : List Sig) (hW : RsF cx K fsX oc D) (hCF : CallFail cx K fsX oc D G) (i : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) : NodeFail cx K fsX oc D G (.call i as) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H fl hT hc hE hA h8 hhb hr h
  cases hT with
  | call tl hd hgi =>
    simp only [OwnSpec.chk] at hc
    split at hc
    · rename_i P R hP hRr
      obtain ⟨⟨x1, x2⟩, hl, h'⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨⟨yF, yE⟩, hfn, -⟩ := Option.map_eq_some_iff.1 h'
      simp only [svF, callF] at h
      rcases bind_err h with h1 | ⟨r1, h1, h2⟩
      · rcases lst_fail cx K fsX hf oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩
      · have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
        have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        simp only [List.nil_append] at hesA; subst hesA
        have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
        obtain ⟨hlP, hfc, hfb⟩ := fin_some hfn
        simp only at hlP hfc hfb
        obtain ⟨hArgs, -, -⟩ := fin_args hR1 hE1 hr1 hS1 hM1 hfc hfb hlP (fun i e he => by simpa using hok i e he)
        obtain ⟨f, hfd, hDF⟩ := hCF i P R hP hRr
        rcases hDF (hgi trivial) _ hd σ1 v' r1.1 _ r1.2 fl hA1 h81 hb1 ((evFL_ok hC tl env hE.ty).2 v' evl') hArgs h2 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, evl', hfd, he, bind, Except.bind]⟩
    · split at hc
      · rename_i hsR; rw [hW.x.w.1] at hsR; cases hsR
      · cases hc

mutual
/-- **value mode, every node**: E's kinded semantics fails only by room, or by cap when `evF` does -/
theorem fail_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsF cx K fsX oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCF : CallFail cx K fsX oc D G) :
    ∀ e : ParSpec.Nd, NodeFail cx K fsX oc D G e
  | .const c => fail_const cx K fsX oc D c
  | .loc s w => fail_loc cx K fsX oc D s w
  | .bin op a b => fail_bin cx K fsX hf oc D hW op a b (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF a) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF b)
  | .ite c a b t e => fail_ite cx K fsX hf oc D hW c a b t e (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF a) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF b)
      (fail_all cx K fsX hf oc D hRs hW hX hCR hCF t) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF e)
  | .letE s w v b => fail_let cx K fsX hf oc D hW s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_fail hf hW (fail_all cx K fsX hf oc D hRs hW hX hCR hCF v) fun cs e => by subst e; exact fails_all cx K fsX hf oc D hRs hW hX hCR hCF cs) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF b)
  | .pair cs => fail_pair cx K fsX hf oc D hW cs (fails_all cx K fsX hf oc D hRs hW hX hCR hCF cs)
  | .call i as => fail_call cx K fsX hf oc D hW hCF i as (fails_all cx K fsX hf oc D hRs hW hX hCR hCF as)
  | .prim p as => fail_prim cx K fsX hf oc D hW hX p as (fails_all cx K fsX hf oc D hRs hW hX hCR hCF as)
  | .loop z s => fun _ _ Γ ks F F' es env ew σ sp H f _ hc => by simp [OwnSpec.chk] at hc
  | .cont e => fun _ _ Γ ks F F' es env ew σ sp H f hT => by cases hT
theorem fails_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsF cx K fsX oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCF : CallFail cx K fsX oc D G) :
    ∀ cs : List ParSpec.Nd, ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n
  | [] => fun _ h => by simp [flat] at h
  | c :: cs => mem_flat (fun d e n hn => by subst e; exact fails_all cx K fsX hf oc D hRs hW hX hCR hCF d n hn) (fun _ d e n hn => by subst e; exact fails_all cx K fsX hf oc D hRs hW hX hCR hCF d n hn)
      ⟨node_all cx K oc D hRs hW hX hCR c, fail_all cx K fsX hf oc D hRs hW hX hCR hCF c⟩
      (fails_all cx K fsX hf oc D hRs hW hX hCR hCF cs)
end

/- [MainConvF4] the failure kinds forward — tail mode (loop arms). -/
def TailFail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ sk ks F F' es env ew σ sp H f, TyG D G True Γ (some sk) e ks →
    OwnSpec.chk oc e F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → stF K fsX e ew sp H = .error f → FailOK f (evF cx e env)

theorem tfail_exit {cx : Ctx} {K : SC} {fsX : Nat → SemDX} {oc : OwnSpec.Cx} {D : List Sig} {e : ParSpec.Nd}
    (hN : NodeFail cx K fsX oc D G e) (hT' : ∀ Γ sk ks, TyG D G True Γ (some sk) e ks → TyG D G True Γ none e ks)
    (hst : ∀ env sp H, stF K fsX e env sp H = exitF (svF K fsX e) env sp H) : TailFail cx K fsX oc D G e := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  rw [hst] at h
  exact hN hC hK2 Γ ks F F' es env ew σ sp H f (hT' Γ sk ks hT) hc hE hA h8 hhb hr (map_err h)

theorem tfail_cont {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx}
    {D : List Sig} (hW : RsF cx K fsX oc D)
    (hAll : ∀ n, NodeOK cx K oc D G n ∧ NodeFail cx K fsX oc D G n) (e : ParSpec.Nd) : TailFail cx K fsX oc D G (.cont e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | cont te =>
    simp only [stF, contF] at h
    have h' := map_err h
    rw [OwnSpec.chk_cont] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := Option.bind_eq_some_iff.1 hc
    rcases (lst_fail2 cx K fsX hf oc D hC hK2 hW).2 e (fun n _ => hAll n) te hl hE hA h8 hhb hr h' with h | ⟨xk, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨xk, rfl, by simp [evF, he, bind, Except.bind]⟩

theorem tfail_ite (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b)
    (hFa : NodeFail cx K fsX oc D G a) (hFb : NodeFail cx K fsX oc D G b) (hFt : TailFail cx K fsX oc D G t)
    (hFe : TailFail cx K fsX oc D G e) : TailFail cx K fsX oc D G (.ite c a b t e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    cases hsig : sigS c a b with
    | some q =>
    obtain ⟨s, s'⟩ := q
    obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
    simp only [stF, hsig] at h
    by_cases c1 : H.top + 8 ≤ sp
    · rw [ifTF_ok (sig_blk s s' ew sp H c1)] at h
      obtain ⟨fa, -, -, wa⟩ := chk_sigop hca
      obtain ⟨fb, -, -, wb⟩ := chk_sigop hcb
      have fy : y.1 = F := by rw [(two_spec hy).1, fb, fa]
      rw [fy] at h1 h3 hry
      have eva := sigop_val (cx := cx) hK2 hE ta wa
      have evb := sigop_val (cx := cx) hK2 hE tb wb
      have hev : evF cx (ParSpec.Nd.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
          (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) env =
          (if ew s + 9223372036854775808 < ew s' + 9223372036854775808 then evF cx t env else evF cx e env) := by
        generalize ParSpec.Nd.bin 1 (.loc s 1) (.const 9223372036854775808) = A at eva ⊢
        generalize ParSpec.Nd.bin 1 (.loc s' 1) (.const 9223372036854775808) = B at evb ⊢
        simp [evF, eva, evb, val, bind, Except.bind]
      have hcm : cmpF 3 (ew s) (ew s') ↔ ew s + 9223372036854775808 < ew s' + 9223372036854775808 := by
        unfold cmpF; simp [UInt64.lt_iff_toNat_lt]
      rw [hev]
      by_cases hcmp : cmpF 3 (ew s) (ew s')
      · rw [ite_eq_left (hcm.1 hcmp)]; rw [ite_eq_left hcmp] at h
        exact hFt hC hK2 Γ sk ks _ _ _ env ew σ sp H f tt h1 hE hA h8 hhb hry h
      · rw [ite_eq_right (fun q => hcmp (hcm.2 q))]; rw [ite_eq_right hcmp] at h
        exact hFe hC hK2 Γ sk ks _ _ _ env ew σ sp H f te h3 hE hA h8 hhb hry h
    · rw [ifTF_err (sig_blk_room s s' ew sp H c1)] at h; injection h with h; exact .inl h.symm
    | none =>
    simp only [stF, hsig, ifTF] at h
    rcases bind_err h with hp | ⟨r, hp, hq⟩
    · rcases operands_fail hf hNa hFa hFb hC hK2 hW ta tb hca hcb hE hA h8 hhb hr hp with h | ⟨xk, rfl, ea | ⟨va, ea, eb⟩⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by simp [evF, ea, bind, Except.bind]⟩
      · exact .inr ⟨xk, rfl, by simp [evF, ea, eb, bind, Except.bind]⟩
    · have hp' : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r.1, r.2) := by rw [← pairF_eq K fsX hf, hp]; rfl
      obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
        hE hA h8 hhb hr hp'
      have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
        evF_ite_w hc12 eva evb
      rw [hev']
      rw [hu] at hq
      simp only at hq
      by_cases hcmp : cmpF c x1 x2
      · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)]
        simp only [hcmp, ite_true] at hq
        exact hFt hC hK2 Γ sk ks _ _ _ env ew σ2 sp r.2 f tt h1 hE2 hA2 h82 hb2 hry hq
      · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))]
        simp only [hcmp] at hq
        exact hFe hC hK2 Γ sk ks _ _ _ env ew σ2 sp r.2 f te h3 hE2 hA2 h82 hb2 hry hq

theorem tfail_let (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsF cx K fsX oc D) (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (hFv : ∀ ds, CkFail (OwnSpec.chkV oc ds v) cx K fsX oc D G v)
    (hFb : TailFail cx K fsX oc D G b) : TailFail cx K fsX oc D G (.letE s w v b) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H f hT hc hE hA h8 hhb hr h
  cases hT with
  | letE hv htv hsl hfr hb =>
    rename_i tv
    rw [OwnSpec.chk_let] at hc
    simp only [Option.bind_eq_some_iff] at hc
    obtain ⟨v0, hcv, v1, htr, hc⟩ := hc
    split at hc
    · rename_i hcond
      obtain ⟨-, hsK, hv12, -⟩ := hcond
      obtain ⟨b0, hcb, htr2⟩ := Option.bind_eq_some_iff.1 hc
      simp only [stF, letTF] at h
      rcases bind_err h with h1 | ⟨r1, hs1, h2⟩
      · rcases hd_fail hFv hC hK2 hv htv hcv hE hA h8 hhb hr h1 with h | ⟨xk, rfl, he⟩
        · exact .inl h
        · exact .inr ⟨xk, rfl, by simp [evF, he, val, bind, Except.bind]⟩
      · have hs1' : letV K.hb (frV w v) (sv K v) ew sp H = some r1 := by rw [← letVF_eq K fsX hf, hs1]; rfl
        obtain ⟨σ1, x, evx, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
          hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1'
        obtain ⟨m2, hR2, r2, ro, hrv⟩ := trR_spec hK2 _ x r1.1 _ _ _ hR1 hE1 hsh1 ((chkV_keep hK2 hW hv _ _ _ hcv).imp_left hr.keep) htr
        obtain ⟨-, kv, -⟩ := evFH_ok hC hv env hE.ty
        have hk := kv x evx
        have hxl : x.length = w := by rw [← kOf_length, hk, htv]
        have hel := hE.len
        have hss : setSlots env s x = .ok (env.take s ++ x ++ env.drop (s + x.length)) := by
          simp only [setSlots]; rw [ite_eq_left (by omega)]
        obtain ⟨env1, e1, he1⟩ := setSlots_ok (vs := x) (s := s) hE.ty (by omega)
        rw [hss] at e1; cases e1
        rw [hk] at he1
        have hEb' := let_envI (r := r1.1) (hE1.mono m2) hR2 hv12 r2 ro hrv hxl hsK htv hsl he1
        have hle : evF cx (ParSpec.Nd.letE s w v b) env = evF cx b (env.take s ++ x ++ env.drop (s + x.length)) := by
          simp only [evF, evx, val, bind, Except.bind]; rw [ite_eq_left hxl]; simp only [hss]
        rw [hle]
        exact hFb hC hK2 _ sk ks _ _ _ _ _ σ1 sp r1.2 f hb hcb hEb' hA1 h81 hb1 hrv h2
    · cases hc

/-- **tail mode, every node** -/
theorem tfail_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsF cx K fsX oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCF : CallFail cx K fsX oc D G) :
    ∀ e : ParSpec.Nd, TailFail cx K fsX oc D G e
  | .ite c a b t e => tfail_ite cx K fsX hf oc D hW c a b t e (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF a) (fail_all cx K fsX hf oc D hRs hW hX hCR hCF b)
      (tfail_all cx K fsX hf oc D hRs hW hX hCR hCF t) (tfail_all cx K fsX hf oc D hRs hW hX hCR hCF e)
  | .letE s w v b => tfail_let cx K fsX hf oc D hW s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_fail hf hW (fail_all cx K fsX hf oc D hRs hW hX hCR hCF v) fun cs _ => fails_all cx K fsX hf oc D hRs hW hX hCR hCF cs) (tfail_all cx K fsX hf oc D hRs hW hX hCR hCF b)
  | .cont e => tfail_cont hf hW (fun n => ⟨node_all cx K oc D hRs hW hX hCR n, fail_all cx K fsX hf oc D hRs hW hX hCR hCF n⟩) e
  | .loop z s => fun _ _ Γ sk ks F F' es env ew σ sp H f _ hc => by simp [OwnSpec.chk] at hc
  | .const v => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _) (fun _ _ _ h => by cases h; exact .const) (fun _ _ _ => by simp only [stF])
  | .loc s w => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _)
      (fun _ _ _ h => by cases h with | loc hk => exact .loc hk) (fun _ _ _ => by simp only [stF])
  | .bin op a b => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _)
      (fun _ _ _ h => by cases h with | bin o1 ta tb => exact .bin o1 ta tb) (fun _ _ _ => by simp only [stF])
  | .pair cs => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _)
      (fun _ _ _ h => by cases h with | pair tl => exact .pair tl) (fun _ _ _ => by simp only [stF])
  | .call i as => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _)
      (fun _ _ _ h => by cases h with | call tl hd hgi => exact .call tl hd hgi) (fun _ _ _ => by simp only [stF])
  | .prim p as => tfail_exit (fail_all cx K fsX hf oc D hRs hW hX hCR hCF _)
      (fun _ _ _ h => by cases h with | prim tl hp hn => exact .prim tl hp hn) (fun _ _ _ => by simp only [stF])

/- [MainConvF5] the failure kinds forward — the fuel loop. -/
theorem loop_fail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsF cx K fsX oc D)
    (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCF : CallFail cx K fsX oc D G)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    {sk : List Kd} {m : Nat} {ks : List Kd} {z s : ParSpec.Nd} {z0 s0 : List Bool × List Nat}
    (hlen : oc.K.length = 1 + sk.length + m) (hp : K.p = 1 + sk.length) (hnpw : oc.npw = 1 + sk.length)
    (tz : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) none z ks)
    (ts : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) (some sk) s ks)
    (hz0 : OwnSpec.chk oc z (List.replicate (1 + sk.length + m) false) = some z0)
    (hs0 : OwnSpec.chk oc s (List.replicate (1 + sk.length + m) false) = some s0) (σ0 : AH) (OA : UInt64 → Prop) :
    ∀ N σ H env ew sp f, LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
      (List.replicate (1 + sk.length + m) false) K.hb K.κ σ H env ew → (ew 0).toNat = N → env[0]? = some (.w (ew 0)) →
      loopGoF K.p (stF K fsX z) (stF K fsX s) sp N ew H = .error f →
      FailOK f (loopRun (evF cx z) (evF cx s) N env) := by
  have hr0 := r2_init (Kk := oc.K) hlen
  obtain ⟨ks0, ts0⟩ := chk_keep_tail hK2 hW ts _ _ _ hs0
  intro N
  induction N with
  | zero =>
    intro σ H env ew sp f hI h0 he0 h
    have hz : ew 0 = 0 := UInt64.toNat_inj.1 (by simpa using h0)
    unfold loopGoF at h; rw [ite_eq_left hz, NanoMain.stF_none' K fsX tz rfl] at h
    simp only [loopRun]
    rcases bind_err h with h1 | ⟨r, h1, h2⟩
    · rcases fail_all cx K fsX hf oc D hRs hW hX hCR hCF z hC hK2 _ ks _ _ _ env ew σ sp H f tz hz0 hI.E hI.A hI.t8
        hI.tb hr0 (map_err h1) with h | ⟨xk, rfl, he⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by rw [he]; rfl⟩
    · simp only [exitF] at h1
      cases hz' : svF K fsX z ew sp H with
      | error x => rw [hz'] at h1; cases h1
      | ok r' => rw [hz'] at h1; cases h1; cases h2
  | succ N ih =>
    intro σ H env ew sp f hI h0 he0 h
    have hnz : ew 0 ≠ 0 := fun q => by rw [q] at h0; simp at h0
    obtain ⟨x0, tl, rfl⟩ : ∃ x0 tl, env = x0 :: tl := by
      cases env with | nil => simp at he0 | cons x0 tl => exact ⟨x0, tl, rfl⟩
    have hdec : decE ew 0 = UInt64.ofNat N := by simp only [decE, ite_true]; exact dec_word h0
    have hE1 := envI_slot0 (y := UInt64.ofNat N) hI.E (by simp) hdec (fun k hk => by simp [decE, hk])
    have hO1 : OwnSt σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none) (.w (UInt64.ofNat N) :: tl)
        (decE ew) := by
      intro j l kj k1 ej
      rcases j with _ | j
      · cases ej
      · have := hI.Os (j + 1) l kj k1 ej; simpa [decE] using this
    have hss1 : setSlots (x0 :: tl) 0 [.w (UInt64.ofNat N)] = .ok (.w (UInt64.ofNat N) :: tl) := by
      simp [setSlots]
    simp only [loopRun, hss1, bind, Except.bind]
    conv at h => rw [loopGoF.eq_def]
    simp only [ite_eq_right hnz] at h
    rcases bind_err h with h1 | ⟨r1, hssF, h2⟩
    · rcases tfail_all cx K fsX hf oc D hRs hW hX hCR hCF s hC hK2 _ sk ks _ _ _ _ _ σ sp H f ts hs0 hE1 hI.A hI.t8 hI.tb
        hr0 h1 with h | ⟨xk, rfl, he⟩
      · exact .inl h
      · exact .inr ⟨xk, rfl, by rw [he]⟩
    have hss : st K s (decE ew) sp H = some r1 := by rw [← stF_eq K fsX hf, hssF]; rfl
    obtain ⟨σ2, out, evs, hA2, hE2, hCh2, hM2, h82, hb2, hout⟩ :=
      tail_all cx K oc D hRs hW hX hCR s hC hK2 _ sk ks _ _ _ _ _ σ sp H r1.1 r1.2 ts hs0 hE1 hI.A hI.t8 hI.tb hr0 hss
    rw [evs]
    have hFr := frame_step hI.Fr hCh2 ks0 hO1
    rcases hout with ⟨v', vs', rfl, hr1, -⟩ | ⟨st', ws, rfl, hr1, hst⟩
    · simp only [hr1] at h2; cases h2
    · simp only [hr1] at h2
      simp only
      have kst := (evF_ok hC ts _ hE1.ty).2.2 st' evs
      obtain ⟨sk', hsk, kst⟩ := kst
      cases hsk
      have hst_len : st'.length = sk.length := by rw [← kst, kOf_length]
      have hl1 := hE1.len
      simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate] at hl1
      have hss2 : setSlots (.w (UInt64.ofNat N) :: tl) 1 st' =
          .ok ((.w (UInt64.ofNat N) :: tl).take 1 ++ st' ++ (.w (UInt64.ofNat N) :: tl).drop (1 + st'.length)) := by
        simp only [setSlots]; rw [ite_eq_left (by simp; omega)]
      have hA' : ArgsR σ2 (OwnSpec.stD oc.K (1 + sk.length)) st' ws := by rw [← hnpw]; exact hst.1
      have hEn := envI_cont (F := List.replicate (1 + sk.length + m) false) (ew1 := decE ew) hlen hE1.ty
        (by simp [hdec]) kst hA'
      rw [show K.p - 1 = sk.length by omega] at h2
      have hw0 : setW (decE ew) 1 sk.length ws 0 = UInt64.ofNat N := by rw [setW_out _ _ _ _ _ (by omega), hdec]
      have hIn : LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
          (List.replicate (1 + sk.length + m) false) K.hb K.κ σ2 r1.2
          ((.w (UInt64.ofNat N) :: tl).take 1 ++ st' ++ (.w (UInt64.ofNat N) :: tl).drop (1 + st'.length))
          (setW (decE ew) 1 sk.length ws) := by
        refine ⟨hEn, hA2, h82, hb2, hFr, fun j l kj k1 ej => ?_⟩
        have hj1 : j < 1 + sk.length := by
          obtain ⟨kd, h⟩ := kj
          rw [loopΓ_get] at h
          by_cases a : j = 0
          · omega
          · rw [ite_eq_right a] at h
            by_cases b : j < 1 + sk.length
            · exact b
            · rw [ite_eq_right b] at h; split at h <;> simp at h
        rcases j with _ | i
        · simp at ej
        · have hi : i < sk.length := by omega
          have es' : st'[i]? = some (.b l) := by
            rw [show i + 1 = 1 + i by omega, ss_in (by simp; omega) (by omega)] at ej; exact ej
          have hw : ws.length = sk.length := by
            have := hA'.2.1; rw [this]; simp [OwnSpec.stD]; omega
          have wi : setW (decE ew) 1 sk.length ws (i + 1) = ws[i]'(by omega) := by
            rw [show i + 1 = 1 + i by omega, setW_in _ _ _ _ _ hi, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < ws.length by omega)]; rfl
          rw [wi]
          have pi := stD_get (Kk := oc.K) (npw := 1 + sk.length) (i := i) (by omega) (by omega)
          rw [show 1 + i = i + 1 by omega, k1] at pi
          simp only [show (1 : Nat) ≠ 2 by decide, ite_false] at pi
          by_cases hs : (σ (ws[i]'(by omega)).toNat).isSome
          · obtain ⟨j', l', kj', cj', ej', wj'⟩ := hst.2.1 i l _ (by rw [← hnpw] at pi; exact pi) es'
              (List.getElem?_eq_getElem _) hs
            rw [← wj']
            exact hO1 j' l' kj' (cons_owned ks0 cj') ej'
          · exact hI.Fr.gone hs
      rw [hss2]
      exact ih σ2 r1.2 _ _ sp f hIn (by rw [hw0]; exact toNat_ofNat_lt (by have := (ew 0).toNat_lt; omega))
          (by simp [hw0]) h2

/- [MainConvF6] the failure kinds forward — a def. -/
theorem def_fail (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf' : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsF cx K fsX oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCF : CallFail cx K fsX oc D G)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (d : ParSpec.DefA) (sg : Sig) (R : List Nat)
    (hTy : TyGDef D G True d sg) {ids0 : List Bool} (ps0 rs0 : List (List Nat)) (hpl : ps0.length = rs0.length)
    (hdo : OwnSpec.defOk ids0 ps0 rs0 oc.K d = some R)
    (hoc : oc = ({ ps := ps0, rs := rs0, K := oc.K, npw := d.npw, ids := ids0 } : OwnSpec.Cx).view R) (hp : K.p = d.npw) :
    DefFail K.hb K.κ sg.1 (oc.K.take d.npw) (defMeanF cx.inp cx.κ cx.defs d) (defSF d.npw d.nslots (svF K fsX d.body)) := by
  intro σ args ws sp H fl hA h8 hhb hk hArgs hx
  obtain ⟨t1, t2, t3, t4⟩ := hTy
  have hnpw : oc.npw = d.npw := by rw [hoc]; rfl
  -- G5: the walk of the def's own context passes in the self-free view `oc` (self-calls = calls of entry `ps.length`)
  have V : ∀ (sr : Option (List Nat)), sr = none ∨ sr = some R → ∀ e F x,
      OwnSpec.chk { ps := ps0, rs := rs0, K := oc.K, npw := d.npw, selfR := sr, ids := ids0 } e F = some x →
      OwnSpec.chk oc e F = some x := by
    intro sr hsr e F x h
    rw [hoc]; exact OwnSpec.chk_view { ps := ps0, rs := rs0, K := oc.K, npw := d.npw, selfR := sr, ids := ids0 } R hpl hsr e F x h
  unfold OwnSpec.defOk at hdo
  split at hdo
  · rename_i hcond
    obtain ⟨hKl, -⟩ := hcond
    obtain ⟨k, hr, hk2⟩ := Option.bind_eq_some_iff.1 hdo
    have hal : args.length = d.npw := by rw [← kOf_length, hk, t1]
    have hpk : sg.1.length = d.npw := t1.symm
    have hE0 := def_envI (F := List.replicate d.nslots false) (n := d.nslots - d.npw) hk
      (by rw [hpk]; exact hArgs) (by rw [hKl, hpk]; omega)
    rw [hpk] at hE0
    have hr0 := r2_init (Kk := oc.K) hKl
    simp only [defSF] at hx
    by_cases hfr : fl = .room
    · exact .inl hfr
    have hroom : H.top + 16 + 8 * (d.nslots - d.npw) + 2000 ≤ sp :=
      Classical.byContradiction fun c => by rw [ite_eq_right c] at hx; cases hx; exact hfr rfl
    rw [ite_eq_left hroom] at hx
    have hdm : defMeanF cx.inp cx.κ cx.defs d = fun ps =>
        if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
          let v ← val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
          if v.length = d.nres then pure v else .error .stuck
        else .error .stuck := rfl
    rw [hdm]
    simp only [hal, t2, and_self, ite_true, bind, Except.bind]
    suffices hO : FailOK fl (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (args ++ List.replicate (d.nslots - d.npw) (.w 0))) by
      rcases hO with h' | ⟨xk, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨xk, h1, by rw [h2]; rfl⟩
    generalize hbd : d.body = body at t4 hr hx ⊢
    cases t4 with
    | plain tb =>
      split at hr
      · cases tb
      · obtain ⟨⟨x1, x2⟩, hcx, -⟩ := Option.bind_eq_some_iff.1 hr
        replace hcx := V none (.inl rfl) _ _ _ hcx
        exact fail_all cx K fsX hf' oc D hRs hW hX hCR hCF _ hC hK2 _ sg.2 _ _ _ _ _ σ _ H fl tb hcx hE0 hA h8 hhb hr0 hx
    | loop hΓ tz ts =>
      rename_i z s sk n'
      obtain ⟨hsg, hn'⟩ := map_some_inj _ (Kd.w :: sk) _ _ (by simpa using hΓ)
      have hnp : d.npw = 1 + sk.length := by rw [← hpk, hsg]; simp; omega
      have hns : d.nslots = 1 + sk.length + n' := by omega
      have hOs : OwnSt σ (fun u => ∃ (j : Nat) (l : List UInt64), (oc.K.take d.npw)[j]? = some 1 ∧
          args[j]? = some (W.b l) ∧ ws[j]? = some u) oc.K (sg.1.map some ++ List.replicate (d.nslots - d.npw) none)
          (args ++ List.replicate (d.nslots - d.npw) (.w 0)) (argEnv d.npw ws) := by
        intro j l kj k1 ej
        have hj : j < d.npw := by
          obtain ⟨kd, h⟩ := kj
          refine Nat.lt_of_not_le fun hj => ?_
          rw [List.getElem?_append_right (by simp; omega)] at h; simp [List.getElem?_replicate] at h
        right
        refine ⟨j, l, ?_, by rw [← List.getElem?_append_left (show j < args.length by omega)]; exact ej, ?_⟩
        · rw [List.getElem?_take_of_lt hj, ← k1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show j < oc.K.length by omega)]; rfl
        · have hw : ws.length = d.npw := by rw [hArgs.2.1]; simp; omega
          rw [argEnv_get _ _ _ hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ws.length by omega)]
          rfl
      rw [hΓ] at hE0 hOs tz ts
      have hF : List.replicate d.nslots false = List.replicate (1 + sk.length + n') false := by rw [hns]
      rw [hF] at hE0 hr
      obtain ⟨z0, hz0, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨z1, hz1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s0, hs0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s1, hs1, hj⟩ := Option.bind_eq_some_iff.1 h
      have hc : s1.2 = [] ∨ s1.2 = z1.2 := by
        split at hj
        · assumption
        · cases hj
      rw [ite_eq_left hc] at hj; simp only [Option.some.injEq] at hj
      have hj' := join_selfR hc
      have hzR : z1.2 = R := by
        rw [hj]; split at hk2
        · exact Option.some.inj hk2
        · cases hk2
      replace hz0 := V none (.inl rfl) _ _ _ hz0
      replace hs0 := V (some z1.2) (.inr (by rw [hzR])) _ _ _ hs0
      rw [hsg] at hk
      obtain ⟨x0, rest, rfl⟩ : ∃ x0 rest, args = x0 :: rest := by
        cases args with | nil => simp [kOf] at hk | cons x0 rest => exact ⟨x0, rest, rfl⟩
      obtain ⟨n0, rfl⟩ : ∃ n0, x0 = .w n0 := by
        cases x0 with
        | w n0 => exact ⟨n0, rfl⟩
        | b l => simp [kOf, W.k] at hk
      have hw0 : argEnv d.npw ws 0 = n0 := by
        have := hArgs.2.2.1 0 (.w n0) (ws.getD 0 0) rfl (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < ws.length by
            rw [hArgs.2.1]; simp; omega)]; rfl)
        rw [argEnv_get _ _ _ (by omega)]; simp only [VR] at this; exact this
      have hLI : LI σ (fun u => ∃ (j : Nat) (l : List UInt64), (oc.K.take d.npw)[j]? = some 1 ∧
          (W.w n0 :: rest)[j]? = some (W.b l) ∧ ws[j]? = some u) oc.K
          (some Kd.w :: sk.map some ++ List.replicate n' none) (List.replicate (1 + sk.length + n') false) K.hb K.κ
          σ H (W.w n0 :: rest ++ List.replicate (d.nslots - d.npw) (.w 0)) (argEnv d.npw ws) :=
        ⟨hE0, hA, h8, hhb, fun a _ _ => rfl, hOs⟩
      simp only [svF, loopF] at hx
      have hF := loop_fail cx K fsX hf' oc D hRs hW hX hCR hCF hC hK2 (by omega) (by omega) (by omega) tz ts hz0
        hs0 σ _ n0.toNat σ H _ _ _ fl hLI (by rw [hw0]) (by simp [hw0]) (by rw [hw0] at hx; exact hx)
      simp only [evF, List.cons_append, bind, Except.bind]
      rcases hF with h' | ⟨xk, h1, h2⟩
      · exact .inl h'
      · refine .inr ⟨xk, h1, ?_⟩
        have e : loopRun (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ z e) (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ s e) n0.toNat
            (W.w n0 :: (rest ++ List.replicate (d.nslots - d.npw) (W.w 0))) = .error xk.s := h2
        rw [e]
  · cases hdo

/- [MainConvF7] the failure kinds forward — the program, and E's all-room statement: at ANY work size,
main's kinded E semantics returns `SemF`'s result, or `room`, or `cap` exactly when `SemF` stops with `cap`. -/
/-- the call of an identity def fails only by room -/
theorem ids_room (P : Templates.PC) {ds : List ParSpec.DefA} (hid : ∀ k g, P.ov k = some g → OwnSpec.isId (dA ds k) = false) {n : Nat} (X : SemDX) (i : Nat)
    (h : ((ds.take n).map OwnSpec.isId).getD i false = true) (ws : List UInt64) (sp : Nat) (H : Hp) (f : Fail)
    (hx : fsS P ds n X i ws sp H = .error f) : f = .room := by
  obtain ⟨hi, d, hd, hb⟩ := ids_get h
  have hda : dA ds i = d := by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hd; rw [dA_get ds i hl, e]
  simp only [fsS, hi, dite_true] at hx
  rw [semAtF_eq P ds (show P.ov i = none by
        cases ho : P.ov i with
        | none => rfl
        | some g => have := hid i g ho; rw [hda, show OwnSpec.isId d = true by simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, hd] using h] at this; cases this), hda] at hx
  simp only [depthUD, hb] at hx
  rw [semAtDF, hda, hb, svF, defSF] at hx
  split at hx
  · exact localF_fail _ _ _ _ _ _ hx
  · cases hx; rfl

/-- the routines fail as the defs do: out of room, or a full list -/
abbrev OvFail (ov : Nat → Option HandRun) (κ : Nat) := OvP (fun hb g sg Pk _ f => DefFail hb κ sg.1 Pk f (g.run hb)) ov κ

set_option maxHeartbeats 1000000 in
/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_fail (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hvf : OvFail P.ov P.κ inp sigs Ks ds) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧ modesTo Ks ds n = some (ps, rs) ∧
      OwnSpec.progI ((ds.take n).map OwnSpec.isId) ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i, i < n → ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (meansF inp P.κ [] ds)[i]? = some f ∧
          (G i → DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i) ∧
          DefFail P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAtF P ds i)) := by
  obtain ⟨hsl, hts, -⟩ := hTy
  have hC := meansF_ok inp P.κ ds [] [] sigs G ⟨rfl, by simp⟩ hsl (by simpa using hts)
  simp only [List.nil_append] at hC
  intro n
  induction n with
  | zero => intro _; exact ⟨[], [], rfl, rfl, rfl, hO, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨ps, rs, hl1, hl2, hst, hpo, hall⟩ := ih (by omega)
    have hdn : ds.drop n = ds[n] :: ds.drop (n + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hdn] at hpo
    obtain ⟨K, Ks', hK⟩ : ∃ K Ks', Ks.drop n = K :: Ks' := by
      cases h : Ks.drop n with
      | nil => rw [h] at hpo; simp [OwnSpec.progI] at hpo
      | cons K Ks' => exact ⟨K, Ks', rfl⟩
    rw [hK] at hpo
    simp only [OwnSpec.progI] at hpo
    split at hpo
    · rename_i R hd
      have hKn : Ks.getD n [] = K := by
        have := congrArg (·[0]?) hK; simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        simp [List.getD_eq_getElem?_getD, this]
      have hKmem : K ∈ Ks := by
        have := congrArg (·[0]?) hK; simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        exact List.mem_of_getElem? this
      obtain ⟨hKl, hpn, hRl, hR1⟩ := defOk_res hd
      have hda := dA_get ds n (by omega)
      have hsn : n < sigs.length := by omega
      obtain ⟨t1, t2, t3, t4⟩ := hts n ds[n] sigs[n] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      -- G5: the def's context with self entry `f` (SemF) / `X` (E)
      have hpl : ps.length = rs.length := by rw [hl1, hl2]
      have hmn : ((meansF inp P.κ [] ds).take n).length = n := by
        rw [List.length_take, means_len]; simp; omega
      have hDt : sigs.take (n + 1) = sigs.take n ++ [sigs[n]] := List.take_succ_eq_append_getElem hsn
      have hT1 : TyGDef (sigs.take n ++ [sigs[n]]) G (G n) ds[n] sigs[n] := hDt ▸ ⟨t1, t2, t3, t4⟩
      let oc : OwnSpec.Cx := ({ ps, rs, K, npw := ds[n].npw, ids := (ds.take n).map OwnSpec.isId } : OwnSpec.Cx).view R
      let low := fun i => if _h : i < n then semAt P ds i else dflt
      let cxf := fun (f : List W → Except Stop (List W)) => (⟨inp, P.κ, (meansF inp P.κ [] ds).take n ++ [f]⟩ : Ctx)
      have hRs : RsOK oc (sigs.take (n + 1)) := ⟨rfl, fun i sg h hs => ids_sig hts h hs, fun i R' sg' hr hs => by
        simp only [oc, OwnSpec.Cx.view] at hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hr
          obtain ⟨R0, h0, -, hl0, -⟩ := hall i hi
          rw [hr] at h0; cases h0
          rw [List.getElem?_take_of_lt (by omega)] at hs
          obtain ⟨-, -, t3', -⟩ := hts i (dA ds i) sg' (by rw [dA_get ds i (by omega)]; exact List.getElem?_eq_getElem _) hs
          omega
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hr; simp [hl2] at hr; subst hr
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          omega⟩
      have hW0 : RsW oc := ⟨rfl, fun R' hR' x hx => by
        simp only [oc, OwnSpec.Cx.view, List.mem_append, List.mem_singleton] at hR'
        rcases hR' with hR' | rfl
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hR'
          have hi' : i < n := by rw [← hl2]; exact (List.getElem?_eq_some_iff.1 hi).1
          obtain ⟨R0, h0, h01, -⟩ := hall i hi'
          rw [hi] at h0; cases h0; exact h01 x hx
        · exact hR1 x hx⟩
      have hW := fun f g => (⟨hW0, ids_run P inp (fun k g h => (hv k g h).1) hts (by omega) f g⟩ : RsX (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)))
      have hK2' : ∀ s, oc.K.getD s 0 ≤ 2 := fun s => by
        show K.getD s 0 ≤ 2
        rw [List.getD_eq_getElem?_getD]
        cases h : K[s]? with
        | none => simp
        | some k => exact hK2 K hKmem k (List.mem_of_getElem? h)
      -- the callee entries of `oc`: below n from `hall`, n itself = the self entry
      have callee : ∀ (f : List W → Except Stop (List W)) (i : Nat) P' R', oc.ps[i]? = some P' →
          oc.rs[i]? = some R' → ∃ f', (cxf f).defs[i]? = some f' ∧ ((i < n ∧ R' = R' ∧
            P' = (Ks.getD i []).take (dA ds i).npw ∧ (meansF inp P.κ [] ds)[i]? = some f' ∧
            ∃ R0, rs[i]? = some R0 ∧ R' = R0) ∨ (i = n ∧ P' = K.take ds[n].npw ∧ R' = R ∧ f' = f)) := by
        intro f i P' R' hp hr
        simp only [oc, OwnSpec.Cx.view] at hp hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hp hr
          obtain ⟨R0, h0, -, -, hp0, f', hf', -⟩ := hall i hi
          rw [hp] at hp0; cases hp0
          refine ⟨f', by simp only [cxf]; rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]; exact hf',
            .inl ⟨hi, rfl, rfl, hf', R0, h0, by rw [hr] at h0; cases h0; rfl⟩⟩
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hp hr; simp [hl1] at hp; simp [hl2] at hr
          exact ⟨f, by simp only [cxf]; rw [List.getElem?_append_right (by omega)]; simp [hmn],
            .inr ⟨rfl, hp.symm, hr.symm, rfl⟩⟩
      have hCR : ∀ (f : List W → Except Stop (List W)) (g : SemD),
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g →
          CallR (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) G := fun f g hfg i P' R' hp hr => by
        obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
        refine ⟨f', hf', fun hgi sg' hs => ?_⟩
        rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨hdr, -⟩ := hgg hgi
          rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
          rw [List.getElem?_take_of_lt (by omega)] at hs
          have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
          rw [this] at hdr
          have hfs : (scW P ds n low g).fs i = semAt P ds i := by simp [scW, low, hi]
          rw [hfs]; exact hdr
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          have hfs : (scW P ds i low g).fs i = g := by simp [scW]
          rw [hfs]; exact hfg
      have hX : ∀ f g, CtxR (cxf f) (scW P ds n low g) :=
        fun f g => ⟨rfl, by simp [scW, cxf, hc29], by simp [scW, cxf, hinp], hil, by simpa [scW] using hκ⟩
      have hp' : ∀ g, (scW P ds n low g).p = ds[n].npw := fun g => by simp only [scW, hda]
      -- DefR, at every self-call depth
      have stepR : G n → ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (scW P ds n low g) (dA ds n).body)) := by
        intro hgn f g hf hfg
        have hDR := def_ok (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) hRs (hW f g) (hX f g) (hCR f g hfg)
          (hDt ▸ ctx_snoc (ctxOK_take hC n) hf) hK2' ds[n] sigs[n] R ps rs hpl (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) hd rfl (hp' g)
        rw [← hda] at hDR ⊢; exact hDR
      have hJR : G n → ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
          (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro hgn j
        induction j with
        | zero =>
          rw [defMeanRF, semAtD_zero]
          exact stepR hgn _ dflt (resp_cap _) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
        | succ j ih =>
          rw [defMeanRF, semAtD_succ]
          exact stepR hgn _ _ (defMeanRF_ok (ctxOK_take hC n) hT1 j) ih
      -- DefFail, for a self entry pair meeting it
      have stepF : G n → ∀ (f : List W → Except Stop (List W)) (X : SemDX), Resp f sigs[n] →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f (oD X) →
          DefFail P.hb P.κ sigs[n].1 (K.take ds[n].npw) f X →
          DefFail P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n]) (bodyX P ds n X) := by
        intro hgn f X hf hfr hff
        have hfX : ∀ m, (scW P ds n low (oD X)).fs m = oD (fsS P ds n X m) := by
          intro m; simp only [scW, low, fsS]
          by_cases hm : m < n
          · simp only [hm, ite_true]; exact (oD_semAt P ds m).symm
          · simp only [hm, ite_false]; split <;> rfl
        have hCF : CallFail (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) oc (sigs.take (n + 1)) G :=
          fun i P' R' hp hr => by
            obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
            refine ⟨f', hf', fun hgi sg' hs => ?_⟩
            rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨-, hdf⟩ := hgg hgi
              rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
              rw [List.getElem?_take_of_lt (by omega)] at hs
              have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
              rw [this] at hdf
              simp only [fsS, dite_eq_left hi]; exact hdf
            · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
              simp only [fsS, dite_eq_right (Nat.lt_irrefl i), ite_true]; exact hff
        have hDC := def_fail (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) hfX oc (sigs.take (n + 1)) hRs ⟨hW f (oD X), ids_room P (fun k g h => (hv k g h).1) X⟩
          (hX f (oD X)) (hCR f (oD X) hfr) hCF (hDt ▸ ctx_snoc (ctxOK_take hC n) hf) hK2' ds[n] sigs[n] R
          (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) ps rs hpl hd rfl (hp' (oD X))
        have e : svF (scW P ds n low (oD X)) (fsS P ds n X) ds[n].body = svF (scAt P ds n) (fsS P ds n X) ds[n].body :=
          svF_fs (scAt P ds n) _ _ _
        rw [e] at hDC; unfold bodyX; rw [hda]; exact hDC
      have hSOn : SelfOK n ds[n] = true := hSO n ds[n] (List.getElem?_eq_getElem _)
      have hms : ((meansF inp P.κ [] ds).take n).length = n := hmn
      -- the bounded failure contract, by induction on the depth (guarded self entries)
      have hB : G n → ∀ j σ args ws sp H fl, AHeap P.hb P.κ H σ → H.top % 8 = 0 → P.hb ≤ H.top →
          kOf args = sigs[n].1 → ArgsR σ (K.take ds[n].npw) args ws → depthUD (dA ds n) ws ≤ j →
          semAtDF P ds n j ws sp H = .error fl →
          FailOK fl (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j args) := by
        intro hgn j
        induction j with
        | zero =>
          intro σ args ws sp H fl a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_zero_body] at hx
          cases hb : ds[n].body with
          | loop z s =>
            exfalso
            have hdu : depthUD (dA ds n) ws = depthU ws := by simp only [depthUD, hda, hb]
            have hwl : ws.length = ds[n].npw := by rw [a5.2.1]; simp; omega
            have hnp : 1 ≤ ds[n].npw := by
              obtain ⟨ks, hks⟩ := loop_fuel_first ⟨t1, t2, t3, t4⟩ hb; rw [t1, hks]; simp
            cases ws with
            | nil => simp at hwl; omega
            | cons u r => rw [hdu] at hdj; simp [depthU] at hdj
          | _ =>
            all_goals
              have hcl : callsLt n ds[n].body = true := by
                unfold SelfOK at hSOn; rw [hb] at hSOn ⊢; exact hSOn
              rw [defMeanRF_noself_any hT1 inp P.κ _ (by rw [hms]; exact hcl) 0 (fun _ => .error .cap)]
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) dfltF capF] at hx
              exact stepF hgn _ capF (resp_cap _) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [capF] at h; subst h; exact .inr ⟨.cap, rfl, rfl⟩)
                σ args ws sp H fl a1 a2 a3 a4 a5 hx
        | succ j ih =>
          intro σ args ws sp H fl a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_succ_body] at hx
          cases hb : ds[n].body with
          | loop z s =>
            have hSO' := hSOn
            unfold SelfOK at hSO'; rw [hb] at hSO'
            simp only [Bool.and_eq_true] at hSO'
            have hdm := depth_match (σ := σ) (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            have hdu : depthUD (dA ds n) ws = depthU ws := by simp only [depthUD, hda, hb]
            have hdo : depthD ds[n] args = depthOf args := by simp only [depthD, hb]
            rw [bodyX_guard P ds n (by rw [hda, hb]) hSO'.1 hSO'.2 j ws (by omega)] at hx
            rw [defMeanRF_guard hT1 inp P.κ _ hb (by rw [hms]; exact hSO'.1) (by rw [hms]; exact hSO'.2) j args
              (by have h' := hdm; rw [hdo, ← hda] at h'; omega)]
            refine stepF hgn _ _ ?_ ?_ ?_ σ args ws sp H fl a1 a2 a3 a4 a5 hx
            · intro xs hk
              simp only [gS]; split
              · exact defMeanRF_ok (ctxOK_take hC n) hT1 j xs hk
              · exact resp_cap _ xs hk
            · intro σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [oD_gE_in hle, oD_semAtD] at hs
                obtain ⟨σ'', res, h1, rest⟩ := hJR hgn j σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
                exact ⟨σ'', res, by rw [gS_in (by rw [hdm']; exact hle)]; exact h1, rest⟩
              · rw [oD_gE_out hle] at hs; cases hs
            · intro σ' a' w' sp' H0 fl' b1 b2 b3 b4 b5 hs
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [gE_in hle] at hs
                rw [gS_in (by rw [hdm']; exact hle)]
                exact ih σ' a' w' sp' H0 fl' b1 b2 b3 b4 b5 hle hs
              · rw [gE_out hle] at hs
                simp only [capF, Except.error.injEq] at hs; subst hs
                rw [gS_out (by rw [hdm']; exact hle)]; exact .inr ⟨.cap, rfl, rfl⟩
          | _ =>
            all_goals
              have hcl : callsLt n ds[n].body = true := by
                unfold SelfOK at hSOn; rw [hb] at hSOn ⊢; exact hSOn
              rw [defMeanRF_noself_any hT1 inp P.κ _ (by rw [hms]; exact hcl) (j + 1) (fun _ => .error .cap)]
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) _ capF] at hx
              exact stepF hgn _ capF (resp_cap _) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [capF] at h; subst h; exact .inr ⟨.cap, rfl, rfl⟩)
                σ args ws sp H fl a1 a2 a3 a4 a5 hx
      clear stepR stepF callee hCR hRs hW hW0 hK2' hX hp'
      clear_value oc low cxf
      refine ⟨ps ++ [K.take ds[n].npw], rs ++ [R], by simp [hl1], by simp [hl2], ?_, ?_, fun i hi => ?_⟩
      · simp only [modesTo, hst, Option.bind_some]; rw [hKn, hda, hd]; rfl
      · have e1 : Ks.drop (n + 1) = Ks' := by
          have := congrArg List.tail hK; simpa [List.tail_drop] using this
        rw [e1, List.take_succ_eq_append_getElem (show n < ds.length by omega), List.map_append]; exact hpo
      · rcases Nat.lt_or_ge i n with h | h
        · obtain ⟨R0, h0, a, b, c, rest⟩ := hall i h
          exact ⟨R0, by rw [List.getElem?_append_left (by omega)]; exact h0, a, b,
            by rw [List.getElem?_append_left (by omega)]; exact c, rest⟩
        · have hin : i = n := by omega
          subst hin
          refine ⟨R, by simp [hl2], hR1, by rw [hda]; exact hRl, by simp [hl1, hda]; rw [← hKn]; simp [List.getD_eq_getElem?_getD]; try rfl, ?_⟩
          have hmg := means_get inp P.κ ds [] i (by omega)
          simp only [List.length_nil, Nat.zero_add] at hmg
          refine ⟨_, hmg, ?_⟩
          rw [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hsn], hKn, hda]
          intro hgi
          cases ho : P.ov i with
          | some g =>
            rw [semAt_ov P ds ho, semAtF_ov P ds ho]
            have hres : resultsOf Ks ds i = some R := by simp only [resultsOf, hst, Option.bind_some]; rw [hKn, hda]; exact hd
            have := And.intro ((hv i g ho).2 P.hb R _ hres hmg) ((hvf i g ho).2 P.hb R _ hres hmg)
            rwa [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn], hKn, hda] at this
          | none =>
          refine ⟨fun σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs => ?_, fun σ args ws sp H fl a1 a2 a3 a4 a5 hx => ?_⟩
          · rw [semAt_eq P ds ho, hda] at hs
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep]
            exact hJR hgi _ σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          · rw [semAtF_eq P ds ho, hda] at hx
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep]
            exact hB hgi _ σ args ws sp H fl a1 a2 a3 a4 a5 (by rw [hda]; exact Nat.le_refl _) hx
    · simp at hpo

/-- **main, failure kinds**: at any stack pointer, if main's kinded E semantics fails, the failure is `room`, or `cap`
with `SemF` stopping with `cap` -/
theorem main_kind (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hvf : OvFail P.ov P.κ inp sigs Ks ds) (sp : Nat) (H : Hp) (hA0 : AHeap P.hb P.κ H (fun _ => none)) (fl : Fail)
    (h : semAtF P ds (ds.length - 1) [] sp H = .error fl) : FailOK fl (SemF P.κ ds inp) := by
  obtain ⟨hsl, hts, hlast, hgm⟩ := id hTy
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, -, hall⟩ := prog_fail P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hSO hv hvf ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, -, -, f, hf, hgg⟩ := hall (ds.length - 1) hk; obtain ⟨-, hDF⟩ := hgg hgm
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  rw [hsg] at hDF
  obtain ⟨t1, -, -, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDF
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hf' : (meansF inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  rcases hDF _ [] [] sp H fl hA0 hA0.top.1 hA0.top.2 rfl hAr h with h' | ⟨xk, h1, h2⟩
  · exact .inl h'
  · refine .inr ⟨xk, h1, ?_⟩
    unfold SemF
    rw [List.getLast?_eq_getElem?, hml, hf']
    simp only [h2]

/-- **E's all-room statement**: for every work block, main's kinded E semantics from the empty heap returns `SemF`'s
result, or fails by `room`, or reports a stop exactly when `SemF` does -/
theorem main_all (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hvf : OvFail P.ov P.κ inp sigs Ks ds) (sp : Nat) (H : Hp) (hA0 : AHeap P.hb P.κ H (fun _ => none)) :
    (∃ a l H', semAtF P ds (ds.length - 1) [] sp H = .ok ([a], H') ∧ BufAt P.hb P.κ H' a l ∧
      SemF P.κ ds inp = .ok (l.map UInt64.toUInt8)) ∨
    semAtF P ds (ds.length - 1) [] sp H = .error .room ∨
    (∃ xk : EStop, semAtF P ds (ds.length - 1) [] sp H = .error xk.f ∧ SemF P.κ ds inp = .error xk.s) := by
  cases hr : semAtF P ds (ds.length - 1) [] sp H with
  | ok r =>
    left
    have hs : semAt P ds (ds.length - 1) [] sp H = some r := by
      rw [← oD_semAt]; simp only [oD, hr]; rfl
    obtain ⟨a, l, e, hb, hS⟩ := main_bridge P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hv sp H r.1 r.2 hA0 hs
    exact ⟨a, l, r.2, by rw [← e], hb, hS⟩
  | error fl =>
    rcases main_kind P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hSO hv hvf sp H hA0 fl hr with rfl | ⟨xk, rfl, hS⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨xk, rfl, hS⟩)

/- [MainConvG] the converse in E's GenStage vocabulary — for a parsed `LinearK` program and an input of
at most 2^20 bytes: one work bound `R` (uniform in the work base and in Gen's def table T) above which E's semantics
returns `SemF`'s outcome; and at every work size, the kinded outcome is ok (agreeing with `SemF`), room, or cap exactly
when `SemF` caps. -/
/-- **the routines of `ov` do what the defs of `p` do**: the facts about memory that the theorems below use (`ByHand.sem`: they follow from the proofs that
a routine carries) -/
structure OvOKs (ov : Nat → Option HandRun) (sigs : List Sig) (Ks : List (List Nat)) (p : List ParSpec.DefA) : Prop where
  ty : ∃ G, TyGProg p sigs G
  lin : OwnSpec.progOk [] [] Ks p = true
  k2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2
  val : ∀ inp, OvR ov κC inp sigs Ks p
  ex : ∀ inp, OvEx ov κC inp sigs Ks p
  exC : ∀ xk inp, OvExC xk ov κC inp sigs Ks p
  fail : ∀ inp, OvFail ov κC inp sigs Ks p
  sh : OvSh ov sigs
/-- the same for some types and some kinds of the slots: the program keeps the ownership rules, and its routines fit to these -/
def OvOK (ov : Nat → Option HandRun) (p : List ParSpec.DefA) : Prop := ∃ sigs Ks, OvOKs ov sigs Ks p

theorem OvOK.none {p} (hp : GenP p) : LinearK p → OvOK (fun _ => none) p := fun ⟨Ks, h1, h2⟩ => by
  obtain ⟨sigs, hTy⟩ := hp.ty
  exact ⟨sigs, Ks, hTy, h1, h2, fun _ => OvP.none, fun _ => OvP.none, fun _ _ => OvP.none, fun _ => OvP.none, OvSh.none⟩
theorem OvOK.shift {ov p} : OvOK ov p → OvShT ov p := fun ⟨sigs, _, h⟩ => by obtain ⟨G, hT⟩ := h.ty; exact ⟨sigs, G, hT, h.sh⟩

/-- **the work bound** -/
theorem gen_R {p : List ParSpec.DefA} (hp : GenP p) {ov : Nat → Option HandRun} (hv : OvOK ov p) (x : List UInt8)
    (hx : x.length ≤ 2 ^ 20) :
    ∃ R, ∀ (T : Buf) (base len : Nat), base % 8 = 0 → base + len ≤ 2 ^ 32 → R ≤ len →
      (∀ y, SemF κC p x = .ok y → ∃ a l H', semAt (pcOf κC (base + 16) (UInt64.ofNat x.length) (inpW x) T ov) p (p.length - 1)
        [] ((base + len) / 8 * 8) (startH (base + 16)) = some ([a], H') ∧
        BufAt (base + 16) κC H' a l ∧ y = l.map UInt64.toUInt8) ∧
      (∀ xk : EStop, SemF κC p x = .error xk.s → semAtF (pcOf κC (base + 16) (UInt64.ofNat x.length) (inpW x) T ov) p (p.length - 1)
        [] ((base + len) / 8 * 8) (startH (base + 16)) = .error xk.f) := by
  obtain ⟨sigs, Ks, hv⟩ := hv
  obtain ⟨G, hTy⟩ := hv.ty
  have hO := hv.lin; have hK2 := hv.k2
  have hil : x.length < 2 ^ 64 := by omega
  have hκ : IniOk κC := ini_C
  cases hS : SemF κC p x with
  | ok y =>
    obtain ⟨R, hR⟩ := main_room p sigs Ks x hTy hO hK2 hil κC hκ y hS _ (hv.val _) (hv.ex _)
    refine ⟨R, fun T base len h8 h2 h3 => ⟨fun y' hy => ?_, fun _ h => (by cases h)⟩⟩
    cases hy
    exact hR (pcOf κC (base + 16) (UInt64.ofNat x.length) (inpW x) T ov) base len rfl rfl rfl rfl rfl h8 h2 h3
  | error e =>
    obtain ⟨xk, rfl⟩ : ∃ xk : EStop, e = xk.s := by
      cases e with
      | stuck => exact absurd hS (hp.not_stuck κC x)
      | cap => exact ⟨.cap, rfl⟩
      | big => exact ⟨.big, rfl⟩
    · obtain ⟨R, hR⟩ := main_capR p sigs Ks x hTy hO hK2 hil κC hκ hp.self hS _ (hv.val _) (hv.ex _) (hv.exC _ _)
      exact ⟨R, fun T base len h8 h2 h3 => ⟨fun y hy => (by cases hy),
        fun xk' h' => (show xk' = xk by cases xk <;> cases xk' <;> first | rfl | cases h') ▸ hR (pcOf κC (base + 16) (UInt64.ofNat x.length) (inpW x) T ov) base len rfl rfl rfl rfl rfl h8 h2 h3⟩⟩

/-- **every work size** -/
theorem gen_all {p : List ParSpec.DefA} (hp : GenP p) {ov : Nat → Option HandRun} (hv : OvOK ov p) (x : List UInt8)
    (hx : x.length ≤ 2 ^ 20) (T : Buf) (hb sp : Nat) (H : Hp) (hA0 : AHeap hb κC H (fun _ => none)) :
    let P := pcOf κC hb (UInt64.ofNat x.length) (inpW x) T ov
    (∃ a l H', semAtF P p (p.length - 1) [] sp H = .ok ([a], H') ∧ BufAt hb κC H' a l ∧
      SemF κC p x = .ok (l.map UInt64.toUInt8)) ∨
    semAtF P p (p.length - 1) [] sp H = .error .room ∨
    (∃ xk : EStop, semAtF P p (p.length - 1) [] sp H = .error xk.f ∧ SemF κC p x = .error xk.s) := by
  obtain ⟨sigs, Ks, hv⟩ := hv
  obtain ⟨G, hTy⟩ := hv.ty
  have hO := hv.lin; have hK2 := hv.k2
  exact main_all _ p sigs Ks x hTy hO hK2 rfl rfl (by omega) ini_C hp.self (hv.val _) (hv.fail _) sp H hA0

end NanoMain
