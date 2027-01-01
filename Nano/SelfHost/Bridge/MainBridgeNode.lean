/- Nano/SelfHost/Bridge/MainBridgeNode: the SemF ⇐ sv bridge in value mode: the node cases (`node_all`).
(one file for the former MainBridge4 … MainBridge11; each part keeps its header, marked [name].) -/
import Nano.Ownership.MainKeep
import Nano.SelfHost.Bridge.MainBridge
import Nano.SelfHost.Bridge.TyFree

/- [MainBridge4] the SemF ⇐ sv bridge, layer 4 — the node cases.  `NodeOK` = the value-mode claim
for one node: E's `sv` succeeding implies `evF` succeeding with related results, invariants kept. -/
namespace NanoMain
open Templates

/-- **source of owned results**: an owned result whose block already existed in `σ` is the block of a slot consumed
between `F` and `F'` (so a LET that binds it and later consumes it changes only blocks its own scope accounts for) -/
def Src (σ : AH) (Γ : List (Option Kd)) (F F' : List Bool) (env : List W) (ew : Env) :
    List Nat → List W → List UInt64 → Prop
  | e :: es, x :: v, u :: vs => (e = 1 → ∀ l, x = .b l → (σ u.toNat).isSome →
      ∃ j l', Kn Γ j ∧ Cons F F' j ∧ env[j]? = some (.b l') ∧ ew j = u) ∧ Src σ Γ F F' env ew es v vs
  | _, _, _ => True

theorem src_ne1 {σ Γ F F' env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64}, (∀ e ∈ es, e ≠ 1) →
    Src σ Γ F F' env ew es v vs
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [Src]
  | e :: es, _ :: _, _ :: _, h => ⟨fun h1 => absurd h1 (h e (by simp)), src_ne1 fun z hz => h z (by simp [hz])⟩

theorem Src.mono {σ Γ F F1 F2 env ew} (m : Mono F1 F2) : ∀ {es : List Nat} {v : List W} {vs : List UInt64},
    Src σ Γ F F1 env ew es v vs → Src σ Γ F F2 env ew es v vs
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [Src]
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨fun h1 l hl hs => by
      obtain ⟨j, l', a, b, c, d⟩ := h h1 l hl hs; exact ⟨j, l', a, ⟨b.1, m j b.2⟩, c, d⟩, Src.mono m t⟩

/-- move the start of a `Src` back over a step that changed `σ` only at consumed slots -/
theorem Src.pre {σ σ2 Γ F F2 F' env ew} (hCh : Ch σ σ2 Γ F F2 env ew) (m1 : Mono F F2) (m2 : Mono F2 F') :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, Src σ2 Γ F2 F' env ew es v vs → Src σ Γ F F' env ew es v vs
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [Src]
  | _ :: _, _ :: _, u :: _, ⟨h, t⟩ => ⟨fun h1 l hl hs => by
      by_cases hx : ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ (ew j).toNat = u.toNat
      · obtain ⟨j, l', a, b, c, d⟩ := hx; exact ⟨j, l', a, ⟨b.1, m2 j b.2⟩, c, UInt64.toNat_inj.1 d⟩
      · have e2 := hCh _ hs fun s l' hk hc hl' hq => hx ⟨s, l', hk, hc, hl', hq⟩
        obtain ⟨j, l', a, b, c, d⟩ := h h1 l hl (by rw [e2]; exact hs)
        exact ⟨j, l', a, ⟨live_of_mono m1 b.1, b.2⟩, c, d⟩, Src.pre hCh m1 m2 t⟩

/-- O's def context, with what a call of an identity def meansF: it gives back its arguments, in `SemF` and in E -/
structure RsX (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) : Prop where
  w : RsW oc
  id : ∀ i ps rs, oc.ids.getD i false = true → D[i]? = some (ps, rs) →
    (∃ f, cx.defs[i]? = some f ∧ ∀ a, kOf a = ps → f a = .ok a) ∧
    ∀ ws : List UInt64, ws.length = ps.length → (∀ sp H r, K.fs i ws sp H = some r → r = (ws, H)) ∧
      ∃ N, ∀ sp (H : Hp), H.top + N ≤ sp → ∃ r, K.fs i ws sp H = some r
instance {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} : CoeOut (RsX cx K oc D) (RsW oc) := ⟨RsX.w⟩

/-- the value-mode claim for node `e` in a frame (`Kk` = O's slot kinds, `oc` = O's def context) -/
def CkOK (ck : List Bool → Option (List Bool × List Nat)) (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ sp H vs H', TyG D G True Γ none e ks → ck F = some (F', es) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    sv K e ew sp H = some (vs, H') →
    ∃ σ' v, evF cx e env = .ok (.inl v) ∧ AHeap K.hb K.κ H' σ' ∧ ResI σ' oc.K F' Γ env ew es v vs ∧
      EnvI σ' oc.K F' Γ env ew ∧ Ch σ σ' Γ F F' env ew ∧ Mono F F' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      Src σ Γ F F' env ew es v vs ∧ (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x)
def NodeOK (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop := CkOK (OwnSpec.chk oc e) cx K oc D G e

theorem node_const (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (c : UInt64) : NodeOK cx K oc D G (ParSpec.Nd.const c) := by
  intro _ _ Γ ks F F' es env ew σ sp H vs H' _ hc hE hA h8 hb _ hs
  simp only [OwnSpec.chk, Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
  simp only [sv] at hs; obtain ⟨rfl, rfl⟩ := leafS_some hs
  exact ⟨σ, [.w c], rfl, hA, by simp [ResI, VR], hE, Ch.refl _ _ _ _ _, Mono.refl _, h8, hb, by simp [Src], by simp⟩

theorem locE_succ (Kk : List Nat) (s w : Nat) :
    OwnSpec.locE Kk s (w + 1) = (Kk.getD s 0 + 4 * (s + 1)) :: OwnSpec.locE Kk (s + 1) w := by
  simp only [OwnSpec.locE, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1; apply List.map_congr_left; intro j _; simp only [Function.comp]
  rw [show s + 1 + j = s + (j + 1) by omega]

theorem resI_loc {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hK2 : ∀ s, Kk.getD s 0 ≤ 2) : ∀ (w s : Nat), s + w ≤ env.length → (∀ j, s ≤ j → j < s + w → Kn Γ j) →
    ResI σ Kk F Γ env ew (OwnSpec.locE Kk s w) ((env.drop s).take w) ((List.range w).map fun j => ew (s + j))
  | 0, s, _, _ => by simp [OwnSpec.locE, ResI]
  | w + 1, s, hl, hk => by
    rw [locE_succ, List.range_succ_eq_map]
    have hd : (env.drop s).take (w + 1) = env[s]'(by omega) :: (env.drop (s + 1)).take w := by
      rw [List.drop_eq_getElem_cons (show s < env.length by omega), List.take_succ_cons]
    rw [hd]
    simp only [List.map_cons, List.map_map]
    have := hK2 s
    have e1 : (Kk.getD s 0 + 4 * (s + 1)) / 4 - 1 = s := by omega
    refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ?_, ?_⟩
    · rw [e1]; refine ⟨by simp, by simp [List.getElem?_eq_getElem (show s < env.length by omega)], by omega,
        hk s (Nat.le_refl _) (by omega)⟩
    · have := resI_loc (σ := σ) (F := F) (env := env) (ew := ew) hK2 w (s + 1) (by omega)
        (fun j h1 h2 => hk j (by omega) (by omega))
      rwa [show (fun j => ew (s + 1 + j)) = (fun j => ew (s + j)) ∘ Nat.succ from
        funext fun j => congrArg ew (by omega)] at this

theorem node_loc (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (s w : Nat) :
    NodeOK cx K oc D G (ParSpec.Nd.loc s w) := by
  intro _ hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hb _ hs
  simp only [OwnSpec.chk] at hc; split at hc
  · simp only [Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    simp only [sv] at hs; obtain ⟨rfl, rfl⟩ := localS_some w s hs
    cases hT with
    | loc hk =>
      have hk1 := hk.1
      have hl := hE.len
      have he : evF cx (ParSpec.Nd.loc s w) env = .ok (.inl ((env.drop s).take w)) := by simp [evF, hl, hk1]
      exact ⟨σ, _, he, hA, resI_loc hK2 w s (by omega) (fun j h1 h2 => known_get hk j h1 h2), hE,
        Ch.refl _ _ _ _ _, Mono.refl _, h8, hb, src_ne1 fun z hz => by
          simp only [OwnSpec.locE, List.mem_map] at hz; obtain ⟨j, -, rfl⟩ := hz; omega, fun z hz => by
          simp only [OwnSpec.locE, List.mem_map] at hz; obtain ⟨j, -, rfl⟩ := hz; omega⟩
  · cases hc

/-! ## word operands -/

theorem ok1_word {F : List Bool} {e : Nat} (h : OwnSpec.ok1 F e 0 = true) : e = 0 ∨ (4 ≤ e ∧ e % 4 = 0) := by
  unfold OwnSpec.ok1 at h
  split at h
  · simp at h; omega
  · split at h
    · right; constructor <;> omega
    · split at h <;> (try split at h) <;> simp at h

theorem finC_nocons (F : List Bool) : ∀ (o : Nat) (es : List Nat), (∀ k, o ≤ k → OwnSpec.dest (some [0, 0]) k ≠ 1) →
    OwnSpec.finC (some [0, 0]) F o es = some F
  | _, [], _ => rfl
  | o, e :: r, h => by
    simp only [OwnSpec.finC]
    rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq, not_and]; intro _; exact h o (Nat.le_refl _))]
    exact finC_nocons F (o + 1) r fun k hk => h k (by omega)

theorem dest00 (k : Nat) : OwnSpec.dest (some [0, 0]) k ≠ 1 := by
  simp only [OwnSpec.dest]; rcases k with _ | _ | k <;> simp

theorem two_spec {a0 b0 y : List Bool × List Nat} (h : OwnSpec.two a0 b0 = some y) :
    y.1 = b0.1 ∧ (a0.2 ++ b0.2).length = 2 ∧ (∀ e ∈ a0.2, e = 0 ∨ (4 ≤ e ∧ e % 4 = 0)) ∧
      (∀ e ∈ b0.2, e = 0 ∨ (4 ≤ e ∧ e % 4 = 0)) := by
  unfold OwnSpec.two at h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    have okw : ∀ (F : List Bool) (o : Nat) (es : List Nat), OwnSpec.okAll (some [0, 0]) F o es = true →
        o + es.length ≤ 2 → ∀ e ∈ es, e = 0 ∨ (4 ≤ e ∧ e % 4 = 0) := by
      intro F o es
      induction es generalizing o with
      | nil => simp
      | cons e r ih =>
        intro hh hl x hx
        simp only [OwnSpec.okAll, Bool.and_eq_true] at hh
        rcases List.mem_cons.1 hx with rfl | hx
        · have : OwnSpec.dest (some [0, 0]) o = 0 := by
            simp only [OwnSpec.dest]; rcases o with _ | _ | o <;> simp at hl ⊢; omega
          rw [this] at hh; exact ok1_word hh.1.1
        · exact ih (o + 1) hh.2 (by simp at hl; omega) x hx
    simp only [OwnSpec.fin, List.length_cons, List.length_nil] at h
    split at h
    · rename_i hlen
      simp only [beq_iff_eq] at hlen
      rw [finC_nocons _ 0 _ fun k _ => dest00 k] at h
      simp only [Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨rfl, hlen, okw _ 0 _ hok.1 (by simp at hlen; omega), okw _ _ _ hok.2 (by simp at hlen ⊢; omega)⟩
      · cases h
    · cases h
  · cases h

/-- a one-word operand that the walk accepts at a word destination is a word on both sides -/
theorem word_of {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {e : Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew [e] v vs) (hE : EnvI σ Kk F Γ env ew)
    (he : e = 0 ∨ (4 ≤ e ∧ e % 4 = 0)) : ∃ x, v = [.w x] ∧ vs = [x] := by
  obtain ⟨l1, l2⟩ := hR.len
  obtain ⟨v0, rfl⟩ := List.length_eq_one_iff.1 l1.symm
  obtain ⟨u0, rfl⟩ := List.length_eq_one_iff.1 l2.symm
  · obtain ⟨c1, c2, -, c4, -⟩ := hR
    rcases he with rfl | ⟨h4, h0⟩
    · obtain ⟨x, rfl⟩ := c2 rfl; have := c1 (by omega); simp only [VR] at this; exact ⟨x, rfl, by rw [this]⟩
    · obtain ⟨e1, e2, e3, hk⟩ := c4 h4
      obtain ⟨w0, ew0, vr, wd⟩ := hE.val _ hk (.inl (by omega))
      rw [e2] at ew0; cases ew0
      obtain ⟨x, rfl⟩ := wd (by omega)
      simp only [VR] at vr
      exact ⟨x, rfl, by rw [e1, vr]⟩

theorem binop_binR (op : Nat) (x y : UInt64) (hop : OpTab.OpOk op) : binop op x y = .ok (CallProbe.binR op x y) := by
  simp [binop, CallProbe.binR, hop]

theorem node_bin (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (op : Nat) (a b : ParSpec.Nd)
    (iha : NodeOK cx K oc D G a) (ihb : NodeOK cx K oc D G b) : NodeOK cx K oc D G (ParSpec.Nd.bin op a b) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | bin o1 ta tb =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, he⟩ := hc
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [sv, fin2S, pairS, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u, Hu⟩, ⟨⟨ua, H1⟩, hsa, ⟨ub, H2⟩, hsb, hpe⟩, hfin⟩ := hs
    obtain ⟨_, hsb⟩ := right_run hsb
    simp only [Option.some.injEq, Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨σ1, v1, eva, hA1, hR1, hE1, hCh1, hM1, h81, hb1, -, -⟩ := iha hC hK2 Γ _ F _ _ env ew σ sp H ua H1 ta hca hE hA h8 hhb hr hsa
    obtain ⟨σ2, v2, evb, hA2, hR2, hE2, hCh2, hM2, h82, hb2, -, -⟩ :=
      ihb hC hK2 Γ _ _ _ _ env ew σ1 _ H1 ub H2 tb hcb hE1 hA1 h81 hb1 (hr.keep (chk_keep hK2 hW ta rfl _ _ _ hca).1) hsb
    obtain ⟨y1, hlen, wa, wb⟩ := two_spec hy
    obtain ⟨-, ka, -⟩ := evF_ok hC ta env hE.ty
    obtain ⟨-, kb, -⟩ := evF_ok hC tb env hE.ty
    obtain ⟨x1, rfl⟩ := kw1 (ka v1 eva)
    obtain ⟨x2, rfl⟩ := kw1 (kb v2 evb)
    have la : a0.2.length = 1 := by rw [hR1.len.1]; rfl
    have lb : b0.2.length = 1 := by rw [hR2.len.1]; rfl
    obtain ⟨ea, hea⟩ : ∃ ea, a0.2 = [ea] := by
      match h : a0.2, la with | [ea], _ => exact ⟨ea, rfl⟩
    obtain ⟨eb, heb⟩ : ∃ eb, b0.2 = [eb] := by
      match h : b0.2, lb with | [eb], _ => exact ⟨eb, rfl⟩
    rw [hea] at hR1 wa; rw [heb] at hR2 wb
    obtain ⟨z1, hz1, rfl⟩ := word_of hR1 hE1 (wa ea (by simp))
    obtain ⟨z2, hz2, rfl⟩ := word_of hR2 hE2 (wb eb (by simp))
    cases hz1; cases hz2
    simp only [List.cons_append, List.nil_append, Option.map_eq_some_iff, aluF2] at hfin
    obtain ⟨⟨r, Hr⟩, hr, hre⟩ := hfin
    simp only [Option.some.injEq, Prod.mk.injEq] at hr hre; obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hre
    have hev : evF cx (ParSpec.Nd.bin op a b) env = .ok (.inl [.w (CallProbe.binR op x1 x2)]) := by
      simp [evF, eva, evb, val, binop_binR op x1 x2 o1, bind, Except.bind, pure, Except.pure]
    rw [y1]
    refine ⟨σ2, _, hev, hA2, ?_, hE2, Ch.trans hCh1 hCh2 hM1 hM2, hM1.trans hM2, h82, hb2, ?_, ?_⟩
    · simp [ResI, VR]
    · simp [Src]
    · simp

/- [MainBridge5] the TRANSFER of a value (`OwnSpec.tr`: let value, branch / body result): owned
pinned slots are consumed and their entries become owned results; all invariants carry over. -/
/-- every pinned OWNED entry's slot is live in `F` -/
def TagLive (F : List Bool) : List Nat → Prop
  | e :: es => (4 ≤ e → e % 4 = 1 → OwnSpec.dead F (e / 4 - 1) = false) ∧ TagLive F es
  | [] => True

/-- no owned buffer entry, plain or pinned, sits at address `u` -/
def OwnFreeT : List Nat → List W → List UInt64 → UInt64 → Prop
  | e :: es, x :: v, u' :: vs, u => ((e = 1 ∨ (4 ≤ e ∧ e % 4 = 1)) → ∀ l, x = .b l → u' ≠ u) ∧ OwnFreeT es v vs u
  | _, _, _, _ => True

theorem TagLive.mono {F F1 : List Bool} (m : Mono F1 F) : ∀ {es : List Nat}, TagLive F es → TagLive F1 es
  | [], _ => trivial
  | _ :: _, ⟨h, t⟩ => ⟨fun a b => live_of_mono m (h a b), TagLive.mono m t⟩

theorem ownFreeT_of {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {u : UInt64} (ne : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ u) :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, ResI σ Kk F Γ env ew es v vs → TagLive F es →
      OwnFree es v vs u → OwnFreeT es v vs u
  | [], [], [], _, _, _ => trivial
  | e :: es, x :: v, u' :: vs, ⟨_, _, _, c4, cR⟩, ⟨t1, tT⟩, ⟨o1, oT⟩ => by
    refine ⟨fun he l hl => ?_, ownFreeT_of ne cR tT oT⟩
    rcases he with he | ⟨h4, h1⟩
    · exact o1 he l hl
    · obtain ⟨e1, e2, e3, hk⟩ := c4 h4
      rw [e1]; exact ne _ l hk (by omega) (t1 h4 h1) (by rw [e2, hl])
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, h, _, _ | _ :: _, [], _, h, _, _ | _ :: _, _ :: _, [], h, _, _ => by
    simp [ResI] at h

theorem ownFree_slot {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {s : Nat} {ls : List UInt64} (hk : Kn Γ s) (k0 : Kk.getD s 0 ≠ 0) (ds : OwnSpec.dead F s = false)
    (es' : env[s]? = some (.b ls)) : ∀ {es : List Nat} {v : List W} {vs : List UInt64},
      ResI σ Kk F Γ env ew es v vs → OwnFree es v vs (ew s)
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨_, _, c3, _, cR⟩ =>
    ⟨fun h1 l hl => fun q => (c3 h1 l hl).1 s ls hk k0 ds es' q.symm, ownFree_slot hk k0 ds es' cR⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [ResI] at h

theorem trK_spec {r : Nat} (r02 : r = 0 ∨ r = 2) {σ : AH} {Kk : List Nat} {Γ : List (Option Kd)} {env : List W} {ew : Env} (hK2 : ∀ s, Kk.getD s 0 ≤ 2) :
    ∀ (es : List Nat) (v : List W) (vs : List UInt64) (F F1 : List Bool) (es1 : List Nat),
    ResI σ Kk F Γ env ew es v vs → EnvI σ Kk F Γ env ew → (r = 2 → R2 Kk F) → OwnSpec.trK r F es = some (F1, es1) →
    Mono F F1 ∧ ResI σ Kk F1 Γ env ew es1 v vs ∧ (∀ e ∈ es1, e ≤ 1 ∨ e = 2 ∧ r = 2) ∧ TagLive F es ∧
      ∀ u, OwnFreeT es v vs u → OwnFree es1 v vs u
  | [], [], [], F, F1, es1, _, _, _, h => by
    simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Mono.refl _, trivial, by simp, trivial, fun _ _ => trivial⟩
  | e :: es, x :: v, u0 :: vs, F, F1, es1, hR, hE, h2, h => by
    obtain ⟨c1, c2, c3, c4, cR⟩ := hR
    simp only [OwnSpec.trK] at h
    split at h
    · -- plain entry
      rename_i he4
      split at h
      · rename_i he1
        obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨m, rR, r3, rT, rF⟩ := trK_spec r02 hK2 es v vs F F2 es2 cR hE h2 ht
        refine ⟨m, ⟨c1, c2, fun h1 l hl => ⟨fun s ls k1 k2 d hs => (c3 h1 l hl).1 s ls k1 k2 (live_of_mono m d) hs, ?_⟩,
          fun h4 => absurd h4 (by omega), rR⟩, ?_, ⟨fun h4 => absurd h4 (by omega), rT⟩, fun u hu => ⟨fun h1 l hl => hu.1 (.inl h1) l hl, rF u hu.2⟩⟩
        · subst h1; subst hl
          exact rF u0 (ownFreeT_of (c3 rfl l rfl).1 cR rT (c3 rfl l rfl).2)
        · intro y hy; rcases List.mem_cons.1 hy with rfl | hy; omega; exact r3 y hy
      · cases h
    · split at h
      · -- pinned word
        rename_i hn4 h0
        obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨m, rR, r3, rT, rF⟩ := trK_spec r02 hK2 es v vs F F2 es2 cR hE h2 ht
        obtain ⟨e1, e2, e3, hk⟩ := c4 (by omega)
        obtain ⟨w0, ew0, vr, wd⟩ := hE.val _ hk (.inl (by omega))
        rw [e2] at ew0; cases ew0
        obtain ⟨y, rfl⟩ := wd (by omega)
        refine ⟨m, ⟨fun _ => by rw [e1]; exact vr, fun _ => ⟨y, rfl⟩, fun h1 => absurd h1 (by omega),
          fun h4 => absurd h4 (by omega), rR⟩, ?_, ⟨fun _ h1 => absurd h1 (by omega), rT⟩,
          fun u hu => ⟨fun h1 => absurd h1 (by omega), rF u hu.2⟩⟩
        intro z hz; rcases List.mem_cons.1 hz with rfl | hz; omega; exact r3 z hz
      · split at h
        · -- pinned owned
          rename_i hn4 hn0 h1
          obtain ⟨Fh, hc, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨d0, d1, mh, dk⟩ := consume_spec hc
          obtain ⟨m, rR, r3, rT, rF⟩ := trK_spec r02 hK2 es v vs Fh F2 es2 (ResI.mono mh cR) (hE.mono mh)
            (fun q => (h2 q).keep (consume_keep hc (by obtain ⟨-, -, a, -⟩ := c4 (by omega); omega))) ht
          obtain ⟨e1, e2, e3, hk⟩ := c4 (by omega)
          have hks : Kk.getD (e / 4 - 1) 0 = 1 := by omega
          obtain ⟨w0, ew0, vr, -⟩ := hE.val _ hk (.inr d0)
          rw [e2] at ew0; cases ew0
          -- the consumed slot's block differs from every live buffer slot and every tail owned entry
          have neS : ∀ t lt, Kn Γ t → Kk.getD t 0 ≠ 0 → OwnSpec.dead F t = false → env[t]? = some (.b lt) →
              t ≠ e / 4 - 1 → ∀ l, x = .b l → ew t ≠ ew (e / 4 - 1) := by
            intro t lt kt k0 dt et hne l hl
            exact fun q => hE.dist (e / 4 - 1) t l lt (Ne.symm hne) hk kt hks k0 d0 dt (by rw [e2, hl]) et q.symm
          refine ⟨mh.trans m, ⟨fun _ => by rw [e1]; exact vr, fun h0 => absurd h0 (by omega), fun _ l hl => ⟨?_, ?_⟩,
            fun h4 => absurd h4 (by omega), rR⟩, ?_, ⟨fun _ _ => d0, rT.mono mh⟩, fun u hu => ⟨?_, rF u hu.2⟩⟩
          · intro t lt kt k0 dt et
            have hne : t ≠ e / 4 - 1 := by
              intro q; subst q; have := m _ d1; rw [dt] at this; cases this
            rw [e1]; exact neS t lt kt k0 (live_of_mono (mh.trans m) dt) et hne l hl
          · rw [e1]
            apply rF
            refine ownFreeT_of (F := Fh) (fun t lt kt k0 dt et => ?_) (ResI.mono mh cR) rT ?_
            · have hne : t ≠ e / 4 - 1 := by intro q; subst q; rw [d1] at dt; cases dt
              exact neS t lt kt k0 (live_of_mono mh dt) et hne l hl
            · exact ResI.mono mh cR |> fun _ => ownFree_slot hk (by omega) d0 (by rw [e2, hl]) cR |>
                fun h => by
                  clear rF rR rT ht
                  exact h
          · intro z hz; rcases List.mem_cons.1 hz with rfl | hz; omega; exact r3 z hz
          · intro h1' l' hl'; exact hu.1 (.inr ⟨by omega, by omega⟩) l' hl'
        · split at h
          · -- a read-only word
            obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨m, rR, r3, rT, rF⟩ := trK_spec r02 hK2 es v vs F F2 es2 cR hE h2 ht
            obtain ⟨e1, e2, e3, hk⟩ := c4 (by omega)
            obtain ⟨w0, ew0, vr, -⟩ := hE.val _ hk (.inr (h2 (by omega) _ (by omega)))
            rw [e2] at ew0; cases ew0
            refine ⟨m, ⟨fun _ => by rw [e1]; exact vr, fun h0 => absurd h0 (by omega), fun h1 => absurd h1 (by omega),
              fun h4 => absurd h4 (by omega), rR⟩, ?_, ⟨fun _ h1 => absurd h1 (by omega), rT⟩,
              fun u hu => ⟨fun h1 => absurd h1 (by omega), rF u hu.2⟩⟩
            intro z hz; rcases List.mem_cons.1 hz with rfl | hz; omega; exact r3 z hz
          · cases h
  | [], _ :: _, _, _, _, _, h, _, _, _ | [], [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _ => by simp [ResI] at h

/-- the transfer of a result: no read-only words -/
theorem tr_spec {σ : AH} {Kk : List Nat} {Γ : List (Option Kd)} {env : List W} {ew : Env} (hK2 : ∀ s, Kk.getD s 0 ≤ 2)
    (es : List Nat) (v : List W) (vs : List UInt64) (F F1 : List Bool) (es1 : List Nat)
    (hR : ResI σ Kk F Γ env ew es v vs) (hE : EnvI σ Kk F Γ env ew) (h : OwnSpec.tr F es = some (F1, es1)) :
    Mono F F1 ∧ ResI σ Kk F1 Γ env ew es1 v vs ∧ (∀ e ∈ es1, e ≤ 1) ∧ TagLive F es ∧
      ∀ u, OwnFreeT es v vs u → OwnFree es1 v vs u := by
  obtain ⟨a, b, c, d⟩ := trK_spec (.inl rfl) hK2 es v vs F F1 es1 hR hE (by simp) h
  exact ⟨a, b, fun e he => by have := c e he; omega, d⟩

/-- every read-only entry (2) is the word of a read-only slot -/
def Ro (Kk : List Nat) (Γ : List (Option Kd)) (env : List W) (ew : Env) (es : List Nat) (v : List W) (vs : List UInt64) : Prop :=
  ∀ (i : Nat) x u, es[i]? = some 2 → v[i]? = some x → vs[i]? = some u →
    ∃ j, Kn Γ j ∧ Kk.getD j 0 = 2 ∧ env[j]? = some x ∧ ew j = u

theorem Ro.cons {Kk Γ env ew e es x v u vs} (h : e = 2 → ∃ j, Kn Γ j ∧ Kk.getD j 0 = 2 ∧ env[j]? = some x ∧ ew j = u)
    (t : Ro Kk Γ env ew es v vs) : Ro Kk Γ env ew (e :: es) (x :: v) (u :: vs) := by
  intro i y w a b c
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at a b c; subst b c; exact h a
  | succ i => exact t i y w (by simpa using a) (by simpa using b) (by simpa using c)

theorem trR_ro {σ : AH} {Kk : List Nat} {Γ : List (Option Kd)} {env : List W} {ew : Env} {F0 : List Bool} :
    ∀ (es : List Nat) (v : List W) (vs : List UInt64) (F F1 : List Bool) (es1 : List Nat),
    (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x) → ResI σ Kk F0 Γ env ew es v vs → OwnSpec.trR F es = some (F1, es1) → Ro Kk Γ env ew es1 v vs
  | [], v, vs, F, F1, es1, _, _, h => by
    simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro i; simp
  | e :: es, x :: v, u0 :: vs, F, F1, es1, h0, ⟨_, _, _, c4, cR⟩, h => by
    have he0 := h0 e (by simp)
    have h0 : ∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x := fun x hx => h0 x (by simp [hx])
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
        exact (trR_ro es v vs _ _ _ h0 cR ht).cons (by omega)
      · cases h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
        exact (trR_ro es v vs _ _ _ h0 cR ht).cons (by omega)
      · split at h
        · obtain ⟨Fh, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
          exact (trR_ro es v vs _ _ _ h0 cR ht).cons (by omega)
        · split at h
          · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
            obtain ⟨e1, e2, e3, hk⟩ := c4 (by omega)
            exact (trR_ro es v vs _ _ _ h0 cR ht).cons fun _ => ⟨_, hk, by omega, e2, e1.symm⟩
          · cases h
  | _ :: _, [], _, _, _, _, _, h, _ | _ :: _, _ :: _, [], _, _, _, _, h, _ => by simp [ResI] at h

/-- the transfer of a `let` value: the read-only words are words of read-only slots, and those stay live -/
theorem trR_spec {σ : AH} {Kk : List Nat} {Γ : List (Option Kd)} {env : List W} {ew : Env} (hK2 : ∀ s, Kk.getD s 0 ≤ 2)
    (es : List Nat) (v : List W) (vs : List UInt64) (F F1 : List Bool) (es1 : List Nat)
    (hR : ResI σ Kk F Γ env ew es v vs) (hE : EnvI σ Kk F Γ env ew) (hsh : ∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x) (hr : R2 Kk F ∧ TagsOK Kk es)
    (h : OwnSpec.trR F es = some (F1, es1)) :
    Mono F F1 ∧ ResI σ Kk F1 Γ env ew es1 v vs ∧ (∀ e ∈ es1, e ≤ 2) ∧ Ro Kk Γ env ew es1 v vs ∧ R2 Kk F1 := by
  obtain ⟨a, b, c, -⟩ := trK_spec (.inr rfl) hK2 es v vs F F1 es1 hR hE (fun _ => hr.1) h
  exact ⟨a, b, fun e he => by have := c e he; omega, trR_ro es v vs F F1 es1 hsh hR h, hr.1.keep (tr_keep _ _ _ _ hr.2 h).1⟩

/-! ## static entry counts (value mode) -/

theorem tr_len {r : Nat} : ∀ (F F1 : List Bool) (es es1 : List Nat), OwnSpec.trK r F es = some (F1, es1) → es1.length = es.length
  | F, F1, [], es1, h => by simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | F, F1, e :: es, es1, h => by
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        simp [tr_len _ _ _ _ ht]
      · cases h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        simp [tr_len _ _ _ _ ht]
      · split at h
        · obtain ⟨Fh, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          simp [tr_len _ _ _ _ ht]
        · split at h
          · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            simp [tr_len _ _ _ _ ht]
          · cases h

theorem fin_len {ds : Option (List Nat)} {F F' : List Bool} {es es' : List Nat} (h : OwnSpec.fin ds F es = some (F', es')) :
    es'.length = es.length := by
  have key : ∀ F2, (if OwnSpec.finB ds F2 0 es = true then some (F2, OwnSpec.strip es) else none) = some (F', es') →
      es'.length = es.length := by
    intro F2 h2; split at h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; simp [OwnSpec.strip]
    · simp at h2
  cases ds with
  | none =>
    simp only [OwnSpec.fin, ite_true, Option.bind_eq_some_iff] at h
    obtain ⟨F2, -, h2⟩ := h; exact key F2 h2
  | some l =>
    simp only [OwnSpec.fin] at h
    split at h
    · obtain ⟨F2, -, h2⟩ := Option.bind_eq_some_iff.1 h; exact key F2 h2
    · simp at h

theorem join_len {a b k : List Nat} (h : OwnSpec.join a b = some k) (hab : a.length = b.length) : k.length = a.length := by
  unfold OwnSpec.join at h
  split at h
  · simp only [Option.some.injEq] at h; subst_vars; simp_all
  · split at h
    · simp only [Option.some.injEq] at h; subst_vars; rfl
    · simp only [Option.some.injEq] at h; subst h; simp [List.length_zipWith, hab]

/-- O's result kinds agree in length with the signatures -/
def RsOK (oc : OwnSpec.Cx) (D : List Sig) : Prop :=
  oc.selfR = none ∧ (∀ (i : Nat) sg, oc.ids.getD i false = true → D[i]? = some sg → sg.2 = sg.1) ∧
    ∀ (i : Nat) R sg, oc.rs[i]? = some R → D[i]? = some sg → R.length = sg.2.length

mutual
theorem chk_len {oc : OwnSpec.Cx} {D : List Sig} (hR : RsOK oc D) : ∀ {Γ S e ks}, TyG D G g Γ S e ks → S = none →
    ∀ F F' es, OwnSpec.chk oc e F = some (F', es) → es.length = ks.length
  | _, _, _, _, .const, _, F, F', es, h => by
    simp only [OwnSpec.chk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
  | _, _, _, _, .loc hk, _, F, F', es, h => by
    simp only [OwnSpec.chk] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      have := congrArg List.length hk.2; have := hk.1; simp at *; simp [OwnSpec.locE]; omega
    · cases h
  | _, _, _, _, .bin _ _ _, _, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, he⟩ := h; simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he; rfl
  | _, _, _, _, .ite _ _ _ ht he', hS, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a0, -, b0, -, y, -, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := h
    simp only [Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
    have lt := chk_len hR ht hS _ _ _ h1
    have le := chk_len hR he' hS _ _ _ h3
    have lt1 := tr_len _ _ _ _ h2
    have le1 := tr_len _ _ _ _ h4
    rw [join_len hj (by omega)]; omega
  | _, _, _, _, .letE _ _ _ _ hb, hS, F, F', es, h => by
    rw [OwnSpec.chk_let] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v0, -, v1, -, h⟩ := h
    split at h
    · obtain ⟨b0, hb0, hb1⟩ := Option.bind_eq_some_iff.mp h
      rw [tr_len _ _ _ _ hb1]; exact chk_len hR hb hS _ _ _ hb0
    · cases h
  | _, _, _, _, .pair hl, _, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hf⟩ := h
    rw [fin_len hf, lstA_len hR hl _ _ _ _ _ hx]; simp
  | _, _, _, _, .call (i := i) hl hd _, _, F, F', es, h => by
    simp only [OwnSpec.chk] at h
    split at h
    · rename_i P R hP hRr
      obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, -, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      exact hR.2.2 i R _ hRr hd
    · split at h
      · rename_i hsR; rw [hR.1] at hsR; cases hsR
      · cases h
  | _, _, _, _, .prim _ hp _, _, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, he⟩ := h; simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    simp [(primK_ar hp).1]
  | _, _, _, _, .cont _, hS, _, _, _, _ => by cases hS
theorem lstA_len {oc : OwnSpec.Cx} {D : List Sig} (hR : RsOK oc D) : ∀ {Γ cs ks}, TyGL D G g Γ cs ks →
    ∀ ds F es0 F' es', OwnSpec.lstA oc cs ds F es0 = some (F', es') → es'.length = es0.length + ks.length
  | _, _, _, .nil, ds, F, es0, F', es', h => by
    simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | _, _, _, .cons (n := n) hn hr _, ds, F, es0, F', es', h => by
    by_cases hp : ∃ cs, n = ParSpec.Nd.pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [OwnSpec.lstA_pair] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      cases hn with
      | pair hl =>
        rw [lstA_len hR hr _ _ _ _ _ h, lstA_len hR hl _ _ _ _ _ hx, List.length_append]; omega
    cases hi : OwnSpec.idc oc.ids n with
    | true =>
      cases hn with
      | call hl hd _ =>
        rw [OwnSpec.lstA_id _ hi] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
        have e := hR.2.1 _ _ (by simp only [OwnSpec.idc, Bool.and_eq_true] at hi; exact hi.2) hd
        simp only at e; subst e
        rw [lstA_len hR hr _ _ _ _ _ h, lstA_len hR hl _ _ _ _ _ hx, List.length_append]; omega
      | _ => simp [OwnSpec.idc] at hi
    | false =>
      rw [OwnSpec.lstA_cons _ (fun cs h => hp ⟨cs, h⟩) hi] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · have l1 := chk_len hR hn rfl _ _ _ hx
        rw [lstA_len hR hr _ _ _ _ _ h]; simp; omega
      · cases h
end

/- [MainBridge6] the SemF ⇐ sv bridge — two word operands (shared by BIN / IF), branch joins, IF. -/
/-- two word operands (`OwnSpec.two`) evaluated by `pairS 1 (sv a) (sv b)` -/
theorem operands2 {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {a b : ParSpec.Nd}
    (iha : NodeOK cx K oc D G a) (ihb : NodeOK cx K oc D G b) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    (hW : RsX cx K oc D)
    {Γ : List (Option Kd)} {F : List Bool} {env : List W} {ew : Env} {σ : AH} {sp : Nat} {H : Hp}
    (ta : TyG D G True Γ none a [.w]) (tb : TyG D G True Γ none b [.w]) {a0 b0 y : List Bool × List Nat}
    (hca : OwnSpec.chk oc a F = some a0) (hcb : OwnSpec.chk oc b a0.1 = some b0) (hy : OwnSpec.two a0 b0 = some y)
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F)
    {u : List UInt64} {H2 : Hp} (hs : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (u, H2)) :
    ∃ σ2 x1 x2, evF cx a env = .ok (.inl [.w x1]) ∧ evF cx b env = .ok (.inl [.w x2]) ∧ u = [x1, x2] ∧
      AHeap K.hb K.κ H2 σ2 ∧ EnvI σ2 oc.K y.1 Γ env ew ∧ Ch σ σ2 Γ F y.1 env ew ∧ Mono F y.1 ∧
      H2.top % 8 = 0 ∧ K.hb ≤ H2.top := by
  simp only [pairS, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨ua, H1⟩, hsa, ⟨ub, H2'⟩, hsb, hpe⟩ := hs
  obtain ⟨_, hsb⟩ := right_run hsb
  simp only [Option.some.injEq, Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
  obtain ⟨σ1, v1, eva, hA1, hR1, hE1, hCh1, hM1, h81, hb1, -, -⟩ := iha hC hK2 Γ _ F _ _ env ew σ sp H ua H1 ta hca hE hA h8 hhb hr hsa
  obtain ⟨σ2, v2, evb, hA2, hR2, hE2, hCh2, hM2, h82, hb2, -, -⟩ :=
    ihb hC hK2 Γ _ _ _ _ env ew σ1 _ H1 ub H2' tb hcb hE1 hA1 h81 hb1 (hr.keep (chk_keep hK2 hW ta rfl _ _ _ hca).1) hsb
  obtain ⟨y1, hlen, wa, wb⟩ := two_spec hy
  obtain ⟨-, ka, -⟩ := evF_ok hC ta env hE.ty
  obtain ⟨-, kb, -⟩ := evF_ok hC tb env hE.ty
  obtain ⟨x1, rfl⟩ := kw1 (ka v1 eva)
  obtain ⟨x2, rfl⟩ := kw1 (kb v2 evb)
  have la : a0.2.length = 1 := by rw [hR1.len.1]; rfl
  have lb : b0.2.length = 1 := by rw [hR2.len.1]; rfl
  obtain ⟨ea, hea⟩ : ∃ ea, a0.2 = [ea] := List.length_eq_one_iff.1 la
  obtain ⟨eb, heb⟩ : ∃ eb, b0.2 = [eb] := List.length_eq_one_iff.1 lb
  rw [hea] at hR1 wa; rw [heb] at hR2 wb
  obtain ⟨z1, hz1, rfl⟩ := word_of hR1 hE1 (wa ea (by simp))
  obtain ⟨z2, hz2, rfl⟩ := word_of hR2 hE2 (wb eb (by simp))
  cases hz1; cases hz2
  rw [y1]
  exact ⟨σ2, x1, x2, eva, evb, rfl, hA2, hE2, Ch.trans hCh1 hCh2 hM1 hM2, hM1.trans hM2, h82, hb2⟩

/-! ## branch joins -/


theorem mono_orF_l (a b : List Bool) : Mono a (OwnSpec.orF a b) := fun s h => by rw [dead_orF, h]; rfl
theorem mono_orF_r (a b : List Bool) : Mono b (OwnSpec.orF a b) := fun s h => by rw [dead_orF, h]; simp

theorem Ch.weak {σ σ' : AH} {Γ : List (Option Kd)} {F F1 F2 : List Bool} {env : List W} {ew : Env}
    (h : Ch σ σ' Γ F F1 env ew) (m : Mono F1 F2) : Ch σ σ' Γ F F2 env ew :=
  fun a ha hn => h a ha fun s l hk hc hl => hn s l hk ⟨hc.1, m s hc.2⟩ hl

theorem ownFree_max {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {u : UInt64} : ∀ {t e : List Nat} {v : List W} {vs : List UInt64}, ResI σ Kk F Γ env ew t v vs →
      (∀ x ∈ t, x ≤ 1) → (∀ x ∈ e, x ≤ 1) → OwnFree t v vs u → OwnFree (List.zipWith max t e) v vs u
  | [], _, _, _, _, _, _, _ => by simp [OwnFree]
  | _ :: _, [], _, _, _, _, _, _ => by simp [OwnFree]
  | ti :: t, ei :: e, x :: v, u' :: vs, ⟨_, c2, _, _, cR⟩, h1, h2, ⟨o1, oT⟩ => by
    have ht := h1 ti (by simp); have he := h2 ei (by simp)
    simp only [List.zipWith_cons_cons]
    refine ⟨fun hk l hl => ?_, ownFree_max cR (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) oT⟩
    rcases Nat.lt_or_ge ti 1 with h0 | h0
    · obtain ⟨y, rfl⟩ := c2 (by omega); cases hl
    · exact o1 (by omega) l hl
  | _ :: _, _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, _ :: _, [], h, _, _, _ => by simp [ResI] at h

/-- joining a branch's entries with the other branch's (max): the result invariant survives (entries ≤ 1) -/
theorem resI_max {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env} :
    ∀ {t e : List Nat} {v : List W} {vs : List UInt64}, ResI σ Kk F Γ env ew t v vs → (∀ x ∈ t, x ≤ 1) →
      (∀ x ∈ e, x ≤ 1) → t.length = e.length → ResI σ Kk F Γ env ew (List.zipWith max t e) v vs
  | [], [], [], [], _, _, _, _ => trivial
  | ti :: t, ei :: e, x :: v, u :: vs, ⟨c1, c2, c3, c4, cR⟩, h1, h2, hl => by
    have ht := h1 ti (by simp); have he := h2 ei (by simp)
    simp only [List.zipWith_cons_cons]
    refine ⟨fun _ => c1 (by omega), fun h0 => c2 (by omega), fun hk l hl' => ?_, fun h4 => absurd h4 (by omega),
      resI_max cR (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) (by simpa using hl)⟩
    rcases Nat.lt_or_ge ti 1 with h0 | h0
    · obtain ⟨y, rfl⟩ := c2 (by omega); cases hl'
    · obtain ⟨n1, n2⟩ := c3 (by omega) l hl'
      exact ⟨n1, ownFree_max cR (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) n2⟩
  | [], _ :: _, _, _, _, _, _, hl | _ :: _, [], _, _, _, _, _, hl => by simp at hl
  | [], [], _ :: _, _, h, _, _, _ | [], [], [], _ :: _, h, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _
  | _ :: _, _ :: _, _ :: _, [], h, _, _, _ => by simp [ResI] at h

theorem max_le1 : ∀ (t e : List Nat), (∀ x ∈ t, x ≤ 1) → (∀ x ∈ e, x ≤ 1) → ∀ x ∈ List.zipWith max t e, x ≤ 1
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: t, b :: e, h1, h2 => by
    intro x hx
    simp only [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h1 a (by simp); have := h2 b (by simp); omega
    · exact max_le1 t e (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) x hx

theorem resI_join {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {t e k : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew t v vs) (h1 : ∀ x ∈ t, x ≤ 1)
    (h2 : ∀ x ∈ e, x ≤ 1) (hl : t.length = e.length) (hj : OwnSpec.join t e = some k) :
    ResI σ Kk F Γ env ew k v vs ∧ ∀ x ∈ k, x ≤ 1 := by
  unfold OwnSpec.join at hj
  split at hj
  · simp only [Option.some.injEq] at hj; subst_vars; simp at hl
    rw [List.length_eq_zero_iff.1 hl.symm]; exact ⟨by simpa using hR, by simp⟩
  · split at hj
    · simp only [Option.some.injEq] at hj; subst_vars; exact ⟨hR, h1⟩
    · simp only [Option.some.injEq] at hj; subst hj
      exact ⟨resI_max hR h1 h2 hl, max_le1 _ _ h1 h2⟩

theorem resI_join_r {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {t e k : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew e v vs) (h1 : ∀ x ∈ t, x ≤ 1)
    (h2 : ∀ x ∈ e, x ≤ 1) (hl : t.length = e.length) (hj : OwnSpec.join t e = some k) :
    ResI σ Kk F Γ env ew k v vs ∧ ∀ x ∈ k, x ≤ 1 := by
  have hj' : OwnSpec.join e t = some k := by
    unfold OwnSpec.join at hj ⊢
    by_cases ht : t = [] <;> by_cases he : e = [] <;> simp_all
    rw [← hj, List.zipWith_comm_of_comm (fun a b => Nat.max_comm a b)]
  exact resI_join hR h2 h1 hl.symm hj'

theorem tr_le1 : ∀ (F : List Bool) (es : List Nat) (F1 : List Bool) (es1 : List Nat),
    OwnSpec.tr F es = some (F1, es1) → ∀ x ∈ es1, x ≤ 1
  | F, [], F1, es1, h => by simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | F, e :: r, F1, es1, h => by
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨a, b⟩, h', he⟩ := h; simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he; intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact tr_le1 _ _ _ _ h' x hx
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨a, b⟩, h', he⟩ := h; simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he; intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact tr_le1 _ _ _ _ h' x hx
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨F2, -, ⟨a, b⟩, h', he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he; intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact tr_le1 _ _ _ _ h' x hx
        · cases h

theorem tr_src {r : Nat} {σ : AH} {Kk : List Nat} {Γ : List (Option Kd)} {env : List W} {ew : Env} {F0 : List Bool} :
    ∀ (es : List Nat) (v : List W) (vs : List UInt64) (F F1 : List Bool) (es1 : List Nat) {σr : AH} {Fr : List Bool},
    ResI σr Kk Fr Γ env ew es v vs → Mono F0 F → Src σ Γ F0 F env ew es v vs → OwnSpec.trK r F es = some (F1, es1) →
    Mono F F1 ∧ Src σ Γ F0 F1 env ew es1 v vs
  | [], [], [], F, F1, es1, _, _, _, _, _, h => by
    simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Mono.refl _, trivial⟩
  | e :: es, x :: v, u0 :: vs, F, F1, es1, _, _, hR, m0, ⟨s1, sR⟩, h => by
    obtain ⟨c1, c2, c3, c4, cR⟩ := hR
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨m, sT⟩ := tr_src es v vs F F2 es2 cR m0 sR ht
        refine ⟨m, fun h1 l hl hs => ?_, sT⟩
        obtain ⟨j, l', a, b, c, d⟩ := s1 h1 l hl hs; exact ⟨j, l', a, ⟨b.1, m j b.2⟩, c, d⟩
      · cases h
    · split at h
      · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨m, sT⟩ := tr_src es v vs F F2 es2 cR m0 sR ht
        exact ⟨m, fun h1 => absurd h1 (by omega), sT⟩
      · split at h
        · obtain ⟨Fh, hc, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨d0, d1, mh, -⟩ := consume_spec hc
          obtain ⟨m, sT⟩ := tr_src es v vs Fh F2 es2 cR (m0.trans mh) (Src.mono mh sR) ht
          obtain ⟨e1, e2, -, hk⟩ := c4 (by omega)
          refine ⟨mh.trans m, fun _ l hl _ => ⟨e / 4 - 1, l, hk, ⟨live_of_mono m0 d0, m _ d1⟩, by rw [e2, hl], e1.symm⟩, sT⟩
        · split at h
          · obtain ⟨⟨F2, es2⟩, ht, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨m, sT⟩ := tr_src es v vs F F2 es2 cR m0 sR ht
            exact ⟨m, fun h1 => absurd h1 (by omega), sT⟩
          · cases h
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _ | [], [], _ :: _, _, _, _, _, _, h, _, _, _
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp [ResI] at h

theorem src_max {σ : AH} {Γ : List (Option Kd)} {F F' : List Bool} {env : List W} {ew : Env} {σr : AH} {Kk : List Nat}
    {Fr : List Bool} : ∀ {t e : List Nat} {v : List W} {vs : List UInt64}, ResI σr Kk Fr Γ env ew t v vs →
    Src σ Γ F F' env ew t v vs → (∀ x ∈ t, x ≤ 1) → (∀ x ∈ e, x ≤ 1) → Src σ Γ F F' env ew (List.zipWith max t e) v vs
  | [], _, _, _, _, _, _, _ => by simp [Src]
  | _ :: _, [], _, _, _, _, _, _ => by simp [Src]
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp [Src]
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _ => by simp [Src]
  | ti :: t, ei :: e, x :: v, u :: vs, ⟨_, c2, _, _, cR⟩, ⟨s1, sR⟩, h1, h2 => by
    refine ⟨fun hm l hl hs => ?_, src_max cR sR (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz]))⟩
    have := h1 ti (by simp); have := h2 ei (by simp)
    rcases Nat.lt_or_ge ti 1 with h0 | h0
    · obtain ⟨y, rfl⟩ := c2 (by omega); cases hl
    · exact s1 (by omega) l hl hs

theorem src_join {σ : AH} {Γ : List (Option Kd)} {F F' : List Bool} {env : List W} {ew : Env} {σr : AH} {Kk : List Nat}
    {Fr : List Bool} {t e k : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σr Kk Fr Γ env ew t v vs)
    (hS : Src σ Γ F F' env ew t v vs) (h1 : ∀ x ∈ t, x ≤ 1) (h2 : ∀ x ∈ e, x ≤ 1) (hj : OwnSpec.join t e = some k) :
    Src σ Γ F F' env ew k v vs := by
  unfold OwnSpec.join at hj
  split at hj
  · simp only [Option.some.injEq] at hj; subst_vars
    have := hR.len; cases v <;> cases vs <;> simp_all [Src]
  · split at hj
    · simp only [Option.some.injEq] at hj; subst_vars; exact hS
    · split at hj
      · simp only [Option.some.injEq] at hj; subst hj; exact src_max hR hS h1 h2
      · cases hj

theorem src_join_r {σ : AH} {Γ : List (Option Kd)} {F F' : List Bool} {env : List W} {ew : Env} {σr : AH} {Kk : List Nat}
    {Fr : List Bool} {t e k : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σr Kk Fr Γ env ew e v vs)
    (hS : Src σ Γ F F' env ew e v vs) (h1 : ∀ x ∈ t, x ≤ 1) (h2 : ∀ x ∈ e, x ≤ 1) (hj : OwnSpec.join t e = some k) :
    Src σ Γ F F' env ew k v vs := by
  have hj' : OwnSpec.join e t = some k := by
    unfold OwnSpec.join at hj ⊢
    by_cases ht : t = [] <;> by_cases he : e = [] <;> simp_all
    obtain ⟨hl, rfl⟩ := hj
    exact List.zipWith_comm_of_comm (fun a b => Nat.max_comm a b)
  exact src_join hR hS h2 h1 hj'

/-- A2': a signed-IF operand's ownership walk keeps the flags; its LOCAL entry is a word entry -/
theorem chk_sigop {oc : OwnSpec.Cx} {F : List Bool} {s : Nat} {u : UInt64} {a0 : List Bool × List Nat}
    (h : OwnSpec.chk oc (ParSpec.Nd.bin 1 (.loc s 1) (.const u)) F = some a0) :
    a0.1 = F ∧ a0.2 = [0] ∧ s + 1 ≤ oc.K.length ∧ (∀ e ∈ OwnSpec.locE oc.K s 1, e = 0 ∨ (4 ≤ e ∧ e % 4 = 0)) := by
  simp only [OwnSpec.chk] at h
  split at h
  · rename_i hl
    simp only [Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨e1, -, w1, -⟩ := two_spec hy
    exact ⟨e1, rfl, hl, w1⟩
  · simp at h

/-- A2': a signed-IF operand's value: the word at slot s, plus 2^63 -/
theorem sigop_val {cx : Ctx} {D : List Sig} {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)}
    {env : List W} {ew : Env} {s : Nat} {u : UInt64} (hK2 : ∀ s, Kk.getD s 0 ≤ 2) (hE : EnvI σ Kk F Γ env ew)
    (ta : TyG D G True Γ none (ParSpec.Nd.bin 1 (.loc s 1) (.const u)) [.w])
    (hw : ∀ e ∈ OwnSpec.locE Kk s 1, e = 0 ∨ (4 ≤ e ∧ e % 4 = 0)) :
    evF cx (ParSpec.Nd.bin 1 (.loc s 1) (.const u)) env = .ok (.inl [.w (ew s + u)]) := by
  cases ta with
  | bin _ tl tc =>
    cases tl with
    | loc hk =>
      have hk1 := hk.1
      have hl := hE.len
      have hR := resI_loc (σ := σ) (F := F) (env := env) (ew := ew) hK2 1 s (by omega)
        (fun j h1 h2 => known_get hk j h1 h2)
      have he : OwnSpec.locE Kk s 1 = [Kk.getD s 0 + 4 * (s + 1)] := by simp [OwnSpec.locE]
      rw [he] at hR hw
      obtain ⟨x, hx, hxs⟩ := word_of hR hE (hw _ (by simp))
      simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons.injEq, and_true] at hxs
      subst hxs
      have hev : evF cx (ParSpec.Nd.loc s 1) env = .ok (.inl ((env.drop s).take 1)) := by simp [evF, hl, hk1]
      have hs1 : s + 1 ≤ env.length := by omega
      simp [evF, hx, hs1, val, bind, Except.bind, pure, Except.pure, binop]

theorem node_ite (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (c : Nat)
    (a b t e : ParSpec.Nd) (iha : NodeOK cx K oc D G a) (ihb : NodeOK cx K oc D G b) (iht : NodeOK cx K oc D G t)
    (ihe : NodeOK cx K oc D G e) : NodeOK cx K oc D G (ParSpec.Nd.ite c a b t e) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    simp only [Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
    cases hsig : sigS c a b with
    | some r =>
    obtain ⟨s, s'⟩ := r
    obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
    simp only [sv, hsig, ifS, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u, H2⟩, hp, hrest⟩ := hs
    simp only [pairS, Option.bind_eq_some_iff] at hp
    obtain ⟨⟨ua, H1⟩, hsa, ⟨ub, H2'⟩, hsb, hpe⟩ := hp
    obtain ⟨rfl, rfl⟩ := localS_some 1 s hsa
    simp only [rightS_loc1, Option.some.injEq, Prod.mk.injEq] at hsb; obtain ⟨rfl, rfl⟩ := hsb
    simp only [Option.some.injEq, Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append, List.nil_append] at hrest
    -- the operands' ownership walk keeps the flags; their values are the slots' words plus 2^63
    obtain ⟨fa, -, -, wa⟩ := chk_sigop hca
    obtain ⟨fb, -, -, wb⟩ := chk_sigop hcb
    have fy : y.1 = F := by rw [(two_spec hy).1, fb, fa]
    rw [fy] at h1 h3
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
    have lt := tr_len _ _ _ _ h2
    have le := tr_len _ _ _ _ h4
    have ct := chk_len hRs tt rfl _ _ _ h1
    have ce := chk_len hRs te rfl _ _ _ h3
    by_cases hcmp : cmpF 3 (ew s) (ew s')
    · rw [ite_eq_left hcmp] at hrest
      obtain ⟨σ3, v, evt, hA3, hR3, hE3, hCh3, hM3, h83, hb3, hS3, -⟩ :=
        iht hC hK2 Γ ks _ _ _ env ew σ sp _ vs H' tt h1 hE hA h8 hhb hr hrest
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h2
      obtain ⟨hRk, hk1⟩ := resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by omega) hj
      have mo := mono_orF_l t1.1 e1.1
      have sk := src_join hR4 (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h2).2 r4 (tr_le1 _ _ _ _ h4) hj
      exact ⟨σ3, v, by rw [hev, ite_eq_left (hcm.1 hcmp)]; exact evt, hA3, ResI.mono mo hRk,
        (hE3.mono m4).mono mo, hCh3.weak (m4.trans mo), (hM3.trans m4).trans mo, h83, hb3,
        Src.pre (Ch.refl _ _ _ _ _) (Mono.refl _) ((hM3.trans m4).trans mo) (Src.mono mo sk), fun z hz => .inl (hk1 z hz)⟩
    · rw [ite_eq_right hcmp] at hrest
      obtain ⟨σ3, v, evt, hA3, hR3, hE3, hCh3, hM3, h83, hb3, hS3, -⟩ :=
        ihe hC hK2 Γ ks _ _ _ env ew σ sp _ vs H' te h3 hE hA h8 hhb hr hrest
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h4
      obtain ⟨hRk, hk1⟩ := resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 (by omega) hj
      have mo := mono_orF_r t1.1 e1.1
      have sk := src_join_r hR4 (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h4).2 (tr_le1 _ _ _ _ h2) r4 hj
      exact ⟨σ3, v, by rw [hev, ite_eq_right (fun h => hcmp (hcm.2 h))]; exact evt, hA3, ResI.mono mo hRk,
        (hE3.mono m4).mono mo, hCh3.weak (m4.trans mo), (hM3.trans m4).trans mo, h83, hb3,
        Src.pre (Ch.refl _ _ _ _ _) (Mono.refl _) ((hM3.trans m4).trans mo) (Src.mono mo sk), fun z hz => .inl (hk1 z hz)⟩
    | none =>
    simp only [sv, hsig, ifS, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u, H2⟩, hp, hrest⟩ := hs
    obtain ⟨σ2, x1, x2, eva, evb, rfl, hA2, hE2, hCh2, hM2, h82, hb2⟩ :=
      operands2 iha ihb hC hK2 hW ta tb hca hcb hy hE hA h8 hhb hr hp
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    have lt := tr_len _ _ _ _ h2
    have le := tr_len _ _ _ _ h4
    have ct := chk_len hRs tt rfl _ _ _ h1
    have ce := chk_len hRs te rfl _ _ _ h3
    have hev : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
      evF_ite_w hc12 eva evb
    simp only at hrest
    by_cases hcmp : cmpF c x1 x2
    · rw [ite_eq_left hcmp] at hrest
      obtain ⟨σ3, v, evt, hA3, hR3, hE3, hCh3, hM3, h83, hb3, hS3, -⟩ := iht hC hK2 Γ ks _ _ _ env ew σ2 sp H2 vs H' tt h1 hE2 hA2 h82 hb2 hry hrest
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h2
      obtain ⟨hRk, hk1⟩ := resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by omega) hj
      have mo := mono_orF_l t1.1 e1.1
      have sk := src_join hR4 (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h2).2 r4 (tr_le1 _ _ _ _ h4) hj
      exact ⟨σ3, v, by rw [hev, ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)]; exact evt, hA3, ResI.mono mo hRk,
        (hE3.mono m4).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (m4.trans mo),
        ((hM2.trans hM3).trans m4).trans mo, h83, hb3, Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo sk), fun z hz => .inl (hk1 z hz)⟩
    · rw [ite_eq_right hcmp] at hrest
      obtain ⟨σ3, v, evt, hA3, hR3, hE3, hCh3, hM3, h83, hb3, hS3, -⟩ := ihe hC hK2 Γ ks _ _ _ env ew σ2 sp H2 vs H' te h3 hE2 hA2 h82 hb2 hry hrest
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h4
      obtain ⟨hRk, hk1⟩ := resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 (by omega) hj
      have mo := mono_orF_r t1.1 e1.1
      have sk := src_join_r hR4 (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h4).2 (tr_le1 _ _ _ _ h2) r4 hj
      exact ⟨σ3, v, by rw [hev, ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))]; exact evt, hA3, ResI.mono mo hRk,
        (hE3.mono m4).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (m4.trans mo),
        ((hM2.trans hM3).trans m4).trans mo, h83, hb3, Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo sk), fun z hz => .inl (hk1 z hz)⟩

/- [MainBridge7] the SemF ⇐ sv bridge — LET (bound slots enter Γ / env / E's word env; results and
invariants restricted back to the outer frame). -/
/-! ## indexed views of `ResI` / `OwnFree` / `Src` -/

theorem resI_idx {σ Kk F Γ env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64} (i : Nat),
    ResI σ Kk F Γ env ew es v vs → ∀ {e x u}, es[i]? = some e → v[i]? = some x → vs[i]? = some u →
    (e < 4 → VR σ x u) ∧ (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 →
      OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ u)
  | _ :: _, _ :: _, _ :: _, 0, h, _, _, _, he, hx, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he hx hu; subst he hx hu
    exact ⟨h.1, h.2.1, fun h1 l hl => (h.2.2.1 h1 l hl).1⟩
  | _ :: _, _ :: _, _ :: _, i + 1, h, _, _, _, he, hx, hu => by
    simp only [List.getElem?_cons_succ] at he hx hu; exact resI_idx i h.2.2.2.2 he hx hu
  | [], _, _, _, _, _, _, _, he, _, _ => by simp at he
  | _ :: _, [], _, _, _, _, _, _, _, hx, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hu => by simp at hu

theorem ownFree_idx : ∀ {es : List Nat} {v : List W} {vs : List UInt64} {u : UInt64} (j : Nat), OwnFree es v vs u →
    ∀ {l u'}, es[j]? = some 1 → v[j]? = some (.b l) → vs[j]? = some u' → u' ≠ u
  | _ :: _, _ :: _, _ :: _, _, 0, h, _, _, he, hx, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he hx hu; subst hx hu; exact h.1 he _ rfl
  | _ :: _, _ :: _, _ :: _, _, j + 1, h, _, _, he, hx, hu => by
    simp only [List.getElem?_cons_succ] at he hx hu; exact ownFree_idx j h.2 he hx hu
  | [], _, _, _, _, _, _, _, he, _, _ => by simp at he
  | _ :: _, [], _, _, _, _, _, _, _, hx, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hu => by simp at hu

theorem resI_pair {σ Kk F Γ env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64} (i j : Nat),
    ResI σ Kk F Γ env ew es v vs → i < j → ∀ {li lj ui uj}, es[i]? = some 1 → es[j]? = some 1 → v[i]? = some (.b li) →
    v[j]? = some (.b lj) → vs[i]? = some ui → vs[j]? = some uj → ui ≠ uj
  | _ :: _, _ :: _, _ :: _, 0, j + 1, h, _, _, _, _, _, ei, ej, xi, xj, hi, hj => by
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ei xi hi ej xj hj
    subst xi hi
    exact Ne.symm (ownFree_idx j ((h.2.2.1 ei _ rfl).2) ej xj hj)
  | _ :: _, _ :: _, _ :: _, i + 1, j + 1, h, hij, _, _, _, _, ei, ej, xi, xj, hi, hj => by
    simp only [List.getElem?_cons_succ] at ei xi hi ej xj hj
    exact resI_pair i j h.2.2.2.2 (by omega) ei ej xi xj hi hj
  | [], _, _, _, _, _, _, _, _, _, _, ei, _, _, _, _, _ => by simp at ei
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, xi, _, _, _ => by simp at xi
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _ :: _, _ :: _, _, 0, _, hij, _, _, _, _, _, _, _, _, _, _ => by omega

theorem src_idx {σ Γ F F' env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64} (i : Nat),
    Src σ Γ F F' env ew es v vs → ∀ {l u}, es[i]? = some 1 → v[i]? = some (.b l) → vs[i]? = some u →
    (σ u.toNat).isSome → ∃ j l', Kn Γ j ∧ Cons F F' j ∧ env[j]? = some (.b l') ∧ ew j = u
  | _ :: _, _ :: _, _ :: _, 0, h, _, _, he, hx, hu, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he hx hu; subst hx hu; exact h.1 he _ rfl hs
  | _ :: _, _ :: _, _ :: _, i + 1, h, _, _, he, hx, hu, hs => by
    simp only [List.getElem?_cons_succ] at he hx hu; exact src_idx i h.2 he hx hu hs
  | [], _, _, _, _, _, _, he, _, _, _ => by simp at he
  | _ :: _, [], _, _, _, _, _, _, hx, _, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hu, _ => by simp at hu

/-! ## restriction to an outer frame (no tags, outer slots unchanged) -/

def Outer (Γ Γ' : List (Option Kd)) (env env' : List W) (ew ew' : Env) : Prop :=
  ∀ t, Kn Γ t → Kn Γ' t ∧ env'[t]? = env[t]? ∧ ew' t = ew t

theorem resI_restrict {σ Kk F Γ Γ' env env' ew ew'} (P : Outer Γ Γ' env env' ew ew') :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, ResI σ Kk F Γ' env' ew' es v vs → (∀ e ∈ es, e < 4) →
    ResI σ Kk F Γ env ew es v vs
  | [], [], [], _, _ => trivial
  | e :: es, x :: v, u :: vs, ⟨c1, c2, c3, _, cR⟩, h4 => by
    refine ⟨c1, c2, fun h1 l hl => ⟨fun t ls kt k0 dt et => ?_, (c3 h1 l hl).2⟩,
      fun h => absurd (h4 e (by simp)) (by omega), resI_restrict P cR fun z hz => h4 z (by simp [hz])⟩
    obtain ⟨k', e', w'⟩ := P t kt
    rw [← w']; exact (c3 h1 l hl).1 t ls k' k0 dt (by rw [e', et])
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by simp [ResI] at h

theorem envI_restrict {σ Kk F Γ Γ' env env' ew ew'} (P : Outer Γ Γ' env env' ew ew') (h : EnvI σ Kk F Γ' env' ew')
    (hl : env.length = Γ.length) (ht : EnvOK env Γ) : EnvI σ Kk F Γ env ew where
  len := hl
  ty := ht
  val s ks hr := by
    obtain ⟨k', e', w'⟩ := P s ks
    obtain ⟨y, hy, vr, wd⟩ := h.val s k' hr
    exact ⟨y, by rw [← e', hy], by rw [← w']; exact vr, wd⟩
  dist s t ls lt hst ks kt k1 k0 ds dt es et := by
    obtain ⟨k1', e1', w1'⟩ := P s ks
    obtain ⟨k2', e2', w2'⟩ := P t kt
    rw [← w1', ← w2']; exact h.dist s t ls lt hst k1' k2' k1 k0 ds dt (by rw [e1', es]) (by rw [e2', et])

/-! ## the LET slot layout -/

theorem rng (s w k : Nat) : (k < s ∨ s + w ≤ k) ∨ ∃ i, i < w ∧ k = s + i := by
  by_cases h : k < s ∨ s + w ≤ k
  · exact .inl h
  · exact .inr ⟨k - s, by omega, by omega⟩

theorem ss_in {env x : List W} {s i : Nat} (hs : s + x.length ≤ env.length) (hi : i < x.length) :
    (env.take s ++ x ++ env.drop (s + x.length))[s + i]? = x[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  have : (List.take s env).length = s := by simp; omega
  rw [this, Nat.add_sub_cancel_left, List.getElem?_append_left hi]

theorem ss_out {env x : List W} {s k : Nat} (hs : s + x.length ≤ env.length) (hk : k < s ∨ s + x.length ≤ k) :
    (env.take s ++ x ++ env.drop (s + x.length))[k]? = env[k]? := by
  rcases hk with hk | hk
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]
  · have : (List.take s env ++ x).length = s + x.length := by simp; omega
    rw [List.getElem?_append_right (by omega), this, List.getElem?_drop]; congr 1; omega

theorem setW_in (ew : Env) (s w : Nat) (r : List UInt64) (i : Nat) (hi : i < w) : setW ew s w r (s + i) = r.getD i 0 := by
  simp [setW, hi]

theorem setW_out (ew : Env) (s w : Nat) (r : List UInt64) (k : Nat) (hk : k < s ∨ s + w ≤ k) : setW ew s w r k = ew k := by
  simp only [setW]; rw [ite_eq_right (by omega)]

theorem let_outer {Γ : List (Option Kd)} {env x : List W} {ew : Env} {s w : Nat} {tv : List Kd} {r : List UInt64}
    (hxl : x.length = w) (htv : tv.length = w) (hsl : s + w ≤ Γ.length) (hel : env.length = Γ.length)
    (hfr : ∀ k, s ≤ k → k < s + w → Γ[k]? = some none) :
    Outer Γ (setK Γ s tv) env (env.take s ++ x ++ env.drop (s + x.length)) ew (setW ew s w r) := by
  intro t ⟨kd, hk⟩
  have ho : t < s ∨ s + w ≤ t := by
    refine Classical.byContradiction fun h => ?_
    rw [hfr t (by omega) (by omega)] at hk; cases hk
  exact ⟨⟨kd, by rw [setK_get_out (by omega) t (by omega), hk]⟩, ss_out (by omega) (by omega), setW_out _ _ _ _ _ ho⟩

theorem let_envI {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env x : List W} {ew : Env}
    {s w : Nat} {tv : List Kd} {r : List UInt64} {es : List Nat}
    (hE : EnvI σ Kk F Γ env ew) (hR : ResI σ Kk F Γ env ew es x r) (hes : es = (Kk.drop s).take w)
    (h1 : ∀ e ∈ es, e ≤ 2) (ro : Ro Kk Γ env ew es x r) (hr : R2 Kk F) (hxl : x.length = w) (hsK : s + w ≤ Kk.length) (htv : tv.length = w)
    (hsl : s + w ≤ Γ.length)
    (he' : EnvOK (env.take s ++ x ++ env.drop (s + x.length)) (setK Γ s tv)) :
    EnvI σ Kk F (setK Γ s tv) (env.take s ++ x ++ env.drop (s + x.length)) (setW ew s w r) := by
  have hel := hE.len
  have hrl : r.length = w := by have := hR.len; rw [← this.2, hxl]
  have esi : ∀ i, i < w → es[i]? = some (Kk.getD (s + i) 0) := by
    intro i hi; rw [hes, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show s + i < Kk.length by omega)]; rfl
  have xi : ∀ i (hi : i < w), x[i]? = some (x[i]'(by omega)) := fun i hi => List.getElem?_eq_getElem (by omega)
  have ri : ∀ i, i < w → r[i]? = some (r.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < r.length by omega)]; rfl
  have k1 : ∀ i, i < w → Kk.getD (s + i) 0 ≤ 2 := fun i hi => h1 _ (List.mem_of_getElem? (esi i hi))
  have Kout : ∀ k, (k < s ∨ s + w ≤ k) → Kn (setK Γ s tv) k → Kn Γ k := fun k hk ⟨kd, h⟩ =>
    ⟨kd, by rw [← setK_get_out (Γ := Γ) (s := s) (ks := tv) (by omega) k (by omega), h]⟩
  refine ⟨he'.length_eq, he', fun k kn hr => ?_, fun a b la lb hab ka kb ka1 kb0 da db ea eb => ?_⟩
  · rcases rng s w k with hk | ⟨i, hi, rfl⟩
    · obtain ⟨y, hy, vr, wd⟩ := hE.val k (Kout k hk kn) hr
      exact ⟨y, by rw [ss_out (by omega) (by omega), hy], by rw [setW_out _ _ _ _ _ hk]; exact vr, wd⟩
    · obtain ⟨c1, c2, -⟩ := resI_idx i hR (esi i hi) (xi i hi) (ri i hi)
      have := k1 i hi
      exact ⟨x[i]'(by omega), by rw [ss_in (by omega) (by omega), xi i hi], by rw [setW_in _ _ _ _ _ hi]; exact c1 (by omega), c2⟩
  · rcases rng s w a with ha | ⟨i, hi, rfl⟩ <;> rcases rng s w b with hb | ⟨j, hj, rfl⟩
    · rw [setW_out _ _ _ _ _ ha, setW_out _ _ _ _ _ hb]
      exact hE.dist a b la lb hab (Kout a ha ka) (Kout b hb kb) ka1 kb0 da db
        (by rw [← ss_out (x := x) (s := s) (by omega) (by omega)]; exact ea)
        (by rw [← ss_out (x := x) (s := s) (by omega) (by omega)]; exact eb)
    · rw [setW_out _ _ _ _ _ ha, setW_in _ _ _ _ _ hj]
      have := k1 j hj
      rw [ss_in (by omega) (by omega)] at eb
      rw [ss_out (by omega) (by omega)] at ea
      by_cases h2 : Kk.getD (s + j) 0 = 2
      · obtain ⟨c, kc, k2, ec, wc⟩ := ro j _ _ (by rw [esi j hj, h2]) eb (ri j hj)
        rw [← wc]; exact hE.dist a c la lb (by intro q; subst q; omega) (Kout a ha ka) kc ka1 (by omega) da (hr c k2) ea ec
      · obtain ⟨-, -, c3⟩ := resI_idx j hR (esi j hj) eb (ri j hj)
        exact c3 (by omega) lb rfl a la (Kout a ha ka) (by omega) da ea
    · rw [setW_in _ _ _ _ _ hi, setW_out _ _ _ _ _ hb]
      rw [ss_in (by omega) (by omega)] at ea
      obtain ⟨-, -, c3⟩ := resI_idx i hR (esi i hi) ea (ri i hi)
      exact Ne.symm (c3 ka1 la rfl b lb (Kout b hb kb) kb0 db
        (by rw [← ss_out (x := x) (s := s) (by omega) (by omega)]; exact eb))
    · rw [setW_in _ _ _ _ _ hi, setW_in _ _ _ _ _ hj]
      have := k1 j hj
      rw [ss_in (by omega) (by omega)] at ea eb
      have ei := esi i hi; have ej := esi j hj
      rw [ka1] at ei
      by_cases h2 : Kk.getD (s + j) 0 = 2
      · obtain ⟨c, kc, k2, ec, wc⟩ := ro j _ _ (by rw [ej, h2]) eb (ri j hj)
        obtain ⟨-, -, c3⟩ := resI_idx i hR ei ea (ri i hi)
        rw [← wc]; exact Ne.symm (c3 rfl la rfl c lb kc (by omega) (hr c k2) ec)
      rw [show Kk.getD (s + j) 0 = 1 by omega] at ej
      rcases Nat.lt_or_gt_of_ne (show i ≠ j by omega) with h | h
      · exact resI_pair i j hR h ei ej ea eb (ri i hi) (ri j hj)
      · exact Ne.symm (resI_pair j i hR h ej ei eb ea (ri j hj) (ri i hi))

theorem Src.imp {σ σ' : AH} {Γ Γ' : List (Option Kd)} {F F' G G' : List Bool} {env env' : List W} {ew ew' : Env}
    (h : ∀ u, (σ u.toNat).isSome → ((σ' u.toNat).isSome → ∃ j l', Kn Γ' j ∧ Cons G G' j ∧ env'[j]? = some (.b l') ∧
      ew' j = u) → ∃ j l', Kn Γ j ∧ Cons F F' j ∧ env[j]? = some (.b l') ∧ ew j = u) :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, Src σ' Γ' G G' env' ew' es v vs → Src σ Γ F F' env ew es v vs
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [Src]
  | _ :: _, _ :: _, u :: _, ⟨h1, t⟩ => ⟨fun e1 l hl hs => h u hs (h1 e1 l hl), Src.imp h t⟩

/-- a buffer slot of the LET frame whose block pre-existed is an outer slot, or a bound slot holding a block that an
outer slot consumed by the value gave up -/
theorem let_src1 {σ σ1 : AH} {Kk : List Nat} {F F1 G : List Bool} {Γ : List (Option Kd)} {env x : List W} {ew : Env}
    {s w : Nat} {tv : List Kd} {r : List UInt64} {es : List Nat}
    (hR : ResI σ1 Kk F1 Γ env ew es x r) (hS : Src σ Γ F F1 env ew es x r) (hes : es = (Kk.drop s).take w)
    (h1 : ∀ e ∈ es, e ≤ 2) (hr : R2 Kk G) (hxl : x.length = w) (hsK : s + w ≤ Kk.length) (htv : tv.length = w)
    (hsl : s + w ≤ Γ.length) (hel : env.length = Γ.length) (mF : Mono F F1) (mG : Mono F1 G) :
    ∀ t l, Kn (setK Γ s tv) t → (env.take s ++ x ++ env.drop (s + x.length))[t]? = some (.b l) →
      (σ (setW ew s w r t).toNat).isSome → Cons F1 G t →
      ∃ j l', Kn Γ j ∧ Cons F G j ∧ env[j]? = some (.b l') ∧ ew j = setW ew s w r t := by
  intro t l kt et hs ct
  have hrl : r.length = w := by have := hR.len; rw [← this.2, hxl]
  rcases rng s w t with ht | ⟨i, hi, rfl⟩
  · obtain ⟨kd, hk⟩ := kt
    refine ⟨t, l, ⟨kd, by rw [← setK_get_out (Γ := Γ) (s := s) (ks := tv) (by omega) t (by omega), hk]⟩,
      ⟨live_of_mono mF ct.1, ct.2⟩, by rw [← ss_out (x := x) (s := s) (by omega) (by omega)]; exact et,
      (setW_out _ _ _ _ _ ht).symm⟩
  · have esi : es[i]? = some (Kk.getD (s + i) 0) := by
      rw [hes, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show s + i < Kk.length by omega)]; rfl
    have ri : r[i]? = some (r.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < r.length by omega)]; rfl
    rw [ss_in (by omega) (by omega)] at et
    rw [setW_in _ _ _ _ _ hi] at hs ⊢
    have k1 := h1 _ (List.mem_of_getElem? esi)
    obtain ⟨-, c2, -⟩ := resI_idx i hR esi et ri
    have k1' : Kk.getD (s + i) 0 = 1 := by
      rcases Nat.lt_or_ge (Kk.getD (s + i) 0) 1 with h0 | h0
      · obtain ⟨y, hy⟩ := c2 (by omega); cases hy
      · have : Kk.getD (s + i) 0 ≠ 2 := fun h2 => by have := hr _ h2; rw [ct.2] at this; cases this
        omega
    rw [k1'] at esi
    obtain ⟨j, l', a, b, c, d⟩ := src_idx i hS esi et ri hs
    exact ⟨j, l', a, ⟨b.1, mG j b.2⟩, c, d⟩

/-- **what the ownership check knows of a `free`**: the slot is an owned one (kind 1), it is live, and dead behind it; the statement gives a word -/
theorem free_chk {oc : OwnSpec.Cx} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {j : Nat} {F F' : List Bool} {es : List Nat}
    (h : OwnSpec.chk oc (.prim 10 [.loc j 1]) F = some (F', es)) : es = [0] ∧ oc.K.getD j 0 = 1 ∧ OwnSpec.consume1 F j = some F' := by
  simp only [OwnSpec.chk, OwnSpec.lstA, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨x1, x2⟩, ⟨z, hz, hx⟩, y, hy, he⟩ := h
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  split at hz
  · cases hz; split at hx
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq, List.nil_append] at hx; obtain ⟨rfl, rfl⟩ := hx
      have hk := hK2 j
      have e1 : OwnSpec.locE oc.K j 1 = [oc.K.getD j 0 + 4 * (j + 1)] := by simp [OwnSpec.locE]
      rw [e1] at hy hok
      generalize oc.K.getD j 0 = k at *
      have k1 : k = 1 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · unfold OwnSpec.finP at hy; rw [ite_eq_left ⟨rfl, by simp [OwnSpec.strip]; omega⟩] at hy; cases hy
        · rfl
        · simp only [OwnSpec.okAll, OwnSpec.ok1, OwnSpec.dest, OwnSpec.dsP] at hok
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hok; simp at hok
      subst k1
      have hf := OwnSpec.finP_fin hy
      simp only [OwnSpec.fin, OwnSpec.dsP] at hf
      split at hf
      · obtain ⟨F2, h2, hf⟩ := Option.bind_eq_some_iff.1 hf
        split at hf
        · cases hf
          simp only [OwnSpec.finC] at h2
          rw [ite_eq_left (by simp [OwnSpec.own, OwnSpec.dest]; omega)] at h2
          obtain ⟨F3, h3, h4⟩ := Option.bind_eq_some_iff.1 h2; cases h4
          rw [show (1 + 4 * (j + 1)) / 4 - 1 = j by omega] at h3
          exact ⟨rfl, rfl, h3⟩
        · cases hf
      · cases hf
    · cases hx
  · cases hz

/-- a block that no live list slot leads to can be given back -/
theorem EnvI.rel {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hE : EnvI σ Kk F Γ env ew) {a : UInt64}
    (hn : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ a) :
    EnvI (rel σ a.toNat) Kk F Γ env ew where
  len := hE.len
  ty := hE.ty
  val s ks hr := by
    obtain ⟨y, hy, vr, wd⟩ := hE.val s ks hr
    refine ⟨y, hy, ?_, wd⟩
    cases y with
    | w x => exact vr
    | b l =>
      have k0 : Kk.getD s 0 ≠ 0 := fun k0 => by obtain ⟨z, hz⟩ := wd k0; cases hz
      have live : OwnSpec.dead F s = false := by rcases hr with h | h; exact absurd h k0; exact h
      show NanoMain.rel σ a.toNat (ew s).toNat = some l
      unfold NanoMain.rel; rw [ite_eq_right fun q => hn s l ks k0 live hy (UInt64.toNat_inj.1 q)]; exact vr
  dist := hE.dist

/-- **`free`, bridge**: the block of a live owned slot goes back, the slot is dead, all other slots keep their lists -/
theorem free_ok {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {Γ : List (Option Kd)} {j : Nat} {F F' : List Bool} {es : List Nat} {env : List W}
    {ew : Env} {σ : AH} {sp : Nat} {H : Hp} (hj : Γ[j]? = some (some .b)) (hc : OwnSpec.chk oc (.prim 10 [.loc j 1]) F = some (F', es))
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) :
    (∃ H', freeS K.hb j ew sp H = some ([0], H')) ∧ ∀ vs H', freeS K.hb j ew sp H = some (vs, H') →
    ∃ σ' v, evF cx (.prim 10 [.loc j 1]) env = .ok (.inl v) ∧ AHeap K.hb K.κ H' σ' ∧ ResI σ' oc.K F' Γ env ew es v vs ∧
      EnvI σ' oc.K F' Γ env ew ∧ Ch σ σ' Γ F F' env ew ∧ Mono F F' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      Src σ Γ F F' env ew es v vs ∧ (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x) := by
  obtain ⟨rfl, k1, hcs⟩ := free_chk hK2 hc
  obtain ⟨live, dd, m, -⟩ := consume_spec hcs
  have kj : Kn Γ j := ⟨_, hj⟩
  obtain ⟨y, hy, vr, -⟩ := hE.val j kj (.inr live)
  obtain ⟨l, rfl⟩ : ∃ l, y = .b l := by
    obtain ⟨-, h2⟩ := known_ok (s := j) (w := 1) (ks := [.b]) hE.ty (known_one hj)
    have hlt := (List.getElem?_eq_some_iff.1 hy).1
    rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hy).2] at h2
    cases y with
    | w _ => simp [kOf, W.k] at h2
    | b l => exact ⟨l, rfl⟩
  have vr : σ (ew j).toNat = some l := vr
  obtain ⟨H1, hg, hA1⟩ := hA.give (b := ew j) (by rw [vr]; rfl)
  have hf : freeS K.hb j ew sp H = some ([0], H1) := by
    simp only [freeS, bufInfo_at (hA.buf vr), Option.bind_some, hg, Option.map_some]
  refine ⟨⟨H1, hf⟩, fun vs H' hs => ?_⟩
  rw [hf] at hs; cases hs
  obtain ⟨t8, tb⟩ := hA1.top
  refine ⟨_, [.w 0], evF_free (List.getElem?_eq_some_iff.1 hy).1, hA1, ?_, (hE.mono m).rel fun s ls ks k0 lv es he => ?_, fun a ha hn => ?_, m, t8, tb, by simp [Src], by simp⟩
  · simp [ResI, VR]
  · have sj : s ≠ j := fun q => by subst q; rw [dd] at lv; cases lv
    exact hE.dist j s l ls (Ne.symm sj) kj ks k1 k0 live (live_of_mono m lv) hy es he.symm
  · have := hn j l kj ⟨live, dd⟩ hy
    unfold rel; rw [ite_eq_right (Ne.symm this)]

/-- the value-mode claim for the right side of a `let` of `w` words -/
def HdOK (ck : List Bool → Option (List Bool × List Nat)) (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (w : Nat) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ sp H vs H', TyGH D G True Γ e ks → ks.length = w → ck F = some (F', es) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    letV K.hb (frV w e) (sv K e) ew sp H = some (vs, H') →
    ∃ σ' v, evF cx e env = .ok (.inl v) ∧ AHeap K.hb K.κ H' σ' ∧ ResI σ' oc.K F' Γ env ew es v vs ∧
      EnvI σ' oc.K F' Γ env ew ∧ Ch σ σ' Γ F F' env ew ∧ Mono F F' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      Src σ Γ F F' env ew es v vs ∧ (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x)
theorem hd_ok {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {w : Nat} {v : ParSpec.Nd} (h : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (ds : List Nat) :
    HdOK (OwnSpec.chkV oc ds v) cx K oc D G w v := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hw hc hE hA h8 hhb hr hs
  cases hT with
  | val hT => rw [hT.frV w] at hs; exact h ds hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  | free hj hb => cases hb trivial; subst hw; exact (free_ok (sp := sp) hK2 hj hc hE hA).2 vs H' hs

theorem node_let (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (s w : Nat)
    (v b : ParSpec.Nd) (ihv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (ihb : NodeOK cx K oc D G b) :
    NodeOK cx K oc D G (ParSpec.Nd.letE s w v b) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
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
      simp only [sv, letS, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨r, H1⟩, hsv, hsb⟩ := hs
      obtain ⟨σ1, x, evv, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh1⟩ :=
        hd_ok ihv _ hC hK2 Γ tv F _ _ env ew σ sp H r H1 hv htv hcv hE hA h8 hhb hr hsv
      obtain ⟨m2, hR2, r2, ro, hrv⟩ := trR_spec hK2 _ x r _ _ _ hR1 hE1 hsh1 ((chkV_keep hK2 hW hv _ _ _ hcv).imp_left hr.keep) htr
      obtain ⟨-, hS2⟩ := tr_src _ _ _ _ _ _ hR1 hM1 hS1 htr
      obtain ⟨-, kv, -⟩ := evFH_ok hC hv env hE.ty
      have hk := kv x evv
      have hxl : x.length = w := by rw [← kOf_length, hk, htv]
      have hel := hE.len
      have hss : setSlots env s x = .ok (env.take s ++ x ++ env.drop (s + x.length)) := by
        simp only [setSlots]; rw [ite_eq_left (by omega)]
      obtain ⟨env1, e1, he1⟩ := setSlots_ok (vs := x) (s := s) hE.ty (by omega)
      rw [hss] at e1; cases e1
      rw [hk] at he1
      have hEb := let_envI (r := r) (hE1.mono m2) hR2 hv12 r2 ro hrv hxl hsK htv hsl he1
      obtain ⟨σ2, y, evb, hA2, hR3, hE3, hCh3, hM3, h83, hb3, hS3, -⟩ :=
        ihb hC hK2 _ ks _ _ _ _ _ σ1 sp H1 vs H' hb hcb hEb hA1 h81 hb1 hrv hsb
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ y vs _ _ _ hR3 hE3 htr2
      obtain ⟨-, hS4⟩ := tr_src _ _ _ _ _ _ hR3 hM3 hS3 htr2
      have P := let_outer (r := r) (ew := ew) hxl htv hsl hel hfr
      have mF1 : Mono F v1.1 := hM1.trans m2
      have mG : Mono v1.1 F' := hM3.trans m4
      have S1 := let_src1 (σ := σ) hR2 hS2 hv12 r2 (body_r2 hK2 hW hb hrv hcb htr2) hxl hsK htv hsl hel mF1 mG
      have hCh1' := hCh1.weak m2
      have hev : evF cx (ParSpec.Nd.letE s w v b) env = .ok (.inl y) := by
        simp only [evF, evv, val, bind, Except.bind]; rw [ite_eq_left hxl]; simp only [hss]; exact evb
      refine ⟨σ2, y, hev, hA2, resI_restrict P hR4 (fun e he => by have := r4 e he; omega),
        envI_restrict P (hE3.mono m4) hel hE.ty, ?_, mF1.trans mG, h83, hb3, ?_, fun z hz => .inl (r4 z hz)⟩
      · intro a ha hn
        have e1 : σ1 a = σ a := hCh1' a ha fun t l kt ct et => hn t l kt ⟨ct.1, mG t ct.2⟩ et
        rw [← e1]
        refine hCh3 a (by rw [e1]; exact ha) fun t l kt ct et hq => ?_
        obtain ⟨j, l', kj, cj, ej, wj⟩ := S1 t l kt et (by rw [hq]; exact ha) ⟨ct.1, m4 t ct.2⟩
        exact hn j l' kj cj ej (by rw [wj]; exact hq)
      · refine Src.imp (fun u hu H => ?_) hS4
        by_cases hx : ∃ j l', Kn Γ j ∧ Cons F v1.1 j ∧ env[j]? = some (.b l') ∧ (ew j).toNat = u.toNat
        · obtain ⟨j, l', a, c, d, e⟩ := hx; exact ⟨j, l', a, ⟨c.1, mG j c.2⟩, d, UInt64.toNat_inj.1 e⟩
        · have e2 := hCh1' _ hu fun t l' kt ct et hq => hx ⟨t, l', kt, ct, et, hq⟩
          obtain ⟨j, l', kj, cj, ej, wj⟩ := H (by rw [e2]; exact hu)
          obtain ⟨j', l'', a, c, d, e⟩ := S1 j l' kj ej (by rw [wj]; exact hu) cj
          exact ⟨j', l'', a, c, d, by rw [e, wj]⟩
    · cases hc

/- [MainBridge8] the SemF ⇐ sv bridge — argument lists (`lstA` / `svL` / `evFL`). -/
/-- results survive a later step: their blocks are not consumed slots' blocks -/
theorem ResI.ch {σ1 σ2 : AH} {Kk : List Nat} {F1 F2 : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hCh : Ch σ1 σ2 Γ F1 F2 env ew) (hE : EnvI σ1 Kk F1 Γ env ew) (m : Mono F1 F2) :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x) →
    ResI σ1 Kk F1 Γ env ew es v vs → ResI σ2 Kk F2 Γ env ew es v vs
  | [], [], [], _, _ => trivial
  | e :: es, x :: v, u :: vs, hsh, ⟨c1, c2, c3, c4, cR⟩ => by
    refine ⟨fun h4 => ?_, c2, fun h1 l hl => ⟨fun s ls k1 k2 d hs => (c3 h1 l hl).1 s ls k1 k2 (live_of_mono m d) hs,
      (c3 h1 l hl).2⟩, c4, ResI.ch hCh hE m (fun z hz => hsh z (by simp [hz])) cR⟩
    have v1 := c1 h4
    cases x with
    | w y => exact v1
    | b l =>
      have e1 : e = 1 := by
        rcases hsh e (by simp) with h | h
        · rcases Nat.lt_or_ge e 1 with h0 | h0
          · obtain ⟨y, hy⟩ := c2 (by omega); cases hy
          · omega
        · omega
      have hn := (c3 e1 l rfl).1
      show σ2 u.toNat = some l
      rw [hCh u.toNat (by simp only [VR] at v1; rw [v1]; rfl) fun s ls ks cs es hq => ?_]
      · exact v1
      · have k0 : Kk.getD s 0 ≠ 0 := by
          intro k0
          obtain ⟨y, hy, -, wd⟩ := hE.val s ks (.inl k0)
          rw [es] at hy; cases hy; obtain ⟨_, h⟩ := wd k0; cases h
        exact hn s ls ks k0 cs.1 es (UInt64.toNat_inj.1 hq)
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [ResI] at h

theorem ownFree_append : ∀ {es0 : List Nat} {v0 : List W} {u0 : List UInt64} {es1 : List Nat} {v1 : List W}
    {u1 : List UInt64} {u : UInt64}, es0.length = v0.length → v0.length = u0.length →
    OwnFree es0 v0 u0 u → OwnFree es1 v1 u1 u → OwnFree (es0 ++ es1) (v0 ++ v1) (u0 ++ u1) u
  | [], [], [], _, _, _, _, _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, _, _, _, _, l1, l2, ⟨h, t⟩, h1 => ⟨h, ownFree_append (by simpa using l1) (by simpa using l2) t h1⟩
  | [], _ :: _, _, _, _, _, _, l1, _, _, _ | _ :: _, [], _, _, _, _, _, l1, _, _, _ => by simp at l1
  | [], [], _ :: _, _, _, _, _, _, l2, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, l2, _, _ => by simp at l2

theorem resI_append {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env} :
    ∀ {es0 : List Nat} {v0 : List W} {u0 : List UInt64} {es1 : List Nat} {v1 : List W} {u1 : List UInt64},
    ResI σ Kk F Γ env ew es0 v0 u0 → ResI σ Kk F Γ env ew es1 v1 u1 →
    (∀ (i : Nat) (l : List UInt64) (u : UInt64), es0[i]? = some 1 → v0[i]? = some (W.b l) → u0[i]? = some u → OwnFree es1 v1 u1 u) →
    ResI σ Kk F Γ env ew (es0 ++ es1) (v0 ++ v1) (u0 ++ u1)
  | [], [], [], _, _, _, _, h1, _ => h1
  | e :: es0, x :: v0, u :: u0, _, _, _, ⟨c1, c2, c3, c4, cR⟩, h1, hx => by
    have ln := cR.len
    refine ⟨c1, c2, fun e1 l hl => ⟨(c3 e1 l hl).1, ownFree_append ln.1 ln.2 (c3 e1 l hl).2 (hx 0 l u (by simp [e1])
      (by simp [hl]) rfl)⟩, c4, resI_append cR h1 fun i l u' a b c => hx (i + 1) l u' a b c⟩
  | [], _ :: _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [ResI] at h

theorem src_append {σ : AH} {Γ : List (Option Kd)} {F F' : List Bool} {env : List W} {ew : Env} :
    ∀ {es0 : List Nat} {v0 : List W} {u0 : List UInt64} {es1 : List Nat} {v1 : List W} {u1 : List UInt64},
    es0.length = v0.length → v0.length = u0.length →
    Src σ Γ F F' env ew es0 v0 u0 → Src σ Γ F F' env ew es1 v1 u1 → Src σ Γ F F' env ew (es0 ++ es1) (v0 ++ v1) (u0 ++ u1)
  | [], [], [], _, _, _, _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, _, _, _, l1, l2, ⟨h, t⟩, h1 => ⟨h, src_append (by simpa using l1) (by simpa using l2) t h1⟩
  | [], _ :: _, _, _, _, _, l1, _, _, _ | _ :: _, [], _, _, _, _, l1, _, _, _ => by simp at l1
  | [], [], _ :: _, _, _, _, _, l2, _, _ | _ :: _, _ :: _, [], _, _, _, _, l2, _, _ => by simp at l2

/-- a later owned result is not an earlier owned block: fresh, or a consumed slot's block -/
theorem ownFree_of_src {σ : AH} {Kk : List Nat} {F F' : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hE : EnvI σ Kk F Γ env ew) {u : UInt64} {l0 : List UInt64} (hu : σ u.toNat = some l0)
    (hn : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ u) :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, Src σ Γ F F' env ew es v vs → OwnFree es v vs u
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [OwnFree]
  | _ :: _, _ :: _, u' :: _, ⟨h, t⟩ => ⟨fun e1 l hl q => by
      subst q
      obtain ⟨j, l', kj, cj, ej, wj⟩ := h e1 l hl (by rw [hu]; rfl)
      have k0 : Kk.getD j 0 ≠ 0 := by
        intro k0
        obtain ⟨y, hy, -, wd⟩ := hE.val j kj (.inl k0)
        rw [ej] at hy; cases hy; obtain ⟨_, h⟩ := wd k0; cases h
      exact hn j l' kj k0 cj.1 ej wj, ownFree_of_src hE hu hn t⟩

theorem okAll_idx {ds : Option (List Nat)} {F : List Bool} : ∀ {o : Nat} {es : List Nat}, OwnSpec.okAll ds F o es = true →
    ∀ i e, es[i]? = some e → OwnSpec.ok1 F e (OwnSpec.dest ds (o + i)) = true
  | _, [], _, i, e, h => by simp at h
  | o, x :: r, h, 0, e, he => by
    simp only [OwnSpec.okAll, Bool.and_eq_true] at h; simp at he; subst he; simpa using h.1.1
  | o, x :: r, h, i + 1, e, he => by
    simp only [OwnSpec.okAll, Bool.and_eq_true] at h; simp at he
    have := okAll_idx h.2 i e he; rwa [show o + 1 + i = o + (i + 1) by omega] at this

/-- argument lists: the list analogue of `NodeOK`, with the destination checks each entry passed -/
def ClaimOK (K : SC) (oc : OwnSpec.Cx) (T : List (Option Kd) → List Kd → Prop) (cs : List ParSpec.Nd)
    (E : List W → Except Stop (List W)) (S : SemW) : Prop :=
    ∀ {Γ ks ds F F1 es0 esA env ew σ sp H vs H'}, T Γ ks → OwnSpec.lstA oc cs ds F es0 = some (F1, esA) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    S ew sp H = some (vs, H') →
    ∃ σ' v esN, esA = es0 ++ esN ∧ E env = .ok v ∧ AHeap K.hb K.κ H' σ' ∧ ResI σ' oc.K F1 Γ env ew esN v vs ∧
      EnvI σ' oc.K F1 Γ env ew ∧ Ch σ σ' Γ F F1 env ew ∧ Mono F F1 ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      Src σ Γ F F1 env ew esN v vs ∧ (∀ x ∈ esN, x ≤ 1 ∨ 4 ≤ x) ∧
      ∀ i e, esN[i]? = some e → ∃ G, OwnSpec.ok1 G e (OwnSpec.dest ds (es0.length + i)) = true
def LstOK (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (cs : List ParSpec.Nd) : Prop :=
  ClaimOK K oc (fun Γ ks => TyGL D G True Γ cs ks) cs (evFL cx cs) (svL K cs)
/-- one item of a list -/
def ItemOK (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (n : ParSpec.Nd) : Prop :=
  ClaimOK K oc (fun Γ ks => TyG D G True Γ none n ks) [n] (fun env => val (evF cx n env)) (sv K n)

/-- **argument lists** -/
theorem lst_ok2 (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    (hW : RsX cx K oc D) : (∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n) → LstOK cx K oc D G cs) ∧
    ∀ n, (∀ m ∈ flat oc.ids [n], NodeOK cx K oc D G m) → ItemOK cx K oc D G n := by
  refine flat_ind ?_ ?_ ?_ ?_ ?_
  · intro Γ ks ds F F1 es0 esA env ew σ sp H vs H' _ hl hE hA h8 hb _ hs
    simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
    simp only [svL, nilS, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact ⟨σ, [], [], by simp, rfl, hA, trivial, hE, Ch.refl _ _ _ _ _, Mono.refl _, h8, hb, trivial, by simp, by simp⟩
  · intro n r _ hn ih Γ ks ds F F1 es0 esA env ew σ sp H vs H' hT hl hE hA h8 hb hr hs
    cases hT with
    | cons tn tr _ =>
      rw [OwnSpec.lstA_split] at hl
      obtain ⟨x, hcn, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [svL, pairS, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨u1, H1⟩, hs1, ⟨u2, H2⟩, hs2, he⟩ := hs
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨σ1, v1, es1, hes1, evn, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh1, hok⟩ :=
        hn tn hcn hE hA h8 hb hr hs1
      obtain ⟨σ2, v2, esR, hesA, evr, hA2, hR2, hE2, hCh2, hM2, h82, hb2, hS2, hsh2, hok2⟩ :=
        ih tr hl hE1 hA1 h81 hb1 (hr.keep (item_keep hK2 hW tn hcn).1) hs2
      have ln1 := hR1.len
      refine ⟨σ2, v1 ++ v2, es1 ++ esR, by rw [hesA, hes1, List.append_assoc], ?_, hA2, ?_, hE2,
        Ch.trans hCh1 hCh2 hM1 hM2, hM1.trans hM2, h82, hb2, ?_, ?_, ?_⟩
      · simp [evFL, evn, evr, bind, Except.bind, pure, Except.pure]
      · refine resI_append (ResI.ch hCh2 hE1 hM2 hsh1 hR1) hR2 fun i l u a b c => ?_
        obtain ⟨c1, -, c3⟩ := resI_idx i hR1 a b c
        exact ownFree_of_src hE1 (c1 (by omega)) (c3 rfl l rfl) hS2
      · exact src_append ln1.1 ln1.2 (Src.mono hM2 hS1) (Src.pre hCh1 hM1 hM2 hS2)
      · intro z hz; rcases List.mem_append.1 hz with hz | hz; exact hsh1 z hz; exact hsh2 z hz
      · intro i e he
        rcases Nat.lt_or_ge i es1.length with hi | hi
        · rw [List.getElem?_append_left hi] at he; exact hok i e he
        · rw [List.getElem?_append_right hi] at he
          obtain ⟨G, hG⟩ := hok2 _ e he
          refine ⟨G, ?_⟩; rwa [hes1, List.length_append, Nat.add_assoc, Nat.add_sub_cancel' hi] at hG
  · intro cs ih Γ ks ds F F1 es0 esA env ew σ sp H vs H' hT hl hE hA h8 hb hr hs
    cases hT with
    | pair tl =>
      rw [sv] at hs
      rw [OwnSpec.lstA_pair] at hl
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨σ1, v, esN, h1, evl, h2⟩ := ih tl hx hE hA h8 hb hr hs
      exact ⟨σ1, v, esN, h1, by simp [evF, evl, val, bind, Except.bind, pure, Except.pure], h2⟩
  · intro i as hi _ ih Γ ks ds F F1 es0 esA env ew σ sp H vs H' hT hl hE hA h8 hb hr hs
    cases hT with
    | call tl hd hgi =>
      obtain ⟨⟨f, hf, hfa⟩, hrun⟩ := hW.id _ _ _ (by simp only [OwnSpec.idc, Bool.and_eq_true] at hi; exact hi.2) hd
      rw [sv] at hs
      simp only [callS, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨ua, H1⟩, hs, hg⟩ := hs
      rw [OwnSpec.lstA_id _ hi] at hl
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨σ1, v, esN, h1, evl, hA1, hR1, h2⟩ := ih tl hx hE hA h8 hb hr hs
      have hk := (evFL_ok hC tl env hE.ty).2 v evl
      have he := (hrun ua (by rw [← hR1.len.2, ← hk, kOf_length])).1 _ _ _ hg
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨σ1, v, esN, h1, by simp [evF, evl, hf, hfa v hk, val, bind, Except.bind, pure, Except.pure], hA1, hR1, h2⟩
  · intro n hp hi hN Γ ks ds F F1 es0 esA env ew σ sp H vs H' tn hl hE hA h8 hb hr hs
    rw [OwnSpec.lstA_cons _ hp hi] at hl
    obtain ⟨x, hcn, hl⟩ := Option.bind_eq_some_iff.1 hl
    split at hl
    · rename_i hok
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨σ1, v1, evn, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh1⟩ :=
        hN hC hK2 Γ _ F _ _ env ew σ sp H vs H' tn hcn hE hA h8 hb hr hs
      exact ⟨σ1, v1, x.2, rfl, by simp only [evn]; rfl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh1,
        fun i e he => ⟨_, okAll_idx hok i e he⟩⟩
    · cases hl

theorem lst_ok (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    (hW : RsX cx K oc D) : ∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n) → LstOK cx K oc D G cs := (lst_ok2 cx K oc D hC hK2 hW).1

/-! ## PAIR: `fin none` is the transfer `tr` -/

theorem ok1_one {G : List Bool} {e : Nat} (h : OwnSpec.ok1 G e 1 = true) : (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≤ 1) := by
  unfold OwnSpec.ok1 at h
  split at h
  · simp at h; omega
  · split at h
    · omega
    · split at h
      · omega
      · split at h <;> simp at h

theorem finB_none (F : List Bool) : ∀ (o : Nat) (es : List Nat), OwnSpec.finB none F o es = true
  | _, [] => rfl
  | o, e :: r => by simp [OwnSpec.finB, OwnSpec.dest, finB_none F (o + 1) r]

theorem tr_finC : ∀ (es : List Nat) (F : List Bool) (o : Nat), (∀ e ∈ es, (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≤ 1)) →
    OwnSpec.tr F es = (OwnSpec.finC none F o es).map fun F2 => (F2, OwnSpec.strip es)
  | [], F, o, _ => rfl
  | e :: r, F, o, h => by
    have ih : ∀ F, OwnSpec.trK 0 F r = _ := fun F => tr_finC r F (o + 1) fun z hz => h z (by simp [hz])
    have he := h e (by simp)
    simp only [OwnSpec.tr, OwnSpec.trK, OwnSpec.finC, OwnSpec.strip, List.map_cons, OwnSpec.own, OwnSpec.dest]
    by_cases h4 : e < 4
    · rw [ite_eq_left h4, ite_eq_left (.inl (he.1 h4)), ih]
      simp only [show (4 ≤ e) = False by simp; omega, decide_false, Bool.false_and, Option.map_map]
      rw [ite_eq_left h4]; rfl
    · rw [ite_eq_right h4]
      by_cases h0 : e % 4 = 0
      · rw [ite_eq_left h0, ih]
        simp only [h0, Option.map_map, show ((0 : Nat) == 1) = false from rfl, Bool.and_false]
        rw [ite_eq_right h4]; rfl
      · have h1 : e % 4 = 1 := by have := he.2 (by omega); omega
        rw [ite_eq_right h0, ite_eq_left h1]
        simp only [h1, show 4 ≤ e by omega, decide_true, Bool.true_and, beq_self_eq_true, ite_true]
        cases hc : OwnSpec.consume1 F (e / 4 - 1) with
        | none => rfl
        | some F1 => simp only [Option.bind_some, ih, Option.map_map]; rw [ite_eq_right h4]; rfl

theorem fin_none_tr {F F2 : List Bool} {es es2 : List Nat} (h : ∀ e ∈ es, (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≤ 1))
    (hf : OwnSpec.fin none F es = some (F2, es2)) : OwnSpec.tr F es = some (F2, es2) := by
  simp only [OwnSpec.fin, ite_true, Option.bind_eq_some_iff, finB_none] at hf
  obtain ⟨F3, h3, he⟩ := hf
  simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  rw [tr_finC es F 0 h, h3]; rfl

theorem node_pair (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (cs : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n) : NodeOK cx K oc D G (ParSpec.Nd.pair cs) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | pair tl =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at hc
    obtain ⟨x, hl, hf⟩ := hc
    simp only [sv] at hs
    obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
      lst_ok cx K oc D hC hK2 hW cs hN tl hl hE hA h8 hhb hr hs
    simp only [List.nil_append] at hesA
    have hsh : ∀ e ∈ x.2, (e < 4 → e ≤ 1) ∧ (4 ≤ e → e % 4 ≤ 1) := by
      intro e he
      obtain ⟨i, hi⟩ := List.getElem?_of_mem he
      rw [hesA] at hi
      obtain ⟨G, hG⟩ := hok i e hi
      exact ok1_one (by simpa [OwnSpec.dest] using hG)
    have ht := fin_none_tr hsh hf
    rw [hesA] at ht
    obtain ⟨m2, hR2, r2, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR1 hE1 ht
    obtain ⟨-, hS2⟩ := tr_src _ _ _ _ _ _ hR1 hM1 hS1 ht
    have hev : evF cx (ParSpec.Nd.pair cs) env = .ok (.inl v) := by
      simp [evF, evl, bind, Except.bind, pure, Except.pure]
    exact ⟨σ1, v, hev, hA1, hR2, hE1.mono m2, hCh1.weak m2, hM1.trans m2, h81, hb1, hS2, fun z hz => .inl (r2 z hz)⟩

/-- the value of a `let`: as a node, or, for a pair, field by field (its read-only fields stay tagged) -/
theorem letv_ok {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} (hW : RsX cx K oc D) {v : ParSpec.Nd} (h1 : NodeOK cx K oc D G v)
    (h2 : ∀ cs, v = .pair cs → ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n) (ds : List Nat) :
    CkOK (OwnSpec.chkV oc ds v) cx K oc D G v := by
  cases v with
  | pair cs =>
    intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
    cases hT with
    | pair tl =>
      simp only [sv] at hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh, -⟩ :=
        lst_ok cx K oc D hC hK2 hW cs (h2 cs rfl) tl hc hE hA h8 hhb hr hs
      simp only [List.nil_append] at hesA; subst hesA
      exact ⟨σ1, v, by simp [evF, evl, bind, Except.bind, pure, Except.pure], hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh⟩
  | _ => exact h1

/- [MainBridge9] the SemF ⇐ sv bridge — prims (RD, ISIZE/LEN, BNEW, BSIZE, BGET, PUT/BPUSH, BSET). -/
/-! ## the end of an argument list (`fin`) -/

theorem finC_mono {ds : Option (List Nat)} : ∀ (F F2 : List Bool) (o : Nat) (es : List Nat),
    OwnSpec.finC ds F o es = some F2 → Mono F F2
  | F, F2, _, [], h => by simp only [OwnSpec.finC, Option.some.injEq] at h; subst h; exact Mono.refl _
  | F, F2, o, e :: es, h => by
    simp only [OwnSpec.finC] at h
    split at h
    · obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      exact (consume_spec h1).2.2.1.trans (finC_mono _ _ _ _ h)
    · exact finC_mono _ _ _ _ h

theorem finC_none1 {ds : Option (List Nat)} : ∀ (F F2 : List Bool) (o : Nat) (es : List Nat),
    (∀ i, i < es.length → OwnSpec.dest ds (o + i) ≠ 1) → OwnSpec.finC ds F o es = some F2 → F2 = F
  | F, F2, _, [], _, h => by simp only [OwnSpec.finC, Option.some.injEq] at h; exact h.symm
  | F, F2, o, e :: es, hd, h => by
    simp only [OwnSpec.finC] at h
    rw [ite_eq_right (by have := hd 0 (by simp); simp_all)] at h
    exact finC_none1 _ _ _ _ (fun i hi => by have := hd (i + 1) (by simp; omega); rwa [Nat.add_assoc, Nat.add_comm 1]) h

theorem finC_own1 {ds : Option (List Nat)} : ∀ (F F2 : List Bool) (o : Nat) (es : List Nat),
    OwnSpec.finC ds F o es = some F2 → ∀ i e, es[i]? = some e → OwnSpec.own e = true → OwnSpec.dest ds (o + i) = 1 →
    OwnSpec.dead F (e / 4 - 1) = false ∧ OwnSpec.dead F2 (e / 4 - 1) = true
  | F, F2, _, [], _, i, e, he, _, _ => by simp at he
  | F, F2, o, x :: es, h, 0, e, he, ho, hd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
    simp only [Nat.add_zero] at hd
    simp only [OwnSpec.finC] at h
    rw [ite_eq_left (by simp [ho, hd])] at h
    obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c0, c1, -, -⟩ := consume_spec h1
    exact ⟨c0, finC_mono _ _ _ _ h _ c1⟩
  | F, F2, o, x :: es, h, i + 1, e, he, ho, hd => by
    simp only [List.getElem?_cons_succ] at he
    rw [show o + (i + 1) = o + 1 + i by omega] at hd
    simp only [OwnSpec.finC] at h
    split at h
    · obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a, b⟩ := finC_own1 _ _ _ _ h i e he ho hd
      exact ⟨live_of_mono (consume_spec h1).2.2.1 a, b⟩
    · exact finC_own1 _ _ _ _ h i e he ho hd

theorem finB_own2 {ds : Option (List Nat)} {F : List Bool} : ∀ (o : Nat) (es : List Nat), OwnSpec.finB ds F o es = true →
    ∀ i e, es[i]? = some e → OwnSpec.own e = true → OwnSpec.dest ds (o + i) = 2 → OwnSpec.dead F (e / 4 - 1) = false
  | _, [], _, i, e, he, _, _ => by simp at he
  | o, x :: es, h, 0, e, he, ho, hd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
    simp only [Nat.add_zero] at hd
    simp only [OwnSpec.finB, Bool.and_eq_true] at h
    simpa [ho, hd] using h.1
  | o, x :: es, h, i + 1, e, he, ho, hd => by
    simp only [List.getElem?_cons_succ] at he
    simp only [OwnSpec.finB, Bool.and_eq_true] at h
    exact finB_own2 (o + 1) es h.2 i e he ho (by rwa [show o + (i + 1) = o + 1 + i by omega] at hd)

theorem fin_some {l : List Nat} {F F2 : List Bool} {es es2 : List Nat} (h : OwnSpec.fin (some l) F es = some (F2, es2)) :
    es.length = l.length ∧ OwnSpec.finC (some l) F 0 es = some F2 ∧ OwnSpec.finB (some l) F2 0 es = true := by
  simp only [OwnSpec.fin] at h
  split at h
  · rename_i hl
    obtain ⟨F3, h3, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hl, h3, by assumption⟩
    · simp at h
  · simp at h

/-! ## arguments -/

theorem resI_tag {σ Kk F Γ env ew} : ∀ {es : List Nat} {v : List W} {vs : List UInt64} (i : Nat),
    ResI σ Kk F Γ env ew es v vs → ∀ {e x u}, es[i]? = some e → v[i]? = some x → vs[i]? = some u → 4 ≤ e →
    u = ew (e / 4 - 1) ∧ env[e / 4 - 1]? = some x ∧ e % 4 = Kk.getD (e / 4 - 1) 0 ∧ Kn Γ (e / 4 - 1)
  | _ :: _, _ :: _, _ :: _, 0, h, _, _, _, he, hx, hu, h4 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he hx hu; subst he hx hu; exact h.2.2.2.1 h4
  | _ :: _, _ :: _, _ :: _, i + 1, h, _, _, _, he, hx, hu, h4 => by
    simp only [List.getElem?_cons_succ] at he hx hu; exact resI_tag i h.2.2.2.2 he hx hu h4
  | [], _, _, _, _, _, _, _, he, _, _, _ => by simp at he
  | _ :: _, [], _, _, _, _, _, _, _, hx, _, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hu, _ => by simp at hu

/-- a buffer argument at a transfer or borrow destination is its block in `σ` -/
theorem arg_buf {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {es : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew es v vs) (hE : EnvI σ Kk F Γ env ew)
    (hr : R2 Kk F) {i e : Nat} {l : List UInt64} {a : UInt64} {G : List Bool} {d : Nat} (he : es[i]? = some e)
    (hv : v[i]? = some (.b l)) (hu : vs[i]? = some a) (hok : OwnSpec.ok1 G e d = true)
    (hlive : OwnSpec.own e = true → OwnSpec.dead F (e / 4 - 1) = false) : σ a.toNat = some l := by
  rcases Nat.lt_or_ge e 4 with h4 | h4
  · exact (resI_idx i hR he hv hu).1 h4
  · obtain ⟨ua, ex, ek, kn⟩ := resI_tag i hR he hv hu h4
    have rd : Rd Kk F (e / 4 - 1) := by
      unfold OwnSpec.ok1 at hok
      rw [ite_eq_right (by omega)] at hok
      by_cases h0 : e % 4 = 0
      · exact .inl (by omega)
      · rw [ite_eq_right h0] at hok
        by_cases h1 : e % 4 = 1
        · exact .inr (hlive (by simp [OwnSpec.own, h1]; omega))
        · rw [ite_eq_right h1] at hok
          by_cases h2 : e % 4 = 2
          · exact .inr (hr _ (by omega))
          · rw [ite_eq_right h2] at hok; cases hok
    obtain ⟨y, hy, vr, wd⟩ := hE.val _ kn rd
    rw [ex] at hy; cases hy
    rw [ua]; exact vr

/-- an argument at a word destination is that word -/
theorem arg_word {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {es : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew es v vs) (hE : EnvI σ Kk F Γ env ew)
    {i e : Nat} {x : W} {u : UInt64} {G : List Bool} (he : es[i]? = some e) (hv : v[i]? = some x) (hu : vs[i]? = some u)
    (hok : OwnSpec.ok1 G e 0 = true) : x = .w u := by
  rcases ok1_word hok with h0 | ⟨h4, h0⟩
  · subst h0
    obtain ⟨c1, c2, -⟩ := resI_idx i hR he hv hu
    obtain ⟨y, rfl⟩ := c2 rfl
    have := c1 (by omega); simp only [VR] at this; rw [this]
  · obtain ⟨ua, ex, ek, kn⟩ := resI_tag i hR he hv hu h4
    obtain ⟨y, hy, vr, wd⟩ := hE.val _ kn (.inl (by omega))
    rw [ex] at hy; cases hy
    obtain ⟨z, rfl⟩ := wd (by omega)
    simp only [VR] at vr; rw [ua, vr]

/-! ## the owned buffer argument of PUT / BPUSH / BSET -/

/-- the transferred block `a` (argument 0, destination 1): no live buffer slot holds it after `fin`, and if it existed
before the node it is the block of a slot consumed by the node -/
theorem own0 {σ σ1 : AH} {Kk : List Nat} {F x1 F2 : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {ds : List Nat} {es : List Nat} {v : List W} {vs : List UInt64} (hR1 : ResI σ1 Kk x1 Γ env ew es v vs)
    (hE1 : EnvI σ1 Kk x1 Γ env ew) (hS1 : Src σ Γ F x1 env ew es v vs) (hM1 : Mono F x1)
    (hf : OwnSpec.finC (some ds) x1 0 es = some F2) (hd0 : OwnSpec.dest (some ds) 0 = 1)
    {e0 : Nat} {l : List UInt64} {a : UInt64} {G : List Bool} (he0 : es[0]? = some e0) (hv0 : v[0]? = some (.b l))
    (hu0 : vs[0]? = some a) (hok : OwnSpec.ok1 G e0 1 = true) :
    σ1 a.toNat = some l ∧
    (∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F2 s = false → env[s]? = some (.b ls) → ew s ≠ a) ∧
    ((σ a.toNat).isSome → ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ ew j = a) := by
  have mf := finC_mono _ _ _ _ hf
  rcases Nat.lt_or_ge e0 4 with h4 | h4
  · have e1 : e0 = 1 := by
      have := (ok1_one hok).1 h4
      rcases Nat.lt_or_ge e0 1 with h0 | h0
      · obtain ⟨y, hy⟩ := (resI_idx 0 hR1 he0 hv0 hu0).2.1 (by omega); cases hy
      · omega
    subst e1
    obtain ⟨c1, -, c3⟩ := resI_idx 0 hR1 he0 hv0 hu0
    refine ⟨c1 (by omega), fun s ls k1 k2 d hs => c3 rfl l rfl s ls k1 k2 (live_of_mono mf d) hs, fun hs => ?_⟩
    obtain ⟨j, l', a1, b, c, d⟩ := src_idx 0 hS1 he0 hv0 hu0 hs
    exact ⟨j, l', a1, ⟨b.1, mf j b.2⟩, c, d⟩
  · obtain ⟨ua, ex, ek, kn⟩ := resI_tag 0 hR1 he0 hv0 hu0 h4
    have h1 : e0 % 4 = 1 := by
      have := (ok1_one hok).2 h4
      rcases Nat.lt_or_ge (e0 % 4) 1 with h0 | h0
      · obtain ⟨y, hy, -, wd⟩ := hE1.val _ kn (.inl (by omega))
        rw [ex] at hy; cases hy; obtain ⟨z, hz⟩ := wd (by omega); cases hz
      · omega
    have ho : OwnSpec.own e0 = true := by simp [OwnSpec.own, h1]; omega
    obtain ⟨d0, d1⟩ := finC_own1 _ _ _ _ hf 0 e0 he0 ho (by simpa using hd0)
    obtain ⟨y, hy, vr, -⟩ := hE1.val _ kn (.inr d0)
    rw [ex] at hy; cases hy
    refine ⟨by rw [ua]; exact vr, fun s ls k1 k2 d hs => ?_, fun _ => ⟨e0 / 4 - 1, l, kn, ⟨live_of_mono hM1 d0, d1⟩, ex, ua.symm⟩⟩
    have hne : e0 / 4 - 1 ≠ s := fun q => by subst q; rw [d1] at d; cases d
    rw [ua]
    exact fun q => hE1.dist (e0 / 4 - 1) s l ls hne kn k1 (by omega) k2 d0 (live_of_mono mf d) ex hs q.symm

theorem VR.upd_ne {σ : AH} {a : Nat} {l' : Blk} {x : W} {u : UInt64} (h : VR σ x u)
    (hn : ∀ l, x = .b l → u.toNat ≠ a) : VR (upd σ a l') x u := by
  cases x with
  | w y => exact h
  | b l => show (if u.toNat = a then some l' else σ u.toNat) = some (lay64.blk l); rw [ite_eq_right (hn l rfl)]; exact h

/-- the frame after a block update that no readable buffer slot holds -/
theorem EnvI.upd {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hE : EnvI σ Kk F Γ env ew) {a : UInt64} (l' : Blk)
    (hn : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ a) :
    EnvI (upd σ a.toNat l') Kk F Γ env ew where
  len := hE.len
  ty := hE.ty
  val s ks hr := by
    obtain ⟨y, hy, vr, wd⟩ := hE.val s ks hr
    refine ⟨y, hy, VR.upd_ne vr fun l hl q => ?_, wd⟩
    subst hl
    have k0 : Kk.getD s 0 ≠ 0 := fun k0 => by obtain ⟨z, hz⟩ := wd k0; cases hz
    have live : OwnSpec.dead F s = false := by rcases hr with h | h; exact absurd h k0; exact h
    exact hn s l ks k0 live hy (UInt64.toNat_inj.1 q)
  dist := hE.dist

/-- a push may give the list another block: that one was in nobody's use, so no live slot leads to it, and what is known of the old block's origin holds for it too -/
theorem moved {σ σ1 : AH} {Kk : List Nat} {F F1 F2 : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env} (hE1 : EnvI σ1 Kk F1 Γ env ew) (mf : Mono F1 F2) {a a2 : UInt64}
    (hn : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F2 s = false → env[s]? = some (.b ls) → ew s ≠ a)
    (hc : (σ a2.toNat).isSome → (∀ s l, Kn Γ s → Cons F F2 s → env[s]? = some (.b l) → (ew s).toNat ≠ a2.toNat) → σ1 a2.toNat = σ a2.toNat)
    (hs : (σ a.toNat).isSome → ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ ew j = a) (h : a2 = a ∨ σ1 a2.toNat = none) :
    (∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F2 s = false → env[s]? = some (.b ls) → ew s ≠ a2) ∧
    ((σ a2.toNat).isSome → ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ ew j = a2) := by
  rcases h with rfl | h
  · exact ⟨hn, hs⟩
  refine ⟨fun s ls ks k0 d he q => ?_, fun ha => Classical.byContradiction fun hx => ?_⟩
  · obtain ⟨y, hy, vr, -⟩ := (hE1.mono mf).val s ks (.inr d)
    rw [he] at hy; cases hy
    simp only [VR] at vr; rw [q, h] at vr; cases vr
  · have := hc ha fun s l k1 k2 k3 k4 => hx ⟨s, l, k1, k2, k3, UInt64.toNat_inj.1 k4⟩
    rw [← this, h] at ha; cases ha

/-! ## PRIM -/

/-- E's frame constants agree with the `SemF` context -/
structure CtxR (cx : Ctx) (K : SC) : Prop where
  κ : K.κ = cx.κ
  c29 : K.c29 = UInt64.ofNat cx.inp.length
  inp : K.inp = inpW cx.inp
  inl : cx.inp.length < 2 ^ 64
  ini : IniOk K.κ

theorem kOf_w {v : List W} (h : kOf v = [.w]) : ∃ x, v = [.w x] := by
  match v, h with | [.w x], _ => exact ⟨x, rfl⟩
theorem kOf_b {v : List W} (h : kOf v = [.b]) : ∃ l, v = [.b l] := by
  match v, h with | [.b l], _ => exact ⟨l, rfl⟩
theorem kOf_bw {v : List W} (h : kOf v = [.b, .w]) : ∃ l x, v = [.b l, .w x] := by
  match v, h with | [.b l, .w x], _ => exact ⟨l, x, rfl⟩
theorem kOf_bww {v : List W} (h : kOf v = [.b, .w, .w]) : ∃ l x y, v = [.b l, .w x, .w y] := by
  match v, h with | [.b l, .w x, .w y], _ => exact ⟨l, x, y, rfl⟩

theorem len3 {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
theorem len2 {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with | [a, b], _ => exact ⟨a, b, rfl⟩

theorem bufAt_of {hb κ : Nat} {H : Hp} {σ : AH} (hA : AHeap hb κ H σ) {a : UInt64} {l : List UInt64}
    (h : σ a.toNat = some l) : BufAt hb κ H a l := by
  exact hA.buf h

/-- `NodeOK` for a given semantics `S` of the node (`NodeOK` is `NodeOKS … (sv K e)`) -/
def NodeOKS (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) (S : SemW) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ sp H vs H', TyG D G True Γ none e ks → OwnSpec.chk oc e F = some (F', es) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    S ew sp H = some (vs, H') →
    ∃ σ' rv, evF cx e env = .ok (.inl rv) ∧ AHeap K.hb K.κ H' σ' ∧ ResI σ' oc.K F' Γ env ew es rv vs ∧
      EnvI σ' oc.K F' Γ env ew ∧ Ch σ σ' Γ F F' env ew ∧ Mono F F' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      Src σ Γ F F' env ew es rv vs ∧ (∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x)

theorem kOf_ww {v : List W} (h : kOf v = [.w, .w]) : ∃ a b, v = [.w a, .w b] := by
  match v, h with | [.w a, .w b], _ => exact ⟨a, b, rfl⟩

/-- `+ - *` on Nats: their kinds -/
theorem nat_kinds {p : Nat} {ps ks : List Kd} (h10 : 10 < p) (h : primK p ps = some ks) : (p = 11 ∨ p = 12 ∨ p = 13) ∧ ps = [.w, .w] ∧ ks = [.w] := by
  rcases kinds_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd h10 (by decide) | (simp only [primK, Option.some.injEq] at h; exact ⟨by decide, rfl, h.symm⟩)

/-- **the meaning of `+ - *` on Nats is what the code computes** (`natW`): the exact value, or the stop -/
theorem primF_nat (cx : Ctx) {p : Nat} (hp : p = 11 ∨ p = 12 ∨ p = 13) (a b : UInt64) :
    primF cx p [.w a, .w b] = match natW p a b with | some w => .ok [.w w] | none => .error .big := by
  rcases hp with rfl | rfl | rfl <;> simp (config := { decide := true }) only [primF, prim, natW, ite_true, ite_false] <;> (try split) <;> rfl

/-- the two operands of `+ - *` on Nats, from `lst_ok`: words, and the owners stay as they are -/
theorem nat_args {σ : AH} {Kk : List Nat} {F yF : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env} {es : List Nat} {v : List W} {ua : List UInt64}
    {p : Nat} (hp : p = 11 ∨ p = 12 ∨ p = 13) (hR : ResI σ Kk F Γ env ew es v ua) (hE : EnvI σ Kk F Γ env ew) (kv : kOf v = [.w, .w])
    (hok : ∀ i e, es[i]? = some e → ∃ G, OwnSpec.ok1 G e (OwnSpec.dest (some (OwnSpec.dsP p)) (([] : List Nat).length + i)) = true)
    (hfc : OwnSpec.finC (some (OwnSpec.dsP p)) F 0 es = some yF) : ∃ a b, (ua = [a, b]) ∧ (v = [.w a, .w b]) ∧ (yF = F) := by
  have hds : OwnSpec.dsP p = [0, 0] := by rcases hp with rfl | rfl | rfl <;> rfl
  rw [hds] at hok hfc
  have ln := hR.len
  obtain ⟨x, y, rfl⟩ := kOf_ww kv
  obtain ⟨a, b, rfl⟩ := len2 (show ua.length = 2 by simp at ln; omega)
  obtain ⟨e0, e1, rfl⟩ := len2 (show es.length = 2 by simp at ln; omega)
  obtain ⟨G, hG⟩ := hok 0 e0 rfl
  obtain ⟨G1, hG1⟩ := hok 1 e1 rfl
  simp only [OwnSpec.dest, List.length_nil, Nat.zero_add] at hG hG1
  simp at hG hG1
  have hx := W.w.inj (arg_word hR hE (i := 0) rfl rfl rfl hG)
  have hy := W.w.inj (arg_word hR hE (i := 1) rfl rfl rfl hG1)
  subst hx hy
  exact ⟨x, y, rfl, rfl, finC_none1 _ _ _ _ (fun j hi => by
    simp at hi; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [OwnSpec.dest]) hfc⟩

/-- the walk of Gen's prim table for them -/
theorem primS_nat (K : SC) {p : Nat} (h10 : 10 < p) (SA : SemW) : primS K p SA = fin2S SA (fun a b _ H => (natW p a b).map (·, H)) := by
  unfold primS primF2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h10]
theorem primSF_nat (K : SC) {p : Nat} (h10 : 10 < p) (SA : SemWX) : primSF K p SA = fin2F SA (fun a b _ H => ofO .big ((natW p a b).map (·, H))) := by
  unfold primSF primF2F
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h10]

/-- a PRIM's bridge on `primS` -/
theorem node_prim0 (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hX : CtxR cx K) (p : Nat)
    (as : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n) :
    NodeOKS cx K oc D G (ParSpec.Nd.prim p as) (primS K p (svL K as)) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | prim tl hpk hnil =>
    rename_i ps
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, ⟨yF, yE⟩, hf, he⟩ := hc
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, hk⟩ := evFL_ok hC tl env hE.ty
    obtain ⟨-, hfc, hfb⟩ := fin_some (OwnSpec.finP_fin hf)
    by_cases h10 : 10 < p
    · -- `+ - *` on Nats
      obtain ⟨hp3, rfl, rfl⟩ := nat_kinds h10 hpk
      rw [primS_nat K h10] at hs
      unfold fin2S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      obtain ⟨a, b, rfl, rfl, rfl⟩ := nat_args hp3 hR1 hE1 (hk v evl) hok hfc
      cases hw : natW p a b with
      | none => simp [hw] at hrest
      | some w' =>
      simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have rk0 : OwnSpec.rk p = 0 := by rcases hp3 with rfl | rfl | rfl <;> rfl
      refine ⟨σ1, [.w w'], by simp [evF, evl, primF_nat cx hp3, hw, bind, Except.bind, pure, Except.pure],
        hA1, ?_, hE1, hCh1, hM1, h81, hb1, by simp [Src, rk0], by simp [rk0]⟩
      simp [ResI, VR, rk0]
    rcases kinds_cases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left 9
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · -- 1
      have h0 : as = [] := hnil (by decide)
      subst h0
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      simp only [OwnSpec.finC, Option.some.injEq] at hfc; subst hfc
      simp (config := { decide := true }) only [primS, ite_true, ite_false] at hs
      obtain ⟨rfl, rfl⟩ := leafS_some hs
      refine ⟨σ, [.w cx.inp.length.toUInt64], by simp [evF, evFL, primF, prim, bind, Except.bind, pure, Except.pure], hA, ?_, hE,
        Ch.refl _ _ _ _ _, Mono.refl _, h8, hhb, by simp [Src, OwnSpec.rk], by simp [OwnSpec.rk]⟩
      simp [ResI, VR, OwnSpec.rk, hX.c29, Nat.toUInt64_eq]
    · -- 2 RD
      simp (config := { decide := true }) only [primS, ite_true, ite_false] at hs
      unfold fin1S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      obtain ⟨x, rfl⟩ := kOf_w kv
      obtain ⟨u0, rfl⟩ := List.length_eq_one_iff.1 (show ua.length = 1 by simp at ln; omega)
      obtain ⟨e0, rfl⟩ := List.length_eq_one_iff.1 (show x2.length = 1 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      have := arg_word hR1 hE1 (i := 0) rfl rfl rfl (by simpa [OwnSpec.dest, OwnSpec.dsP] using hG)
      cases this
      simp (config := { decide := true }) only [primF1, ite_true, hX.c29, hX.inp, rd_agree _ hX.inl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have := finC_none1 _ _ _ _ (fun i hi => by simp at hi; subst hi; simp [OwnSpec.dest, OwnSpec.dsP]) hfc; subst this
      refine ⟨σ1, [.w (cx.inp.getD x.toNat 0).toUInt64], by simp [evF, evl, primF, prim, bind, Except.bind, pure, Except.pure],
        hA1, ?_, hE1, hCh1, hM1, h81, hb1, by simp [Src, OwnSpec.rk], by simp [OwnSpec.rk]⟩
      simp [ResI, VR, OwnSpec.rk]
    · -- 3
      have h0 : as = [] := hnil (by decide)
      subst h0
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      simp only [OwnSpec.finC, Option.some.injEq] at hfc; subst hfc
      simp (config := { decide := true }) only [primS, ite_true, ite_false] at hs
      obtain ⟨rfl, rfl⟩ := leafS_some hs
      refine ⟨σ, [.w cx.inp.length.toUInt64], by simp [evF, evFL, primF, prim, bind, Except.bind, pure, Except.pure], hA, ?_, hE,
        Ch.refl _ _ _ _ _, Mono.refl _, h8, hhb, by simp [Src, OwnSpec.rk], by simp [OwnSpec.rk]⟩
      simp [ResI, VR, OwnSpec.rk, hX.c29, Nat.toUInt64_eq]
    · -- 4 PUT
      simp (config := { decide := true }) only [primS, ite_false] at hs
      unfold fin2S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨l, x, rfl⟩ := kOf_bw kv
      obtain ⟨a, xw, rfl⟩ := len2 (show ua.length = 2 by simp at ln; omega)
      obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      obtain ⟨G1, hG1⟩ := hok 1 e1 rfl
      simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG hG1
      simp at hG hG1
      have hx := W.w.inj (arg_word hR1 hE1 (i := 1) rfl rfl rfl hG1); subst x
      have hd : OwnSpec.dest (some (OwnSpec.dsP 4)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
      obtain ⟨hσ, hn, hsrc⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl rfl hG
      have h7 : (7 : Nat) ≠ 4 := by decide
      simp only [primF2, ite_eq_right h7.symm, Option.map_eq_some_iff, Prod.mk.injEq] at hrest
      obtain ⟨⟨a2, H2⟩, hp, rfl, rfl⟩ := hrest
      obtain ⟨hlt, hnew, hA2⟩ := hA1.push hσ hp
      have hev : evF cx (ParSpec.Nd.prim 4 as) env = .ok (.inl [.b (l ++ [xw])]) := by
        simp [evF, evl, primF, prim, push, bind, Except.bind, pure, Except.pure, ← hX.κ, hlt]
      have mf := finC_mono _ _ _ _ hfc
      have rk1 : OwnSpec.rk 4 = 1 := by decide
      obtain ⟨hn2, hsrc2⟩ := moved hE1 mf hn (fun q => (hCh1.weak mf) _ q) hsrc hnew
      refine ⟨upd (rel σ1 a.toNat) a2.toNat (l ++ [xw]), [.b (l ++ [xw])], hev, hA2, ?_,
        ((hE1.mono mf).rel hn).upd _ hn2, fun a' ha hn' => ?_, hM1.trans mf, hA2.top.1, hA2.top.2, ?_,
        by simp [rk1]⟩
      · rw [rk1]
        exact ⟨fun _ => by simp [VR, upd], fun h => absurd h (by decide), fun _ l' hl' => ⟨hn2, trivial⟩,
          fun h => absurd h (by decide), trivial⟩
      · have e1 : σ1 a' = σ a' := (hCh1.weak mf) a' ha hn'
        have n1 : a' ≠ a.toNat := fun q => by
          subst q; obtain ⟨j, l', kj, cj, ej, wj⟩ := hsrc ha
          exact absurd (congrArg UInt64.toNat wj) (hn' j l' kj cj ej)
        have n2 : a' ≠ a2.toNat := fun q => by
          subst q; obtain ⟨j, l', kj, cj, ej, wj⟩ := hsrc2 ha
          exact absurd (congrArg UInt64.toNat wj) (hn' j l' kj cj ej)
        simp only [upd, NanoMain.rel, n1, n2, ite_false]; exact e1
      · rw [rk1]; exact ⟨fun _ _ _ hs => hsrc2 hs, trivial⟩
    · -- 5 BNEW
      have h0 : as = [] := hnil (by decide)
      subst h0
      simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      simp only [OwnSpec.finC, Option.some.injEq] at hfc; subst hfc
      simp (config := { decide := true }) only [primS, ite_true, ite_false, one, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨⟨a, H2⟩, hb, rfl, rfl⟩ := hs
      obtain ⟨hfresh, hA'⟩ := hA.take ini_lt hX.ini hb
      have hn : ∀ s ls, Kn Γ s → oc.K.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ a := by
        intro s ls ks k0 d hs q
        obtain ⟨y, hy, vr, -⟩ := hE.val s ks (.inr d)
        rw [hs] at hy; cases hy
        simp only [VR] at vr; rw [q, hfresh] at vr; cases vr
      refine ⟨upd σ a.toNat .empty, [.b []], by simp [evF, evFL, primF, prim, bind, Except.bind, pure, Except.pure], hA', ?_,
        hE.upd .empty hn, fun a' ha _ => ?_, Mono.refl _, hA'.top.1, hA'.top.2, ?_,
        by simp [OwnSpec.rk]⟩
      · refine ⟨fun _ => by simp [VR, upd, blk64_nil], fun h => by simp [OwnSpec.rk] at h, fun _ l hl => ⟨?_, trivial⟩,
          fun h => by simp [OwnSpec.rk] at h, trivial⟩
        cases hl; exact hn
      · simp only [upd]; split
        · rename_i q; subst q; rw [hfresh] at ha; cases ha
        · rfl
      · exact ⟨fun _ _ _ hs => (by rw [hfresh] at hs; simp at hs), trivial⟩
    · -- 6 BSIZE
      simp (config := { decide := true }) only [primS, ite_true, ite_false] at hs
      unfold fin1S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨l, rfl⟩ := kOf_b kv
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show ua.length = 1 by simp at ln; omega)
      obtain ⟨e0, rfl⟩ := List.length_eq_one_iff.1 (show x2.length = 1 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.add_zero] at hG
      have := finC_none1 _ _ _ _ (fun i hi => by simp at hi; subst hi; simp [OwnSpec.dest, OwnSpec.dsP]) hfc; subst this
      have hσ := arg_buf hR1 hE1 hr1 (i := 0) rfl rfl rfl hG
        (fun ho => finB_own2 0 _ hfb 0 e0 rfl ho (by simp [OwnSpec.dest, OwnSpec.dsP]))
      simp (config := { decide := true }) only [primF1, ite_false, bsize_at (bufAt_of hA1 hσ), Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      refine ⟨σ1, [.w l.length.toUInt64], by simp [evF, evl, primF, prim, bind, Except.bind, pure, Except.pure],
        hA1, ?_, hE1, hCh1, hM1, h81, hb1, by simp [Src, OwnSpec.rk], by simp [OwnSpec.rk]⟩
      simp [ResI, VR, OwnSpec.rk, Nat.toUInt64_eq]
    · -- 7 BGET
      simp (config := { decide := true }) only [primS, ite_false] at hs
      unfold fin2S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨l, i, rfl⟩ := kOf_bw kv
      obtain ⟨a, iw, rfl⟩ := len2 (show ua.length = 2 by simp at ln; omega)
      obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      obtain ⟨G1, hG1⟩ := hok 1 e1 rfl
      simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG hG1
      simp at hG hG1
      have hx := W.w.inj (arg_word hR1 hE1 (i := 1) rfl rfl rfl hG1); subst i
      have := finC_none1 _ _ _ _ (fun j hi => by
        simp at hi; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [OwnSpec.dest, OwnSpec.dsP]) hfc
      subst this
      have hσ := arg_buf hR1 hE1 hr1 (i := 0) rfl rfl rfl hG
        (fun ho => finB_own2 0 _ hfb 0 e0 rfl ho (by simp [OwnSpec.dest, OwnSpec.dsP]))
      simp (config := { decide := true }) only [primF2, ite_true, bget_at (bufAt_of hA1 hσ), Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      refine ⟨σ1, [.w (l.getD iw.toNat 0)], by simp [evF, evl, primF, prim, bind, Except.bind, pure, Except.pure],
        hA1, ?_, hE1, hCh1, hM1, h81, hb1, by simp [Src, OwnSpec.rk], by simp [OwnSpec.rk]⟩
      simp [ResI, VR, OwnSpec.rk]
    · -- 8 BSET
      simp (config := { decide := true }) only [primS, ite_true, ite_false] at hs
      unfold fin3S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨l, i, x, rfl⟩ := kOf_bww kv
      obtain ⟨a, iw, xw, rfl⟩ := len3 (show ua.length = 3 by simp at ln; omega)
      obtain ⟨e0, e1, e2, rfl⟩ := len3 (show x2.length = 3 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      obtain ⟨G1, hG1⟩ := hok 1 e1 rfl
      obtain ⟨G2, hG2⟩ := hok 2 e2 rfl
      simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG hG1 hG2
      simp at hG hG1 hG2
      have hx := W.w.inj (arg_word hR1 hE1 (i := 1) rfl rfl rfl hG1); subst i
      have hx := W.w.inj (arg_word hR1 hE1 (i := 2) rfl rfl rfl hG2); subst x
      have hd : OwnSpec.dest (some (OwnSpec.dsP 8)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
      obtain ⟨hσ, hn, hsrc⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl rfl hG
      have hB := bufAt_of hA1 hσ
      obtain ⟨H2, hp, hB2, ht2, hfr2⟩ := bset_at hB iw xw (sp - 24)
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hev : evF cx (ParSpec.Nd.prim 8 as) env = .ok (.inl [.b (l.set iw.toNat xw)]) := by
        simp [evF, evl, primF, prim, bind, Except.bind, pure, Except.pure]
      have mf := finC_mono _ _ _ _ hfc
      have rk1 : OwnSpec.rk 8 = 1 := by decide
      refine ⟨upd σ1 a.toNat (l.set iw.toNat xw), [.b (l.set iw.toNat xw)], hev,
        hA1.writeL hσ hB2 ht2 hfr2, ?_,
        (hE1.mono mf).upd _ hn, fun a' ha hn' => ?_, hM1.trans mf, by rw [ht2]; exact h81, by rw [ht2]; exact hb1, ?_,
        by simp [rk1]⟩
      · rw [rk1]
        exact ⟨fun _ => by simp [VR, upd], fun h => absurd h (by decide), fun _ l' hl' => ⟨hn, trivial⟩,
          fun h => absurd h (by decide), trivial⟩
      · have e1 : σ1 a' = σ a' := (hCh1.weak mf) a' ha hn'
        simp only [upd]; split
        · rename_i q; subst q
          obtain ⟨j, l', kj, cj, ej, wj⟩ := hsrc ha
          exact absurd (congrArg UInt64.toNat wj) (hn' j l' kj cj ej)
        · exact e1
      · rw [rk1]; exact ⟨fun _ _ _ hs => hsrc hs, trivial⟩
    · -- 9 BPUSH
      simp (config := { decide := true }) only [primS, ite_false] at hs
      unfold fin2S at hs
      obtain ⟨⟨ua, H1⟩, hsl, hrest⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have kv := hk v evl
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨l, x, rfl⟩ := kOf_bw kv
      obtain ⟨a, xw, rfl⟩ := len2 (show ua.length = 2 by simp at ln; omega)
      obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
      obtain ⟨G, hG⟩ := hok 0 e0 rfl
      obtain ⟨G1, hG1⟩ := hok 1 e1 rfl
      simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG hG1
      simp at hG hG1
      have hx := W.w.inj (arg_word hR1 hE1 (i := 1) rfl rfl rfl hG1); subst x
      have hd : OwnSpec.dest (some (OwnSpec.dsP 9)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
      obtain ⟨hσ, hn, hsrc⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl rfl hG
      have h7 : (7 : Nat) ≠ 9 := by decide
      simp only [primF2, ite_eq_right h7.symm, Option.map_eq_some_iff, Prod.mk.injEq] at hrest
      obtain ⟨⟨a2, H2⟩, hp, rfl, rfl⟩ := hrest
      obtain ⟨hlt, hnew, hA2⟩ := hA1.push hσ hp
      have hev : evF cx (ParSpec.Nd.prim 9 as) env = .ok (.inl [.b (l ++ [xw])]) := by
        simp [evF, evl, primF, prim, push, bind, Except.bind, pure, Except.pure, ← hX.κ, hlt]
      have mf := finC_mono _ _ _ _ hfc
      have rk1 : OwnSpec.rk 9 = 1 := by decide
      obtain ⟨hn2, hsrc2⟩ := moved hE1 mf hn (fun q => (hCh1.weak mf) _ q) hsrc hnew
      refine ⟨upd (rel σ1 a.toNat) a2.toNat (l ++ [xw]), [.b (l ++ [xw])], hev, hA2, ?_,
        ((hE1.mono mf).rel hn).upd _ hn2, fun a' ha hn' => ?_, hM1.trans mf, hA2.top.1, hA2.top.2, ?_,
        by simp [rk1]⟩
      · rw [rk1]
        exact ⟨fun _ => by simp [VR, upd], fun h => absurd h (by decide), fun _ l' hl' => ⟨hn2, trivial⟩,
          fun h => absurd h (by decide), trivial⟩
      · have e1 : σ1 a' = σ a' := (hCh1.weak mf) a' ha hn'
        have n1 : a' ≠ a.toNat := fun q => by
          subst q; obtain ⟨j, l', kj, cj, ej, wj⟩ := hsrc ha
          exact absurd (congrArg UInt64.toNat wj) (hn' j l' kj cj ej)
        have n2 : a' ≠ a2.toNat := fun q => by
          subst q; obtain ⟨j, l', kj, cj, ej, wj⟩ := hsrc2 ha
          exact absurd (congrArg UInt64.toNat wj) (hn' j l' kj cj ej)
        simp only [upd, NanoMain.rel, n1, n2, ite_false]; exact e1
      · rw [rk1]; exact ⟨fun _ _ _ hs => hsrc2 hs, trivial⟩

theorem node_prim (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hX : CtxR cx K) (p : Nat)
    (as : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n) : NodeOK cx K oc D G (ParSpec.Nd.prim p as) := by
  have h0 := node_prim0 cx K oc D hW hX p as hN
  show NodeOKS cx K oc D G (ParSpec.Nd.prim p as) (sv K (ParSpec.Nd.prim p as))
  simp only [sv]; exact h0

/- [MainBridge10] the SemF ⇐ sv bridge — CALL, against a callee contract `DefR` (proved per def later). -/
/-! ## arguments by index -/

/-- any argument entry that passed `ok1` is related to its word (its slot, if a pin, is readable) -/
theorem arg_vr {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {es : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ Kk F Γ env ew es v vs) (hE : EnvI σ Kk F Γ env ew)
    (hr : R2 Kk F) {i e : Nat} {x : W} {u : UInt64} {G : List Bool} {d : Nat} (he : es[i]? = some e)
    (hv : v[i]? = some x) (hu : vs[i]? = some u) (hok : OwnSpec.ok1 G e d = true)
    (hlive : OwnSpec.own e = true → OwnSpec.dead F (e / 4 - 1) = false) : VR σ x u := by
  rcases Nat.lt_or_ge e 4 with h4 | h4
  · exact (resI_idx i hR he hv hu).1 h4
  · obtain ⟨ua, ex, ek, kn⟩ := resI_tag i hR he hv hu h4
    have rd : Rd Kk F (e / 4 - 1) := by
      unfold OwnSpec.ok1 at hok
      rw [ite_eq_right (by omega)] at hok
      by_cases h0 : e % 4 = 0
      · exact .inl (by omega)
      · rw [ite_eq_right h0] at hok
        by_cases h1 : e % 4 = 1
        · exact .inr (hlive (by simp [OwnSpec.own, h1]; omega))
        · rw [ite_eq_right h1] at hok
          by_cases h2 : e % 4 = 2
          · exact .inr (hr _ (by omega))
          · rw [ite_eq_right h2] at hok; cases hok
    obtain ⟨y, hy, vr, -⟩ := hE.val _ kn rd
    rw [ex] at hy; cases hy
    rw [ua]; exact vr

/-- an owned argument (destination 1) at index `i`: its block is no live buffer slot's after `fin`, and a pre-existing
block was a consumed slot's -/
theorem own_idx {σ σ1 : AH} {Kk : List Nat} {F x1 F2 : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {ds : List Nat} {es : List Nat} {v : List W} {vs : List UInt64} (hR1 : ResI σ1 Kk x1 Γ env ew es v vs)
    (hE1 : EnvI σ1 Kk x1 Γ env ew) (hS1 : Src σ Γ F x1 env ew es v vs) (hM1 : Mono F x1)
    (hf : OwnSpec.finC (some ds) x1 0 es = some F2) {i : Nat} (hd0 : OwnSpec.dest (some ds) i = 1)
    {e0 : Nat} {l : List UInt64} {a : UInt64} {G : List Bool} (he0 : es[i]? = some e0) (hv0 : v[i]? = some (.b l))
    (hu0 : vs[i]? = some a) (hok : OwnSpec.ok1 G e0 1 = true) :
    σ1 a.toNat = some l ∧
    (∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F2 s = false → env[s]? = some (.b ls) → ew s ≠ a) ∧
    ((σ a.toNat).isSome → ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ ew j = a) := by
  have mf := finC_mono _ _ _ _ hf
  rcases Nat.lt_or_ge e0 4 with h4 | h4
  · have e1 : e0 = 1 := by
      have := (ok1_one hok).1 h4
      rcases Nat.lt_or_ge e0 1 with h0 | h0
      · obtain ⟨y, hy⟩ := (resI_idx i hR1 he0 hv0 hu0).2.1 (by omega); cases hy
      · omega
    subst e1
    obtain ⟨c1, -, c3⟩ := resI_idx i hR1 he0 hv0 hu0
    refine ⟨c1 (by omega), fun s ls k1 k2 d hs => c3 rfl l rfl s ls k1 k2 (live_of_mono mf d) hs, fun hs => ?_⟩
    obtain ⟨j, l', a1, b, c, d⟩ := src_idx i hS1 he0 hv0 hu0 hs
    exact ⟨j, l', a1, ⟨b.1, mf j b.2⟩, c, d⟩
  · obtain ⟨ua, ex, ek, kn⟩ := resI_tag i hR1 he0 hv0 hu0 h4
    have h1 : e0 % 4 = 1 := by
      have := (ok1_one hok).2 h4
      rcases Nat.lt_or_ge (e0 % 4) 1 with h0 | h0
      · obtain ⟨y, hy, -, wd⟩ := hE1.val _ kn (.inl (by omega))
        rw [ex] at hy; cases hy; obtain ⟨z, hz⟩ := wd (by omega); cases hz
      · omega
    have ho : OwnSpec.own e0 = true := by simp [OwnSpec.own, h1]; omega
    obtain ⟨d0, d1⟩ := finC_own1 _ _ _ _ hf i e0 he0 ho (by simpa using hd0)
    obtain ⟨y, hy, vr, -⟩ := hE1.val _ kn (.inr d0)
    rw [ex] at hy; cases hy
    refine ⟨by rw [ua]; exact vr, fun s ls k1 k2 d hs => ?_, fun _ => ⟨e0 / 4 - 1, l, kn, ⟨live_of_mono hM1 d0, d1⟩, ex, ua.symm⟩⟩
    have hne : e0 / 4 - 1 ≠ s := fun q => by subst q; rw [d1] at d; cases d
    rw [ua]
    exact fun q => hE1.dist (e0 / 4 - 1) s l ls hne kn k1 (by omega) k2 d0 (live_of_mono mf d) ex hs q.symm

/-- two owned pins at transfer destinations name different slots -/
theorem finC_two {ds : Option (List Nat)} : ∀ (F F2 : List Bool) (o : Nat) (es : List Nat),
    OwnSpec.finC ds F o es = some F2 → ∀ i i' e e', i < i' → es[i]? = some e → es[i']? = some e' →
    OwnSpec.own e = true → OwnSpec.own e' = true → OwnSpec.dest ds (o + i) = 1 → OwnSpec.dest ds (o + i') = 1 →
    e / 4 - 1 ≠ e' / 4 - 1
  | F, F2, _, [], _, i, _, e, _, _, he, _, _, _, _, _ => by simp at he
  | F, F2, o, x :: es, h, 0, i' + 1, e, e', _, he, he', ho, ho', hd, hd' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
    simp only [List.getElem?_cons_succ] at he'
    simp only [Nat.add_zero] at hd
    simp only [OwnSpec.finC] at h
    rw [ite_eq_left (by simp [ho, hd])] at h
    obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, c1, -, -⟩ := consume_spec h1
    obtain ⟨d0, -⟩ := finC_own1 _ _ _ _ h i' e' he' ho' (by rwa [show o + (i' + 1) = o + 1 + i' by omega] at hd')
    intro q; rw [q, d0] at c1; cases c1
  | F, F2, o, x :: es, h, i + 1, i' + 1, e, e', hi, he, he', ho, ho', hd, hd' => by
    simp only [List.getElem?_cons_succ] at he he'
    rw [show o + (i + 1) = o + 1 + i by omega] at hd
    rw [show o + (i' + 1) = o + 1 + i' by omega] at hd'
    simp only [OwnSpec.finC] at h
    split at h
    · obtain ⟨F1, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact finC_two _ _ _ _ h i i' e e' (by omega) he he' ho ho' hd hd'
    · exact finC_two _ _ _ _ h i i' e e' (by omega) he he' ho ho' hd hd'
  | _, _, _, _ :: _, _, _, 0, _, _, hi, _, _, _, _, _, _ => by omega

theorem dest_some {P : List Nat} {j d : Nat} (h : P[j]? = some d) : OwnSpec.dest (some P) j = d := by
  simp [OwnSpec.dest, List.getD_eq_getElem?_getD, h]

theorem get_of_len {α β : Type} {a : List α} {b : List β} (hl : a.length = b.length) {j : Nat} {y : β} (h : b[j]? = some y) :
    ∃ x, a[j]? = some x := by
  have : j < b.length := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨a[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-- a buffer-valued pin at any destination names a readable slot of kind ≠ 0 -/
theorem pin_live {σ : AH} {Kk : List Nat} {x1 yF : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {P es : List Nat} {v : List W} {vs : List UInt64} (hR1 : ResI σ Kk x1 Γ env ew es v vs)
    (hE1 : EnvI σ Kk x1 Γ env ew) (hr1 : R2 Kk x1) (hfc : OwnSpec.finC (some P) x1 0 es = some yF)
    (hfb : OwnSpec.finB (some P) yF 0 es = true) {j e : Nat} {l : List UInt64} {u : UInt64} {G : List Bool}
    (he : es[j]? = some e) (hv : v[j]? = some (.b l)) (hu : vs[j]? = some u)
    (hG : OwnSpec.ok1 G e (OwnSpec.dest (some P) j) = true) (h4 : 4 ≤ e) :
    OwnSpec.dead x1 (e / 4 - 1) = false ∧ Kk.getD (e / 4 - 1) 0 ≠ 0 ∧
      (e % 4 = 1 → OwnSpec.dest (some P) j = 1 ∨ (OwnSpec.dest (some P) j = 2 ∧ OwnSpec.dead yF (e / 4 - 1) = false)) := by
  obtain ⟨ua, ex, ek, kn⟩ := resI_tag j hR1 he hv hu h4
  have mf := finC_mono _ _ _ _ hfc
  unfold OwnSpec.ok1 at hG
  rw [ite_eq_right (by omega)] at hG
  by_cases h0 : e % 4 = 0
  · exfalso
    obtain ⟨y, hy, -, wd⟩ := hE1.val _ kn (.inl (by omega))
    rw [ex] at hy; cases hy; obtain ⟨z, hz⟩ := wd (by omega); cases hz
  · rw [ite_eq_right h0] at hG
    by_cases h1 : e % 4 = 1
    · rw [ite_eq_left h1] at hG
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hG
      have ho : OwnSpec.own e = true := by simp [OwnSpec.own, h1]; omega
      rcases hG.1 with hd | hd
      · exact ⟨(finC_own1 _ _ _ _ hfc j e he ho (by simpa using hd)).1, by omega, fun _ => .inl hd⟩
      · have := finB_own2 0 es hfb j e he ho (by simpa using hd)
        exact ⟨live_of_mono mf this, by omega, fun _ => .inr ⟨hd, this⟩⟩
    · rw [ite_eq_right h1] at hG
      by_cases h2 : e % 4 = 2
      · exact ⟨hr1 _ (by omega), by omega, fun h => absurd h h1⟩
      · rw [ite_eq_right h2] at hG; cases hG

/-- an owned argument's block differs from every other buffer argument's -/
theorem args_distinct {σ : AH} {Kk : List Nat} {x1 yF : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {P es : List Nat} {v : List W} {vs : List UInt64} (hR1 : ResI σ Kk x1 Γ env ew es v vs)
    (hE1 : EnvI σ Kk x1 Γ env ew) (hr1 : R2 Kk x1) (hfc : OwnSpec.finC (some P) x1 0 es = some yF)
    (hfb : OwnSpec.finB (some P) yF 0 es = true)
    (hok : ∀ i e, es[i]? = some e → ∃ G, OwnSpec.ok1 G e (OwnSpec.dest (some P) i) = true) :
    ∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → P[j]? = some 1 → v[j]? = some (W.b l) →
      v[j']? = some (W.b l') → vs[j]? = some u → vs[j']? = some u' → u ≠ u' := by
  intro j j' l l' u u' hne hP hv hv' hu hu'
  have ln := hR1.len
  obtain ⟨e, he⟩ := get_of_len ln.1 hv
  obtain ⟨e', he'⟩ := get_of_len ln.1 hv'
  obtain ⟨G, hG⟩ := hok j e he
  obtain ⟨G', hG'⟩ := hok j' e' he'
  have dj := dest_some hP
  have mf := finC_mono _ _ _ _ hfc
  rcases Nat.lt_or_ge e 4 with h4 | h4
  · -- a plain owned temporary
    rw [dj] at hG
    have e1 : e = 1 := by
      have := (ok1_one hG).1 h4
      rcases Nat.lt_or_ge e 1 with h0 | h0
      · obtain ⟨y, hy⟩ := (resI_idx j hR1 he hv hu).2.1 (by omega); cases hy
      · omega
    subst e1
    obtain ⟨-, -, c3⟩ := resI_idx j hR1 he hv hu
    rcases Nat.lt_or_ge e' 4 with h4' | h4'
    · have e1' : e' = 1 := by
        unfold OwnSpec.ok1 at hG'; rw [ite_eq_left h4'] at hG'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hG'
        rcases hG' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · obtain ⟨y, hy⟩ := (resI_idx j' hR1 he' hv' hu').2.1 rfl; cases hy
        · rfl
      subst e1'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact resI_pair j j' hR1 h he he' hv hv' hu hu'
      · exact Ne.symm (resI_pair j' j hR1 h he' he hv' hv hu' hu)
    · obtain ⟨ua, ex, -, kn⟩ := resI_tag j' hR1 he' hv' hu' h4'
      obtain ⟨d', k0, -⟩ := pin_live hR1 hE1 hr1 hfc hfb he' hv' hu' hG' h4'
      rw [ua]; exact Ne.symm (c3 rfl l rfl _ l' kn k0 d' ex)
  · -- an owned pin of slot k
    obtain ⟨ua, ex, ek, kn⟩ := resI_tag j hR1 he hv hu h4
    obtain ⟨d0, k0, hown⟩ := pin_live hR1 hE1 hr1 hfc hfb he hv hu hG h4
    have h1 : e % 4 = 1 := by
      rw [dj] at hG; have := (ok1_one hG).2 h4
      rcases Nat.lt_or_ge (e % 4) 1 with h0 | h0
      · exact absurd (by omega : Kk.getD (e / 4 - 1) 0 = 0) k0
      · omega
    have ho : OwnSpec.own e = true := by simp [OwnSpec.own, h1]; omega
    obtain ⟨-, dk⟩ := finC_own1 _ _ _ _ hfc j e he ho (by simpa using dj)
    rcases Nat.lt_or_ge e' 4 with h4' | h4'
    · have e1' : e' = 1 := by
        unfold OwnSpec.ok1 at hG'; rw [ite_eq_left h4'] at hG'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hG'
        rcases hG' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · obtain ⟨y, hy⟩ := (resI_idx j' hR1 he' hv' hu').2.1 rfl; cases hy
        · rfl
      subst e1'
      obtain ⟨-, -, c3⟩ := resI_idx j' hR1 he' hv' hu'
      rw [ua]; exact c3 rfl l' rfl _ l kn k0 d0 ex
    · obtain ⟨ua', ex', ek', kn'⟩ := resI_tag j' hR1 he' hv' hu' h4'
      obtain ⟨d0', k0', hown'⟩ := pin_live hR1 hE1 hr1 hfc hfb he' hv' hu' hG' h4'
      have hkk : e / 4 - 1 ≠ e' / 4 - 1 := by
        intro q
        by_cases h1' : e' % 4 = 1
        · rcases hown' h1' with hd' | ⟨-, dl⟩
          · have ho' : OwnSpec.own e' = true := by simp [OwnSpec.own, h1']; omega
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · exact finC_two _ _ _ _ hfc j j' e e' h he he' ho ho' (by simpa using dj) (by simpa using hd') q
            · exact finC_two _ _ _ _ hfc j' j e' e h he' he ho' ho (by simpa using hd') (by simpa using dj) q.symm
          · rw [← q, dk] at dl; cases dl
        · rw [← q] at ek'; omega
      rw [ua, ua']
      exact hE1.dist _ _ l l' hkk kn kn' (by omega) k0' d0 d0' ex ex'

/-! ## building `ResI` / `Src` by index -/

theorem ownFree_of_pair {u : UInt64} : ∀ {es : List Nat} {v : List W} {vs : List UInt64},
    (∀ (j : Nat) (l' : List UInt64) (u' : UInt64), es[j]? = some 1 → v[j]? = some (W.b l') → vs[j]? = some u' → u' ≠ u) →
    OwnFree es v vs u
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [OwnFree]
  | _ :: _, _ :: _, _ :: _, h => ⟨fun e1 l hl => h 0 l _ (by simp [e1]) (by simp [hl]) rfl,
      ownFree_of_pair fun j l' u' a b c => h (j + 1) l' u' a b c⟩

theorem resI_of_idx {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env} :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64}, es.length = v.length → v.length = vs.length → (∀ e ∈ es, e ≤ 1) →
    (∀ (j e : Nat) (x : W) (u : UInt64), es[j]? = some e → v[j]? = some x → vs[j]? = some u → VR σ x u ∧
      (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 →
        OwnSpec.dead F s = false → env[s]? = some (.b ls) → ew s ≠ u)) →
    (∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j < j' → es[j]? = some 1 → es[j']? = some 1 →
      v[j]? = some (W.b l) → v[j']? = some (W.b l') → vs[j]? = some u → vs[j']? = some u' → u ≠ u') →
    ResI σ Kk F Γ env ew es v vs
  | [], [], [], _, _, _, _, _ => trivial
  | e :: es, x :: v, u :: vs, l1, l2, h1, hi, hp => by
    obtain ⟨c1, c2, c3⟩ := hi 0 e x u rfl rfl rfl
    have he := h1 e (by simp)
    refine ⟨fun _ => c1, c2, fun e1 l hl => ⟨c3 e1 l hl, ownFree_of_pair fun j l' u' a b c =>
      Ne.symm (hp 0 (j + 1) l l' u u' (by omega) (by simp [e1]) a (by simp [hl]) b rfl c)⟩, fun h => by omega,
      resI_of_idx (by simpa using l1) (by simpa using l2) (fun z hz => h1 z (by simp [hz]))
        (fun j e x u a b c => hi (j + 1) e x u a b c)
        (fun j j' l l' u u' hj a b c d f g => hp (j + 1) (j' + 1) l l' u u' (by omega) a b c d f g)⟩
  | [], _ :: _, _, l1, _, _, _, _ | _ :: _, [], _, l1, _, _, _, _ => by simp at l1
  | [], [], _ :: _, _, l2, _, _, _ | _ :: _, _ :: _, [], _, l2, _, _, _ => by simp at l2

theorem src_of_idx {σ : AH} {Γ : List (Option Kd)} {F F' : List Bool} {env : List W} {ew : Env} :
    ∀ {es : List Nat} {v : List W} {vs : List UInt64},
    (∀ (j : Nat) (l : List UInt64) (u : UInt64), es[j]? = some 1 → v[j]? = some (W.b l) → vs[j]? = some u →
      (σ u.toNat).isSome → ∃ j' l', Kn Γ j' ∧ Cons F F' j' ∧ env[j']? = some (.b l') ∧ ew j' = u) →
    Src σ Γ F F' env ew es v vs
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [Src]
  | _ :: _, _ :: _, _ :: _, h => ⟨fun e1 l hl hs => h 0 l _ (by simp [e1]) (by simp [hl]) rfl hs,
      src_of_idx fun j l u a b c => h (j + 1) l u a b c⟩

theorem EnvI.frame {σ σ' : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    (hE : EnvI σ Kk F Γ env ew)
    (hf : ∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead F s = false → env[s]? = some (.b ls) →
      σ' (ew s).toNat = σ (ew s).toNat) : EnvI σ' Kk F Γ env ew where
  len := hE.len
  ty := hE.ty
  val s ks hr := by
    obtain ⟨y, hy, vr, wd⟩ := hE.val s ks hr
    refine ⟨y, hy, ?_, wd⟩
    cases y with
    | w z => exact vr
    | b l =>
      have k0 : Kk.getD s 0 ≠ 0 := fun k0 => by obtain ⟨z, hz⟩ := wd k0; cases hz
      have live : OwnSpec.dead F s = false := by rcases hr with h | h; exact absurd h k0; exact h
      show σ' (ew s).toNat = some l; rw [hf s l ks k0 live hy]; exact vr
  dist := hE.dist

/-! ## the callee contract -/

/-- arguments as a callee with parameter kinds `P` receives them -/
def ArgsR (σ : AH) (P : List Nat) (args : List W) (ws : List UInt64) : Prop :=
  args.length = P.length ∧ ws.length = P.length ∧ (∀ (j : Nat) x u, args[j]? = some x → ws[j]? = some u → VR σ x u) ∧
  (∀ (j : Nat) x, P[j]? = some 0 → args[j]? = some x → ∃ y, x = .w y) ∧
  (∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → P[j]? = some 1 → args[j]? = some (W.b l) →
    args[j']? = some (W.b l') → ws[j]? = some u → ws[j']? = some u' → u ≠ u')

/-- **a def's contract**: E's def semantics `g` succeeding on related arguments gives `SemF`'s meaning `f` with related
results; owned results are fresh or owned arguments' blocks, pairwise distinct; other existing blocks are untouched -/
def DefR (hb κ : Nat) (Pk : List Kd) (P R : List Nat) (f : List W → Except Stop (List W))
    (g : List UInt64 → Nat → Hp → Option (List UInt64 × Hp)) : Prop :=
  ∀ σ args ws sp H rs H', AHeap hb κ H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws →
    g ws sp H = some (rs, H') →
  ∃ σ' res, f args = .ok res ∧ AHeap hb κ H' σ' ∧ H'.top % 8 = 0 ∧ hb ≤ H'.top ∧ res.length = R.length ∧
    rs.length = R.length ∧
    (∀ (j e : Nat) (x : W) (u : UInt64), R[j]? = some e → res[j]? = some x → rs[j]? = some u → VR σ' x u ∧
      (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → σ u.toNat = none ∨
        ∃ (j' : Nat) (l' : List UInt64), P[j']? = some 1 ∧ args[j']? = some (W.b l') ∧ ws[j']? = some u)) ∧
    (∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → R[j]? = some 1 → R[j']? = some 1 →
      res[j]? = some (W.b l) → res[j']? = some (W.b l') → rs[j]? = some u → rs[j']? = some u' → u ≠ u') ∧
    (∀ a, (σ a).isSome → (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → args[j]? = some (W.b l) →
      ws[j]? = some u → u.toNat ≠ a) → σ' a = σ a)

/-- every callable def (as O's walk sees it) meets its contract -/
def CallR (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) : Prop :=
  ∀ (i : Nat) P R, oc.ps[i]? = some P → oc.rs[i]? = some R → ∃ f, cx.defs[i]? = some f ∧
    (G i → ∀ sg, D[i]? = some sg → DefR K.hb K.κ sg.1 P R f (K.fs i))

/-! ## CALL -/

theorem node_call (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hCR : CallR cx K oc D G) (i : Nat)
    (as : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n) : NodeOK cx K oc D G (ParSpec.Nd.call i as) := by
  intro hC hK2 Γ ks F F' es env ew σ sp H vs H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | call tl hd hgi =>
    simp only [OwnSpec.chk] at hc
    split at hc
    · rename_i P R hP hRr
      obtain ⟨⟨x1, x2⟩, hl, h⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨⟨yF, yE⟩, hf, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [sv, callS, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨ua, H1⟩, hsl, hg⟩ := hs
      obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hN tl hl hE hA h8 hhb hr hsl
      simp only [List.nil_append] at hesA; subst hesA
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨hlP, hfc, hfb⟩ := fin_some hf
      simp only at hlP hfc hfb
      have mf := finC_mono _ _ _ _ hfc
      obtain ⟨f, hfd, hDR⟩ := hCR i P R hP hRr
      have ln := hR1.len
      have hok' : ∀ (j e : Nat), x2[j]? = some e → ∃ G, OwnSpec.ok1 G e (OwnSpec.dest (some P) j) = true := by
        intro j e he; simpa using hok j e he
      have hlive : ∀ (j e : Nat), x2[j]? = some e → OwnSpec.own e = true → OwnSpec.dead x1 (e / 4 - 1) = false := by
        intro j e he ho
        obtain ⟨G, hG⟩ := hok' j e he
        simp only [OwnSpec.own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
        unfold OwnSpec.ok1 at hG; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ho.2] at hG
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hG
        rcases hG.1 with hd | hd
        · exact (finC_own1 _ _ _ _ hfc j e he (by simp [OwnSpec.own, ho.2]; omega) (by simpa using hd)).1
        · exact live_of_mono mf (finB_own2 0 _ hfb j e he (by simp [OwnSpec.own, ho.2]; omega) (by simpa using hd))
      have hArgs : ArgsR σ1 P v ua := by
        refine ⟨by have := ln.1; have := ln.2; omega, by have := ln.1; have := ln.2; omega, fun j x u hv hu => ?_, fun j x hPj hv => ?_,
          args_distinct hR1 hE1 hr1 hfc hfb hok'⟩
        · obtain ⟨e, he⟩ := get_of_len ln.1 hv
          obtain ⟨G, hG⟩ := hok' j e he
          exact arg_vr hR1 hE1 hr1 he hv hu hG (hlive j e he)
        · obtain ⟨e, he⟩ := get_of_len ln.1 hv
          obtain ⟨u, hu⟩ := get_of_len ln.2.symm hv
          obtain ⟨G, hG⟩ := hok' j e he
          rw [dest_some hPj] at hG
          exact ⟨u, arg_word hR1 hE1 he hv hu hG⟩
      obtain ⟨σ', res, hfres, hA', h8', hb', lres, lrs, hres, hdis, hfr⟩ :=
        hDR (hgi trivial) _ hd σ1 v ua _ H1 vs H' hA1 h81 hb1 ((evFL_ok hC tl env hE.ty).2 v evl) hArgs hg
      have oa : ∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → v[j]? = some (W.b l) → ua[j]? = some u →
          (∀ s ls, Kn Γ s → oc.K.getD s 0 ≠ 0 → OwnSpec.dead yF s = false → env[s]? = some (.b ls) → ew s ≠ u) ∧
          ((σ u.toNat).isSome → ∃ j' l', Kn Γ j' ∧ Cons F yF j' ∧ env[j']? = some (.b l') ∧ ew j' = u) := by
        intro j l u hPj hv hu
        obtain ⟨e, he⟩ := get_of_len ln.1 hv
        obtain ⟨G, hG⟩ := hok' j e he
        rw [dest_some hPj] at hG
        obtain ⟨-, a, b⟩ := own_idx hR1 hE1 hS1 hM1 hfc (dest_some hPj) he hv hu hG
        exact ⟨a, b⟩
      have hev : evF cx (ParSpec.Nd.call i as) env = .ok (.inl res) := by
        simp [evF, evl, hfd, hfres, bind, Except.bind, pure, Except.pure]
      have hRw := hW.w.2 R (List.mem_of_getElem? hRr)
      refine ⟨σ', res, hev, hA', ?_, ?_, ?_, hM1.trans mf, h8', hb', ?_, fun z hz => .inl (hRw z hz)⟩
      · refine resI_of_idx (by omega) (by omega) hRw (fun j e x u he hx hu => ?_)
          (fun j j' l l' u u' hj a b c d f g => hdis j j' l l' u u' (by omega) a b c d f g)
        obtain ⟨c1, c2, c3⟩ := hres j e x u he hx hu
        refine ⟨c1, c2, fun e1 l hl s ls ks k0 d es' => ?_⟩
        rcases c3 e1 l hl with hn | ⟨j', l', hPj, hv, hu'⟩
        · obtain ⟨y, hy, vr, -⟩ := hE1.val s ks (.inr (live_of_mono mf d))
          rw [es'] at hy; cases hy
          intro q; simp only [VR] at vr; rw [q, hn] at vr; cases vr
        · exact (oa j' l' u hPj hv hu').1 s ls ks k0 d es'
      · refine (hE1.mono mf).frame fun s ls ks k0 d es' => ?_
        obtain ⟨y, hy, vr, -⟩ := hE1.val s ks (.inr (live_of_mono mf d))
        rw [es'] at hy; cases hy
        refine hfr _ (by simp only [VR] at vr; rw [vr]; rfl) fun j l u hPj hv hu q => ?_
        exact (oa j l u hPj hv hu).1 s ls ks k0 d es' (UInt64.toNat_inj.1 q.symm)
      · intro a ha hn
        have e1 := (hCh1.weak mf) a ha hn
        rw [← e1]
        refine hfr a (by rw [e1]; exact ha) fun j l u hPj hv hu q => ?_
        obtain ⟨j', l', kj, cj, ej, wj⟩ := (oa j l u hPj hv hu).2 (by rw [q]; exact ha)
        exact hn j' l' kj cj ej (by rw [wj, q])
      · refine src_of_idx fun j l u he hx hu hσ => ?_
        rcases (hres j 1 (.b l) u he hx hu).2.2 rfl l rfl with hn | ⟨j', l', hPj, hv, hu'⟩
        · by_cases hx' : ∃ j l', Kn Γ j ∧ Cons F x1 j ∧ env[j]? = some (.b l') ∧ (ew j).toNat = u.toNat
          · obtain ⟨j, l', a, c, d, e⟩ := hx'; exact ⟨j, l', a, ⟨c.1, mf j c.2⟩, d, UInt64.toNat_inj.1 e⟩
          · have e2 := hCh1 _ hσ fun t l' kt ct et hq => hx' ⟨t, l', kt, ct, et, hq⟩
            rw [hn] at e2; rw [← e2] at hσ; cases hσ
        · exact (oa j' l' u hPj hv hu').2 hσ
    · split at hc
      · rename_i hsR; rw [hW.w.1] at hsR; cases hsR
      · cases hc

/- [MainBridge11] the SemF ⇐ sv bridge in value mode, all nodes (`node_all`). -/
theorem node_loop (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (z s : ParSpec.Nd) :
    NodeOK cx K oc D G (ParSpec.Nd.loop z s) := by
  intro _ _ Γ ks F F' es env ew σ sp H vs H' _ hc
  simp [OwnSpec.chk] at hc

theorem node_cont (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (e : ParSpec.Nd) :
    NodeOK cx K oc D G (ParSpec.Nd.cont e) := by
  intro _ _ Γ ks F F' es env ew σ sp H vs H' hT
  cases hT

mutual
/-- **value mode, every node**: E's `sv` succeeding gives `evF` succeeding with related results -/
theorem node_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) : ∀ e : ParSpec.Nd, NodeOK cx K oc D G e
  | .const c => node_const cx K oc D c
  | .loc s w => node_loc cx K oc D s w
  | .bin op a b => node_bin cx K oc D hW op a b (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b)
  | .ite c a b t e => node_ite cx K oc D hRs hW c a b t e (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b) (node_all cx K oc D hRs hW hX hCR t) (node_all cx K oc D hRs hW hX hCR e)
  | .letE s w v b => node_let cx K oc D hW s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs e => by subst e; exact nodes_all cx K oc D hRs hW hX hCR cs) (node_all cx K oc D hRs hW hX hCR b)
  | .pair cs => node_pair cx K oc D hW cs (nodes_all cx K oc D hRs hW hX hCR cs)
  | .call i as => node_call cx K oc D hW hCR i as (nodes_all cx K oc D hRs hW hX hCR as)
  | .prim p as => node_prim cx K oc D hW hX p as (nodes_all cx K oc D hRs hW hX hCR as)
  | .loop z s => node_loop cx K oc D z s
  | .cont e => node_cont cx K oc D e
theorem nodes_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) : ∀ cs : List ParSpec.Nd, ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n
  | [] => fun _ h => by simp [flat] at h
  | c :: cs => mem_flat (fun d e n hn => by subst e; exact nodes_all cx K oc D hRs hW hX hCR d n hn) (fun _ d e n hn => by subst e; exact nodes_all cx K oc D hRs hW hX hCR d n hn)
      (node_all cx K oc D hRs hW hX hCR c) (nodes_all cx K oc D hRs hW hX hCR cs)
end

end NanoMain
