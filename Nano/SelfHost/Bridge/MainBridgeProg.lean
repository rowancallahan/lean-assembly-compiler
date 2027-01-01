/- Nano/SelfHost/Bridge/MainBridgeProg: the SemF ⇐ sv bridge: tail mode, the fuel loop, one def (`def_ok`), the program (`prog_ok`, `main_bridge`).
(one file for the former MainBridge12 … MainBridge15; each part keeps its header, marked [name].) -/
import Nano.SelfHost.Bridge.MainBridgeNode
import Nano.Ownership.OwnSelf
import Nano.Run.NdProg

/- [MainBridge12] the SemF ⇐ sv bridge — tail mode (loop arms: E's `st` ↔ `evF`'s `.inl` exit / `.inr`
CONTINUE). -/
namespace NanoMain
open Templates

/-- a value-mode expression's tail template is its value template, exiting -/
theorem st_none (K : SC) {D : List Sig} : ∀ {Γ S e ks}, TyG D G True Γ S e ks → S = none →
    ∀ env sp H, st K e env sp H = exitS (sv K e) env sp H
  | _, _, _, _, .const, _, _, _, _ => by simp only [st]
  | _, _, _, _, .loc _, _, _, _, _ => by simp only [st]
  | _, _, _, _, .bin _ _ _, _, _, _, _ => by simp only [st]
  | _, _, _, _, .pair _, _, _, _, _ => by simp only [st]
  | _, _, _, _, .call _ _ _, _, _, _, _ => by simp only [st]
  | _, _, _, _, .prim _ _ _, _, _, _, _ => by simp only [st]
  | _, _, _, _, .cont _, hS, _, _, _ => by cases hS
  | _, _, _, _, .ite (c := c) (a := a) (b := b) (t := t) (e := e) _ _ _ tt te, hS, env, sp, H => by
    cases hsig : sigS c a b with
    | some q =>
      obtain ⟨s, s'⟩ := q
      simp only [st, sv, hsig, ifTS, ifS, exitS]
      cases h : pairS 1 (localS s 1) (rightS (.loc s' 1) (localS s' 1)) env sp H with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        split
        · split
          · rw [st_none K tt hS env sp]; simp_all [exitS]
          · rw [st_none K te hS env sp]; simp_all [exitS]
        · split <;> simp_all
    | none =>
      simp only [st, sv, hsig, ifTS, ifS, exitS]
      cases h : pairS 1 (sv K a) (rightS b (sv K b)) env sp H with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        split
        · split
          · rw [st_none K tt hS env sp]; simp_all [exitS]
          · rw [st_none K te hS env sp]; simp_all [exitS]
        · split <;> simp_all
  | _, _, _, _, .letE (s := s) (w := w) (v := v) (b := b) _ _ _ _ tb, hS, env, sp, H => by
    simp only [st, sv, letTS, letS, exitS]
    cases h : letV K.hb (frV w v) (sv K v) env sp H with
    | none => rfl
    | some r => simp only [Option.bind_some]; rw [st_none K tb hS _ sp]; rfl

/-- tail-mode entry counts: a CONTINUE has none, an exit has one per result word -/
theorem chk_len_tail {oc : OwnSpec.Cx} {D : List Sig} (hR : RsOK oc D) : ∀ {Γ S e ks}, TyG D G True Γ S e ks →
    ∀ F F' es, OwnSpec.chk oc e F = some (F', es) → es = [] ∨ es.length = ks.length
  | Γ, _, _, _, .const, F, F', es, h => .inr (chk_len hR (G := G) (g := True) (Γ := Γ) (S := none) .const rfl F F' es h)
  | _, _, _, _, .loc hk, F, F', es, h => .inr (chk_len hR (G := G) (g := True) (S := none) (.loc hk) rfl F F' es h)
  | _, _, _, _, .bin o1 ta tb, F, F', es, h => .inr (chk_len hR (S := none) (.bin o1 ta tb) rfl F F' es h)
  | _, _, _, _, .pair tl, F, F', es, h => .inr (chk_len hR (S := none) (.pair tl) rfl F F' es h)
  | _, _, _, _, .call tl hd hg, F, F', es, h => .inr (chk_len hR (S := none) (.call tl hd hg) rfl F F' es h)
  | _, _, _, _, .prim tl hp hn, F, F', es, h => .inr (chk_len hR (S := none) (.prim tl hp hn) rfl F F' es h)
  | _, _, _, _, .cont _, F, F', es, h => by
    rw [OwnSpec.chk_cont] at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; exact .inl he.2.symm
  | _, _, _, _, .ite _ _ _ tt te, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a0, -, b0, -, y, -, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := h
    simp only [Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
    have lt := chk_len_tail hR tt _ _ _ h1
    have le := chk_len_tail hR te _ _ _ h3
    have lt1 := tr_len _ _ _ _ h2
    have le1 := tr_len _ _ _ _ h4
    unfold OwnSpec.join at hj
    split at hj
    · simp only [Option.some.injEq] at hj; subst hj
      rcases le with h | h
      · left; rw [← List.length_eq_zero_iff, le1, h]; rfl
      · right; omega
    · split at hj
      · simp only [Option.some.injEq] at hj; subst hj
        rcases lt with h | h
        · left; rw [← List.length_eq_zero_iff, lt1, h]; rfl
        · right; omega
      · split at hj
        · simp only [Option.some.injEq] at hj; subst hj
          rename_i h0 h0' hl
          right; simp only [List.length_zipWith]
          rcases lt with h | h
          · exact absurd (List.length_eq_zero_iff.1 (by rw [lt1, h]; rfl)) h0
          · omega
        · cases hj
  | _, _, _, _, .letE _ _ _ _ tb, F, F', es, h => by
    rw [OwnSpec.chk_let] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v0, -, v1, -, h⟩ := h
    split at h
    · obtain ⟨b0, hb0, hb1⟩ := Option.bind_eq_some_iff.mp h
      rw [← List.length_eq_zero_iff, tr_len _ _ _ _ hb1, List.length_eq_zero_iff]
      exact chk_len_tail hR tb _ _ _ hb0
    · cases h

/-! ## an argument list closed by `fin` at destinations `P` -/

theorem fin_args {σ σ1 : AH} {Kk : List Nat} {F x1 yF : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {P es : List Nat} {v : List W} {vs : List UInt64} (hR1 : ResI σ1 Kk x1 Γ env ew es v vs)
    (hE1 : EnvI σ1 Kk x1 Γ env ew) (hr1 : R2 Kk x1) (hS1 : Src σ Γ F x1 env ew es v vs) (hM1 : Mono F x1)
    (hfc : OwnSpec.finC (some P) x1 0 es = some yF) (hfb : OwnSpec.finB (some P) yF 0 es = true)
    (hlP : es.length = P.length)
    (hok : ∀ (i e : Nat), es[i]? = some e → ∃ G, OwnSpec.ok1 G e (OwnSpec.dest (some P) i) = true) :
    ArgsR σ1 P v vs ∧
    (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → v[j]? = some (W.b l) → vs[j]? = some u →
      (∀ s ls, Kn Γ s → Kk.getD s 0 ≠ 0 → OwnSpec.dead yF s = false → env[s]? = some (.b ls) → ew s ≠ u) ∧
      ((σ u.toNat).isSome → ∃ j' l', Kn Γ j' ∧ Cons F yF j' ∧ env[j']? = some (.b l') ∧ ew j' = u)) ∧
    (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 3 → v[j]? = some (W.b l) → vs[j]? = some u →
      ∃ k l', Kn Γ k ∧ Kk.getD k 0 = 2 ∧ env[k]? = some (.b l') ∧ ew k = u) := by
  have mf := finC_mono _ _ _ _ hfc
  have ln := hR1.len
  have hlive : ∀ (j e : Nat), es[j]? = some e → OwnSpec.own e = true → OwnSpec.dead x1 (e / 4 - 1) = false := by
    intro j e he ho
    obtain ⟨G, hG⟩ := hok j e he
    simp only [OwnSpec.own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
    unfold OwnSpec.ok1 at hG; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ho.2] at hG
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hG
    rcases hG.1 with hd | hd
    · exact (finC_own1 _ _ _ _ hfc j e he (by simp [OwnSpec.own, ho.2]; omega) (by simpa using hd)).1
    · exact live_of_mono mf (finB_own2 0 _ hfb j e he (by simp [OwnSpec.own, ho.2]; omega) (by simpa using hd))
  refine ⟨⟨by have := ln.1; have := ln.2; omega, by have := ln.1; have := ln.2; omega, fun j x u hv hu => ?_,
    fun j x hPj hv => ?_, args_distinct hR1 hE1 hr1 hfc hfb hok⟩, fun j l u hPj hv hu => ?_, fun j l u hPj hv hu => ?_⟩
  · obtain ⟨e, he⟩ := get_of_len ln.1 hv
    obtain ⟨G, hG⟩ := hok j e he
    exact arg_vr hR1 hE1 hr1 he hv hu hG (hlive j e he)
  · obtain ⟨e, he⟩ := get_of_len ln.1 hv
    obtain ⟨u, hu⟩ := get_of_len ln.2.symm hv
    obtain ⟨G, hG⟩ := hok j e he
    rw [dest_some hPj] at hG
    exact ⟨u, arg_word hR1 hE1 he hv hu hG⟩
  · obtain ⟨e, he⟩ := get_of_len ln.1 hv
    obtain ⟨G, hG⟩ := hok j e he
    rw [dest_some hPj] at hG
    obtain ⟨-, a, b⟩ := own_idx hR1 hE1 hS1 hM1 hfc (dest_some hPj) he hv hu hG
    exact ⟨a, b⟩
  · obtain ⟨e, he⟩ := get_of_len ln.1 hv
    obtain ⟨G, hG⟩ := hok j e he
    rw [dest_some hPj] at hG
    unfold OwnSpec.ok1 at hG
    split at hG
    · simp at hG; obtain ⟨y, hy⟩ := (resI_idx j hR1 he hv hu).2.1 (by omega); cases hy
    · rename_i h4
      obtain ⟨ua, ex, ek, kn⟩ := resI_tag j hR1 he hv hu (by omega)
      split at hG
      · obtain ⟨y, hy, -, wd⟩ := hE1.val _ kn (.inl (by omega))
        rw [ex] at hy; cases hy; obtain ⟨z, hz⟩ := wd (by omega); cases hz
      · split at hG
        · simp at hG
        · split at hG
          · exact ⟨_, l, kn, by omega, ex, ua.symm⟩
          · cases hG

/-! ## tail mode -/

/-- a CONTINUE's new states: related as callee arguments at the state kinds `P`; an owned state's pre-existing block
is a consumed slot's; a read-only state is a read-only slot's block -/
def StOK (σ σ' : AH) (Kk : List Nat) (F F' : List Bool) (Γ : List (Option Kd)) (env : List W) (ew : Env) (P : List Nat)
    (st : List W) (ws : List UInt64) : Prop :=
  ArgsR σ' P st ws ∧
  (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → st[j]? = some (W.b l) → ws[j]? = some u →
    (σ u.toNat).isSome → ∃ j' l', Kn Γ j' ∧ Cons F F' j' ∧ env[j']? = some (.b l') ∧ ew j' = u) ∧
  (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 3 → st[j]? = some (W.b l) → ws[j]? = some u →
    ∃ k l', Kn Γ k ∧ Kk.getD k 0 = 2 ∧ env[k]? = some (.b l') ∧ ew k = u)

/-- the tail-mode claim (loop step arm, typed with the state kinds `sk`) -/
def TailOK (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ sk ks F F' es env ew σ sp H r H', TyG D G True Γ (some sk) e ks →
    OwnSpec.chk oc e F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → st K e ew sp H = some (r, H') →
    ∃ σ' out, evF cx e env = .ok out ∧ AHeap K.hb K.κ H' σ' ∧ EnvI σ' oc.K F' Γ env ew ∧ Ch σ σ' Γ F F' env ew ∧
      Mono F F' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
      ((∃ v vs, out = .inl v ∧ r = .inl vs ∧ ResI σ' oc.K F' Γ env ew es v vs ∧ Src σ Γ F F' env ew es v vs ∧
          ∀ x ∈ es, x ≤ 1 ∨ 4 ≤ x) ∨
       (∃ st' ws, out = .inr st' ∧ r = .inr ws ∧ StOK σ σ' oc.K F F' Γ env ew (OwnSpec.stD oc.K oc.npw) st' ws))

theorem tail_exit {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {e : ParSpec.Nd} (hN : NodeOK cx K oc D G e)
    (hT' : ∀ Γ sk ks, TyG D G True Γ (some sk) e ks → TyG D G True Γ none e ks)
    (hst : ∀ env sp H, st K e env sp H = exitS (sv K e) env sp H) : TailOK cx K oc D G e := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H r H' hT hc hE hA h8 hhb hr hs
  rw [hst] at hs
  simp only [exitS, Option.map_eq_some_iff] at hs
  obtain ⟨⟨vs, H2⟩, hs, he⟩ := hs
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  obtain ⟨σ', v, ev', hA', hR', hE', hCh, hM, h8', hb', hS, hsh⟩ :=
    hN hC hK2 Γ ks F F' es env ew σ sp H vs H2 (hT' Γ sk ks hT) hc hE hA h8 hhb hr hs
  exact ⟨σ', .inl v, ev', hA', hE', hCh, hM, h8', hb', .inl ⟨v, vs, rfl, rfl, hR', hS, hsh⟩⟩

theorem tail_cont {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} (hW : RsX cx K oc D)
    (hAll : ∀ n, NodeOK cx K oc D G n) (e : ParSpec.Nd) : TailOK cx K oc D G (ParSpec.Nd.cont e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H r H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | cont te =>
    simp only [st, contS, Option.map_eq_some_iff] at hs
    obtain ⟨⟨ua, H1⟩, hs, he⟩ := hs
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    -- the next state: a list of one item, closed at the state kinds
    rw [OwnSpec.chk_cont] at hc
    obtain ⟨⟨x1, x2⟩, hl, h⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨⟨yF, yE⟩, hf, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨σ1, v, esN, hesA, evl, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
      (lst_ok2 cx K oc D hC hK2 hW).2 e (fun n _ => hAll n) te hl hE hA h8 hhb hr hs
    simp only [List.nil_append] at hesA; subst hesA
    have hr1 : R2 oc.K x1 := hr.keep (item_keep hK2 hW te hl).1
    obtain ⟨hlP, hfc, hfb⟩ := fin_some hf
    simp only at hlP hfc hfb
    have mf := finC_mono _ _ _ _ hfc
    obtain ⟨hArgs, hown, hro⟩ := fin_args hR1 hE1 hr1 hS1 hM1 hfc hfb hlP (fun i e he => by simpa using hok i e he)
    exact ⟨σ1, .inr v, by simp [evF, evl, bind, Except.bind, pure, Except.pure], hA1, hE1.mono mf,
      hCh1.weak mf, hM1.trans mf, h81, hb1, .inr ⟨v, ua, rfl, rfl, hArgs, fun j l u a b c d => (hown j l u a b c).2 d, hro⟩⟩

theorem tr_mono {r : Nat} : ∀ (F F1 : List Bool) (es es1 : List Nat), OwnSpec.trK r F es = some (F1, es1) → Mono F F1
  | F, F1, [], es1, h => by
    simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact Mono.refl _
  | F, F1, e :: es, es1, h => by
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he; exact tr_mono _ _ _ _ h2
      · cases h
    · split at h
      · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he; exact tr_mono _ _ _ _ h2
      · split at h
        · obtain ⟨Fh, hc, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he
          exact (consume_spec hc).2.2.1.trans (tr_mono _ _ _ _ h2)
        · split at h
          · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he; exact tr_mono _ _ _ _ h2
          · cases h

theorem StOK.mono {σ σ' : AH} {Kk : List Nat} {F F1 F2 : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {P : List Nat} {st : List W} {ws : List UInt64} (m : Mono F1 F2) (h : StOK σ σ' Kk F F1 Γ env ew P st ws) :
    StOK σ σ' Kk F F2 Γ env ew P st ws :=
  ⟨h.1, fun j l u a b c d => by
    obtain ⟨j', l', x, y, z, w⟩ := h.2.1 j l u a b c d; exact ⟨j', l', x, ⟨y.1, m j' y.2⟩, z, w⟩, h.2.2⟩

theorem StOK.pre {σ σ2 σ' : AH} {Kk : List Nat} {F F2 F' : List Bool} {Γ : List (Option Kd)} {env : List W} {ew : Env}
    {P : List Nat} {st : List W} {ws : List UInt64} (hCh : Ch σ σ2 Γ F F2 env ew) (m1 : Mono F F2) (m2 : Mono F2 F')
    (h : StOK σ2 σ' Kk F2 F' Γ env ew P st ws) : StOK σ σ' Kk F F' Γ env ew P st ws :=
  ⟨h.1, fun j l u a b c hs => by
    by_cases hx : ∃ j l', Kn Γ j ∧ Cons F F2 j ∧ env[j]? = some (.b l') ∧ (ew j).toNat = u.toNat
    · obtain ⟨j, l', x, y, z, w⟩ := hx; exact ⟨j, l', x, ⟨y.1, m2 j y.2⟩, z, UInt64.toNat_inj.1 w⟩
    · have e2 := hCh _ hs fun s l' hk hc hl' hq => hx ⟨s, l', hk, hc, hl', hq⟩
      obtain ⟨j, l', x, y, z, w⟩ := h.2.1 j l u a b c (by rw [e2]; exact hs)
      exact ⟨j, l', x, ⟨live_of_mono m1 y.1, y.2⟩, z, w⟩, h.2.2⟩

theorem join_nil_r {t k : List Nat} (h : OwnSpec.join t [] = some k) : k = t := by
  unfold OwnSpec.join at h
  split at h
  · simp only [Option.some.injEq] at h; subst_vars; rfl
  · simp at h; exact h.symm

theorem tail_ite (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D)
    (hAll : ∀ n, NodeOK cx K oc D G n) (c : Nat) (a b t e : ParSpec.Nd) (iht : TailOK cx K oc D G t)
    (ihe : TailOK cx K oc D G e) : TailOK cx K oc D G (ParSpec.Nd.ite c a b t e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H r H' hT hc hE hA h8 hhb hr hs
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    simp only [Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
    cases hsig : sigS c a b with
    | some q =>
    obtain ⟨s, s'⟩ := q
    obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
    simp only [st, hsig, ifTS, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u, H⟩, hp, hrest⟩ := hs
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    simp only [pairS, Option.bind_eq_some_iff] at hp
    obtain ⟨⟨ua, H1⟩, hsa, ⟨ub, H2'⟩, hsb, hpe⟩ := hp
    obtain ⟨rfl, rfl⟩ := localS_some 1 s hsa
    simp only [rightS_loc1, Option.some.injEq, Prod.mk.injEq] at hsb; obtain ⟨rfl, rfl⟩ := hsb
    simp only [Option.some.injEq, Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append, List.nil_append] at hrest
    obtain ⟨fa, -, -, wa⟩ := chk_sigop hca
    obtain ⟨fb, -, -, wb⟩ := chk_sigop hcb
    have fy : y.1 = F := by rw [(two_spec hy).1, fb, fa]
    have hE2 : EnvI σ oc.K y.1 Γ env ew := fy ▸ hE
    have hCh2 : Ch σ σ Γ F y.1 env ew := fy ▸ Ch.refl _ _ _ _ _
    have hM2 : Mono F y.1 := fy ▸ Mono.refl _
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
    have mt := tr_mono _ _ _ _ h2
    have me := tr_mono _ _ _ _ h4
    have lt1 := tr_len _ _ _ _ h2
    have le1 := tr_len _ _ _ _ h4
    have ct := chk_len_tail hRs tt _ _ _ h1
    have ce := chk_len_tail hRs te _ _ _ h3
    by_cases hcmp : cmpF 3 (ew s) (ew s')
    · rw [ite_eq_left hcmp] at hrest
      have hev' : evF cx (ParSpec.Nd.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808)) (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) env = evF cx t env := by
        rw [hev, ite_eq_left (hcm.1 hcmp)]
      obtain ⟨σ3, out, evt, hA3, hE3, hCh3, hM3, h83, hb3, hout⟩ :=
        iht hC hK2 Γ sk ks _ _ _ env ew σ sp _ r H' tt h1 hE2 hA h8 hhb hry hrest
      have mo := mono_orF_l t1.1 e1.1
      refine ⟨σ3, out, by rw [hev']; exact evt, hA3, (hE3.mono mt).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (mt.trans mo),
        ((hM2.trans hM3).trans mt).trans mo, h83, hb3, ?_⟩
      rcases hout with ⟨v, vs, rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
      · left
        obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h2
        have sT := (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h2).2
        have kv := (evF_ok hC tt env hE.ty).2.1 v evt
        have lv : t0.2.length = ks.length := by rw [hR3.len.1, ← kOf_length, kv]
        have hk1 : ∀ x ∈ k, x ≤ 1 := by
          intro x hx
          by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj] at hx; exact r4 x hx
          · exact (resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by rcases ce with h | h <;> simp_all) hj).2 x hx
        refine ⟨v, vs, rfl, rfl, ?_, ?_, fun z hz => .inl (hk1 z hz)⟩
        · by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj]; exact ResI.mono mo hR4
          · exact ResI.mono mo (resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by rcases ce with h | h <;> simp_all) hj).1
        · refine Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo ?_)
          by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj]; exact sT
          · exact src_join hR4 sT r4 (tr_le1 _ _ _ _ h4) hj
      · exact .inr ⟨st', ws, rfl, rfl, StOK.pre hCh2 hM2 ((hM3.trans mt).trans mo) (StOK.mono (mt.trans mo) hst)⟩
    · rw [ite_eq_right hcmp] at hrest
      have hev' : evF cx (ParSpec.Nd.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808)) (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) env = evF cx e env := by
        rw [hev, ite_eq_right (fun h => hcmp (hcm.2 h))]
      obtain ⟨σ3, out, evt, hA3, hE3, hCh3, hM3, h83, hb3, hout⟩ :=
        ihe hC hK2 Γ sk ks _ _ _ env ew σ sp _ r H' te h3 hE2 hA h8 hhb hry hrest
      have mo := mono_orF_r t1.1 e1.1
      refine ⟨σ3, out, by rw [hev']; exact evt, hA3, (hE3.mono me).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (me.trans mo),
        ((hM2.trans hM3).trans me).trans mo, h83, hb3, ?_⟩
      rcases hout with ⟨v, vs, rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
      · left
        obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h4
        have sT := (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h4).2
        have kv := (evF_ok hC te env hE.ty).2.1 v evt
        have lv : e0.2.length = ks.length := by rw [hR3.len.1, ← kOf_length, kv]
        have hjr : OwnSpec.join t1.2 e1.2 = some k → (t1.2 = [] ∧ k = e1.2) ∨ (t1.2.length = e1.2.length) := by
          intro hj'
          by_cases h0 : t1.2 = []
          · rw [h0] at hj'; unfold OwnSpec.join at hj'; simp at hj'; exact .inl ⟨h0, hj'.symm⟩
          · rcases ct with h | h
            · exact absurd (List.length_eq_zero_iff.1 (by rw [lt1, h]; rfl)) h0
            · exact .inr (by omega)
        have hk1 : ∀ x ∈ k, x ≤ 1 := by
          intro x hx
          rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact r4 x hx
          · exact (resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 hl hj).2 x hx
        refine ⟨v, vs, rfl, rfl, ?_, ?_, fun z hz => .inl (hk1 z hz)⟩
        · rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact ResI.mono mo hR4
          · exact ResI.mono mo (resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 hl hj).1
        · refine Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo ?_)
          rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact sT
          · exact src_join_r hR4 sT (tr_le1 _ _ _ _ h2) r4 hj
      · exact .inr ⟨st', ws, rfl, rfl, StOK.pre hCh2 hM2 ((hM3.trans me).trans mo) (StOK.mono (me.trans mo) hst)⟩

    | none =>
    simp only [st, hsig, ifTS, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u, H2⟩, hp, hrest⟩ := hs
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    obtain ⟨σ2, x1, x2, eva, evb, rfl, hA2, hE2, hCh2, hM2, h82, hb2⟩ :=
      operands2 (hAll a) (hAll b) hC hK2 hW ta tb hca hcb hy hE hA h8 hhb hr hp
    have hev : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
      evF_ite_w hc12 eva evb
    simp only at hrest
    have mt := tr_mono _ _ _ _ h2
    have me := tr_mono _ _ _ _ h4
    have lt1 := tr_len _ _ _ _ h2
    have le1 := tr_len _ _ _ _ h4
    have ct := chk_len_tail hRs tt _ _ _ h1
    have ce := chk_len_tail hRs te _ _ _ h3
    by_cases hcmp : cmpF c x1 x2
    · rw [ite_eq_left hcmp] at hrest
      have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = evF cx t env := by
        rw [hev, ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)]
      obtain ⟨σ3, out, evt, hA3, hE3, hCh3, hM3, h83, hb3, hout⟩ :=
        iht hC hK2 Γ sk ks _ _ _ env ew σ2 sp H2 r H' tt h1 hE2 hA2 h82 hb2 hry hrest
      have mo := mono_orF_l t1.1 e1.1
      refine ⟨σ3, out, by rw [hev']; exact evt, hA3, (hE3.mono mt).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (mt.trans mo),
        ((hM2.trans hM3).trans mt).trans mo, h83, hb3, ?_⟩
      rcases hout with ⟨v, vs, rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
      · left
        obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h2
        have sT := (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h2).2
        have kv := (evF_ok hC tt env hE.ty).2.1 v evt
        have lv : t0.2.length = ks.length := by rw [hR3.len.1, ← kOf_length, kv]
        have hk1 : ∀ x ∈ k, x ≤ 1 := by
          intro x hx
          by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj] at hx; exact r4 x hx
          · exact (resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by rcases ce with h | h <;> simp_all) hj).2 x hx
        refine ⟨v, vs, rfl, rfl, ?_, ?_, fun z hz => .inl (hk1 z hz)⟩
        · by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj]; exact ResI.mono mo hR4
          · exact ResI.mono mo (resI_join hR4 r4 (tr_le1 _ _ _ _ h4) (by rcases ce with h | h <;> simp_all) hj).1
        · refine Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo ?_)
          by_cases h0 : e1.2 = []
          · rw [h0] at hj; rw [join_nil_r hj]; exact sT
          · exact src_join hR4 sT r4 (tr_le1 _ _ _ _ h4) hj
      · exact .inr ⟨st', ws, rfl, rfl, StOK.pre hCh2 hM2 ((hM3.trans mt).trans mo) (StOK.mono (mt.trans mo) hst)⟩
    · rw [ite_eq_right hcmp] at hrest
      have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = evF cx e env := by
        rw [hev, ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))]
      obtain ⟨σ3, out, evt, hA3, hE3, hCh3, hM3, h83, hb3, hout⟩ :=
        ihe hC hK2 Γ sk ks _ _ _ env ew σ2 sp H2 r H' te h3 hE2 hA2 h82 hb2 hry hrest
      have mo := mono_orF_r t1.1 e1.1
      refine ⟨σ3, out, by rw [hev']; exact evt, hA3, (hE3.mono me).mono mo, (Ch.trans hCh2 hCh3 hM2 hM3).weak (me.trans mo),
        ((hM2.trans hM3).trans me).trans mo, h83, hb3, ?_⟩
      rcases hout with ⟨v, vs, rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
      · left
        obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE3 h4
        have sT := (tr_src _ _ _ _ _ _ hR3 hM3 hS3 h4).2
        have kv := (evF_ok hC te env hE.ty).2.1 v evt
        have lv : e0.2.length = ks.length := by rw [hR3.len.1, ← kOf_length, kv]
        have hjr : OwnSpec.join t1.2 e1.2 = some k → (t1.2 = [] ∧ k = e1.2) ∨ (t1.2.length = e1.2.length) := by
          intro hj'
          by_cases h0 : t1.2 = []
          · rw [h0] at hj'; unfold OwnSpec.join at hj'; simp at hj'; exact .inl ⟨h0, hj'.symm⟩
          · rcases ct with h | h
            · exact absurd (List.length_eq_zero_iff.1 (by rw [lt1, h]; rfl)) h0
            · exact .inr (by omega)
        have hk1 : ∀ x ∈ k, x ≤ 1 := by
          intro x hx
          rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact r4 x hx
          · exact (resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 hl hj).2 x hx
        refine ⟨v, vs, rfl, rfl, ?_, ?_, fun z hz => .inl (hk1 z hz)⟩
        · rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact ResI.mono mo hR4
          · exact ResI.mono mo (resI_join_r hR4 (tr_le1 _ _ _ _ h2) r4 hl hj).1
        · refine Src.pre hCh2 hM2 ((hM3.trans m4).trans mo) (Src.mono mo ?_)
          rcases hjr hj with ⟨-, rfl⟩ | hl
          · exact sT
          · exact src_join_r hR4 sT (tr_le1 _ _ _ _ h2) r4 hj
      · exact .inr ⟨st', ws, rfl, rfl, StOK.pre hCh2 hM2 ((hM3.trans me).trans mo) (StOK.mono (me.trans mo) hst)⟩

theorem tail_let (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D)
    (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (ihb : TailOK cx K oc D G b) :
    TailOK cx K oc D G (ParSpec.Nd.letE s w v b) := by
  intro hC hK2 Γ sk ks F F' es env ew σ sp H rr H' hT hc hE hA h8 hhb hr hs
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
      simp only [st, letTS, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨r, H1⟩, hsv, hsb⟩ := hs
      obtain ⟨σ1, x, evv, hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, hsh1⟩ :=
        hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r H1 hv htv hcv hE hA h8 hhb hr hsv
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
      obtain ⟨σ2, out, evb, hA2, hE3, hCh3, hM3, h83, hb3, hout⟩ :=
        ihb hC hK2 _ sk ks _ _ _ _ _ σ1 sp H1 rr H' hb hcb hEb hA1 h81 hb1 hrv hsb
      have m4 := tr_mono _ _ _ _ htr2
      have P := let_outer (r := r) (ew := ew) hxl htv hsl hel hfr
      have mF1 : Mono F v1.1 := hM1.trans m2
      have mG : Mono v1.1 F' := hM3.trans m4
      have S1 := let_src1 (σ := σ) hR2 hS2 hv12 r2 (body_r2 hK2 hW hb hrv hcb htr2) hxl hsK htv hsl hel mF1 mG
      have hCh1' := hCh1.weak m2
      have hev : evF cx (ParSpec.Nd.letE s w v b) env = .ok out := by
        simp only [evF, evv, val, bind, Except.bind]; rw [ite_eq_left hxl]; simp only [hss]; exact evb
      refine ⟨σ2, out, hev, hA2, envI_restrict P (hE3.mono m4) hel hE.ty, ?_, mF1.trans mG, h83, hb3, ?_⟩
      · intro a ha hn
        have e1 : σ1 a = σ a := hCh1' a ha fun t l kt ct et => hn t l kt ⟨ct.1, mG t ct.2⟩ et
        rw [← e1]
        refine hCh3 a (by rw [e1]; exact ha) fun t l kt ct et hq => ?_
        obtain ⟨j, l', kj, cj, ej, wj⟩ := S1 t l kt et (by rw [hq]; exact ha) ⟨ct.1, m4 t ct.2⟩
        exact hn j l' kj cj ej (by rw [wj]; exact hq)
      · -- the outer-frame image of an owned block's source
        have back : ∀ u, (σ u.toNat).isSome → ((σ1 u.toNat).isSome → ∃ j l', Kn (setK Γ s tv) j ∧ Cons v1.1 F' j ∧
            (env.take s ++ x ++ env.drop (s + x.length))[j]? = some (.b l') ∧ setW ew s w r j = u) →
            ∃ j l', Kn Γ j ∧ Cons F F' j ∧ env[j]? = some (.b l') ∧ ew j = u := by
          intro u hu H
          by_cases hx : ∃ j l', Kn Γ j ∧ Cons F v1.1 j ∧ env[j]? = some (.b l') ∧ (ew j).toNat = u.toNat
          · obtain ⟨j, l', a, c, d, e⟩ := hx; exact ⟨j, l', a, ⟨c.1, mG j c.2⟩, d, UInt64.toNat_inj.1 e⟩
          · have e2 := hCh1' _ hu fun t l' kt ct et hq => hx ⟨t, l', kt, ct, et, hq⟩
            obtain ⟨j, l', kj, cj, ej, wj⟩ := H (by rw [e2]; exact hu)
            obtain ⟨j', l'', a, c, d, e⟩ := S1 j l' kj ej (by rw [wj]; exact hu) cj
            exact ⟨j', l'', a, c, d, by rw [e, wj]⟩
        rcases hout with ⟨y, vs, rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
        · left
          obtain ⟨m4', hR4, r4, -, -⟩ := tr_spec hK2 _ y vs _ _ _ hR3 hE3 htr2
          obtain ⟨-, hS4⟩ := tr_src _ _ _ _ _ _ hR3 hM3 hS3 htr2
          exact ⟨y, vs, rfl, rfl, resI_restrict P hR4 (fun e he => by have := r4 e he; omega),
            Src.imp (fun u hu H => back u hu (fun h => H h)) hS4, fun z hz => .inl (r4 z hz)⟩
        · right
          refine ⟨st', ws, rfl, rfl, hst.1, fun j l u a b c hu => back u hu fun h => ?_, fun j l u a b c => ?_⟩
          · obtain ⟨j', l', kj, cj, ej, wj⟩ := hst.2.1 j l u a b c h
            exact ⟨j', l', kj, ⟨cj.1, m4 j' cj.2⟩, ej, wj⟩
          · obtain ⟨k, l', kk, k2, ek, wk⟩ := hst.2.2 j l u a b c
            rcases rng s w k with ho | ⟨i, hi, rfl⟩
            rotate_left
            · -- a `let` slot that is another name for a read-only slot
              have e' : v1.2[i]? = some 2 := by
                rw [hv12, List.getElem?_take_of_lt hi, List.getElem?_drop, ← k2,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s + i < oc.K.length by omega)]
                rfl
              have hrl := hR2.len
              rw [ss_in (by omega) (by omega)] at ek
              obtain ⟨k', kn', k2', ek', wk'⟩ := ro i _ _ e' ek
                (by rw [List.getElem?_eq_getElem (show i < r.length by omega)])
              refine ⟨k', l', kn', k2', ek', ?_⟩
              rw [wk', ← wk, setW_in _ _ _ _ _ hi, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show i < r.length by omega)]; rfl
            obtain ⟨kd, hkd⟩ := kk
            refine ⟨k, l', ⟨kd, by rw [← setK_get_out (Γ := Γ) (s := s) (ks := tv) (by omega) k (by omega), hkd]⟩, k2,
              by rw [← ss_out (x := x) (s := s) (by omega) (by omega)]; exact ek, ?_⟩
            rw [← wk, setW_out _ _ _ _ _ ho]
    · cases hc

theorem tail_loop (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (z s : ParSpec.Nd) :
    TailOK cx K oc D G (ParSpec.Nd.loop z s) := by
  intro _ _ Γ sk ks F F' es env ew σ sp H r H' _ hc
  simp [OwnSpec.chk] at hc

/-- **tail mode, every node** -/
theorem tail_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) : ∀ e : ParSpec.Nd, TailOK cx K oc D G e
  | .ite c a b t e => tail_ite cx K oc D hRs hW (node_all cx K oc D hRs hW hX hCR) c a b t e
      (tail_all cx K oc D hRs hW hX hCR t) (tail_all cx K oc D hRs hW hX hCR e)
  | .letE s w v b => tail_let cx K oc D hW s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (tail_all cx K oc D hRs hW hX hCR b)
  | .cont e => tail_cont hW (node_all cx K oc D hRs hW hX hCR) e
  | .loop z s => tail_loop cx K oc D z s
  | .const v => tail_exit (node_all cx K oc D hRs hW hX hCR _) (fun _ _ _ h => by cases h; exact .const)
      (fun _ _ _ => by simp only [st])
  | .loc s w => tail_exit (node_all cx K oc D hRs hW hX hCR _) (fun _ _ _ h => by cases h with | loc hk => exact .loc hk)
      (fun _ _ _ => by simp only [st])
  | .bin op a b => tail_exit (node_all cx K oc D hRs hW hX hCR _)
      (fun _ _ _ h => by cases h with | bin o1 ta tb => exact .bin o1 ta tb) (fun _ _ _ => by simp only [st])
  | .pair cs => tail_exit (node_all cx K oc D hRs hW hX hCR _)
      (fun _ _ _ h => by cases h with | pair tl => exact .pair tl) (fun _ _ _ => by simp only [st])
  | .call i as => tail_exit (node_all cx K oc D hRs hW hX hCR _)
      (fun _ _ _ h => by cases h with | call tl hd hgi => exact .call tl hd hgi) (fun _ _ _ => by simp only [st])
  | .prim p as => tail_exit (node_all cx K oc D hRs hW hX hCR _)
      (fun _ _ _ h => by cases h with | prim tl hp hn => exact .prim tl hp hn) (fun _ _ _ => by simp only [st])

/- [MainBridge13] the SemF ⇐ sv bridge — the fuel loop (E's `loopGo` ↔ `SemF`'s `loopRun`). -/
/-- tail mode kills only owned slots too -/
theorem chk_keep_tail {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) {Γ S e ks}
    (h : TyG D G True Γ S e ks) (F F' : List Bool) (es : List Nat) (hc : OwnSpec.chk oc e F = some (F', es)) :
    Keep oc.K F F' ∧ TagsOK oc.K es := chk_keepS hK2 hW h F F' es hc

/-- a slot killed from all-live flags is owned -/
theorem cons_owned {Kk : List Nat} {F F' : List Bool} (hk : Keep Kk F F') {j : Nat} (hc : Cons F F' j) :
    Kk.getD j 0 = 1 := by
  refine Classical.byContradiction fun h => ?_
  have := hk j h hc.2; rw [hc.1] at this; cases this

/-! ## the def-level frame: blocks that existed at the call and are not owned arguments' stay -/

def Frame0 (σ0 σ : AH) (OA : UInt64 → Prop) : Prop :=
  ∀ a, (σ0 a).isSome → (∀ u, OA u → u.toNat ≠ a) → σ a = σ0 a

/-- owned slots hold blocks fresh since the call or owned arguments' -/
def OwnSt (σ0 : AH) (OA : UInt64 → Prop) (Kk : List Nat) (Γ : List (Option Kd)) (env : List W) (ew : Env) : Prop :=
  ∀ j l, Kn Γ j → Kk.getD j 0 = 1 → env[j]? = some (.b l) → σ0 (ew j).toNat = none ∨ OA (ew j)

/-- results in the callee contract's form -/
def ResR (σ0 σ' : AH) (OA : UInt64 → Prop) (R : List Nat) (v : List W) (vs : List UInt64) : Prop :=
  v.length = R.length ∧ vs.length = R.length ∧
  (∀ (j e : Nat) (x : W) (u : UInt64), R[j]? = some e → v[j]? = some x → vs[j]? = some u → VR σ' x u ∧
    (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → σ0 u.toNat = none ∨ OA u)) ∧
  (∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → R[j]? = some 1 → R[j']? = some 1 →
    v[j]? = some (W.b l) → v[j']? = some (W.b l') → vs[j]? = some u → vs[j']? = some u' → u ≠ u')

/-- a block of the caller that is no longer there was handed over: nothing else is ever given back -/
theorem Frame0.gone {σ0 σ : AH} {OA : UInt64 → Prop} (h : Frame0 σ0 σ OA) {u : UInt64} (hs : ¬ (σ u.toNat).isSome) :
    σ0 u.toNat = none ∨ OA u := by
  refine Classical.byContradiction fun hc => ?_
  have h0 : (σ0 u.toNat).isSome := by cases e : σ0 u.toNat with | none => exact absurd (.inl e) hc | some _ => rfl
  refine hs (by rw [h _ h0 fun w hw e => hc (.inr (by rw [← UInt64.toNat_inj.1 e]; exact hw))]; exact h0)

theorem frame_step {σ0 σ σ' : AH} {OA : UInt64 → Prop} {Kk : List Nat} {Γ : List (Option Kd)} {F0 Fx : List Bool}
    {env : List W} {ew : Env} (hF : Frame0 σ0 σ OA) (hCh : Ch σ σ' Γ F0 Fx env ew) (hk : Keep Kk F0 Fx)
    (hO : OwnSt σ0 OA Kk Γ env ew) : Frame0 σ0 σ' OA := by
  intro a ha hn
  have e1 := hF a ha hn
  rw [← e1]
  refine hCh a (by rw [e1]; exact ha) fun t l kt ct et hq => ?_
  rcases hO t l kt (cons_owned hk ct) et with h | h
  · rw [← hq, h] at ha; cases ha
  · exact hn _ h hq

theorem res_step {σ0 σ σ' : AH} {OA : UInt64 → Prop} {Kk : List Nat} {Γ : List (Option Kd)} {F0 Fx : List Bool}
    {env : List W} {ew : Env} {R : List Nat} {v : List W} {vs : List UInt64} (hR : ResI σ' Kk Fx Γ env ew R v vs)
    (h1 : ∀ e ∈ R, e ≤ 1) (hS : Src σ Γ F0 Fx env ew R v vs) (hk : Keep Kk F0 Fx) (hO : OwnSt σ0 OA Kk Γ env ew)
    (hFr : Frame0 σ0 σ OA) : ResR σ0 σ' OA R v vs := by
  have ln := hR.len
  refine ⟨ln.1.symm, by omega, fun j e x u he hx hu => ?_, fun j j' l l' u u' hne a b c d f g => ?_⟩
  · obtain ⟨c1, c2, -⟩ := resI_idx j hR he hx hu
    have := h1 e (List.mem_of_getElem? he)
    refine ⟨c1 (by omega), c2, fun e1 l hl => ?_⟩
    subst hl
    by_cases hs : (σ u.toNat).isSome
    · obtain ⟨i, l', ki, ci, ei, wi⟩ := src_idx j hS (by rw [he, e1]) hx hu hs
      rw [← wi]; exact hO i l' ki (cons_owned hk ci) ei
    · exact hFr.gone hs
  · rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact resI_pair j j' hR h a b c d f g
    · exact Ne.symm (resI_pair j' j hR h b a d c g f)

/-! ## the loop counter (slot 0) -/

theorem envI_slot0 {σ : AH} {Kk : List Nat} {F : List Bool} {Γ : List (Option Kd)} {x : W} {env : List W} {ew ew' : Env}
    (hE : EnvI σ Kk F Γ (x :: env) ew) {y : UInt64} (hΓ : Γ[0]? = some (some .w)) (h0 : ew' 0 = y)
    (hk : ∀ k, k ≠ 0 → ew' k = ew k) : EnvI σ Kk F Γ (.w y :: env) ew' where
  len := by have := hE.len; simpa using this
  ty := by
    have t := hE.ty
    cases t with
    | cons r t' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hΓ
      exact .cons (fun k hk => by rw [hΓ] at hk; cases hk; rfl) t'
  val k kn hr := by
    rcases k with _ | k
    · exact ⟨.w y, rfl, by simp [VR, h0], fun _ => ⟨y, rfl⟩⟩
    · obtain ⟨z, hz, vr, wd⟩ := hE.val (k + 1) kn hr
      exact ⟨z, hz, by rw [hk (k + 1) (by omega)]; exact vr, wd⟩
  dist a b la lb hab ka kb k1 k0 da db ea eb := by
    rcases a with _ | a
    · cases ea
    rcases b with _ | b
    · cases eb
    rw [hk (a + 1) (by omega), hk (b + 1) (by omega)]
    exact hE.dist (a + 1) (b + 1) la lb hab ka kb k1 k0 da db ea eb

/-! ## a CONTINUE re-establishes the loop head's frame invariant -/

theorem stD_get {Kk : List Nat} {npw i : Nat} (hi : i < npw - 1) (hl : npw ≤ Kk.length) :
    (OwnSpec.stD Kk npw)[i]? = some (if Kk.getD (1 + i) 0 = 2 then 3 else Kk.getD (1 + i) 0) := by
  simp only [OwnSpec.stD, List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_drop]
  rw [List.getElem?_eq_getElem (show 1 + i < Kk.length by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 + i < Kk.length by omega)]

theorem loopΓ_get (sk : List Kd) (m : Nat) :
    ∀ k, (some Kd.w :: sk.map some ++ List.replicate m none)[k]? =
      if k = 0 then some (some .w) else if k < 1 + sk.length then (sk[k - 1]?).map some
      else if k < 1 + sk.length + m then some none else none := by
  intro k
  rcases k with _ | k
  · simp
  · simp only [List.cons_append, List.getElem?_cons_succ, Nat.succ_ne_zero, ite_false]
    by_cases h1 : k < sk.length
    · rw [List.getElem?_append_left (by simpa using h1), ite_eq_left (by omega)]; simp
    · rw [List.getElem?_append_right (by simp; omega), ite_eq_right (by omega)]
      simp only [List.length_map, List.getElem?_replicate]
      by_cases h2 : k - sk.length < m
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem envI_cont {σ : AH} {Kk : List Nat} {F : List Bool} {sk : List Kd} {m : Nat} {env1 st : List W} {ew1 : Env}
    {ws : List UInt64} (hlen : Kk.length = 1 + sk.length + m)
    (ht : EnvOK env1 (some Kd.w :: sk.map some ++ List.replicate m none)) (h0 : env1[0]? = some (.w (ew1 0)))
    (hk : kOf st = sk) (hA : ArgsR σ (OwnSpec.stD Kk (1 + sk.length)) st ws) :
    EnvI σ Kk F (some Kd.w :: sk.map some ++ List.replicate m none) (env1.take 1 ++ st ++ env1.drop (1 + st.length))
      (setW ew1 1 sk.length ws) := by
  have hst : st.length = sk.length := by rw [← hk, kOf_length]
  have hl1 := ht.length_eq
  simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate] at hl1
  obtain ⟨env', e1, he'⟩ := setSlots_ok (vs := st) (s := 1) ht (by simp; omega)
  have he2 : env' = env1.take 1 ++ st ++ env1.drop (1 + st.length) := by
    simp only [setSlots] at e1; rw [ite_eq_left (by omega)] at e1; cases e1; rfl
  subst he2
  rw [hk, setK_loop1] at he'
  have hP : ∀ i, i < sk.length → (OwnSpec.stD Kk (1 + sk.length))[i]? =
      some (if Kk.getD (1 + i) 0 = 2 then 3 else Kk.getD (1 + i) 0) := fun i hi => stD_get (by omega) (by omega)
  have hkn : ∀ k, Kn (some Kd.w :: sk.map some ++ List.replicate m none) k → k < 1 + sk.length := by
    intro k ⟨kd, h⟩
    rw [loopΓ_get] at h
    by_cases a : k = 0
    · omega
    · rw [ite_eq_right a] at h
      by_cases b : k < 1 + sk.length
      · exact b
      · rw [ite_eq_right b] at h; split at h <;> simp at h
  refine ⟨he'.length_eq, he', fun k kn hr => ?_, fun a b la lb hab ka kb k1 k0 da db ea eb => ?_⟩
  · have hk1 := hkn k kn
    rcases k with _ | i
    · refine ⟨.w (ew1 0), by rw [ss_out (by omega) (by omega)]; exact h0, by simp [VR, setW], fun _ => ⟨_, rfl⟩⟩
    · have hi : i < sk.length := by omega
      have e' : (env1.take 1 ++ st ++ env1.drop (1 + st.length))[i + 1]? = st[i]? := by
        rw [show i + 1 = 1 + i by omega]; exact ss_in (by omega) (by omega)
      obtain ⟨x, hx⟩ : ∃ x, st[i]? = some x := ⟨st[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have hw : ws.length = sk.length := by
        have := hA.2.1; rw [this]; simp [OwnSpec.stD]; omega
      obtain ⟨u, hu⟩ : ∃ u, ws[i]? = some u := ⟨ws[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have ew' : setW ew1 1 sk.length ws (i + 1) = u := by
        rw [show i + 1 = 1 + i by omega, setW_in _ _ _ _ _ hi, List.getD_eq_getElem?_getD, hu]; rfl
      refine ⟨x, by rw [e', hx], by rw [ew']; exact hA.2.2.1 i x u hx hu, fun h0' => ?_⟩
      have := hP i hi
      rw [show 1 + i = i + 1 by omega, h0'] at this
      exact hA.2.2.2.1 i x (by simpa using this) hx
  · have ha := hkn a ka
    have hb := hkn b kb
    rcases a with _ | a
    · rw [ss_out (by omega) (by omega), h0] at ea; cases ea
    rcases b with _ | b
    · rw [ss_out (by omega) (by omega), h0] at eb; cases eb
    have ea' : st[a]? = some (.b la) := by
      rw [show a + 1 = 1 + a by omega, ss_in (by omega) (by omega)] at ea; exact ea
    have eb' : st[b]? = some (.b lb) := by
      rw [show b + 1 = 1 + b by omega, ss_in (by omega) (by omega)] at eb; exact eb
    have hw : ws.length = sk.length := by
      have := hA.2.1; rw [this]; simp [OwnSpec.stD]; omega
    have pa := hP a (by omega)
    rw [show 1 + a = a + 1 by omega, k1] at pa
    simp only [show (1 : Nat) ≠ 2 by decide, ite_false] at pa
    rw [show a + 1 = 1 + a by omega, show b + 1 = 1 + b by omega, setW_in _ _ _ _ _ (by omega),
      setW_in _ _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show a < ws.length by omega), List.getElem?_eq_getElem (show b < ws.length by omega)]
    exact hA.2.2.2.2 a b la lb ws[a] ws[b] (by omega) pa ea' eb' (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _)

/-! ## the loop -/

theorem dec_word {a : UInt64} {N : Nat} (h : a.toNat = N + 1) : a - 1 = UInt64.ofNat N := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub, h]
  simp [UInt64.toNat_ofNat']
  have : N + 1 < 2 ^ 64 := h ▸ a.toNat_lt
  omega

/-- the loop head's invariant (relative to the call's heap `σ0` and owned-argument blocks `OA`) -/
structure LI (σ0 : AH) (OA : UInt64 → Prop) (Kk : List Nat) (Γ0 : List (Option Kd)) (F0 : List Bool) (hb κ : Nat)
    (σ : AH) (H : Hp) (env : List W) (ew : Env) : Prop where
  E : EnvI σ Kk F0 Γ0 env ew
  A : AHeap hb κ H σ
  t8 : H.top % 8 = 0
  tb : hb ≤ H.top
  Fr : Frame0 σ0 σ OA
  Os : OwnSt σ0 OA Kk Γ0 env ew

theorem r2_init {Kk : List Nat} {n : Nat} (hl : Kk.length = n) : R2 Kk (List.replicate n false) := by
  intro s hs
  have : s < Kk.length := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hs; simp at hs
  simp [OwnSpec.dead, List.getD_eq_getElem?_getD, show s < n by omega]

theorem loop_run (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D)
    (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    {sk : List Kd} {m : Nat} {ks : List Kd} {z s : ParSpec.Nd} {z0 z1 s0 s1 : List Bool × List Nat} {R : List Nat}
    (hlen : oc.K.length = 1 + sk.length + m) (hp : K.p = 1 + sk.length) (hnpw : oc.npw = 1 + sk.length)
    (tz : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) none z ks)
    (ts : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) (some sk) s ks)
    (hz0 : OwnSpec.chk oc z (List.replicate (1 + sk.length + m) false) = some z0) (hz1 : OwnSpec.tr z0.1 z0.2 = some z1)
    (hs0 : OwnSpec.chk oc s (List.replicate (1 + sk.length + m) false) = some s0) (hs1 : OwnSpec.tr s0.1 s0.2 = some s1)
    (hj : OwnSpec.join z1.2 s1.2 = some R) (σ0 : AH) (OA : UInt64 → Prop) (sp : Nat) (vs : List UInt64) (H' : Hp) :
    ∀ N σ H env ew, LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
      (List.replicate (1 + sk.length + m) false) K.hb K.κ σ H env ew → (ew 0).toNat = N → env[0]? = some (.w (ew 0)) →
      loopGo K.p (st K z) (st K s) sp N ew H = some (vs, H') →
      ∃ σ' v, loopRun (evF cx z) (evF cx s) N env = .ok v ∧ AHeap K.hb K.κ H' σ' ∧ H'.top % 8 = 0 ∧ K.hb ≤ H'.top ∧
        Frame0 σ0 σ' OA ∧ ResR σ0 σ' OA R v vs := by
  have hr0 := r2_init (Kk := oc.K) hlen
  obtain ⟨kz0, tz0⟩ := chk_keep hK2 hW tz rfl _ _ _ hz0
  obtain ⟨kz1, lz1⟩ := tr_keep _ _ _ _ tz0 hz1
  obtain ⟨ks0, ts0⟩ := chk_keep_tail hK2 hW ts _ _ _ hs0
  obtain ⟨ks1, ls1⟩ := tr_keep _ _ _ _ ts0 hs1
  have lz : z1.2.length = ks.length := by rw [tr_len _ _ _ _ hz1]; exact chk_len hRs tz rfl _ _ _ hz0
  have ls : s1.2 = [] ∨ s1.2.length = ks.length := by
    rw [← List.length_eq_zero_iff, tr_len _ _ _ _ hs1, List.length_eq_zero_iff]; exact chk_len_tail hRs ts _ _ _ hs0
  intro N
  induction N with
  | zero =>
    intro σ H env ew hI h0 he0 hg
    have hz : ew 0 = 0 := UInt64.toNat_inj.1 (by simpa using h0)
    rw [loopGo, ite_eq_left hz, st_none K tz rfl] at hg
    simp only [exitS, Option.bind_eq_some_iff, Option.map_eq_some_iff, exitOnly] at hg
    obtain ⟨⟨r, H2⟩, ⟨⟨vs', H3⟩, hsv, he⟩, hx⟩ := hg
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨hx1, hx2⟩ := hx; subst vs' H3
    obtain ⟨σ', v, evz, hA', hR, hE', hCh, hM, h8', hb', hS, -⟩ :=
      node_all cx K oc D hRs hW hX hCR z hC hK2 _ ks _ _ _ env ew σ sp H vs H' tz hz0 hI.E hI.A hI.t8 hI.tb hr0 hsv
    obtain ⟨m2, hR2, r2, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR hE' hz1
    obtain ⟨-, hS2⟩ := tr_src _ _ _ _ _ _ hR hM hS hz1
    have hRR : ResI σ' oc.K z1.1 (some Kd.w :: sk.map some ++ List.replicate m none) env ew R v vs ∧
        ∀ x ∈ R, x ≤ 1 := by
      by_cases h0 : s1.2 = []
      · rw [h0] at hj; rw [join_nil_r hj]; exact ⟨hR2, r2⟩
      · exact resI_join hR2 r2 (tr_le1 _ _ _ _ hs1) (by rcases ls with h | h <;> simp_all) hj
    have hSR : Src σ (some Kd.w :: sk.map some ++ List.replicate m none) (List.replicate (1 + sk.length + m) false)
        z1.1 env ew R v vs := by
      by_cases h0 : s1.2 = []
      · rw [h0] at hj; rw [join_nil_r hj]; exact hS2
      · exact src_join hR2 hS2 r2 (tr_le1 _ _ _ _ hs1) hj
    have kz := kz0.trans kz1
    exact ⟨σ', v, by simp [loopRun, evz, val], hA', h8', hb', 
      frame_step hI.Fr (hCh.weak m2) kz hI.Os, res_step hRR.1 hRR.2 hSR kz hI.Os hI.Fr⟩
  | succ N ih =>
    intro σ H env ew hI h0 he0 hg
    have hnz : ew 0 ≠ 0 := fun q => by rw [q] at h0; simp at h0
    rw [loopGo, ite_eq_right hnz] at hg
    simp only [Option.bind_eq_some_iff] at hg
    obtain ⟨⟨r, H2⟩, hss, hrest⟩ := hg
    -- the decremented frame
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
    obtain ⟨σ2, out, evs, hA2, hE2, hCh2, hM2, h82, hb2, hout⟩ :=
      tail_all cx K oc D hRs hW hX hCR s hC hK2 _ sk ks _ _ _ _ _ σ sp H r H2 ts hs0 hE1 hI.A hI.t8 hI.tb hr0 hss
    have hss1 : setSlots (x0 :: tl) 0 [.w (UInt64.ofNat N)] = .ok (.w (UInt64.ofNat N) :: tl) := by
      simp [setSlots]
    have hFr := frame_step hI.Fr hCh2 ks0 hO1
    rcases hout with ⟨v, vs', rfl, rfl, hR3, hS3, -⟩ | ⟨st', ws, rfl, rfl, hst⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrest; obtain ⟨hx1, hx2⟩ := hrest; subst vs' H2
      obtain ⟨m4, hR4, r4, -, -⟩ := tr_spec hK2 _ v vs _ _ _ hR3 hE2 hs1
      obtain ⟨-, hS4⟩ := tr_src _ _ _ _ _ _ hR3 hM2 hS3 hs1
      have kv := (evF_ok hC ts _ hE1.ty).2.1 v evs
      have lv : s1.2.length = ks.length := by rw [tr_len _ _ _ _ hs1, hR3.len.1, ← kOf_length, kv]
      obtain ⟨hRR, hR1⟩ := resI_join_r hR4 (tr_le1 _ _ _ _ hz1) r4 (by omega) hj
      have hSR := src_join_r hR4 hS4 (tr_le1 _ _ _ _ hz1) r4 hj
      refine ⟨σ2, v, ?_, hA2, h82, hb2, hFr, res_step hRR hR1 hSR (ks0.trans ks1) hO1 hI.Fr⟩
      simp [loopRun, hss1, evs, bind, Except.bind, pure, Except.pure]
    · -- CONTINUE: the next head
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
      simp only at hrest
      rw [show K.p - 1 = sk.length by omega] at hrest
      have hw0 : setW (decE ew) 1 sk.length ws 0 = UInt64.ofNat N := by rw [setW_out _ _ _ _ _ (by omega), hdec]
      have hIn : LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
          (List.replicate (1 + sk.length + m) false) K.hb K.κ σ2 H2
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
      obtain ⟨σ', v, hlr, hA', h8', hb', hFr', hRR⟩ :=
        ih σ2 H2 _ _ hIn (by rw [hw0]; exact toNat_ofNat_lt (by have := (ew 0).toNat_lt; omega))
          (by simp [hw0]) hrest
      refine ⟨σ', v, ?_, hA', h8', hb', hFr', hRR⟩
      simp only [loopRun, hss1, evs, bind, Except.bind, hss2]; exact hlr

/- [MainBridge14] the SemF ⇐ sv bridge — one def meets the callee contract (`def_ok`). -/
theorem argEnv_get (p : Nat) (ws : List UInt64) (k : Nat) (hk : k < p) : argEnv p ws k = ws.getD k 0 := by
  simp [argEnv, hk]

/-- the frame invariant at a def's entry: parameters from related arguments, locals unknown -/
theorem def_envI {σ : AH} {Kk : List Nat} {F : List Bool} {pk : List Kd} {n : Nat} {args : List W} {ws : List UInt64}
    (hk : kOf args = pk) (hA : ArgsR σ (Kk.take pk.length) args ws) (hKl : Kk.length = pk.length + n) :
    EnvI σ Kk F (pk.map some ++ List.replicate n none) (args ++ List.replicate n (.w 0)) (argEnv pk.length ws) := by
  have ha : args.length = pk.length := by rw [← hk, kOf_length]
  have hw : ws.length = pk.length := by rw [hA.2.1]; simp; omega
  have hKn : ∀ k, Kn (pk.map some ++ List.replicate n none) k → k < pk.length := by
    intro k ⟨kd, h⟩
    refine Nat.lt_of_not_le fun hk => ?_
    rw [List.getElem?_append_right (by simpa using hk)] at h
    simp [List.getElem?_replicate] at h
  have hP : ∀ k, k < pk.length → (Kk.take pk.length)[k]? = some (Kk.getD k 0) := by
    intro k hk'
    rw [List.getElem?_take_of_lt hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hv : ∀ k, k < pk.length → (args ++ List.replicate n (W.w 0))[k]? = args[k]? := fun k hk' =>
    List.getElem?_append_left (by omega)
  have hu : ∀ k, k < pk.length → ws[k]? = some (argEnv pk.length ws k) := by
    intro k hk'
    rw [argEnv_get _ _ _ hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < ws.length by omega)]; rfl
  refine ⟨by simp; omega, by rw [← hk]; exact (f2_kOf args).append (envOK_rep n), fun k kn hr => ?_,
    fun a b la lb hab ka kb k1 k0 da db ea eb => ?_⟩
  · have hk' := hKn k kn
    obtain ⟨x, hx⟩ : ∃ x, args[k]? = some x := ⟨args[k]'(by omega), List.getElem?_eq_getElem _⟩
    refine ⟨x, by rw [hv k hk', hx], hA.2.2.1 k x _ hx (hu k hk'), fun h0 => hA.2.2.2.1 k x ?_ hx⟩
    rw [hP k hk', h0]
  · have ha' := hKn a ka
    have hb' := hKn b kb
    rw [hv a ha'] at ea; rw [hv b hb'] at eb
    exact hA.2.2.2.2 a b la lb _ _ hab (by rw [hP a ha', k1]) ea eb (hu a ha') (hu b hb')

theorem map_some_inj {α : Type} : ∀ (xs ys : List α) (a b : Nat),
    xs.map some ++ List.replicate a none = ys.map some ++ List.replicate b none → xs = ys ∧ a = b
  | [], [], a, b, h => by simp at h; exact ⟨rfl, h⟩
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨e, r⟩ := map_some_inj xs ys a b h.2; exact ⟨by rw [h.1, e], r⟩
  | [], y :: ys, a, b, h => by
    cases a with
    | zero => simp at h
    | succ a => simp [List.replicate_succ] at h
  | x :: xs, [], a, b, h => by
    cases b with
    | zero => simp at h
    | succ b => simp [List.replicate_succ] at h

/-- turning the loop/body results into the callee contract -/
theorem defR_of {σ σ' : AH} {P R : List Nat} {args : List W} {ws rs : List UInt64} {v : List W}
    (hRR : ResR σ σ' (fun u => ∃ (j : Nat) (l : List UInt64), P[j]? = some 1 ∧ args[j]? = some (W.b l) ∧ ws[j]? = some u)
      R v rs)
    (hFr : Frame0 σ σ' (fun u => ∃ (j : Nat) (l : List UInt64), P[j]? = some 1 ∧ args[j]? = some (W.b l) ∧ ws[j]? = some u)) :
    v.length = R.length ∧ rs.length = R.length ∧
    (∀ (j e : Nat) (x : W) (u : UInt64), R[j]? = some e → v[j]? = some x → rs[j]? = some u → VR σ' x u ∧
      (e = 0 → ∃ y, x = .w y) ∧ (e = 1 → ∀ l, x = .b l → σ u.toNat = none ∨
        ∃ (j' : Nat) (l' : List UInt64), P[j']? = some 1 ∧ args[j']? = some (W.b l') ∧ ws[j']? = some u)) ∧
    (∀ (j j' : Nat) (l l' : List UInt64) (u u' : UInt64), j ≠ j' → R[j]? = some 1 → R[j']? = some 1 →
      v[j]? = some (W.b l) → v[j']? = some (W.b l') → rs[j]? = some u → rs[j']? = some u' → u ≠ u') ∧
    (∀ a, (σ a).isSome → (∀ (j : Nat) (l : List UInt64) (u : UInt64), P[j]? = some 1 → args[j]? = some (W.b l) →
      ws[j]? = some u → u.toNat ≠ a) → σ' a = σ a) :=
  ⟨hRR.1, hRR.2.1, hRR.2.2.1, hRR.2.2.2, fun a ha hn => hFr a ha fun u ⟨j, l, x, y, z⟩ => hn j l u x y z⟩

theorem zipWith_max_self : ∀ l : List Nat, List.zipWith max l l = l
  | [] => rfl
  | a :: l => by simp

/-- G5: a loop def's result kinds are the zero arm's -/
theorem join_selfR {z s : List Nat} (h : s = [] ∨ s = z) : OwnSpec.join z s = some z := by
  unfold OwnSpec.join
  rcases h with rfl | rfl
  · by_cases hz : z = [] <;> simp [hz]
  · by_cases hz : s = [] <;> simp [hz]

/-- **one def meets its contract**: E's `defS` of the body's template ↔ `SemF`'s `defMeanF` -/
theorem def_ok (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (d : ParSpec.DefA) (sg : Sig) (R : List Nat)
    {ids0 : List Bool} (ps0 rs0 : List (List Nat)) (hpl : ps0.length = rs0.length) (hTy : TyGDef D G True d sg)
    (hdo : OwnSpec.defOk ids0 ps0 rs0 oc.K d = some R)
    (hoc : oc = ({ ps := ps0, rs := rs0, K := oc.K, npw := d.npw, ids := ids0 } : OwnSpec.Cx).view R) (hp : K.p = d.npw) :
    DefR K.hb K.κ sg.1 (oc.K.take d.npw) R (defMeanF cx.inp cx.κ cx.defs d) (defS d.npw d.nslots (sv K d.body)) := by
  intro σ args ws sp H rs H' hA h8 hhb hk hArgs hs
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
    split at hk2
    · rename_i hkl
      simp only [Option.some.injEq] at hk2; subst hk2
      unfold defS at hs
      split at hs
      · have hal : args.length = d.npw := by rw [← kOf_length, hk, t1]
        have hpk : sg.1.length = d.npw := t1.symm
        have hcx : (⟨cx.inp, cx.κ, cx.defs⟩ : Ctx) = cx := rfl
        have hE0 := def_envI (F := List.replicate d.nslots false) (n := d.nslots - d.npw) hk
          (by rw [hpk]; exact hArgs) (by rw [hKl, hpk]; omega)
        rw [hpk] at hE0
        have hr0 := r2_init (Kk := oc.K) hKl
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
        have hdm : defMeanF cx.inp cx.κ cx.defs d = fun ps =>
            if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
              let v ← val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
              if v.length = d.nres then pure v else .error .stuck
            else .error .stuck := rfl
        rw [hdm]
        generalize hbd : d.body = body at t4 hr hs ⊢
        cases t4 with
        | plain tb =>
          split at hr
          · cases tb
          · obtain ⟨⟨x1, x2⟩, hx, hy⟩ := Option.bind_eq_some_iff.1 hr
            obtain ⟨⟨y1, y2⟩, hy', he⟩ := Option.map_eq_some_iff.1 hy
            simp only at he; subst he
            obtain ⟨σ', v, evb, hA', hR, hE', hCh, hM, h8', hb', hS, -⟩ :=
              node_all cx K oc D hRs hW hX hCR _ hC hK2 _ sg.2 _ _ _ _ _ σ _ H rs H' tb (V none (.inl rfl) _ _ _ hx) hE0 hA h8 hhb hr0 hs
            obtain ⟨m2, hR2, r2, -, -⟩ := tr_spec hK2 _ v rs _ _ _ hR hE' hy'
            obtain ⟨-, hS2⟩ := tr_src _ _ _ _ _ _ hR hM hS hy'
            obtain ⟨kx, tx⟩ := chk_keep hK2 hW tb rfl _ _ _ (V none (.inl rfl) _ _ _ hx)
            have kp := kx.trans (tr_keep _ _ _ _ tx hy').1
            have hRR := res_step hR2 r2 hS2 kp hOs (fun a _ _ => rfl)
            have hFr := frame_step (fun a _ _ => rfl) (hCh.weak m2) kp hOs
            obtain ⟨l1, l2, c1, c2, c3⟩ := defR_of hRR hFr
            refine ⟨σ', v, ?_, hA', h8', hb', l1, l2, c1, c2, c3⟩
            simp only [hal, t2, and_self, ite_true, evb, val, bind, Except.bind, pure, Except.pure]
            rw [ite_eq_left (by rw [l1]; exact hkl)]
        | loop hΓ tz ts =>
          rename_i sk n'
          obtain ⟨hsg, hn'⟩ := map_some_inj _ (Kd.w :: sk) _ _ (by simpa using hΓ)
          have hnp : d.npw = 1 + sk.length := by rw [← hpk, hsg]; simp; omega
          have hns : d.nslots = 1 + sk.length + n' := by omega
          rw [hΓ] at hE0 hOs tz ts
          have hF : List.replicate d.nslots false = List.replicate (1 + sk.length + n') false := by rw [hns]
          rw [hF] at hE0 hr
          have hr0' := r2_init (Kk := oc.K) (n := 1 + sk.length + n') (by omega)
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
          replace hz0 := V none (.inl rfl) _ _ _ hz0
          replace hs0 := V (some z1.2) (.inr (by rw [hj])) _ _ _ hs0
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
          simp only [sv, loopS] at hs
          have hLI : LI σ (fun u => ∃ (j : Nat) (l : List UInt64), (oc.K.take d.npw)[j]? = some 1 ∧
              (W.w n0 :: rest)[j]? = some (W.b l) ∧ ws[j]? = some u) oc.K
              (some Kd.w :: sk.map some ++ List.replicate n' none) (List.replicate (1 + sk.length + n') false) K.hb K.κ
              σ H (W.w n0 :: rest ++ List.replicate (d.nslots - d.npw) (.w 0)) (argEnv d.npw ws) :=
            ⟨hE0, hA, h8, hhb, fun a _ _ => rfl, hOs⟩
          obtain ⟨σ', v, hlr, hA', h8', hb', hFr', hRR⟩ :=
            loop_run cx K oc D hRs hW hX hCR hC hK2 (by omega) (by omega) (by omega) tz ts hz0 hz1 hs0 hs1 hj' σ _ _ rs H'
              _ σ H _ _ hLI rfl (by simp [hw0]) hs
          obtain ⟨l1, l2, c1, c2, c3⟩ := defR_of hRR hFr'
          rw [hj] at l1 l2 c1 c2
          refine ⟨σ', v, ?_, hA', h8', hb', l1, l2, c1, c2, c3⟩
          rw [hw0] at hlr
          have hlr' : loopRun (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ _ e) (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ _ e)
              n0.toNat (W.w n0 :: (rest ++ List.replicate (d.nslots - d.npw) (W.w 0))) = .ok v := hlr
          simp only [hal, t2, and_self, ite_true, evF, List.cons_append, val, bind, Except.bind, pure,
            Except.pure, hlr']
          rw [ite_eq_left (by rw [l1]; exact hkl)]
      · cases hs
    · cases hk2
  · cases hdo

/- [MainBridge15] the SemF ⇐ sv bridge — the program: every def meets its contract (`prog_ok`), and
main's E semantics determines `SemF` (`main_bridge`). -/
/-! ## `SemF`'s def meanings, one by one -/

theorem means_len (inp : List UInt8) (κ : Nat) : ∀ (ds : List ParSpec.DefA) (ms : List (List W → Except Stop (List W))),
    (meansF inp κ ms ds).length = ms.length + ds.length
  | [], ms => by simp [meansF]
  | d :: r, ms => by rw [meansF, means_len inp κ r]; simp; omega

theorem means_take (inp : List UInt8) (κ : Nat) : ∀ (ds : List ParSpec.DefA) (ms : List (List W → Except Stop (List W))),
    (meansF inp κ ms ds).take ms.length = ms
  | [], ms => by simp [meansF]
  | d :: r, ms => by
    rw [meansF]
    have := means_take inp κ r (ms ++ [defMeanXF inp κ ms d])
    have h3 : List.take ms.length (meansF inp κ (ms ++ [defMeanXF inp κ ms d]) r) =
        List.take ms.length (List.take (ms ++ [defMeanXF inp κ ms d]).length (meansF inp κ (ms ++ [defMeanXF inp κ ms d]) r)) := by
      rw [List.take_take]; congr 1; simp
    rw [h3, this]; simp

theorem means_get (inp : List UInt8) (κ : Nat) : ∀ (ds : List ParSpec.DefA) (ms : List (List W → Except Stop (List W)))
    (k : Nat) (hk : k < ds.length),
    (meansF inp κ ms ds)[ms.length + k]? = some (defMeanXF inp κ ((meansF inp κ ms ds).take (ms.length + k)) ds[k])
  | [], _, k, hk => by simp at hk
  | d :: r, ms, 0, _ => by
    rw [meansF]
    have ht := means_take inp κ r (ms ++ [defMeanXF inp κ ms d])
    have hl := means_len inp κ r (ms ++ [defMeanXF inp κ ms d])
    have e1 : (meansF inp κ (ms ++ [defMeanXF inp κ ms d]) r)[ms.length]? = some (defMeanXF inp κ ms d) := by
      have := congrArg (·[ms.length]?) ht
      try simp only at this -- Lean 4.29 needs the beta step; 4.34.1 has already reduced
      rw [List.getElem?_take_of_lt (by simp)] at this
      rw [this]; simp
    have e2 : (meansF inp κ (ms ++ [defMeanXF inp κ ms d]) r).take ms.length = ms := by
      have := congrArg (List.take ms.length) ht
      simp only [List.take_take] at this
      rw [show min ms.length (ms ++ [defMeanXF inp κ ms d]).length = ms.length by simp] at this
      rw [this]; simp
    simp only [Nat.add_zero, List.getElem_cons_zero]
    rw [e1, e2]
  | d :: r, ms, k + 1, hk => by
    rw [meansF]
    have := means_get inp κ r (ms ++ [defMeanXF inp κ ms d]) k (by simpa using hk)
    simp only [List.length_append, List.length_singleton] at this
    rw [show ms.length + (k + 1) = ms.length + 1 + k by omega, this]
    simp

theorem ctxOK_take {inp : List UInt8} {κ : Nat} {ms : List (List W → Except Stop (List W))} {D : List Sig}
    (h : CtxOK ⟨inp, κ, ms⟩ D) (k : Nat) : CtxOK ⟨inp, κ, ms.take k⟩ (D.take k) := by
  obtain ⟨hl, hr⟩ := h
  refine ⟨by simp [hl], fun i f sg hf hs => ?_⟩
  simp only [List.getElem?_take] at hf hs
  split at hf
  · rw [ite_eq_left (by assumption)] at hs; exact hr i f sg hf hs
  · simp at hf

/-! ## O's program walk -/

theorem defOk_res {ids : List Bool} {ps rs : List (List Nat)} {K : List Nat} {d : ParSpec.DefA} {R : List Nat}
    (h : OwnSpec.defOk ids ps rs K d = some R) :
    K.length = d.nslots ∧ d.npw ≤ d.nslots ∧ R.length = d.nres ∧ ∀ x ∈ R, x ≤ 1 := by
  unfold OwnSpec.defOk at h
  split at h
  · rename_i hc
    obtain ⟨k, hr, hk⟩ := Option.bind_eq_some_iff.1 h
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk
      refine ⟨hc.1, hc.2, by assumption, ?_⟩
      split at hr
      · obtain ⟨z0, -, h⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨z1, hz1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨s0, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨s1, hs1, hj⟩ := Option.bind_eq_some_iff.1 h
        split at hj
        · simp only [Option.some.injEq] at hj; subst hj; exact tr_le1 _ _ _ _ hz1
        · cases hj
      · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
        exact tr_le1 _ _ _ _ hy
    · cases hk
  · cases h

theorem dA_get (ds : List ParSpec.DefA) (n : Nat) (hn : n < ds.length) : dA ds n = ds[n] := by
  simp [dA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

/-- G5: a call's depth, `SemF`'s (`depthD`, from the argument values) = E's (`depthUD`, from the argument words) -/
theorem depth_match {D : List Sig} {d : ParSpec.DefA} {sg : Sig} {σ : AH} {P : List Nat} {args : List W}
    {ws : List UInt64} (hTy : TyGDef D G g d sg) (hk : kOf args = sg.1) (hA : ArgsR σ P args ws) :
    depthD d args = depthUD d ws := by
  obtain ⟨-, -, -, t4⟩ := hTy
  unfold depthD depthUD
  cases hb : d.body with
  | loop z s =>
    simp only
    rw [hb] at t4
    cases t4 with
    | plain tb => cases tb
    | loop hΓ tz ts =>
      rename_i sk n'
      obtain ⟨hsg, -⟩ := map_some_inj _ (Kd.w :: sk) _ _ (by simpa using hΓ)
      rw [hsg] at hk
      cases args with
      | nil => simp [kOf] at hk
      | cons x0 rest =>
        cases x0 with
        | b l => simp [kOf, W.k] at hk
        | w n0 =>
          cases ws with
          | nil => have h1 := hA.1; have h2 := hA.2.1; simp at h1 h2; omega
          | cons u wr =>
            have := hA.2.2.1 0 (.w n0) u rfl rfl
            simp only [VR] at this; subst this; simp [depthOf, depthU]
  | _ => rfl

/-! ## identity defs -/

theorem ids_get {ds : List ParSpec.DefA} {n i : Nat} (h : ((ds.take n).map OwnSpec.isId).getD i false = true) :
    i < n ∧ ∃ d, ds[i]? = some d ∧ d.body = .loc 0 d.npw := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take] at h
  split at h
  · refine ⟨by assumption, ?_⟩
    cases hd : ds[i]? with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      have h : OwnSpec.isId d = true := h
      unfold OwnSpec.isId at h
      split at h
      · rename_i w hb; exact ⟨d, rfl, by rw [hb, beq_iff_eq.1 h]⟩
      · cases h
  · cases h

/-- an identity def gives back its parameters: its result kinds are its parameter kinds -/
theorem ids_sig {ds : List ParSpec.DefA} {sigs : List Sig}
    (hts : ∀ (i : Nat) d sg, ds[i]? = some d → sigs[i]? = some sg → TyGDef (sigs.take (i + 1)) G (G i) d sg) {n i : Nat} {sg : Sig}
    (h : ((ds.take n).map OwnSpec.isId).getD i false = true) (hs : (sigs.take (n + 1))[i]? = some sg) : sg.2 = sg.1 := by
  obtain ⟨hi, d, hd, hb⟩ := ids_get h
  rw [List.getElem?_take_of_lt (by omega)] at hs
  obtain ⟨t1, -, -, t4⟩ := hts i d sg hd hs
  rw [hb] at t4
  cases t4 with
  | plain t =>
    cases t with
    | loc hk =>
      have := hk.2
      rw [List.drop_zero, List.take_append_of_le_length (by simp [t1]), List.take_of_length_le (by simp [t1])] at this
      exact (List.map_inj_right (by simp)).1 this.symm

theorem localS_run : ∀ (w k : Nat) {ew : Env} {sp : Nat} {H : Hp}, H.top + 8 * w ≤ sp → ∃ r, localS k w ew sp H = some r
  | 0, _, _, _, _, _ => ⟨_, rfl⟩
  | w + 1, k, ew, sp, H, h => by
    obtain ⟨r, hr⟩ := localS_run w (k + 1) (ew := ew) (sp := sp - 8 * 1) (H := H) (by omega)
    exact ⟨(ew k :: r.1, r.2), by simp only [localS, pairS, leafS, show H.top + 8 ≤ sp by omega, ite_true, Option.bind_some, hr]; rfl⟩

/-- the kinds of the parameters and of the results of the first n defs, with the slot kinds `Ks` (`OwnSpec.progI` goes through these) -/
def modesTo (Ks : List (List Nat)) (ds : List ParSpec.DefA) : Nat → Option (List (List Nat) × List (List Nat))
  | 0 => some ([], [])
  | n + 1 => (modesTo Ks ds n).bind fun (ps, rs) =>
    (OwnSpec.defOk ((ds.take n).map OwnSpec.isId) ps rs (Ks.getD n []) (dA ds n)).map fun R => (ps ++ [(Ks.getD n []).take (dA ds n).npw], rs ++ [R])
/-- the kinds of the results of def k -/
def resultsOf (Ks : List (List Nat)) (ds : List ParSpec.DefA) (k : Nat) : Option (List Nat) :=
  (modesTo Ks ds k).bind fun (ps, rs) => OwnSpec.defOk ((ds.take k).map OwnSpec.isId) ps rs (Ks.getD k []) (dA ds k)

/-- every routine of `ov` has the property `Φ` for its def `k`: for the def's types, the kinds that the ownership rules give it with the slot kinds `Ks`
(0 a word, 1 a list that is taken or new, 2 a list that is lent), and the meaning `f` that the def has in the program -/
def OvP (Φ : Nat → HandRun → Sig → List Nat → List Nat → (List W → Except Stop (List W)) → Prop) (ov : Nat → Option HandRun) (κ : Nat) (inp : List UInt8)
    (sigs : List Sig) (Ks : List (List Nat)) (ds : List ParSpec.DefA) : Prop :=
  ∀ k g, ov k = some g → OwnSpec.isId (dA ds k) = false ∧ ∀ hb R f, resultsOf Ks ds k = some R → (meansF inp κ [] ds)[k]? = some f →
    Φ hb g (sigs.getD k ([], [])) ((Ks.getD k []).take (dA ds k).npw) R f

theorem OvP.none {Φ κ inp sigs Ks ds} : OvP Φ (fun _ => none) κ inp sigs Ks ds := fun _ _ h => nomatch h

/-- the routines give the defs' values -/
abbrev OvR (ov : Nat → Option HandRun) (κ : Nat) := OvP (fun hb g sg Pk R f => DefR hb κ sg.1 Pk R f (oD (g.run hb))) ov κ

/-- the call of an identity def gives back its arguments, in `SemF` and in E -/
theorem ids_run (P : Templates.PC) {ds : List ParSpec.DefA} {sigs : List Sig} (inp : List UInt8) (hid : ∀ k g, P.ov k = some g → OwnSpec.isId (dA ds k) = false)
    (hts : ∀ (i : Nat) d sg, ds[i]? = some d → sigs[i]? = some sg → TyGDef (sigs.take (i + 1)) G (G i) d sg) {n : Nat} (hn : n < ds.length)
    (f : List W → Except Stop (List W)) (g : SemD) (i : Nat) (ps rs : List Kd)
    (h : ((ds.take n).map OwnSpec.isId).getD i false = true) (hs : (sigs.take (n + 1))[i]? = some (ps, rs)) :
    (∃ f', (⟨inp, P.κ, (meansF inp P.κ [] ds).take n ++ [f]⟩ : Ctx).defs[i]? = some f' ∧ ∀ a, kOf a = ps → f' a = .ok a) ∧
    ∀ ws : List UInt64, ws.length = ps.length →
      (∀ sp H r, (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g).fs i ws sp H = some r → r = (ws, H)) ∧
      ∃ N, ∀ sp (H : Hp), H.top + N ≤ sp →
        ∃ r, (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g).fs i ws sp H = some r := by
  have hsg := ids_sig hts h hs
  obtain ⟨hi, d, hd, hb⟩ := ids_get h
  rw [List.getElem?_take_of_lt (by omega)] at hs
  obtain ⟨t1, t2, t3, -⟩ := hts i d _ hd hs
  simp only at hsg t1 t3; subst hsg
  have hda : dA ds i = d := by
    rw [dA_get ds i (by omega)]; rw [List.getElem?_eq_getElem (by omega)] at hd; exact Option.some.inj hd
  refine ⟨⟨_, by
    have hg := means_get inp P.κ ds [] i (by omega)
    simp only [List.length_nil, Nat.zero_add] at hg
    simp only
    rw [List.getElem?_append_left (by rw [List.length_take, means_len]; simp; omega), List.getElem?_take_of_lt hi]; exact hg,
    fun a ha => ?_⟩, fun ws hw => ?_⟩
  · have hal : a.length = d.npw := by rw [← kOf_length, ha, t1]
    rw [← dA_get ds i (by omega), hda]
    simp only [defMeanXF, depthD, hb, defMeanRF, defMeanF, hal, t2, and_self, ite_true, evF, List.length_append,
      List.length_replicate, Nat.zero_add, show d.npw ≤ d.npw + (d.nslots - d.npw) by omega, List.drop_zero, val, bind, Except.bind]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), ite_eq_left (by omega)]; rfl
  · have e : (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g).fs i ws =
        defS d.npw d.nslots (localS 0 d.npw) ws := by
      simp only [scW, hi, ite_true, dite_true]
      rw [semAt_eq P ds (show P.ov i = none by
        cases ho : P.ov i with
        | none => rfl
        | some g => have := hid i g ho; rw [hda, show OwnSpec.isId d = true by simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, hd] using h] at this; cases this), hda]
      simp only [depthUD, hb]; rw [semAtD_zero, hda, hb, sv]
    rw [e]
    refine ⟨fun sp H r hr => ?_, 2016 + 8 * (d.nslots - d.npw) + 8 * d.npw, fun sp H hN => ?_⟩
    · unfold defS at hr
      split at hr
      · obtain ⟨r1, r2⟩ := r
        obtain ⟨rfl, rfl⟩ := localS_some _ _ hr
        congr 1
        refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
        simp only [List.length_map, List.length_range] at h1
        simp [argEnv_get _ _ _ h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      · cases hr
    · unfold defS; rw [ite_eq_left (by omega)]; exact localS_run _ _ (by omega)

/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_ok (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ) (hv : OvR P.ov P.κ inp sigs Ks ds) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧ modesTo Ks ds n = some (ps, rs) ∧
      OwnSpec.progI ((ds.take n).map OwnSpec.isId) ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i, i < n → ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (meansF inp P.κ [] ds)[i]? = some f ∧
          (G i → DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i)) := by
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
      -- G5: the def's context at self-call depth j: self entry `f` (SemF) / `g` (E) meeting the def's own contract
      have hpl : ps.length = rs.length := by rw [hl1, hl2]
      have hmn : ((meansF inp P.κ [] ds).take n).length = n := by
        rw [List.length_take, means_len]; simp; omega
      have hDt : sigs.take (n + 1) = sigs.take n ++ [sigs[n]] := List.take_succ_eq_append_getElem hsn
      have hT1 : TyGDef (sigs.take n ++ [sigs[n]]) G (G n) ds[n] sigs[n] := hDt ▸ ⟨t1, t2, t3, t4⟩
      have step : G n → ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots
              (sv (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g) (dA ds n).body)) := by
        intro hgn f g hf hfg
        have hDR := def_ok ⟨inp, P.κ, (meansF inp P.κ [] ds).take n ++ [f]⟩
          (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g)
          (({ ps, rs, K, npw := ds[n].npw, ids := (ds.take n).map OwnSpec.isId } : OwnSpec.Cx).view R) (sigs.take (n + 1))
          ⟨rfl, fun i sg h hs => ids_sig hts h hs, fun i R' sg' hr hs => by
            simp only [OwnSpec.Cx.view] at hr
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
          ⟨⟨rfl, fun R' hR' x hx => by
            simp only [OwnSpec.Cx.view, List.mem_append, List.mem_singleton] at hR'
            rcases hR' with hR' | rfl
            · obtain ⟨i, hi⟩ := List.getElem?_of_mem hR'
              have hi' : i < n := by rw [← hl2]; exact (List.getElem?_eq_some_iff.1 hi).1
              obtain ⟨R0, h0, h01, -⟩ := hall i hi'
              rw [hi] at h0; cases h0; exact h01 x hx
            · exact hR1 x hx⟩, ids_run P inp (fun k g h => (hv k g h).1) hts (by omega) f g⟩
          ⟨rfl, by simp [scW, hc29], by simp [scW, hinp], hil, by simpa [scW] using hκ⟩
          (fun i P' R' hp hr => by
            simp only [OwnSpec.Cx.view] at hp hr
            rcases Nat.lt_or_ge i n with hi | hi
            · rw [List.getElem?_append_left (by omega)] at hp hr
              obtain ⟨R0, h0, -, -, hp0, f', hf', hdr⟩ := hall i hi
              rw [hp] at hp0; cases hp0; rw [hr] at h0; cases h0
              refine ⟨f', by simp only; rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]; exact hf',
                fun hgi sg' hs => ?_⟩
              rw [List.getElem?_take_of_lt (by omega)] at hs
              have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
              have hdr := hdr hgi; rw [this] at hdr
              have hfs : (scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g).fs i = semAt P ds i := by
                simp [scW, hi]
              rw [hfs]; exact hdr
            · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
              subst hin
              rw [List.getElem?_append_right (by omega)] at hp hr; simp [hl1] at hp; simp [hl2] at hr
              subst hp hr
              refine ⟨f, by simp only; rw [List.getElem?_append_right (by omega)]; simp [hmn], fun _ sg' hs => ?_⟩
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
              have hfs : (scW P ds i (fun i' => if _h : i' < i then semAt P ds i' else dflt) g).fs i = g := by simp [scW]
              rw [hfs]; exact hfg)
          (hDt ▸ ctx_snoc (ctxOK_take hC n) hf)
          (fun s => by
            show K.getD s 0 ≤ 2
            rw [List.getD_eq_getElem?_getD]
            cases h : K[s]? with
            | none => simp
            | some k => exact hK2 K hKmem k (List.mem_of_getElem? h))
          ds[n] sigs[n] R ps rs hpl (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) hd rfl (by simp only [scW, hda])
        rw [← hda] at hDR ⊢; exact hDR
      have hJ : G n → ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
          (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro hgn j
        induction j with
        | zero =>
          rw [defMeanRF, semAtD_zero]
          exact step hgn _ dflt (resp_cap _) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
        | succ j ih =>
          rw [defMeanRF, semAtD_succ]
          exact step hgn _ _ (defMeanRF_ok (ctxOK_take hC n) hT1 j) ih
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
          | some g => rw [semAt_ov P ds ho]; have hres : resultsOf Ks ds i = some R := (by simp only [resultsOf, hst, Option.bind_some]; rw [hKn, hda]; exact hd); have := (hv i g ho).2 P.hb R _ hres hmg; rwa [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn], hKn, hda] at this
          | none =>
          intro σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          rw [semAt_eq P ds ho, hda] at hs
          have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
          simp only [defMeanXF, hdep]
          exact hJ hgi _ σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
    · simp at hpo

/-- **main**: if E's semantics of the last def (main, no parameters) returns `vs`, then `vs` is one buffer word whose
block holds `l`, and `SemF` returns the low bytes of `l` -/
theorem main_bridge (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (sp : Nat) (H : Hp) (vs : List UInt64) (H' : Hp) (hA0 : AHeap P.hb P.κ H (fun _ => none))
    (hs : semAt P ds (ds.length - 1) [] sp H = some (vs, H')) :
    ∃ a l, vs = [a] ∧ BufAt P.hb P.κ H' a l ∧ SemF P.κ ds inp = .ok (l.map UInt64.toUInt8) := by
  have hTy' := hTy
  obtain ⟨hsl, hts, hlast, hgm⟩ := hTy'
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, -, hall⟩ := prog_ok P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hv ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, hRl, -, f, hf, hDR⟩ := hall (ds.length - 1) hk
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  have hDR := hDR hgm; rw [hsg] at hDR
  obtain ⟨t1, -, t3, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDR
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  obtain ⟨σ', res, hfres, hA', -, -, l1, l2, c1, -⟩ := hDR _ [] [] sp H vs H' hA0 hA0.top.1 hA0.top.2 rfl hAr hs
  have hR1 : R.length = 1 := by rw [hRl, dA_get ds _ hk]; simpa using t3.symm
  -- the result kinds
  have hC := meansF_ok inp P.κ ds [] [] sigs G ⟨rfl, by simp⟩ hsl (by simpa using hts)
  simp only [List.nil_append] at hC
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hresp := hC.2 (ds.length - 1) f ([], [.b]) (by simpa using hf) hsk
  have kres := (hresp [] rfl).2 res hfres
  obtain ⟨l, rfl⟩ := kOf_b kres
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show vs.length = 1 by omega)
  obtain ⟨e, he⟩ := List.length_eq_one_iff.1 hR1
  have vr := (c1 0 e (.b l) a (by simp [he]) rfl rfl).1
  refine ⟨a, l, rfl, bufAt_of hA' vr, ?_⟩
  unfold SemF
  rw [List.getLast?_eq_getElem?, hml]
  have hf' : (meansF inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  rw [hf']
  simp [hfres]

end NanoMain
