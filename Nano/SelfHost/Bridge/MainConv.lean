/- Nano/SelfHost/Bridge/MainConv: the converse bridge (existence): when `SemF` succeeds, E's semantics succeeds given enough stack room; the room theorem.
(one file for the former MainConv1 … MainConv8; each part keeps its header, marked [name].) -/
import Nano.SelfHost.Bridge.MainBridgeProg

/- [MainConv1] the converse bridge, layer 1 — E's semantics only gains by more stack room: a success at
stack pointer `sp` is the same success at any `sp' ≥ sp` (below 2^62).  Results never depend on `sp`. -/
namespace NanoMain
open Templates

/-- room-monotone: success at `sp` is the same success at every larger `sp'` -/
def Mo {α : Type} (S : Nat → Hp → Option α) : Prop :=
  ∀ sp sp' H r, S sp H = some r → sp ≤ sp' → sp' < 2 ^ 62 → S sp' H = some r

theorem leafS_mo (V : Env → UInt64) (env : Env) : Mo (leafS V env) := by
  intro sp sp' H r h hs hs'
  unfold leafS at h ⊢; split at h
  · rw [ite_eq_left (by omega)]; exact h
  · cases h

theorem nilS_mo (env : Env) : Mo (nilS env) := fun _ _ _ _ h _ _ => h

theorem pairS_mo {wa : Nat} {SA SB : SemW} (ha : ∀ env, Mo (SA env)) (hb : ∀ env, Mo (SB env)) (env : Env) :
    Mo (pairS wa SA SB env) := by
  intro sp sp' H r h hs hs'
  simp only [pairS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, r2, h2, he⟩ := h
  exact ⟨r1, ha env _ _ _ _ h1 hs hs', r2, hb env _ _ _ _ h2 (by omega) (by omega), he⟩

theorem rightS_mo (b : ParSpec.Nd) {S : SemW} (h : ∀ env, Mo (S env)) (env : Env) : Mo (rightS b S env) := by
  cases hl : leafR b with
  | none => rw [rightS_none hl]; exact h env
  | some V => rw [rightS_some hl]; exact fun _ _ _ _ h _ _ => h

theorem localS_mo : ∀ (w k : Nat) (env : Env), Mo (localS k w env)
  | 0, _, env => nilS_mo env
  | w + 1, k, env => pairS_mo (fun e => leafS_mo _ e) (fun e => localS_mo w (k + 1) e) env

theorem one_mo {S : Env → Nat → Hp → Option (UInt64 × Hp)} (h : ∀ env, Mo (S env)) (env : Env) : Mo (one S env) := by
  intro sp sp' H r hr hs hs'
  simp only [one, Option.map_eq_some_iff] at hr ⊢
  obtain ⟨a, ha, e⟩ := hr; exact ⟨a, h env _ _ _ _ ha hs hs', e⟩

theorem takeS_mo (hb i : Nat) : Mo (takeS hb i) := by
  intro sp sp' H r h hs hs'
  unfold takeS at h ⊢; split at h
  · rename_i hD; rw [ite_eq_left hD]
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [h1, Option.bind_some]; split at h2
    · rename_i hd; rw [ite_eq_left hd]; unfold newS at h2 ⊢; split at h2
      · rename_i hc; rw [ite_eq_left (by omega)]; exact h2
      · cases h2
    · rename_i hd; rw [ite_eq_right hd]; split at h2
      · rename_i hc; rw [ite_eq_left (by omega)]; exact h2
      · cases h2
  · cases h

theorem ifS_mo {c : Nat} {SP ST SE : SemW} (hp : ∀ env, Mo (SP env)) (ht : ∀ env, Mo (ST env))
    (he : ∀ env, Mo (SE env)) (env : Env) : Mo (ifS c SP ST SE env) := by
  intro sp sp' H r h hs hs'
  simp only [ifS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  refine ⟨r1, hp env _ _ _ _ h1 hs hs', ?_⟩
  split at h2
  · rename_i hc
    split at h2
    · rename_i hcmp; simp only [hcmp, ite_true]; exact ht env _ _ _ _ h2 hs hs'
    · rename_i hcmp; simp only [hcmp, ite_false]; exact he env _ _ _ _ h2 hs hs'
  · cases h2

theorem letV_mo {hb : Nat} {o : Option Nat} {S : SemW} (h : ∀ env, Mo (S env)) (env : Env) : Mo (letV hb o S env) := by
  cases o with
  | none => exact h env
  | some j => exact fun _ _ _ _ h _ _ => h

theorem letS_mo {k w : Nat} {SV SB : SemW} (hv : ∀ env, Mo (SV env)) (hb : ∀ env, Mo (SB env)) (env : Env) :
    Mo (letS k w SV SB env) := by
  intro sp sp' H r h hs hs'
  simp only [letS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  exact ⟨r1, hv env _ _ _ _ h1 hs hs', hb _ _ _ _ _ h2 hs hs'⟩

/-- prim closings ignore `sp` -/
def Ind1 (F : UInt64 → Nat → Hp → Option (UInt64 × Hp)) : Prop := ∀ a sp sp' H, F a sp H = F a sp' H
def Ind2 (F : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)) : Prop := ∀ a b sp sp' H, F a b sp H = F a b sp' H
def Ind3 (F : UInt64 → UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)) : Prop :=
  ∀ a b c sp sp' H, F a b c sp H = F a b c sp' H

theorem fin1S_mo {SP : SemW} {F : UInt64 → Nat → Hp → Option (UInt64 × Hp)} (hp : ∀ env, Mo (SP env)) (hF : Ind1 F)
    (env : Env) : Mo (fin1S SP F env) := by
  intro sp sp' H r h hs hs'
  simp only [fin1S, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  refine ⟨r1, hp env _ _ _ _ h1 hs hs', ?_⟩
  split at h2 <;> simp_all [hF _ (sp - 8) (sp' - 8)]
theorem Ind2.mo {F : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)} (h : Ind2 F) (a b : UInt64) : Mo (F a b) := fun sp sp' H _ e _ _ => (h a b sp' sp H).trans e

theorem fin2S_mo {SP : SemW} {F : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)} (hp : ∀ env, Mo (SP env))
    (hF : ∀ a b, Mo (F a b)) (env : Env) : Mo (fin2S SP F env) := by
  intro sp sp' H r h hs hs'
  simp only [fin2S, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  refine ⟨r1, hp env _ _ _ _ h1 hs hs', ?_⟩
  obtain ⟨l, H1⟩ := r1
  match l, h2 with
  | [a, b], h2 =>
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h2
    exact Option.map_eq_some_iff.2 ⟨x, hF a b _ _ _ _ hx (by omega) (by omega), e⟩
  | [], h2 | [_], h2 | _ :: _ :: _ :: _, h2 => cases h2
theorem fin3S_mo {SP : SemW} {F : UInt64 → UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)} (hp : ∀ env, Mo (SP env))
    (hF : Ind3 F) (env : Env) : Mo (fin3S SP F env) := by
  intro sp sp' H r h hs hs'
  simp only [fin3S, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  refine ⟨r1, hp env _ _ _ _ h1 hs hs', ?_⟩
  split at h2 <;> simp_all [hF _ _ _ (sp - 24) (sp' - 24)]

theorem callS_mo {pa : Nat} {SA : SemW} {g : List UInt64 → Nat → Hp → Option (List UInt64 × Hp)}
    (ha : ∀ env, Mo (SA env)) (hg : ∀ args, Mo (g args)) (env : Env) : Mo (callS pa SA g env) := by
  intro sp sp' H r h hs hs'
  simp only [callS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  exact ⟨r1, ha env _ _ _ _ h1 hs hs', hg _ _ _ _ _ h2 (by omega) (by omega)⟩

theorem exitS_mo {S : SemW} (h : ∀ env, Mo (S env)) (env : Env) : Mo (exitS S env) := by
  intro sp sp' H r hr hs hs'
  simp only [exitS, Option.map_eq_some_iff] at hr ⊢
  obtain ⟨a, ha, e⟩ := hr; exact ⟨a, h env _ _ _ _ ha hs hs', e⟩
theorem contS_mo {S : SemW} (h : ∀ env, Mo (S env)) (env : Env) : Mo (contS S env) := by
  intro sp sp' H r hr hs hs'
  simp only [contS, Option.map_eq_some_iff] at hr ⊢
  obtain ⟨a, ha, e⟩ := hr; exact ⟨a, h env _ _ _ _ ha hs hs', e⟩
theorem ifTS_mo {c : Nat} {SP : SemW} {ST SE : SemT} (hp : ∀ env, Mo (SP env)) (ht : ∀ env, Mo (ST env))
    (he : ∀ env, Mo (SE env)) (env : Env) : Mo (ifTS c SP ST SE env) := by
  intro sp sp' H r h hs hs'
  simp only [ifTS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  refine ⟨r1, hp env _ _ _ _ h1 hs hs', ?_⟩
  split at h2
  · split at h2
    · rename_i hcmp; simp only [hcmp, ite_true]; exact ht env _ _ _ _ h2 hs hs'
    · rename_i hcmp; simp only [hcmp, ite_false]; exact he env _ _ _ _ h2 hs hs'
  · cases h2
theorem letTS_mo {k w : Nat} {SV : SemW} {SB : SemT} (hv : ∀ env, Mo (SV env)) (hb : ∀ env, Mo (SB env)) (env : Env) :
    Mo (letTS k w SV SB env) := by
  intro sp sp' H r h hs hs'
  simp only [letTS, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r1, h1, h2⟩ := h
  exact ⟨r1, hv env _ _ _ _ h1 hs hs', hb _ _ _ _ _ h2 hs hs'⟩

theorem loopGo_mo {p : Nat} {SZ SS : SemT} (hz : ∀ env, Mo (SZ env)) (hs : ∀ env, Mo (SS env)) :
    ∀ (n : Nat) (env : Env) (sp sp' : Nat) (H : Hp) (r : List UInt64 × Hp), loopGo p SZ SS sp n env H = some r →
      sp ≤ sp' → sp' < 2 ^ 62 → loopGo p SZ SS sp' n env H = some r
  | n, env, sp, sp', H, r, h, h1, h2 => by
    unfold loopGo at h ⊢
    split at h
    · rename_i h0; rw [ite_eq_left h0]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r1, a, b⟩ := h; exact ⟨r1, hz env _ _ _ _ a h1 h2, b⟩
    · rename_i h0; rw [ite_eq_right h0]
      cases n with
      | zero => cases h
      | succ n =>
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨r1, a, b⟩ := h
        refine ⟨r1, hs _ _ _ _ _ a h1 h2, ?_⟩
        split at b
        · exact b
        · exact loopGo_mo hz hs n _ sp sp' _ r b h1 h2

theorem loopS_mo {p : Nat} {SZ SS : SemT} (hz : ∀ env, Mo (SZ env)) (hs : ∀ env, Mo (SS env)) (env : Env) :
    Mo (loopS p SZ SS env) := fun sp sp' H r h h1 h2 => loopGo_mo hz hs _ env sp sp' H r h h1 h2

theorem rdF1_ind (c i) : Ind1 (rdF1 c i) := fun _ _ _ _ => rfl
theorem bsizeF_ind (hb) : Ind1 (bsizeF hb) := fun _ _ _ _ => rfl
theorem bgetF_ind (hb) : Ind2 (bgetF hb) := fun _ _ _ _ _ => rfl
/-- a push needs room only where the list moves -/
theorem bpushF_mo (hb : Nat) (a v : UInt64) : Mo (bpushF hb a v) := by
  intro sp sp' H r h hs hs'
  simp only [bpushF, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨lc, h1, h⟩ := h
  refine ⟨lc, h1, ?_⟩
  split at h
  · rename_i c; rw [ite_eq_left c]; exact h
  · rename_i c; rw [ite_eq_right c]; split at h
    · cases h
    · rename_i c2; rw [ite_eq_right c2]
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
      refine Option.map_eq_some_iff.2 ⟨x, ?_, e⟩
      simp only [growS, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨i, h2, hx⟩ := hx
      refine ⟨i, h2, ?_⟩
      split at hx
      · rename_i c3; rw [ite_eq_left c3]
        obtain ⟨t, ht, hx⟩ := Option.bind_eq_some_iff.1 hx
        exact Option.bind_eq_some_iff.2 ⟨t, takeS_mo hb _ _ _ _ _ ht hs hs', hx⟩
      · cases hx
theorem bsetF_ind (hb) : Ind3 (bsetF hb) := fun _ _ _ _ _ _ => rfl
theorem aluF2_ind (op) : Ind2 (aluF2 op) := fun _ _ _ _ _ => rfl

mutual
/-- **room monotonicity** of the node templates, given monotone callees -/
theorem sv_mo (K : SC) (hfs : ∀ i args, Mo (K.fs i args)) : ∀ (e : ParSpec.Nd) (env : Env), Mo (sv K e env)
  | .const _, env => by simp only [sv]; exact leafS_mo _ env
  | .loc s w, env => by simp only [sv]; exact localS_mo w s env
  | .bin op a b, env => by simp only [sv]; exact fin2S_mo (pairS_mo (sv_mo K hfs a) (rightS_mo b (sv_mo K hfs b))) (aluF2_ind op).mo env
  | .ite c a b t e, env => by
    simp only [sv]; cases hsig : sigS c a b with
    | some q => obtain ⟨s, s'⟩ := q; exact ifS_mo (pairS_mo (localS_mo 1 _) (rightS_mo _ (localS_mo 1 _))) (sv_mo K hfs t) (sv_mo K hfs e) env
    | none => exact ifS_mo (pairS_mo (sv_mo K hfs a) (rightS_mo b (sv_mo K hfs b))) (sv_mo K hfs t) (sv_mo K hfs e) env
  | .letE s w v b, env => by simp only [sv]; exact letS_mo (letV_mo (sv_mo K hfs v)) (sv_mo K hfs b) env
  | .pair cs, env => by simp only [sv]; exact svL_mo K hfs cs env
  | .call i as, env => by simp only [sv]; exact callS_mo (svL_mo K hfs as) (hfs i) env
  | .prim pn as, env => by
    simp only [sv]
    unfold primS
    split
    · exact leafS_mo _ env
    · split
      · exact one_mo (fun _ => takeS_mo K.hb iniSize) env
      · split
        · refine fin1S_mo (svL_mo K hfs as) ?_ env
          unfold primF1; split
          · exact rdF1_ind _ _
          · exact bsizeF_ind _
        · split
          · exact fin3S_mo (svL_mo K hfs as) (bsetF_ind _) env
          · refine fin2S_mo (svL_mo K hfs as) ?_ env
            unfold primF2; split
            · exact (bgetF_ind _).mo
            split
            · exact fun _ _ _ _ _ _ h _ _ => h
            · exact bpushF_mo _
  | .loop z s, env => by simp only [sv]; exact loopS_mo (st_mo K hfs z) (st_mo K hfs s) env
  | .cont _, env => fun _ _ _ _ h => by simp [sv] at h
theorem st_mo (K : SC) (hfs : ∀ i args, Mo (K.fs i args)) : ∀ (e : ParSpec.Nd) (env : Env), Mo (st K e env)
  | .ite c a b t e, env => by
    simp only [st]; cases hsig : sigS c a b with
    | some q => obtain ⟨s, s'⟩ := q; exact ifTS_mo (pairS_mo (localS_mo 1 _) (rightS_mo _ (localS_mo 1 _))) (st_mo K hfs t) (st_mo K hfs e) env
    | none => exact ifTS_mo (pairS_mo (sv_mo K hfs a) (rightS_mo b (sv_mo K hfs b))) (st_mo K hfs t) (st_mo K hfs e) env
  | .letE s w v b, env => by simp only [st]; exact letTS_mo (letV_mo (sv_mo K hfs v)) (st_mo K hfs b) env
  | .cont e, env => by simp only [st]; exact contS_mo (sv_mo K hfs e) env
  | .const v, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.const v)) env
  | .loc s w, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.loc s w)) env
  | .bin op a b, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.bin op a b)) env
  | .pair cs, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.pair cs)) env
  | .call i as, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.call i as)) env
  | .prim p as, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.prim p as)) env
  | .loop z s, env => by simp only [st]; exact exitS_mo (sv_mo K hfs (.loop z s)) env
theorem svL_mo (K : SC) (hfs : ∀ i args, Mo (K.fs i args)) : ∀ (cs : List ParSpec.Nd) (env : Env), Mo (svL K cs env)
  | [], env => by simp only [svL]; exact nilS_mo env
  | c :: cs, env => by simp only [svL]; exact pairS_mo (sv_mo K hfs c) (svL_mo K hfs cs) env
end

theorem defS_mo {p nl : Nat} {Sb : SemW} (hb : ∀ env, Mo (Sb env)) (args : List UInt64) : Mo (defS p nl Sb args) := by
  intro sp sp' H r h h1 h2
  unfold defS at h ⊢; split at h
  · rw [ite_eq_left (by omega)]; exact hb _ _ _ _ _ h (by omega) (by omega)
  · cases h

theorem dflt_mo (a : List UInt64) : Mo (dflt a) := fun _ _ _ _ h => by simp [dflt] at h

theorem MoX.mo {α : Type} {S : Nat → Hp → Except Fail α} (h : MoX S) : Mo (fun sp H => toO (S sp H)) := by
  intro sp sp' H r e h1 h2
  dsimp only at e ⊢
  rw [h sp sp' H h1 h2 (fun q => by rw [q] at e; cases e)]; exact e

theorem semAt_mo (P : Templates.PC) (ds : List ParSpec.DefA) : ∀ (k : Nat) (args : List UInt64), Mo (semAt P ds k args)
  | k, args => by
    -- G5: every self-call depth
    have hD : ∀ j a, Mo (semAtD P ds k j a) := by
      intro j
      induction j with
      | zero =>
        intro a; rw [semAtD_zero]
        refine defS_mo (sv_mo _ (fun n b => ?_) _) a
        simp only [scAt, scW]
        split
        · exact semAt_mo P ds n b
        · split
          · exact dflt_mo b
          · exact dflt_mo b
      | succ j ih =>
        intro a; rw [semAtD_succ]
        refine defS_mo (sv_mo _ (fun n b => ?_) _) a
        simp only [scW]
        split
        · exact semAt_mo P ds n b
        · split
          · exact ih b
          · exact dflt_mo b
    cases ho : P.ov k with
    | some g => rw [semAt_ov P ds ho]; exact MoX.mo (g.mo _ _)
    | none => rw [semAt_eq P ds ho]; exact hD _ args
termination_by k => k

/-- G5: def k's semantics at every self-call depth is monotone in the stack bound -/
theorem semAtD_mo (P : Templates.PC) (ds : List ParSpec.DefA) (k : Nat) : ∀ j a, Mo (semAtD P ds k j a) := by
  intro j
  induction j with
  | zero =>
    intro a; rw [semAtD_zero]
    refine defS_mo (sv_mo _ (fun n b => ?_) _) a
    simp only [scAt, scW]
    split
    · exact semAt_mo P ds n b
    · split <;> exact dflt_mo b
  | succ j ih =>
    intro a; rw [semAtD_succ]
    refine defS_mo (sv_mo _ (fun n b => ?_) _) a
    simp only [scW]
    split
    · exact semAt_mo P ds n b
    · split
      · exact ih b
      · exact dflt_mo b

/- [MainConv2] the converse bridge, layer 2 — existence: when `SemF` succeeds, E's semantics succeeds
given enough stack room above the heap top.  (The relations then come from `NodeOK`.) -/
/-- `S` succeeds once the room above the heap top is at least some `N` -/
def Ex {α : Type} (S : Nat → Hp → Option α) (H : Hp) : Prop :=
  ∃ N, ∀ sp, H.top + N ≤ sp → sp < 2 ^ 62 → ∃ r, S sp H = some r

/-- sequencing: first `S`, then `T` on its result at `sp − c` -/
theorem ex_seq {α β : Type} {S : Nat → Hp → Option α} {T : α → Nat → Hp → Option β} {H : Hp} (c : Nat)
    (getH : α → Hp) (hS : Ex S H) (hM : Mo S)
    (hT : ∀ sp r1, sp < 2 ^ 62 → S sp H = some r1 → Ex (fun sp' (_ : Hp) => T r1 sp' (getH r1)) (getH r1)) :
    Ex (fun sp H => (S sp H).bind fun r1 => T r1 (sp - c) (getH r1)) H := by
  obtain ⟨Na, ha⟩ := hS
  by_cases h0 : H.top + Na < 2 ^ 62
  · obtain ⟨r1, h1⟩ := ha (H.top + Na) (Nat.le_refl _) h0
    obtain ⟨Nb, hb⟩ := hT _ r1 h0 h1
    refine ⟨Na + ((getH r1).top + Nb + c), fun sp hs hs' => ?_⟩
    have e1 := hM _ sp H r1 h1 (by omega) hs'
    obtain ⟨r2, h2⟩ := hb (sp - c) (by omega) (by omega)
    exact ⟨r2, by simp only [e1, Option.bind_some]; exact h2⟩
  · exact ⟨Na, fun sp hs hs' => absurd (Nat.lt_of_le_of_lt hs hs') h0⟩

theorem ex_of_eq {α : Type} {S S' : Nat → Hp → Option α} {H : Hp} (e : ∀ sp, S sp H = S' sp H) (h : Ex S H) : Ex S' H := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun sp a b => by rw [← e]; exact hN sp a b⟩

theorem ex_map {α β : Type} {S : Nat → Hp → Option α} {H : Hp} (f : α → β) (h : Ex S H) :
    Ex (fun sp H => (S sp H).map f) H := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun sp a b => by obtain ⟨r, hr⟩ := hN sp a b; exact ⟨f r, by simp [hr]⟩⟩

theorem leafS_ex (V : Env → UInt64) (env : Env) (H : Hp) : Ex (leafS V env) H :=
  ⟨8, fun sp a _ => ⟨([V env], H), by simp [leafS, show H.top + 8 ≤ sp by omega]⟩⟩

theorem pairS_ex {wa : Nat} {SA SB : SemW} {env : Env} {H : Hp} (hA : Ex (SA env) H) (hM : Mo (SA env))
    (hB : ∀ sp r1, sp < 2 ^ 62 → SA env sp H = some r1 → Ex (SB env) r1.2) : Ex (pairS wa SA SB env) H := by
  have := ex_seq (T := fun r1 sp' H' => (SB env sp' H').bind fun r2 => some (r1.1 ++ r2.1, r2.2)) (8 * wa) Prod.snd hA hM
    (fun sp r1 h0 h1 => by
      obtain ⟨N, hN⟩ := hB sp r1 h0 h1
      exact ⟨N, fun sp' a b => by obtain ⟨r, hr⟩ := hN sp' a b; exact ⟨(r1.1 ++ r.1, r.2), by simp [hr]⟩⟩)
  exact ex_of_eq (fun sp => rfl) this

theorem rightS_ex (b : ParSpec.Nd) {S : SemW} {env : Env} {H : Hp} (h : Ex (S env) H) : Ex (rightS b S env) H := by
  cases hl : leafR b with
  | none => rw [rightS_none hl]; exact h
  | some V => rw [rightS_some hl]; exact ⟨0, fun _ _ _ => ⟨_, rfl⟩⟩

theorem localS_ex : ∀ (w k : Nat) (env : Env) (H : Hp), Ex (localS k w env) H
  | 0, k, env, H => ⟨0, fun _ _ _ => ⟨_, rfl⟩⟩
  | w + 1, k, env, H => pairS_ex (leafS_ex _ env H) (leafS_mo _ env) (fun sp r1 _ h1 => by
      unfold leafS at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1; exact localS_ex w (k + 1) env H
      · cases h1)

/-- the value-mode existence claim -/
def CkEx (ck : List Bool → Option (List Bool × List Nat)) (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ H v, TyG D G True Γ none e ks →
    ck F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → evF cx e env = .ok (.inl v) → Ex (sv K e ew) H
def NodeEx (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop := CkEx (OwnSpec.chk oc e) cx K oc D G e

theorem ex_nconst (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (c : UInt64) : NodeEx cx K oc D G (.const c) := by
  intro _ _ Γ ks F F' es env ew σ H v _ _ _ _ _ _ _ _
  simp only [sv]; exact leafS_ex _ _ H

theorem ex_loc (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (s w : Nat) : NodeEx cx K oc D G (.loc s w) := by
  intro _ _ Γ ks F F' es env ew σ H v _ _ _ _ _ _ _ _
  simp only [sv]; exact localS_ex w s ew H

theorem val_ok_of {r : Out} {v : List W} (h : val r = .ok v) : r = .ok (.inl v) := by
  unfold val at h; split at h <;> simp_all

/-- an operand pair evaluates when the whole BIN / IF head does -/
theorem operands_ex {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {a b : ParSpec.Nd}
    (hNa : NodeOK cx K oc D G a) (hEa : NodeEx cx K oc D G a) (hEb : NodeEx cx K oc D G b) (hC : CtxOK cx D)
    (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    {Γ : List (Option Kd)} {F : List Bool} {env : List W} {ew : Env} {σ : AH} {H : Hp}
    (ta : TyG D G True Γ none a [.w]) (tb : TyG D G True Γ none b [.w]) {a0 b0 : List Bool × List Nat}
    (hca : OwnSpec.chk oc a F = some a0) (hcb : OwnSpec.chk oc b a0.1 = some b0)
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F)
    {va vb : List W} (eva : evF cx a env = .ok (.inl va)) (evb : evF cx b env = .ok (.inl vb)) :
    Ex (pairS 1 (sv K a) (rightS b (sv K b)) ew) H := by
  refine pairS_ex (hEa hC hK2 Γ _ F _ _ env ew σ H va ta hca hE hA h8 hhb hr eva) (sv_mo K hFM a ew)
    fun sp r1 _ h1 => ?_
  obtain ⟨σ1, v1, -, hA1, -, hE1, -, -, h81, hb1, -, -⟩ := hNa hC hK2 Γ _ F _ _ env ew σ sp H r1.1 r1.2 ta hca hE hA h8 hhb hr h1
  exact rightS_ex b (hEb hC hK2 Γ _ _ _ _ env ew σ1 r1.2 vb tb hcb hE1 hA1 h81 hb1
    (hr.keep (chk_keep hK2 hW ta rfl _ _ _ hca).1) evb)

theorem ex_bin (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (op : Nat) (a b : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b) (hEa : NodeEx cx K oc D G a)
    (hEb : NodeEx cx K oc D G b) : NodeEx cx K oc D G (.bin op a b) := by
  intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  cases hT with
  | bin o1 ta tb =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, -⟩ := hc
    simp only [evF, bind, Except.bind] at hev
    cases ea : val (evF cx a env) with
    | error e => rw [ea] at hev; cases hev
    | ok va =>
      cases eb : val (evF cx b env) with
      | error e => rw [ea, eb] at hev; cases hev
      | ok vb =>
        have hp := operands_ex hNa hEa hEb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (val_ok_of ea) (val_ok_of eb)
        have := ex_seq (T := fun r1 sp' H' => match r1.1 with
            | [x, y] => (aluF2 op x y (sp' - 16) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd hp
          (pairS_mo (sv_mo K hFM a) (rightS_mo b (sv_mo K hFM b)) ew) (fun sp r1 _ h1 => by
            obtain ⟨σ2, x1, x2, -, -, hu, -⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy hE hA h8 hhb hr
              (show pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r1.1, r1.2) from h1)
            exact ⟨0, fun sp' _ _ => ⟨([CallProbe.binR op x1 x2], r1.2), by simp [hu, aluF2]⟩⟩)
        simp only [sv]
        exact ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this

theorem loc1_eq (s : Nat) (env : Env) (sp : Nat) (H : Hp) :
    localS s 1 env sp H = if H.top + 8 ≤ sp then some ([env s], H) else none := by
  unfold localS localS pairS leafS nilS
  by_cases c : H.top + 8 ≤ sp <;> simp only [c, ite_true, ite_false, Option.bind_some, Option.bind_none] <;> rfl

theorem binc_eq (K : SC) (s : Nat) (u : UInt64) (env : Env) (sp : Nat) (H : Hp) :
    sv K (.bin 1 (.loc s 1) (.const u)) env sp H =
      if H.top + 8 ≤ sp then some ([env s + u], H) else none := by
  simp only [sv]
  rw [rightS_some (V := fun _ => u) rfl]
  unfold fin2S pairS; rw [loc1_eq]
  by_cases c1 : H.top + 8 ≤ sp
  · simp only [c1, ite_true, Option.bind_some]; rfl
  · simp only [c1, ite_false, Option.bind_none]

/-- A2': the signed IF's operand block (LOCAL, LOCAL in a register) needs less room than the biased one (LOCAL + u, twice) and, when
`cmpF 2 (x + u) (y + u) ↔ cmpF 3 x y` (u = 2^63, `sig_cmp`), gives the same comparison, so it succeeds with the same
result wherever the biased one does. Generic in u, and no `simp`/`rw` on goals that hold the comparison: elaborating
`cmpF` on the 2^63 numeral by unfolding runs out of memory. -/
theorem sig_sub (K : SC) (s s' : Nat) (u : UInt64) (hu : ∀ x y, cmpF 2 (x + u) (y + u) ↔ cmpF 3 x y)
    (T E : SemW) (env : Env) (sp : Nat) (H : Hp) (r : List UInt64 × Hp)
    (h : ifS 2 (pairS 1 (sv K (.bin 1 (.loc s 1) (.const u))) (rightS (.bin 1 (.loc s' 1) (.const u)) (sv K (.bin 1 (.loc s' 1) (.const u))))) T E env sp H = some r) :
    ifS 3 (pairS 1 (localS s 1) (rightS (.loc s' 1) (localS s' 1))) T E env sp H = some r := by
  unfold ifS pairS at h ⊢
  rw [rightS_none rfl] at h
  simp only [binc_eq] at h; simp only [loc1_eq, rightS_loc1]
  simp only [Nat.mul_one] at h
  by_cases c1 : H.top + 8 ≤ sp
  · rw [ite_eq_left c1, Option.bind_some] at h
    dsimp only at h
    by_cases c2 : H.top + 8 ≤ sp - 8
    · rw [ite_eq_left c2, Option.bind_some, Option.bind_some] at h
      dsimp only [List.cons_append, List.nil_append] at h
      rw [ite_eq_left c1, Option.bind_some, Option.bind_some, Option.bind_some]
      dsimp only [List.cons_append, List.nil_append]
      by_cases hc : cmpF 3 (env s) (env s')
      · rw [ite_eq_left ((hu _ _).2 hc)] at h; rw [ite_eq_left hc]; exact h
      · rw [ite_eq_right (fun q => hc ((hu _ _).1 q))] at h; rw [ite_eq_right hc]; exact h
    · rw [ite_eq_right c2, Option.bind_none, Option.bind_none] at h; cases h
  · rw [ite_eq_right c1, Option.bind_none, Option.bind_none] at h; cases h

/-- the same for a tail-mode IF -/
theorem sig_subT (K : SC) (s s' : Nat) (u : UInt64) (hu : ∀ x y, cmpF 2 (x + u) (y + u) ↔ cmpF 3 x y)
    (T E : SemT) (env : Env) (sp : Nat) (H : Hp) (r : TRes × Hp)
    (h : ifTS 2 (pairS 1 (sv K (.bin 1 (.loc s 1) (.const u))) (rightS (.bin 1 (.loc s' 1) (.const u)) (sv K (.bin 1 (.loc s' 1) (.const u))))) T E env sp H = some r) :
    ifTS 3 (pairS 1 (localS s 1) (rightS (.loc s' 1) (localS s' 1))) T E env sp H = some r := by
  unfold ifTS pairS at h ⊢
  rw [rightS_none rfl] at h
  simp only [binc_eq] at h; simp only [loc1_eq, rightS_loc1]
  simp only [Nat.mul_one] at h
  by_cases c1 : H.top + 8 ≤ sp
  · rw [ite_eq_left c1, Option.bind_some] at h
    dsimp only at h
    by_cases c2 : H.top + 8 ≤ sp - 8
    · rw [ite_eq_left c2, Option.bind_some, Option.bind_some] at h
      dsimp only [List.cons_append, List.nil_append] at h
      rw [ite_eq_left c1, Option.bind_some, Option.bind_some, Option.bind_some]
      dsimp only [List.cons_append, List.nil_append]
      by_cases hc : cmpF 3 (env s) (env s')
      · rw [ite_eq_left ((hu _ _).2 hc)] at h; rw [ite_eq_left hc]; exact h
      · rw [ite_eq_right (fun q => hc ((hu _ _).1 q))] at h; rw [ite_eq_right hc]; exact h
    · rw [ite_eq_right c2, Option.bind_none, Option.bind_none] at h; cases h
  · rw [ite_eq_right c1, Option.bind_none, Option.bind_none] at h; cases h

theorem sig_cmp (x y : UInt64) : cmpF 2 (x + 9223372036854775808) (y + 9223372036854775808) ↔ cmpF 3 x y := by
  unfold cmpF; rw [CmpTab.sem_signed]

theorem ex_ite (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b) (hEa : NodeEx cx K oc D G a)
    (hEb : NodeEx cx K oc D G b) (hEt : NodeEx cx K oc D G t) (hEe : NodeEx cx K oc D G e) :
    NodeEx cx K oc D G (.ite c a b t e) := by
  intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  suffices hU : Ex (ifS c (pairS 1 (sv K a) (rightS b (sv K b))) (sv K t) (sv K e) ew) H by
    simp only [sv]
    cases hsig : sigS c a b with
    | none => exact hU
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      obtain ⟨N, hN⟩ := hU
      exact ⟨N, fun sp h1 h2 => by
        obtain ⟨r, hr⟩ := hN sp h1 h2
        exact ⟨r, sig_sub K s s' _ sig_cmp _ _ ew sp H r hr⟩⟩
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    have hev0 := hev
    simp only [evF, bind, Except.bind] at hev
    cases ea : val (evF cx a env) with
    | error e' => rw [ea] at hev; cases hev
    | ok va =>
      cases eb : val (evF cx b env) with
      | error e' => rw [ea, eb] at hev; cases hev
      | ok vb =>
        have hp := operands_ex hNa hEa hEb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (val_ok_of ea) (val_ok_of eb)
        have := ex_seq (T := fun r1 sp' H' => match r1.1 with
            | [x, z] => if cmpF c x z then sv K t ew sp' H' else sv K e ew sp' H' | _ => none) 0 Prod.snd hp
          (pairS_mo (sv_mo K hFM a) (rightS_mo b (sv_mo K hFM b)) ew) (fun sp r1 _ hr1 => by
            obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
              hE hA h8 hhb hr (show pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r1.1, r1.2) from hr1)
            have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
              evF_ite_w hc12 eva evb
            rw [hev'] at hev0
            simp only [hu]
            by_cases hcmp : cmpF c x1 x2
            · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)] at hev0
              obtain ⟨N, hN⟩ := hEt hC hK2 Γ ks _ _ _ env ew σ2 r1.2 v tt h1 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_true]; exact hN sp' a b⟩
            · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))] at hev0
              obtain ⟨N, hN⟩ := hEe hC hK2 Γ ks _ _ _ env ew σ2 r1.2 v te h3 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_false]; exact hN sp' a b⟩)
        exact ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this

theorem hd_ex {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {v : ParSpec.Nd} (h : ∀ ds, CkEx (OwnSpec.chkV oc ds v) cx K oc D G v) {w : Nat} {ds : List Nat}
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {Γ ks F F' es env ew σ H x} (hT : TyGH D G True Γ v ks) (hw : ks.length = w) (hc : OwnSpec.chkV oc ds v F = some (F', es))
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F) (hev : evF cx v env = .ok (.inl x)) :
    Ex (letV K.hb (frV w v) (sv K v) ew) H := by
  cases hT with
  | val hT => rw [hT.frV w]; exact h ds hC hK2 Γ ks F F' es env ew σ H x hT hc hE hA h8 hhb hr hev
  | free hj hb => cases hb trivial; subst hw; exact ⟨0, fun sp _ _ => let ⟨H', e⟩ := (free_ok (cx := cx) (sp := sp) hK2 hj hc hE hA).1; ⟨_, e⟩⟩

theorem ex_let (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (hEv : ∀ ds, CkEx (OwnSpec.chkV oc ds v) cx K oc D G v) (hEb : NodeEx cx K oc D G b) :
    NodeEx cx K oc D G (.letE s w v b) := by
  intro hC hK2 Γ ks F F' es env ew σ H vv hT hc hE hA h8 hhb hr hev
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
      have hev0 := hev
      simp only [evF, bind, Except.bind] at hev
      cases ea : val (evF cx v env) with
      | error e' => rw [ea] at hev; cases hev
      | ok x0 =>
        have evx := val_ok_of ea
        have := ex_seq (T := fun r1 sp' H' => sv K b (setW ew s w r1.1) sp' H') 0 Prod.snd
          (hd_ex hEv hC hK2 hv htv hcv hE hA h8 hhb hr evx) (letV_mo (sv_mo K hFM v) ew) (fun sp r1 _ hs1 => by
            obtain ⟨σ1, x, evv, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
              hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1
            rw [evx] at evv
            have hx0 : x0 = x := by simpa using evv
            subst x0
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
            rw [hle] at hev0
            exact hEb hC hK2 _ ks _ _ _ _ _ σ1 r1.2 vv hb hcb hEb' hA1 h81 hb1 hrv hev0)
        simp only [sv]
        exact ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this
    · cases hc

/-- argument lists -/
def ClaimEx (K : SC) (oc : OwnSpec.Cx) (T : List (Option Kd) → List Kd → Prop) (cs : List ParSpec.Nd)
    (E : List W → Except Stop (List W)) (S : SemW) : Prop :=
    ∀ {Γ ks ds F F1 es0 esA env ew σ H v}, T Γ ks → OwnSpec.lstA oc cs ds F es0 = some (F1, esA) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    E env = .ok v → Ex (S ew) H
def LstEx (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (cs : List ParSpec.Nd) : Prop :=
  ClaimEx K oc (fun Γ ks => TyGL D G True Γ cs ks) cs (evFL cx cs) (svL K cs)
def ItemEx (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (n : ParSpec.Nd) : Prop :=
  ClaimEx K oc (fun Γ ks => TyG D G True Γ none n ks) [n] (fun env => val (evF cx n env)) (sv K n)

theorem lst_ex2 (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) :
    (∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) → LstEx cx K oc D G cs) ∧
    ∀ n, (∀ m ∈ flat oc.ids [n], NodeOK cx K oc D G m ∧ NodeEx cx K oc D G m) → ItemEx cx K oc D G n := by
  refine flat_ind ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _; exact ⟨0, fun _ _ _ => ⟨([], H), by simp [svL, nilS]⟩⟩
  · intro n r hN hn ih Γ ks ds F F1 es0 esA env ew σ H v hT hl hE hA h8 hb hr hev
    cases hT with
    | cons tn tr _ =>
      rw [OwnSpec.lstA_split] at hl
      obtain ⟨x, hcn, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [evFL, bind, Except.bind] at hev
      cases en : val (evF cx n env) with
      | error e => rw [en] at hev; cases hev
      | ok vn =>
        cases er : evFL cx r env with
        | error e => rw [en, er] at hev; cases hev
        | ok vr =>
          simp only [svL]
          refine pairS_ex (hn tn hcn hE hA h8 hb hr en)
            (sv_mo K hFM n ew) fun sp r1 _ h1 => ?_
          obtain ⟨σ1, v1, -, -, -, hA1, -, hE1, -, -, h81, hb1, -, -⟩ := (lst_ok2 cx K oc D hC hK2 hW).2 n (fun m hm => (hN m hm).1)
            tn hcn hE hA h8 hb hr (show sv K n ew sp H = some (r1.1, r1.2) from h1)
          exact ih tr hl hE1 hA1 h81 hb1 (hr.keep (item_keep hK2 hW tn hcn).1) er
  · intro cs ih Γ ks ds F F1 es0 esA env ew σ H v hT hl hE hA h8 hb hr hev
    cases hT with
    | pair tl =>
      rw [OwnSpec.lstA_pair] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx cs env with
      | error e => rw [el] at hev; cases hev
      | ok vl => rw [sv]; exact ih tl hx hE hA h8 hb hr el
  · intro i as hi hN ih Γ ks ds F F1 es0 esA env ew σ H v hT hl hE hA h8 hb hr hev
    cases hT with
    | call tl hd hgi =>
      rw [OwnSpec.lstA_id _ hi] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx as env with
      | error e => rw [el] at hev; cases hev
      | ok vl =>
        rw [sv]
        refine ex_of_eq (fun sp => rfl) (ex_seq (T := fun (r1 : List UInt64 × Hp) sp' H' => K.fs i r1.1 sp' H') (8 * K.npwOf i) Prod.snd
          (ih tl hx hE hA h8 hb hr el) (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
        obtain ⟨σ1, v1, esN, hes, evl, hA1, hR1, _⟩ := lst_ok cx K oc D hC hK2 hW as (fun m hm => (hN m hm).1)
          tl hx hE hA h8 hb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
        obtain ⟨N, h⟩ := ((hW.id _ _ _ (by simp only [OwnSpec.idc, Bool.and_eq_true] at hi; exact hi.2) hd).2 r1.1
          (by rw [← hR1.len.2, ← (evFL_ok hC tl env hE.ty).2 v1 evl, kOf_length])).2
        exact ⟨N, fun sp a _ => h sp _ a⟩
  · intro n hp hi hN Γ ks ds F F1 es0 esA env ew σ H v tn hl hE hA h8 hb hr hev
    rw [OwnSpec.lstA_cons _ hp hi] at hl
    obtain ⟨x, hcn, -⟩ := Option.bind_eq_some_iff.1 hl
    exact hN.2 hC hK2 Γ _ F _ _ env ew σ H v tn hcn hE hA h8 hb hr (val_ok_of hev)

theorem lst_ex (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) : ∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) →
      LstEx cx K oc D G cs := (lst_ex2 cx K oc D hC hK2 hW hFM).1

theorem ex_pair (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (cs : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) : NodeEx cx K oc D G (.pair cs) := by
  intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  cases hT with
  | pair tl =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := hc
    simp only [evF, bind, Except.bind] at hev
    cases el : evFL cx cs env with
    | error e => rw [el] at hev; cases hev
    | ok vl =>
      simp only [sv]
      exact lst_ex cx K oc D hC hK2 hW hFM cs hN tl hl hE hA h8 hhb hr el

/-- the value of a `let` (`letv_ok`) -/
theorem letv_ex {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    {v : ParSpec.Nd} (h1 : NodeEx cx K oc D G v)
    (h2 : ∀ cs, v = .pair cs → ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) (ds : List Nat) :
    CkEx (OwnSpec.chkV oc ds v) cx K oc D G v := by
  cases v with
  | pair cs =>
    intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
    cases hT with
    | pair tl =>
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx cs env with
      | error e => rw [el] at hev; cases hev
      | ok vl => simp only [sv]; exact lst_ex cx K oc D hC hK2 hW hFM cs (h2 cs rfl) tl hc hE hA h8 hhb hr el
  | _ => exact h1

/- [MainConv3] the converse bridge — existence for prims and calls. -/
theorem ex_some {α : Type} {S : Nat → Hp → Option α} {H : Hp} (h : ∀ sp, S sp H ≠ none) : Ex S H :=
  ⟨0, fun sp _ _ => Option.ne_none_iff_exists'.1 (h sp)⟩

theorem take_ex {hb κ i : Nat} (hi : i < nSizes) {H : Hp} {σ : AH} (hA : AHeap hb κ H σ) (env : Env) : Ex (one (fun _ => takeS hb i) env) H :=
  ⟨2000 + 8 * (capOf i + 2), fun sp a b => by obtain ⟨r, h⟩ := hA.room (sp := sp) hi (by omega) b; exact ⟨([r.1], r.2), by simp only [one, h, Option.map_some]⟩⟩

/-- a PRIM's existence on `primS` -/
theorem ex_prim0 (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hFM : ∀ i args, Mo (K.fs i args)) (_ : IniOk K.κ) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) :
    CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ H rv, TyG D G True Γ none (.prim p as) ks →
    OwnSpec.chk oc (.prim p as) F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 →
    K.hb ≤ H.top → R2 oc.K F → evF cx (.prim p as) env = .ok (.inl rv) → Ex (primS K p (svL K as) ew) H := by
  intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  cases hT with
  | prim tl hpk hnil =>
    rename_i ps
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, ⟨yF, yE⟩, hf, -⟩ := hc
    obtain ⟨-, hk⟩ := evFL_ok hC tl env hE.ty
    obtain ⟨-, hfc, hfb⟩ := fin_some (OwnSpec.finP_fin hf)
    simp only [evF, bind, Except.bind] at hev
    cases el : evFL cx as env with
    | error e => rw [el] at hev; cases hev
    | ok va =>
    rw [el] at hev
    have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
    have LE := lst_ex cx K oc D hC hK2 hW hFM as hN tl hl hE hA h8 hhb hr el
    have kv := hk va el
    by_cases h10 : 10 < p
    · -- `+ - *` on Nats
      obtain ⟨hp3, rfl, rfl⟩ := nat_kinds h10 hpk
      rw [primS_nat K h10]
      refine ex_of_eq (fun sp => by rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a, b] => ((natW p a b).map (·, H')).map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
      obtain ⟨a, b, hu, rfl, rfl⟩ := nat_args hp3 hR1 hE1 kv hok hfc
      cases hw : natW p a b with
      | none => simp [primF_nat cx hp3, hw] at hev
      | some w => exact ex_some fun sp' => by simp [hu, hw]
    rcases kinds_cases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left 9
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · exact absurd (by decide) h10
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]; exact leafS_ex _ _ H
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a] => (primF1 K 2 a (sp' - 8) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
      have ln := hR1.len
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨x, rfl⟩ := kOf_w kv
      obtain ⟨u0, hu⟩ := List.length_eq_one_iff.1 (show r1.1.length = 1 by simp at ln; omega)
      exact ex_some fun sp' => by simp [hu, primF1, rdF1]
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]; exact leafS_ex _ _ H
    · simp (config := { decide := true }) only [primS, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a, b] => (primF2 K 4 a b (sp' - 16) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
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
      have hlt : l.length < K.κ := by
        rcases Nat.lt_or_ge l.length cx.κ with h | h
        · rw [hX.κ]; exact h
        · exfalso; simp [primF, prim, push, Nat.not_lt.2 h] at hev
      refine ⟨2016 + 8 * (2 * l.length + 2), fun sp' q1 q2 => ?_⟩
      obtain ⟨r2, hp⟩ := hA1.push_room (v := xw) (sp := sp' - 16) hσ hlt (by omega) (by omega)
      exact ⟨([r2.1], r2.2), by simp (config := { decide := true }) only [hu, primF2, ite_false, hp, Option.map_some]⟩
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]; exact take_ex ini_lt hA _
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a] => (primF1 K 6 a (sp' - 8) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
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
      exact ex_some fun sp' => by simp (config := { decide := true }) [hu, primF1, bsize_at (bufAt_of hA1 hσ)]
    · simp (config := { decide := true }) only [primS, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a, b] => (primF2 K 7 a b (sp' - 16) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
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
      exact ex_some fun sp' => by simp (config := { decide := true }) [hu, primF2, bget_at (bufAt_of hA1 hσ)]
    · simp (config := { decide := true }) only [primS, ite_true, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a, b, c] => (bsetF K.hb a b c (sp' - 24) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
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
      exact ex_some fun sp' => by
        simp only [hu]
        rw [show (bsetF K.hb a iw xw (sp' - 24) r1.2) = bsetF K.hb a iw xw 0 r1.2 from rfl, hp]; simp
    · simp (config := { decide := true }) only [primS, ite_false]
      refine ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (ex_seq (T := fun r1 sp' H' => match r1.1 with
        | [a, b] => (primF2 K 9 a b (sp' - 16) H').map fun x => ([x.1], x.2) | _ => none) 0 Prod.snd LE (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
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
      have hlt : l.length < K.κ := by
        rcases Nat.lt_or_ge l.length cx.κ with h | h
        · rw [hX.κ]; exact h
        · exfalso; simp [primF, prim, push, Nat.not_lt.2 h] at hev
      refine ⟨2016 + 8 * (2 * l.length + 2), fun sp' q1 q2 => ?_⟩
      obtain ⟨r2, hp⟩ := hA1.push_room (v := xw) (sp := sp' - 16) hσ hlt (by omega) (by omega)
      exact ⟨([r2.1], r2.2), by simp (config := { decide := true }) only [hu, primF2, ite_false, hp, Option.map_some]⟩


theorem ex_prim (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) : NodeEx cx K oc D G (.prim p as) := by
  intro hC hK2 Γ ks F F' es env ew σ H rv hT hc hE hA h8 hhb hr hev
  have h0 := ex_prim0 cx K oc D hW hX hFM hκ p as hN hC hK2 Γ ks F F' es env ew σ H rv hT hc hE hA h8 hhb hr hev
  simp only [sv]; exact h0

/-- a def's existence contract: on related arguments, if `SemF`'s meaning succeeds, E's def succeeds with enough room -/
def DefEx (hb κ : Nat) (Pk : List Kd) (P : List Nat) (f : List W → Except Stop (List W))
    (g : List UInt64 → Nat → Hp → Option (List UInt64 × Hp)) : Prop :=
  ∀ σ args ws H res, AHeap hb κ H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws →
    f args = .ok res → Ex (g ws) H

def CallEx (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) : Prop :=
  ∀ (i : Nat) P R, oc.ps[i]? = some P → oc.rs[i]? = some R → ∃ f, cx.defs[i]? = some f ∧
    (G i → ∀ sg, D[i]? = some sg → DefEx K.hb K.κ sg.1 P f (K.fs i))

theorem ex_call (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (hCE : CallEx cx K oc D G) (i : Nat) (as : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) :
    NodeEx cx K oc D G (.call i as) := by
  intro hC hK2 Γ ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  cases hT with
  | call tl hd hgi =>
    simp only [OwnSpec.chk] at hc
    split at hc
    · rename_i P R hP hRr
      obtain ⟨⟨x1, x2⟩, hl, h⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨⟨yF, yE⟩, hf, -⟩ := Option.map_eq_some_iff.1 h
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx as env with
      | error e => rw [el] at hev; cases hev
      | ok va =>
      rw [el] at hev
      obtain ⟨f, hfd, hDE⟩ := hCE i P R hP hRr
      rw [hfd] at hev
      simp only at hev
      cases ef : f va with
      | error e => rw [ef] at hev; cases hev
      | ok res =>
      have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
      have LE := lst_ex cx K oc D hC hK2 hW hFM as hN tl hl hE hA h8 hhb hr el
      simp only [sv]
      refine ex_of_eq (fun sp => rfl) (ex_seq (T := fun (r1 : List UInt64 × Hp) sp' H' => K.fs i r1.1 sp' H') (8 * K.npwOf i) Prod.snd LE
        (svL_mo K hFM as ew) fun sp r1 _ h1 => ?_)
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr (show svL K as ew sp H = some (r1.1, r1.2) from h1)
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨hlP, hfc, hfb⟩ := fin_some hf
      simp only at hlP hfc hfb
      obtain ⟨hArgs, -, -⟩ := fin_args hR1 hE1 hr1 hS1 hM1 hfc hfb hlP (fun i e he => by simpa using hok i e he)
      exact hDE (hgi trivial) _ hd σ1 va r1.1 r1.2 res hA1 h81 hb1 ((evFL_ok hC tl env hE.ty).2 va el) hArgs ef
    · split at hc
      · rename_i hsR; rw [hW.w.1] at hsR; cases hsR
      · cases hc


mutual
/-- **value mode, every node**: `evF` succeeding ⇒ E's `sv` succeeds given enough room -/
theorem ex_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ e : ParSpec.Nd, NodeEx cx K oc D G e
  | .const c => ex_nconst cx K oc D c
  | .loc s w => ex_loc cx K oc D s w
  | .bin op a b => ex_bin cx K oc D hW hFM op a b (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b)
  | .ite c a b t e => ex_ite cx K oc D hW hFM c a b t e (node_all cx K oc D hRs hW hX hCR a)
      (node_all cx K oc D hRs hW hX hCR b) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ t)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ e)
  | .letE s w v b => ex_let cx K oc D hW hFM s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_ex hW hFM (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ v) fun cs e => by subst e; exact exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b)
  | .pair cs => ex_pair cx K oc D hW hFM cs (exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs)
  | .call i as => ex_call cx K oc D hW hFM hCE i as (exs_all cx K oc D hRs hW hX hCR hCE hFM hκ as)
  | .prim p as => ex_prim cx K oc D hW hX hFM hκ p as (exs_all cx K oc D hRs hW hX hCR hCE hFM hκ as)
  | .loop z s => fun _ _ Γ ks F F' es env ew σ H v _ hc => by simp [OwnSpec.chk] at hc
  | .cont e => fun _ _ Γ ks F F' es env ew σ H v hT => by cases hT
theorem exs_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ cs : List ParSpec.Nd, ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n
  | [] => fun _ h => by simp [flat] at h
  | c :: cs => mem_flat (fun d e n hn => by subst e; exact exs_all cx K oc D hRs hW hX hCR hCE hFM hκ d n hn) (fun _ d e n hn => by subst e; exact exs_all cx K oc D hRs hW hX hCR hCE hFM hκ d n hn)
      ⟨node_all cx K oc D hRs hW hX hCR c, ex_all cx K oc D hRs hW hX hCR hCE hFM hκ c⟩
      (exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs)
end

/- [MainConv4] the converse bridge — existence in tail mode (loop arms). -/
def TailEx (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ sk ks F F' es env ew σ H out, TyG D G True Γ (some sk) e ks →
    OwnSpec.chk oc e F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → evF cx e env = .ok out → Ex (st K e ew) H

theorem tex_exit {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} {e : ParSpec.Nd} (hN : NodeEx cx K oc D G e)
    (hT' : ∀ Γ sk ks, TyG D G True Γ (some sk) e ks → TyG D G True Γ none e ks)
    (hst : ∀ env sp H, st K e env sp H = exitS (sv K e) env sp H) : TailEx cx K oc D G e := by
  intro hC hK2 Γ sk ks F F' es env ew σ H out hT hc hE hA h8 hhb hr hev
  obtain ⟨v, rfl⟩ : ∃ v, out = .inl v := by
    cases out with
    | inl v => exact ⟨v, rfl⟩
    | inr st' => obtain ⟨_, h, -⟩ := (evF_ok hC (hT' Γ sk ks hT) env hE.ty).2.2 st' hev; cases h
  exact ex_of_eq (fun sp => (hst ew sp H).symm) (ex_map _ (hN hC hK2 Γ ks F F' es env ew σ H v (hT' Γ sk ks hT) hc hE hA
    h8 hhb hr hev))

theorem tex_cont {cx : Ctx} {K : SC} {oc : OwnSpec.Cx} {D : List Sig} (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (hAll : ∀ n, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n) (e : ParSpec.Nd) : TailEx cx K oc D G (.cont e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H out hT hc hE hA h8 hhb hr hev
  cases hT with
  | cont te =>
    simp only [evF, bind, Except.bind] at hev
    cases ee : val (evF cx e env) with
    | error x => rw [ee] at hev; cases hev
    | ok ve =>
    simp only [st]
    refine ex_map _ ?_
    rw [OwnSpec.chk_cont] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := Option.bind_eq_some_iff.1 hc
    exact (lst_ex2 cx K oc D hC hK2 hW hFM).2 e (fun n _ => hAll n) te hl hE hA h8 hhb hr ee

theorem tex_ite (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a) (hNb : NodeOK cx K oc D G b) (hEa : NodeEx cx K oc D G a)
    (hEb : NodeEx cx K oc D G b) (hEt : TailEx cx K oc D G t) (hEe : TailEx cx K oc D G e) :
    TailEx cx K oc D G (.ite c a b t e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H v hT hc hE hA h8 hhb hr hev
  suffices hU : Ex (ifTS c (pairS 1 (sv K a) (rightS b (sv K b))) (st K t) (st K e) ew) H by
    simp only [st]
    cases hsig : sigS c a b with
    | none => exact hU
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      obtain ⟨N, hN⟩ := hU
      exact ⟨N, fun sp h1 h2 => by
        obtain ⟨r, hr⟩ := hN sp h1 h2
        exact ⟨r, sig_subT K s s' _ sig_cmp _ _ ew sp H r hr⟩⟩
  cases hT with
  | ite hc12 ta tb tt te =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := hc
    have hry : R2 oc.K y.1 := by
      obtain ⟨ka, ta'⟩ := chk_keep hK2 hW ta rfl _ _ _ hca
      obtain ⟨kb, tb'⟩ := chk_keep hK2 hW tb rfl _ _ _ hcb
      exact hr.keep ((ka.trans kb).trans (two_keep ta' tb' hy))
    have hev0 := hev
    simp only [evF, bind, Except.bind] at hev
    cases ea : val (evF cx a env) with
    | error e' => rw [ea] at hev; cases hev
    | ok va =>
      cases eb : val (evF cx b env) with
      | error e' => rw [ea, eb] at hev; cases hev
      | ok vb =>
        have hp := operands_ex hNa hEa hEb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (val_ok_of ea) (val_ok_of eb)
        have := ex_seq (T := fun r1 sp' H' => match r1.1 with
            | [x, z] => if cmpF c x z then st K t ew sp' H' else st K e ew sp' H' | _ => none) 0 Prod.snd hp
          (pairS_mo (sv_mo K hFM a) (rightS_mo b (sv_mo K hFM b)) ew) (fun sp r1 _ hr1 => by
            obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
              hE hA h8 hhb hr (show pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r1.1, r1.2) from hr1)
            have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
              evF_ite_w hc12 eva evb
            rw [hev'] at hev0
            simp only [hu]
            by_cases hcmp : cmpF c x1 x2
            · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)] at hev0
              obtain ⟨N, hN⟩ := hEt hC hK2 Γ sk ks _ _ _ env ew σ2 r1.2 v tt h1 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_true]; exact hN sp' a b⟩
            · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))] at hev0
              obtain ⟨N, hN⟩ := hEe hC hK2 Γ sk ks _ _ _ env ew σ2 r1.2 v te h3 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_false]; exact hN sp' a b⟩)
        exact ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this

theorem tex_let (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v) (hEv : ∀ ds, CkEx (OwnSpec.chkV oc ds v) cx K oc D G v) (hEb : TailEx cx K oc D G b) :
    TailEx cx K oc D G (.letE s w v b) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H vv hT hc hE hA h8 hhb hr hev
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
      have hev0 := hev
      simp only [evF, bind, Except.bind] at hev
      cases ea : val (evF cx v env) with
      | error e' => rw [ea] at hev; cases hev
      | ok x0 =>
        have evx := val_ok_of ea
        have := ex_seq (T := fun r1 sp' H' => st K b (setW ew s w r1.1) sp' H') 0 Prod.snd
          (hd_ex hEv hC hK2 hv htv hcv hE hA h8 hhb hr evx) (letV_mo (sv_mo K hFM v) ew) (fun sp r1 _ hs1 => by
            obtain ⟨σ1, x, evv, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
              hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1
            rw [evx] at evv
            have hx0 : x0 = x := by simpa using evv
            subst x0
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
            rw [hle] at hev0
            exact hEb hC hK2 _ sk ks _ _ _ _ _ σ1 r1.2 vv hb hcb hEb' hA1 h81 hb1 hrv hev0)
        simp only [st]
        exact ex_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this
    · cases hc

/-- **tail mode, every node** -/
theorem tex_all (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ e : ParSpec.Nd, TailEx cx K oc D G e
  | .ite c a b t e => tex_ite cx K oc D hW hFM c a b t e (node_all cx K oc D hRs hW hX hCR a)
      (node_all cx K oc D hRs hW hX hCR b) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b) (tex_all cx K oc D hRs hW hX hCR hCE hFM hκ t)
      (tex_all cx K oc D hRs hW hX hCR hCE hFM hκ e)
  | .letE s w v b => tex_let cx K oc D hW hFM s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_ex hW hFM (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ v) fun cs _ => exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs) (tex_all cx K oc D hRs hW hX hCR hCE hFM hκ b)
  | .cont e => tex_cont hW hFM (fun n => ⟨node_all cx K oc D hRs hW hX hCR n, ex_all cx K oc D hRs hW hX hCR hCE hFM hκ n⟩) e
  | .loop z s => fun _ _ Γ sk ks F F' es env ew σ H out _ hc => by simp [OwnSpec.chk] at hc
  | .const v => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _) (fun _ _ _ h => by cases h; exact .const)
      (fun _ _ _ => by simp only [st])
  | .loc s w => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _)
      (fun _ _ _ h => by cases h with | loc hk => exact .loc hk) (fun _ _ _ => by simp only [st])
  | .bin op a b => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _)
      (fun _ _ _ h => by cases h with | bin o1 ta tb => exact .bin o1 ta tb) (fun _ _ _ => by simp only [st])
  | .pair cs => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _)
      (fun _ _ _ h => by cases h with | pair tl => exact .pair tl) (fun _ _ _ => by simp only [st])
  | .call i as => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _)
      (fun _ _ _ h => by cases h with | call tl hd hgi => exact .call tl hd hgi) (fun _ _ _ => by simp only [st])
  | .prim p as => tex_exit (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _)
      (fun _ _ _ h => by cases h with | prim tl hp hn => exact .prim tl hp hn) (fun _ _ _ => by simp only [st])

/- [MainConv5] the converse bridge — existence for the fuel loop. -/
theorem loop_ex (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D)
    (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hFM : ∀ i args, Mo (K.fs i args))
    (hκ : IniOk K.κ) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    {sk : List Kd} {m : Nat} {ks : List Kd} {z s : ParSpec.Nd} {z0 s0 : List Bool × List Nat}
    (hlen : oc.K.length = 1 + sk.length + m) (hp : K.p = 1 + sk.length) (hnpw : oc.npw = 1 + sk.length)
    (tz : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) none z ks)
    (ts : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) (some sk) s ks)
    (hz0 : OwnSpec.chk oc z (List.replicate (1 + sk.length + m) false) = some z0)
    (hs0 : OwnSpec.chk oc s (List.replicate (1 + sk.length + m) false) = some s0) (σ0 : AH) (OA : UInt64 → Prop) :
    ∀ N σ H env ew v, LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
      (List.replicate (1 + sk.length + m) false) K.hb K.κ σ H env ew → (ew 0).toNat = N → env[0]? = some (.w (ew 0)) →
      loopRun (evF cx z) (evF cx s) N env = .ok v →
      Ex (fun sp H => loopGo K.p (st K z) (st K s) sp N ew H) H := by
  have hr0 := r2_init (Kk := oc.K) hlen
  obtain ⟨ks0, ts0⟩ := chk_keep_tail hK2 hW ts _ _ _ hs0
  intro N
  induction N with
  | zero =>
    intro σ H env ew v hI h0 he0 hrun
    have hz : ew 0 = 0 := UInt64.toNat_inj.1 (by simpa using h0)
    simp only [loopRun] at hrun
    have evz := val_ok_of hrun
    have E := ex_all cx K oc D hRs hW hX hCR hCE hFM hκ z hC hK2 _ ks _ _ _ env ew σ H v tz hz0 hI.E hI.A hI.t8 hI.tb
      hr0 evz
    refine ex_of_eq (fun sp => ?_) (ex_map id E)
    rw [loopGo, ite_eq_left hz, st_none K tz rfl]
    cases h : sv K z ew sp H <;> simp [h, exitS, exitOnly]
  | succ N ih =>
    intro σ H env ew v hI h0 he0 hrun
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
    simp only [loopRun, hss1, bind, Except.bind] at hrun
    cases evo : evF cx s (.w (UInt64.ofNat N) :: tl) with
    | error e => rw [evo] at hrun; cases hrun
    | ok out0 =>
    rw [evo] at hrun
    have ES := tex_all cx K oc D hRs hW hX hCR hCE hFM hκ s hC hK2 _ sk ks _ _ _ _ _ σ H out0 ts hs0 hE1 hI.A hI.t8
      hI.tb hr0 evo
    refine ex_of_eq (fun sp => ?_) (ex_seq (T := fun (r1 : TRes × Hp) sp' H' => match r1.1 with
        | .inl vs => some (vs, H')
        | .inr st' => loopGo K.p (st K z) (st K s) sp' N (setW (decE ew) 1 (K.p - 1) st') H') 0 Prod.snd ES
      (st_mo K hFM s _) fun sp r1 _ hss => ?_)
    · rw [loopGo, ite_eq_right hnz]; simp only [Nat.sub_zero]; rfl
    obtain ⟨σ2, out, evs, hA2, hE2, hCh2, hM2, h82, hb2, hout⟩ :=
      tail_all cx K oc D hRs hW hX hCR s hC hK2 _ sk ks _ _ _ _ _ σ sp H r1.1 r1.2 ts hs0 hE1 hI.A hI.t8 hI.tb hr0 hss
    rw [evo] at evs; cases evs
    have hFr := frame_step hI.Fr hCh2 ks0 hO1
    rcases hout with ⟨v', vs', rfl, hr1, -⟩ | ⟨st', ws, rfl, hr1, hst⟩
    · exact ex_some fun sp' => by simp [hr1]
    · simp only at hrun
      simp only [hr1]
      have kst := (evF_ok hC ts _ hE1.ty).2.2 st' evo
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
      rw [show K.p - 1 = sk.length by omega]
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
      rw [hss2] at hrun
      exact ih σ2 r1.2 _ _ v hIn (by rw [hw0]; exact toNat_ofNat_lt (by have := (ew 0).toNat_lt; omega))
          (by simp [hw0]) hrun

/- [MainConv6] the converse bridge — one def meets the existence contract (`def_ex`). -/
theorem defS_ex {p nl : Nat} {Sb : SemW} {args : List UInt64} {H : Hp} (h : Ex (Sb (argEnv p args)) H) :
    Ex (defS p nl Sb args) H := by
  obtain ⟨N, hN⟩ := h
  refine ⟨2016 + 8 * (nl - p) + N, fun sp a b => ?_⟩
  unfold defS; rw [ite_eq_left (by omega)]
  exact hN _ (by omega) (by omega)

theorem def_ex (cx : Ctx) (K : SC) (oc : OwnSpec.Cx) (D : List Sig) (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (d : ParSpec.DefA) (sg : Sig) (R : List Nat)
    (hTy : TyGDef D G True d sg) {ids0 : List Bool} (ps0 rs0 : List (List Nat)) (hpl : ps0.length = rs0.length)
    (hdo : OwnSpec.defOk ids0 ps0 rs0 oc.K d = some R)
    (hoc : oc = ({ ps := ps0, rs := rs0, K := oc.K, npw := d.npw, ids := ids0 } : OwnSpec.Cx).view R) (hp : K.p = d.npw) :
    DefEx K.hb K.κ sg.1 (oc.K.take d.npw) (defMeanF cx.inp cx.κ cx.defs d) (defS d.npw d.nslots (sv K d.body)) := by
  intro σ args ws H res hA h8 hhb hk hArgs hf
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
    refine defS_ex ?_
    have hdm : defMeanF cx.inp cx.κ cx.defs d = fun ps =>
        if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
          let v ← val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
          if v.length = d.nres then pure v else .error .stuck
        else .error .stuck := rfl
    rw [hdm] at hf
    simp only [hal, t2, and_self, ite_true, bind, Except.bind] at hf
    cases evb : val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (args ++ List.replicate (d.nslots - d.npw) (.w 0))) with
    | error e => rw [evb] at hf; cases hf
    | ok v =>
    have evb' := val_ok_of evb
    generalize hbd : d.body = body at t4 hr evb' ⊢
    cases t4 with
    | plain tb =>
      split at hr
      · cases tb
      · obtain ⟨⟨x1, x2⟩, hx, -⟩ := Option.bind_eq_some_iff.1 hr
        replace hx := V none (.inl rfl) _ _ _ hx
        exact ex_all cx K oc D hRs hW hX hCR hCE hFM hκ _ hC hK2 _ sg.2 _ _ _ _ _ σ H v tb hx hE0 hA h8 hhb hr0 evb'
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
      simp only [evF, List.cons_append, bind, Except.bind] at evb'
      cases hlr : loopRun (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ z e) (fun e => evF ⟨cx.inp, cx.κ, cx.defs⟩ s e) n0.toNat
          (W.w n0 :: (rest ++ List.replicate (d.nslots - d.npw) (W.w 0))) with
      | error e => rw [hlr] at evb'; cases evb'
      | ok v' =>
      have E := loop_ex cx K oc D hRs hW hX hCR hCE hFM hκ hC hK2 (by omega) (by omega) (by omega) tz ts hz0 hs0 σ _
        n0.toNat σ H _ _ v' hLI (by rw [hw0]) (by simp [hw0]) hlr
      simp only [sv]
      exact ex_of_eq (fun sp => by simp only [loopS, hw0]) E
  · cases hdo

/- [MainConv7] the converse bridge — the program: every def meets both contracts, and when `SemF`
succeeds, main's E semantics succeeds given enough room (`main_ex`). -/
/-- with enough room the routines succeed where the defs do -/
abbrev OvEx (ov : Nat → Option HandRun) (κ : Nat) := OvP (fun hb g sg Pk _ f => DefEx hb κ sg.1 Pk f (oD (g.run hb))) ov κ

/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_both (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hve : OvEx P.ov P.κ inp sigs Ks ds) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧ modesTo Ks ds n = some (ps, rs) ∧
      OwnSpec.progI ((ds.take n).map OwnSpec.isId) ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i, i < n → ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (meansF inp P.κ [] ds)[i]? = some f ∧
          (G i → DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i) ∧
          DefEx P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAt P ds i)) := by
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
      -- G5: the def's context at self-call depth j: self entry `f` (SemF) / `g` (E) meeting the def's own contracts
      have hpl : ps.length = rs.length := by rw [hl1, hl2]
      have hmn : ((meansF inp P.κ [] ds).take n).length = n := by
        rw [List.length_take, means_len]; simp; omega
      have hDt : sigs.take (n + 1) = sigs.take n ++ [sigs[n]] := List.take_succ_eq_append_getElem hsn
      have hT1 : TyGDef (sigs.take n ++ [sigs[n]]) G (G n) ds[n] sigs[n] := hDt ▸ ⟨t1, t2, t3, t4⟩
      let oc : OwnSpec.Cx := ({ ps, rs, K, npw := ds[n].npw, ids := (ds.take n).map OwnSpec.isId } : OwnSpec.Cx).view R
      let Kg := fun g => scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g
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
      have hW := fun f g => (⟨hW0, ids_run P inp (fun k g h => (hv k g h).1) hts (by omega) f g⟩ : RsX (cxf f) (Kg g) oc (sigs.take (n + 1)))
      have hK2' : ∀ s, oc.K.getD s 0 ≤ 2 := fun s => by
        show K.getD s 0 ≤ 2
        rw [List.getD_eq_getElem?_getD]
        cases h : K[s]? with
        | none => simp
        | some k => exact hK2 K hKmem k (List.mem_of_getElem? h)
      -- the callee entries of `oc`: below n from `hall`, n itself = (f, g)
      have callee : ∀ (f : List W → Except Stop (List W)) (g : SemD) (i : Nat) P' R', oc.ps[i]? = some P' →
          oc.rs[i]? = some R' → ∃ f', (cxf f).defs[i]? = some f' ∧ ((i < n ∧ ∃ R0, rs[i]? = some R0 ∧ R' = R0 ∧
            P' = (Ks.getD i []).take (dA ds i).npw ∧ (meansF inp P.κ [] ds)[i]? = some f' ∧ (Kg g).fs i = semAt P ds i) ∨
            (i = n ∧ P' = K.take ds[n].npw ∧ R' = R ∧ f' = f ∧ (Kg g).fs i = g)) := by
        intro f g i P' R' hp hr
        simp only [oc, OwnSpec.Cx.view] at hp hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hp hr
          obtain ⟨R0, h0, -, -, hp0, f', hf', -⟩ := hall i hi
          rw [hp] at hp0; cases hp0
          refine ⟨f', by simp only [cxf]; rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]; exact hf',
            .inl ⟨hi, R0, h0, by rw [hr] at h0; cases h0; rfl, rfl, hf', by simp [Kg, scW, hi]⟩⟩
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hp hr; simp [hl1] at hp; simp [hl2] at hr
          exact ⟨f, by simp only [cxf]; rw [List.getElem?_append_right (by omega)]; simp [hmn],
            .inr ⟨rfl, hp.symm, hr.symm, rfl, by simp [Kg, scW]⟩⟩
      have step : G n → ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] → (∀ a, Mo (g a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g → DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (Kg g) (dA ds n).body)) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (Kg g) (dA ds n).body)) := by
        intro hgn f g hf hgm hfr hfe
        have hCR : CallR (cxf f) (Kg g) oc (sigs.take (n + 1)) G := fun i P' R' hp hr => by
          obtain ⟨f', hf', hc⟩ := callee f g i P' R' hp hr
          refine ⟨f', hf', fun hgi sg' hs => ?_⟩
          rcases hc with ⟨hi, R0, h0, rfl, rfl, hmf, hfs⟩ | ⟨rfl, rfl, rfl, rfl, hfs⟩
          · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨hdr, -⟩ := hgg hgi
            rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
            rw [List.getElem?_take_of_lt (by omega)] at hs
            have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
            rw [this] at hdr; rw [hfs]; exact hdr
          · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
            rw [hfs]; exact hfr
        have hCE : CallEx (cxf f) (Kg g) oc (sigs.take (n + 1)) G := fun i P' R' hp hr => by
          obtain ⟨f', hf', hc⟩ := callee f g i P' R' hp hr
          refine ⟨f', hf', fun hgi sg' hs => ?_⟩
          rcases hc with ⟨hi, R0, h0, rfl, rfl, hmf, hfs⟩ | ⟨rfl, rfl, rfl, rfl, hfs⟩
          · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨-, hde⟩ := hgg hgi
            rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
            rw [List.getElem?_take_of_lt (by omega)] at hs
            have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
            rw [this] at hde; rw [hfs]; exact hde
          · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
            rw [hfs]; exact hfe
        have hFMn : ∀ i args, Mo ((Kg g).fs i args) := fun i a => by
          simp only [Kg, scW]
          split
          · exact semAt_mo P ds i a
          · split
            · exact hgm a
            · exact dflt_mo a
        have hX : CtxR (cxf f) (Kg g) := ⟨rfl, by simp [Kg, cxf, scW, hc29], by simp [Kg, cxf, scW, hinp], hil, by simpa [Kg, scW] using hκ⟩
        have hC' : CtxOK (cxf f) (sigs.take (n + 1)) := hDt ▸ ctx_snoc (ctxOK_take hC n) hf
        have hDR := def_ok (cxf f) (Kg g) oc (sigs.take (n + 1)) hRs (hW f g) hX hCR hC' hK2' ds[n] sigs[n] R ps rs hpl
          (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) hd rfl (by simp only [Kg, scW, hda])
        have hDE := def_ex (cxf f) (Kg g) oc (sigs.take (n + 1)) hRs (hW f g) hX hCR hCE hFMn (by simpa [Kg, scW] using hκ) hC'
          hK2' ds[n] sigs[n] R (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) ps rs hpl hd rfl (by simp only [Kg, scW, hda])
        rw [← hda] at hDR hDE ⊢; exact ⟨hDR, hDE⟩
      have hJ : G n → ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro hgn j
        induction j with
        | zero =>
          rw [defMeanRF, semAtD_zero]
          exact step hgn _ dflt (resp_cap _) dflt_mo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        | succ j ih =>
          rw [defMeanRF, semAtD_succ]
          exact step hgn _ _ (defMeanRF_ok (ctxOK_take hC n) hT1 j) (semAtD_mo P ds n j) ih.1 ih.2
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
            rw [semAt_ov P ds ho]
            have hres : resultsOf Ks ds i = some R := by simp only [resultsOf, hst, Option.bind_some]; rw [hKn, hda]; exact hd
            have := And.intro ((hv i g ho).2 P.hb R _ hres hmg) ((hve i g ho).2 P.hb R _ hres hmg)
            rwa [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn], hKn, hda] at this
          | none =>
          refine ⟨fun σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs => ?_, fun σ args ws H res a1 a2 a3 a4 a5 hf => ?_⟩
          · rw [semAt_eq P ds ho, hda] at hs
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep]
            exact (hJ hgi _).1 σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep] at hf
            have E := (hJ hgi _).2 σ args ws H res a1 a2 a3 a4 a5 hf
            obtain ⟨N, hN⟩ := E
            exact ⟨N, fun sp h1 h2 => by rw [semAt_eq P ds ho, hda]; exact hN sp h1 h2⟩
    · simp at hpo

/-- **main, existence**: if `SemF` succeeds, then from any well-formed heap above `hb`, main's E semantics succeeds
given enough room, and its result is what `SemF` returns -/
theorem main_ex (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hve : OvEx P.ov P.κ inp sigs Ks ds) (H : Hp) (hA0 : AHeap P.hb P.κ H (fun _ => none)) (y : List UInt8) (hS : SemF P.κ ds inp = .ok y) :
    ∃ N, ∀ sp, H.top + N ≤ sp → sp < 2 ^ 62 → ∃ a l H', semAt P ds (ds.length - 1) [] sp H = some ([a], H') ∧
      BufAt P.hb P.κ H' a l ∧ y = l.map UInt64.toUInt8 := by
  obtain ⟨hsl, hts, hlast, hgm⟩ := id hTy
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, -, hall⟩ := prog_both P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hv hve ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, -, -, f, hf, hgg⟩ := hall (ds.length - 1) hk; obtain ⟨-, hDE⟩ := hgg hgm
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  rw [hsg] at hDE
  obtain ⟨t1, -, -, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDE
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hf' : (meansF inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  have hS0 := hS
  unfold SemF at hS0
  rw [List.getLast?_eq_getElem?, hml, hf'] at hS0
  obtain ⟨res, hres⟩ : ∃ res, f [] = .ok res := by
    simp only at hS0; split at hS0
    · exact ⟨_, by assumption⟩
    · exact ⟨_, by assumption⟩
    · cases hS0
  obtain ⟨N, hN⟩ := hDE _ [] [] H res hA0 hA0.top.1 hA0.top.2 rfl hAr hres
  refine ⟨N, fun sp h1 h2 => ?_⟩
  obtain ⟨⟨vs, H'⟩, hs⟩ := hN sp h1 h2
  obtain ⟨a, l, rfl, hb, hS'⟩ := main_bridge P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hv sp H vs H' hA0 hs
  rw [hS] at hS'
  exact ⟨a, l, H', hs, hb, by cases hS'; rfl⟩

/- [MainConv8] E's form of the room theorem.  `memoryNeeded` is a function of the program and its
input only, so the room bound must not depend on the work block's base (hb = base + 16) or on Gen's def table T:
* `sv` never reads `K.T` (T only places code), so `semAt` does not depend on T (`semAt_T`);
* hb takes finitely many values (base < 2^32) and room is monotone, so the largest of finitely many bounds is uniform
  (`unif_fin`). -/
mutual
theorem wd_T (K : SC) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, wd { K with T := T' } e = wd K e
  | .ite _ _ _ t _ => by simp only [wd]; rw [wd_T K T' t]
  | .letE _ _ _ b => by simp only [wd]; rw [wd_T K T' b]
  | .pair cs => by simp only [wd]; rw [wdL_T K T' cs]
  | .const _ | .loc _ _ | .bin _ _ _ | .call _ _ | .prim _ _ | .loop _ _ | .cont _ => by simp only [wd]
theorem wdL_T (K : SC) (T' : Nat → Nat) : ∀ cs : List ParSpec.Nd, wdL { K with T := T' } cs = wdL K cs
  | [] => by simp only [wdL]
  | c :: cs => by simp only [wdL]; rw [wd_T K T' c, wdL_T K T' cs]
end

mutual
theorem sv_T (K : SC) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, sv { K with T := T' } e = sv K e
  | .const _ => by simp only [sv]
  | .loc _ _ => by simp only [sv]
  | .bin op a b => by simp only [sv]; rw [sv_T K T' a, sv_T K T' b]
  | .ite c a b t e => by simp only [sv]; rw [sv_T K T' a, sv_T K T' b, sv_T K T' t, sv_T K T' e]
  | .letE s w v b => by simp only [sv]; rw [sv_T K T' v, sv_T K T' b]
  | .pair cs => by simp only [sv]; rw [svL_T K T' cs]
  | .call id as => by simp only [sv]; rw [svL_T K T' as]
  | .prim pn as => by simp only [sv]; rw [svL_T K T' as]; rfl
  | .loop z s => by simp only [sv]; rw [st_T K T' z, st_T K T' s]
  | .cont _ => by simp only [sv]
theorem st_T (K : SC) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, st { K with T := T' } e = st K e
  | .ite c a b t e => by simp only [st]; rw [sv_T K T' a, sv_T K T' b, st_T K T' t, st_T K T' e]
  | .letE s w v b => by simp only [st]; rw [sv_T K T' v, st_T K T' b]
  | .cont e => by simp only [st]; rw [sv_T K T' e]
  | .const _ => by simp only [st]; rw [sv_T K T' (.const _)]
  | .loc _ _ => by simp only [st]; rw [sv_T K T' (.loc _ _)]
  | .bin op a b => by simp only [st]; rw [sv_T K T' (.bin op a b)]
  | .pair cs => by simp only [st]; rw [sv_T K T' (.pair cs)]
  | .call id as => by simp only [st]; rw [sv_T K T' (.call id as)]
  | .prim pn as => by simp only [st]; rw [sv_T K T' (.prim pn as)]
  | .loop z s => by simp only [st]; rw [sv_T K T' (.loop z s)]
theorem svL_T (K : SC) (T' : Nat → Nat) : ∀ cs : List ParSpec.Nd, svL { K with T := T' } cs = svL K cs
  | [] => by simp only [svL]
  | c :: cs => by simp only [svL]; rw [sv_T K T' c, svL_T K T' cs, wd_T K T' c]
end

/-- `semAt` does not depend on the def table T -/
theorem semAt_T (P : Templates.PC) (T' : Nat → Nat) (ds : List ParSpec.DefA) :
    ∀ k, semAt { P with T := T' } ds k = semAt P ds k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    -- G5: at every self-call depth
    have hD : ∀ j, semAtD { P with T := T' } ds k j = semAtD P ds k j := by
      intro j
      induction j with
      | zero =>
        rw [semAtD_zero, semAtD_zero]
        have e : scAt { P with T := T' } ds k = { scAt P ds k with T := T' } := by
          simp only [scAt, scW]
          congr 1
          funext n
          by_cases h : n < k
          · simp only [h, ite_true]; exact ih n h
          · simp only [h, ite_false]
        rw [e, sv_T]
      | succ j ihj =>
        rw [semAtD_succ, semAtD_succ]
        have e : scW { P with T := T' } ds k
              (fun n => if _h : n < k then semAt { P with T := T' } ds n else dflt)
              (semAtD { P with T := T' } ds k j) =
            { scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j) with T := T' } := by
          simp only [scW]
          congr 1
          funext n
          by_cases h : n < k
          · simp only [h, ite_true]; exact ih n h
          · simp only [h, ite_false, ihj]
        rw [e, sv_T]
    cases ho : P.ov k with
    | some g => rw [semAt_ov P ds ho, semAt_ov { P with T := T' } ds ho]
    | none =>
    funext xs
    rw [semAt_eq P ds ho, semAt_eq { P with T := T' } ds ho, hD]

/-- finitely many monotone bounds have a common bound -/
theorem unif_fin (Q : Nat → Nat → Prop) (hmono : ∀ b N N', N ≤ N' → Q b N → Q b N') :
    ∀ M, (∀ b < M, ∃ N, Q b N) → ∃ R, ∀ b < M, Q b R
  | 0, _ => ⟨0, fun b h => absurd h (Nat.not_lt_zero b)⟩
  | M + 1, h => by
    obtain ⟨R, hR⟩ := unif_fin Q hmono M (fun b hb => h b (by omega))
    obtain ⟨N, hN⟩ := h M (by omega)
    refine ⟨max R N, fun b hb => ?_⟩
    rcases Nat.lt_or_ge b M with hb' | hb'
    · exact hmono b R _ (Nat.le_max_left _ _) (hR b hb')
    · obtain rfl : b = M := by omega
      exact hmono b N _ (Nat.le_max_right _ _) hN

/-- **the room theorem, E's form**: if `SemF` succeeds, one room bound `R` (independent of the work block's base and of
the def table) makes main's E semantics succeed with `SemF`'s result, from the empty heap at `base + 16` with the stack
top at the block's end rounded down to 8 -/
theorem main_room (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hil : inp.length < 2 ^ 64) (κ : Nat) (hκ : IniOk κ) (y : List UInt8) (hS : SemF κ ds inp = .ok y)
    (ov : Nat → Option HandRun) (hv : OvR ov κ inp sigs Ks ds) (hve : OvEx ov κ inp sigs Ks ds) :
    ∃ R, ∀ (P : Templates.PC) (base len : Nat), P.κ = κ → P.hb = base + 16 → P.c29 = UInt64.ofNat inp.length →
      P.inp = inpW inp → P.ov = ov → base % 8 = 0 → base + len ≤ 2 ^ 32 → R ≤ len →
      ∃ a l H', semAt P ds (ds.length - 1) [] ((base + len) / 8 * 8) (startH (base + 16)) = some ([a], H') ∧
        BufAt P.hb P.κ H' a l ∧ y = l.map UInt64.toUInt8 := by
  let P0 : Nat → Templates.PC := fun b => ⟨κ, b + 16, UInt64.ofNat inp.length, inpW inp, fun _ => 0, ov⟩
  let Q : Nat → Nat → Prop := fun b N => ∀ len, b % 8 = 0 → b + len ≤ 2 ^ 32 → N ≤ len →
    ∃ a l H', semAt (P0 b) ds (ds.length - 1) [] ((b + len) / 8 * 8) (startH (b + 16)) = some ([a], H') ∧
      BufAt (P0 b).hb (P0 b).κ H' a l ∧ y = l.map UInt64.toUInt8
  have hmono : ∀ b N N', N ≤ N' → Q b N → Q b N' := fun b N N' hle hQ len h1 h2 h3 => hQ len h1 h2 (by omega)
  obtain ⟨R, hR⟩ := unif_fin Q hmono (2 ^ 32 + 1) (fun b hb0 => by
    by_cases h8 : b % 8 = 0
    · obtain ⟨N, hN⟩ := main_ex (P0 b) ds sigs Ks inp hTy hO hK2 rfl rfl hil hκ hv hve (startH (b + 16))
        (AHeap.start (hb := b + 16) (by omega) (by unfold nSizes; omega) (by omega)) y hS
      refine ⟨N + 256, fun len _ h2 h3 => hN _ ?_ ?_⟩
      · show b + 16 + 8 * nSizes + 8 + N ≤ (b + len) / 8 * 8; unfold nSizes; omega
      · omega
    · exact ⟨0, fun len h1 => absurd h1 h8⟩)
  refine ⟨R, fun P base len e1 e2 e3 e4 e5 h8 h2 h3 => ?_⟩
  have hP : P = { P0 base with T := P.T } := by
    cases P; simp only [P0] at *; subst e1 e2 e3 e4 e5; rfl
  rw [hP, semAt_T (P0 base) P.T ds]
  obtain ⟨a, l, H', h1, h2', h3'⟩ := hR base (by omega) len h8 h2 h3
  exact ⟨a, l, H', h1, by simpa [P0] using h2', h3'⟩

end NanoMain
