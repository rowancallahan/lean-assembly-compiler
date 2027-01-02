/- Nano/SelfHost/Bridge/MainConvX: the cap half: when `SemF` stops at a full buffer, E's kinded semantics reports `cap`.
(one file for the former MainConvX1 … MainConvX7; each part keeps its header, marked [name].) -/
import Nano.SelfHost.Bridge.MainConv
import Nano.SelfHost.Bridge.SemX
import Nano.SelfHost.Bridge.MainSelfGuard

/- [MainConvX1] the cap half, layer 1 — in E's kinded semantics (`SemX`: cap / room / stuck) every
outcome other than `room` is the same outcome at any larger stack pointer (below 2^62): a success stays the same
success, a `cap` or `stuck` stays.  So a `cap` or `stuck` at little room would persist with ample room. -/
namespace NanoMain
open Templates

theorem bindX {α β : Type} {x x' : Except Fail α} {f f' : α → Except Fail β}
    (hx : x ≠ .error .room → x' = x) (hf : ∀ a, f a ≠ .error .room → f' a = f a)
    (h : x.bind f ≠ .error .room) : x'.bind f' = x.bind f := by
  cases x with
  | error e =>
    have : x' = .error e := hx (fun h' => h (by rw [h']; rfl))
    rw [this]; rfl
  | ok a =>
    rw [hx (by simp)]
    exact hf a h

theorem mapX {α β : Type} {x x' : Except Fail α} (f : α → β) (hx : x ≠ .error .room → x' = x)
    (h : x.map f ≠ .error .room) : x'.map f = x.map f := by
  cases x with
  | error e => rw [hx (fun h' => h (by rw [h']; rfl))]
  | ok a => rw [hx (by simp)]

theorem leafF_mo (V : Env → UInt64) (env : Env) : MoX (leafF V env) := by
  intro sp sp' H h1 h2 h
  unfold leafF at h ⊢; split at h
  · rw [ite_eq_left (by omega), ite_eq_left ‹_›]
  · exact absurd rfl h

theorem nilF_mo (env : Env) : MoX (nilF env) := fun _ _ _ _ _ _ => rfl

theorem pairF_mo {wa : Nat} {SA SB : SemWX} (ha : ∀ env, MoX (SA env)) (hb : ∀ env, MoX (SB env)) (env : Env) :
    MoX (pairF wa SA SB env) := by
  intro sp sp' H h1 h2 h
  simp only [pairF] at h ⊢
  refine bindX (ha env _ _ _ h1 h2) (fun r1 hr => bindX (hb env _ _ _ (by omega) (by omega)) (fun _ _ => rfl) hr) h

theorem rightF_mo (b : ParSpec.Nd) {S : SemWX} (h : ∀ env, MoX (S env)) (env : Env) : MoX (rightF b S env) := by
  cases hl : leafR b with
  | none => rw [rightF_none hl]; exact h env
  | some V => rw [rightF_some hl]; exact fun _ _ _ _ _ _ => rfl

theorem localF_mo : ∀ (w k : Nat) (env : Env), MoX (localF k w env)
  | 0, _, env => nilF_mo env
  | w + 1, k, env => pairF_mo (fun e => leafF_mo _ e) (fun e => localF_mo w (k + 1) e) env

theorem oneF_mo {S : Sem1X} (h : ∀ env, MoX (S env)) (env : Env) : MoX (oneF S env) := by
  intro sp sp' H h1 h2 hr
  simp only [oneF] at hr ⊢
  exact mapX _ (h env _ _ _ h1 h2) hr

theorem takeF_mo (hb i : Nat) : MoX (takeF hb i) := by
  intro sp sp' H h1 h2 h
  have last : ofO Fail.room (takeS hb i sp H) ≠ .error .room → ofO Fail.room (takeS hb i sp' H) = ofO Fail.room (takeS hb i sp H) := fun h => by
    cases e : takeS hb i sp H with
    | none => rw [e] at h; exact absurd rfl h
    | some r => rw [takeS_mo hb i _ _ _ _ e h1 h2]
  unfold takeF at h ⊢; split
  · rename_i hD; rw [ite_eq_left hD] at h
    cases e : hread hb H (hb + 8 * i) with
    | none => rfl
    | some d =>
      rw [e] at h; simp only [ofO, Except.bind] at h ⊢; split
      · rename_i hd; rw [ite_eq_left hd] at h; exact last h
      · rename_i hd; rw [ite_eq_right hd] at h
        cases e2 : hread hb H (hb + d.toNat) with
        | none => rfl
        | some n => rw [e2] at h; exact last h
  · rfl

theorem ifF_mo {c : Nat} {SP ST SE : SemWX} (hp : ∀ env, MoX (SP env)) (ht : ∀ env, MoX (ST env))
    (he : ∀ env, MoX (SE env)) (env : Env) : MoX (ifF c SP ST SE env) := by
  intro sp sp' H h1 h2 h
  simp only [ifF] at h ⊢
  refine bindX (hp env _ _ _ h1 h2) (fun r hr => ?_) h
  split at hr
  · split at hr
    · rename_i hcmp; simp only [hcmp, ite_true] at hr ⊢; exact ht env _ _ _ h1 h2 hr
    · rename_i hcmp; simp only [hcmp] at hr ⊢; exact he env _ _ _ h1 h2 hr
  · rfl

theorem letVF_mo {hb : Nat} {o : Option Nat} {S : SemWX} (h : ∀ env, MoX (S env)) (env : Env) : MoX (letVF hb o S env) := by
  cases o with
  | none => exact h env
  | some j => exact fun _ _ _ _ _ _ => rfl

theorem letF_mo {k w : Nat} {SV SB : SemWX} (hv : ∀ env, MoX (SV env)) (hb : ∀ env, MoX (SB env)) (env : Env) :
    MoX (letF k w SV SB env) := by
  intro sp sp' H h1 h2 h
  simp only [letF] at h ⊢
  exact bindX (hv env _ _ _ h1 h2) (fun r hr => hb _ _ _ _ h1 h2 hr) h

/-- prim closings ignore `sp` -/
def IndX1 (F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) : Prop := ∀ a sp sp' H, F a sp H = F a sp' H
def IndX3 (F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)) : Prop :=
  ∀ a b c sp sp' H, F a b c sp H = F a b c sp' H

theorem fin1F_mo {SP : SemWX} {F : UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (hp : ∀ env, MoX (SP env))
    (hF : IndX1 F) (env : Env) : MoX (fin1F SP F env) := by
  intro sp sp' H h1 h2 h
  simp only [fin1F] at h ⊢
  refine bindX (hp env _ _ _ h1 h2) (fun r hr => ?_) h
  split <;> simp only [hF _ (sp' - 8) (sp - 8)]
theorem fin2F_mo {SP : SemWX} {F : UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)} (hp : ∀ env, MoX (SP env))
    (hF : ∀ a b, MoX (F a b)) (env : Env) : MoX (fin2F SP F env) := by
  intro sp sp' H h1 h2 h
  simp only [fin2F] at h ⊢
  refine bindX (hp env _ _ _ h1 h2) (fun r hr => ?_) h
  obtain ⟨l, H1⟩ := r
  match l, hr with
  | [a, b], hr => exact mapX _ (hF a b _ _ _ (by omega) (by omega)) hr
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => rfl
theorem fin3F_mo {SP : SemWX} {F : UInt64 → UInt64 → UInt64 → Nat → Hp → Except Fail (UInt64 × Hp)}
    (hp : ∀ env, MoX (SP env)) (hF : IndX3 F) (env : Env) : MoX (fin3F SP F env) := by
  intro sp sp' H h1 h2 h
  simp only [fin3F] at h ⊢
  refine bindX (hp env _ _ _ h1 h2) (fun r hr => ?_) h
  split <;> simp only [hF _ _ _ (sp' - 24) (sp - 24)]

theorem callF_mo {pa : Nat} {SA : SemWX} {g : SemDX} (ha : ∀ env, MoX (SA env)) (hg : ∀ args, MoX (g args))
    (env : Env) : MoX (callF pa SA g env) := by
  intro sp sp' H h1 h2 h
  simp only [callF] at h ⊢
  exact bindX (ha env _ _ _ h1 h2) (fun r hr => hg _ _ _ _ (by omega) (by omega) hr) h

theorem exitF_mo {S : SemWX} (h : ∀ env, MoX (S env)) (env : Env) : MoX (exitF S env) := by
  intro sp sp' H h1 h2 hr; simp only [exitF] at hr ⊢; exact mapX _ (h env _ _ _ h1 h2) hr
theorem contF_mo {S : SemWX} (h : ∀ env, MoX (S env)) (env : Env) : MoX (contF S env) := by
  intro sp sp' H h1 h2 hr; simp only [contF] at hr ⊢; exact mapX _ (h env _ _ _ h1 h2) hr
theorem ifTF_mo {c : Nat} {SP : SemWX} {ST SE : SemTX} (hp : ∀ env, MoX (SP env)) (ht : ∀ env, MoX (ST env))
    (he : ∀ env, MoX (SE env)) (env : Env) : MoX (ifTF c SP ST SE env) := by
  intro sp sp' H h1 h2 h
  simp only [ifTF] at h ⊢
  refine bindX (hp env _ _ _ h1 h2) (fun r hr => ?_) h
  split at hr
  · split at hr
    · rename_i hcmp; simp only [hcmp, ite_true] at hr ⊢; exact ht env _ _ _ h1 h2 hr
    · rename_i hcmp; simp only [hcmp] at hr ⊢; exact he env _ _ _ h1 h2 hr
  · rfl
theorem letTF_mo {k w : Nat} {SV : SemWX} {SB : SemTX} (hv : ∀ env, MoX (SV env)) (hb : ∀ env, MoX (SB env))
    (env : Env) : MoX (letTF k w SV SB env) := by
  intro sp sp' H h1 h2 h
  simp only [letTF] at h ⊢
  exact bindX (hv env _ _ _ h1 h2) (fun r hr => hb _ _ _ _ h1 h2 hr) h

theorem loopGoF_mo {p : Nat} {SZ SS : SemTX} (hz : ∀ env, MoX (SZ env)) (hs : ∀ env, MoX (SS env)) :
    ∀ (n : Nat) (env : Env) (sp sp' : Nat) (H : Hp), sp ≤ sp' → sp' < 2 ^ 62 →
      loopGoF p SZ SS sp n env H ≠ .error .room → loopGoF p SZ SS sp' n env H = loopGoF p SZ SS sp n env H
  | n, env, sp, sp', H, h1, h2, h => by
    unfold loopGoF at h ⊢
    split at h
    · rename_i h0; simp only [h0, ite_true]
      exact bindX (hz env _ _ _ h1 h2) (fun _ _ => rfl) h
    · rename_i h0; simp only [h0, ite_false]
      cases n with
      | zero => rfl
      | succ n =>
        refine bindX (hs _ _ _ _ h1 h2) (fun r hr => ?_) h
        split
        · rfl
        · rename_i st hst
          simp only [hst] at hr
          exact loopGoF_mo hz hs n _ sp sp' _ h1 h2 hr

theorem loopF_mo {p : Nat} {SZ SS : SemTX} (hz : ∀ env, MoX (SZ env)) (hs : ∀ env, MoX (SS env)) (env : Env) :
    MoX (loopF p SZ SS env) := fun sp sp' H h1 h2 h => loopGoF_mo hz hs _ env sp sp' H h1 h2 h

theorem bpushFF_mo (hb : Nat) (a v : UInt64) : MoX (bpushFF hb a v) := by
  intro sp sp' H h1 h2 h
  unfold bpushFF at h ⊢
  refine bindX (fun _ => rfl) (fun lc h => ?_) h
  split
  · rfl
  · rename_i c; rw [ite_eq_right c] at h; split
    · rfl
    · rename_i c2; rw [ite_eq_right c2] at h
      refine mapX _ (fun h => ?_) h
      unfold growF at h ⊢
      refine bindX (fun _ => rfl) (fun i h => ?_) h
      split
      · rename_i c3; rw [ite_eq_left c3] at h; exact bindX (takeF_mo hb _ _ _ _ h1 h2) (fun _ _ => rfl) h
      · rfl

theorem primF2F_mo (K : SC) (pn : Nat) (a b : UInt64) : MoX (primF2F K pn a b) := by
  unfold primF2F; split
  · intro sp sp' H _ _ _; simp only [bgetF_ind K.hb a b sp sp' H]
  split
  · intro sp sp' H _ _ _; rfl
  · exact bpushFF_mo _ a b

mutual
/-- **room stability** of the kinded node semantics, given room-stable callees -/
theorem svF_mo (K : SC) (fsX : Nat → SemDX) (hfs : ∀ i args, MoX (fsX i args)) :
    ∀ (e : ParSpec.Nd) (env : Env), MoX (svF K fsX e env)
  | .const _, env => by simp only [svF]; exact leafF_mo _ env
  | .loc s w, env => by simp only [svF]; exact localF_mo w s env
  | .bin op a b, env => by
    simp only [svF]
    exact fin2F_mo (pairF_mo (svF_mo K fsX hfs a) (rightF_mo b (svF_mo K fsX hfs b)))
      (fun x y sp sp' H _ _ _ => by simp only [aluF2_ind op x y sp sp' H]) env
  | .ite c a b t e, env => by
    simp only [svF]; cases hsig : sigS c a b with
    | some q =>
      obtain ⟨s, s'⟩ := q
      exact ifF_mo (pairF_mo (localF_mo 1 _) (rightF_mo _ (localF_mo 1 _))) (svF_mo K fsX hfs t) (svF_mo K fsX hfs e) env
    | none =>
      exact ifF_mo (pairF_mo (svF_mo K fsX hfs a) (rightF_mo b (svF_mo K fsX hfs b))) (svF_mo K fsX hfs t) (svF_mo K fsX hfs e) env
  | .letE s w v b, env => by simp only [svF]; exact letF_mo (letVF_mo (svF_mo K fsX hfs v)) (svF_mo K fsX hfs b) env
  | .pair cs, env => by simp only [svF]; exact svLF_mo K fsX hfs cs env
  | .call i as, env => by simp only [svF]; exact callF_mo (svLF_mo K fsX hfs as) (hfs i) env
  | .prim pn as, env => by
    simp only [svF]
    unfold primSF
    split
    · exact leafF_mo _ env
    · split
      · exact oneF_mo (fun _ => takeF_mo K.hb iniSize) env
      · split
        · refine fin1F_mo (svLF_mo K fsX hfs as) (fun x sp sp' H => ?_) env
          unfold primF1; split
          · simp only [rdF1_ind K.c29 K.inp x sp sp' H]
          · simp only [bsizeF_ind K.hb x sp sp' H]
        · split
          · exact fin3F_mo (svLF_mo K fsX hfs as) (fun x y z sp sp' H => by simp only [bsetF_ind K.hb x y z sp sp' H]) env
          · exact fin2F_mo (svLF_mo K fsX hfs as) (primF2F_mo K pn) env
  | .loop z s, env => by simp only [svF]; exact loopF_mo (stF_mo K fsX hfs z) (stF_mo K fsX hfs s) env
  | .cont _, env => fun _ _ _ _ _ _ => by simp only [svF]
theorem stF_mo (K : SC) (fsX : Nat → SemDX) (hfs : ∀ i args, MoX (fsX i args)) :
    ∀ (e : ParSpec.Nd) (env : Env), MoX (stF K fsX e env)
  | .ite c a b t e, env => by
    simp only [stF]; cases hsig : sigS c a b with
    | some q =>
      obtain ⟨s, s'⟩ := q
      exact ifTF_mo (pairF_mo (localF_mo 1 _) (rightF_mo _ (localF_mo 1 _))) (stF_mo K fsX hfs t) (stF_mo K fsX hfs e) env
    | none =>
      exact ifTF_mo (pairF_mo (svF_mo K fsX hfs a) (rightF_mo b (svF_mo K fsX hfs b))) (stF_mo K fsX hfs t) (stF_mo K fsX hfs e) env
  | .letE s w v b, env => by simp only [stF]; exact letTF_mo (letVF_mo (svF_mo K fsX hfs v)) (stF_mo K fsX hfs b) env
  | .cont e, env => by simp only [stF]; exact contF_mo (svF_mo K fsX hfs e) env
  | .const v, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.const v)) env
  | .loc s w, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.loc s w)) env
  | .bin op a b, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.bin op a b)) env
  | .pair cs, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.pair cs)) env
  | .call i as, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.call i as)) env
  | .prim p as, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.prim p as)) env
  | .loop z s, env => by simp only [stF]; exact exitF_mo (svF_mo K fsX hfs (.loop z s)) env
theorem svLF_mo (K : SC) (fsX : Nat → SemDX) (hfs : ∀ i args, MoX (fsX i args)) :
    ∀ (cs : List ParSpec.Nd) (env : Env), MoX (svLF K fsX cs env)
  | [], env => by simp only [svLF]; exact nilF_mo env
  | c :: cs, env => by simp only [svLF]; exact pairF_mo (svF_mo K fsX hfs c) (svLF_mo K fsX hfs cs) env
end

theorem defSF_mo {p nl : Nat} {Sb : SemWX} (hb : ∀ env, MoX (Sb env)) (args : List UInt64) : MoX (defSF p nl Sb args) := by
  intro sp sp' H h1 h2 h
  unfold defSF at h ⊢; split at h
  · rw [ite_eq_left (by omega), ite_eq_left ‹_›]; exact hb _ _ _ _ (by omega) (by omega) h
  · exact absurd rfl h

/-- **room stability of E's kinded semantics**: an outcome other than `room` is the same with more stack room -/
theorem semAtF_mo (P : Templates.PC) (ds : List ParSpec.DefA) : ∀ (k : Nat) (args : List UInt64), MoX (semAtF P ds k args)
  | k, args => by
    -- G5: at every self-call depth
    have hD : ∀ j a, MoX (semAtDF P ds k j a) := by
      intro j
      induction j with
      | zero =>
        intro a; rw [semAtDF]
        refine defSF_mo (svF_mo _ _ (fun n b => ?_) _) a
        split
        · exact semAtF_mo P ds n b
        · exact fun _ _ _ _ _ _ => rfl
      | succ j ih =>
        intro a; rw [semAtDF]
        refine defSF_mo (svF_mo _ _ (fun n b => ?_) _) a
        split
        · exact semAtF_mo P ds n b
        · split
          · exact ih b
          · exact fun _ _ _ _ _ _ => rfl
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho]; exact g.mo _ _
    | none => rw [semAtF_eq P ds ho]; exact hD _ args
termination_by k => k

/- [MainConvX2] the cap half, layer 2 — when `SemF` stops at a full buffer (`.error .cap`), E's kinded
semantics reports `cap` given enough room (`ExC`).  The run up to the failing push is an ordinary successful run (the
success half: `NodeEx`, `NodeOK`), then the push's capacity check fails the same way. -/
/-- a stop that the meaning of a program knows, too: a list at its largest size, or a Nat of 2^64 or more -/
inductive EStop | cap | big
def EStop.f : EStop → Fail | .cap => .cap | .big | .w32 | .huge | .any => .big
def EStop.s : EStop → Stop | .cap => .cap | .big | .w32 | .huge | .any => .big
theorem EStop.s_ne (x : EStop) : x.s ≠ .stuck := by cases x <;> decide
theorem EStop.f_ne (x : EStop) : x.f ≠ .stuck := by cases x <;> decide
theorem EStop.f_nr (x : EStop) : x.f ≠ .room := by cases x <;> decide
attribute [simp] EStop.s_ne EStop.f_ne EStop.f_nr
@[simp] theorem EStop.s_ne' (x : EStop) : (Stop.stuck = x.s) = False := eq_false fun h => x.s_ne h.symm
@[simp] theorem EStop.f_ne' (x : EStop) : (Fail.stuck = x.f) = False := eq_false fun h => x.f_ne h.symm
@[simp] theorem EStop.f_nr' (x : EStop) : (Fail.room = x.f) = False := eq_false fun h => x.f_nr h.symm
variable {xk : EStop}

/-- with enough room, `S` stops with `xk` -/
def ExC (xk : EStop) {α : Type} (S : Nat → Hp → Except Fail α) (H : Hp) : Prop :=
  ∃ N, ∀ sp, H.top + N ≤ sp → sp < 2 ^ 62 → S sp H = .error xk.f

theorem ok_of_toO {α : Type} {x : Except Fail α} {r : α} (h : toO x = some r) : x = .ok r := by
  cases x <;> simp_all [toO]

theorem exc_map {α β : Type} {S : Nat → Hp → Except Fail α} {f : α → β} {H : Hp} (h : ExC xk S H) :
    ExC xk (fun sp H => (S sp H).map f) H := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun sp a b => by dsimp only; rw [hN sp a b]; rfl⟩

theorem exc_of_eq {α : Type} {S S' : Nat → Hp → Except Fail α} {H : Hp} (e : ∀ sp, S sp H = S' sp H) (h : ExC xk S H) :
    ExC xk S' H := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun sp a b => by rw [← e]; exact hN sp a b⟩

/-- sequencing: `S` succeeds (success half), then `T` stops with `cap` -/
theorem exc_seq {α β : Type} {S : Nat → Hp → Except Fail α} {T : α → Nat → Hp → Except Fail β} {H : Hp} (c : Nat)
    (getH : α → Hp) (hS : Ex (fun sp H => toO (S sp H)) H) (hM : Mo (fun sp H => toO (S sp H)))
    (hT : ∀ sp r1, sp < 2 ^ 62 → S sp H = .ok r1 → ExC xk (fun sp' (_ : Hp) => T r1 sp' (getH r1)) (getH r1)) :
    ExC xk (fun sp H => (S sp H).bind fun r1 => T r1 (sp - c) (getH r1)) H := by
  obtain ⟨Na, ha⟩ := hS
  by_cases h0 : H.top + Na < 2 ^ 62
  · obtain ⟨r1, h1⟩ := ha (H.top + Na) (Nat.le_refl _) h0
    obtain ⟨Nb, hb⟩ := hT _ r1 h0 (ok_of_toO h1)
    refine ⟨Na + ((getH r1).top + Nb + c), fun sp hs hs' => ?_⟩
    have e1 := ok_of_toO (hM _ sp H r1 h1 (by omega) hs')
    simp only [e1]
    exact hb (sp - c) (by omega) (by omega)
  · exact ⟨Na, fun sp hs hs' => absurd (Nat.lt_of_le_of_lt hs hs') h0⟩

theorem val_cap {r : Out} (h : val r = .error xk.s) : r = .error xk.s := by
  unfold val at h; split at h <;> simp_all

/-! ## the kinded templates and E's semantics -/
theorem locF1_eq (s : Nat) (env : Env) (sp : Nat) (H : Hp) :
    localF s 1 env sp H = if H.top + 8 ≤ sp then .ok ([env s], H) else .error .room := by
  unfold localF localF pairF leafF nilF
  by_cases c : H.top + 8 ≤ sp
  · rw [ite_eq_left c]; rfl
  · rw [ite_eq_right c]; rfl

theorem bincF_eq (K : SC) (fsX : Nat → SemDX) (s : Nat) (u : UInt64) (env : Env) (sp : Nat) (H : Hp) :
    svF K fsX (.bin 1 (.loc s 1) (.const u)) env sp H =
      if H.top + 8 ≤ sp then .ok ([env s + u], H) else .error .room := by
  simp only [svF]
  rw [rightF_some (V := fun _ => u) rfl]
  unfold fin2F pairF; rw [locF1_eq]
  by_cases c1 : H.top + 8 ≤ sp
  · rw [ite_eq_left c1, ite_eq_left c1]; rfl
  · rw [ite_eq_right c1, ite_eq_right c1]; rfl
theorem rightF_loc1 (s : Nat) (S : SemWX) : rightF (.loc s 1) S = fun env _ H => .ok ([env s], H) := rfl

theorem pairF_ok {wa : Nat} {SA SB : SemWX} {env : Env} {sp : Nat} {H H1 H2 : Hp} {x y : List UInt64}
    (h1 : SA env sp H = .ok (x, H1)) (h2 : SB env (sp - 8 * wa) H1 = .ok (y, H2)) :
    pairF wa SA SB env sp H = .ok (x ++ y, H2) := by
  unfold pairF; rw [h1]; simp only [Except.bind]; rw [h2]
theorem ifF_ok {c : Nat} {SP T E : SemWX} {env : Env} {sp : Nat} {H H1 : Hp} {x y : UInt64}
    (h : SP env sp H = .ok ([x, y], H1)) :
    ifF c SP T E env sp H = if cmpF c x y then T env sp H1 else E env sp H1 := by
  unfold ifF; rw [h]; rfl
theorem ifTF_ok {c : Nat} {SP : SemWX} {T E : SemTX} {env : Env} {sp : Nat} {H H1 : Hp} {x y : UInt64}
    (h : SP env sp H = .ok ([x, y], H1)) :
    ifTF c SP T E env sp H = if cmpF c x y then T env sp H1 else E env sp H1 := by
  unfold ifTF; rw [h]; rfl

/-- the signed IF's operand block and the biased one, with room -/
theorem sig_blk (s s' : Nat) (env : Env) (sp : Nat) (H : Hp) (hs : H.top + 8 ≤ sp) :
    pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1)) env sp H = .ok ([env s, env s'], H) :=
  pairF_ok (x := [env s]) (y := [env s']) (by rw [locF1_eq, ite_eq_left (by omega)]) (by rw [rightF_loc1])
theorem sig_blk_room (s s' : Nat) (env : Env) (sp : Nat) (H : Hp) (hs : ¬ H.top + 8 ≤ sp) :
    pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1)) env sp H = .error .room := by
  unfold pairF; rw [locF1_eq, ite_eq_right hs]; rfl
theorem ifF_err {c : Nat} {SP T E : SemWX} {env : Env} {sp : Nat} {H : Hp} {f : Fail} (h : SP env sp H = .error f) :
    ifF c SP T E env sp H = .error f := by unfold ifF; rw [h]; rfl
theorem ifTF_err {c : Nat} {SP : SemWX} {T E : SemTX} {env : Env} {sp : Nat} {H : Hp} {f : Fail}
    (h : SP env sp H = .error f) : ifTF c SP T E env sp H = .error f := by unfold ifTF; rw [h]; rfl
theorem biased_blk (K : SC) (fsX : Nat → SemDX) (s s' : Nat) (u : UInt64) (env : Env) (sp : Nat) (H : Hp)
    (hs : H.top + 24 ≤ sp) :
    pairF 1 (svF K fsX (.bin 1 (.loc s 1) (.const u))) (rightF (.bin 1 (.loc s' 1) (.const u)) (svF K fsX (.bin 1 (.loc s' 1) (.const u))))
      env sp H = .ok ([env s + u, env s' + u], H) :=
  pairF_ok (x := [env s + u]) (y := [env s' + u]) (by rw [bincF_eq, ite_eq_left (by omega)])
    (by rw [rightF_none rfl, bincF_eq, ite_eq_left (by omega)])

/-- A2': with room for the biased operand block, the signed IF's kinded semantics equals the biased one's -/
theorem sig_eqF (K : SC) (fsX : Nat → SemDX) (s s' : Nat) (u : UInt64) (hu : ∀ x y, cmpF 2 (x + u) (y + u) ↔ cmpF 3 x y)
    (T E : SemWX) (env : Env) (sp : Nat) (H : Hp) (hs : H.top + 24 ≤ sp) :
    ifF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) T E env sp H =
      ifF 2 (pairF 1 (svF K fsX (.bin 1 (.loc s 1) (.const u))) (rightF (.bin 1 (.loc s' 1) (.const u)) (svF K fsX (.bin 1 (.loc s' 1) (.const u))))) T E env sp H := by
  rw [ifF_ok (sig_blk s s' env sp H (by omega)), ifF_ok (biased_blk K fsX s s' u env sp H hs)]
  by_cases hc : cmpF 3 (env s) (env s')
  · rw [ite_eq_left hc, ite_eq_left ((hu _ _).2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun q => hc ((hu _ _).1 q))]

theorem sig_eqTF (K : SC) (fsX : Nat → SemDX) (s s' : Nat) (u : UInt64) (hu : ∀ x y, cmpF 2 (x + u) (y + u) ↔ cmpF 3 x y)
    (T E : SemTX) (env : Env) (sp : Nat) (H : Hp) (hs : H.top + 24 ≤ sp) :
    ifTF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) T E env sp H =
      ifTF 2 (pairF 1 (svF K fsX (.bin 1 (.loc s 1) (.const u))) (rightF (.bin 1 (.loc s' 1) (.const u)) (svF K fsX (.bin 1 (.loc s' 1) (.const u))))) T E env sp H := by
  rw [ifTF_ok (sig_blk s s' env sp H (by omega)), ifTF_ok (biased_blk K fsX s s' u env sp H hs)]
  by_cases hc : cmpF 3 (env s) (env s')
  · rw [ite_eq_left hc, ite_eq_left ((hu _ _).2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun q => hc ((hu _ _).1 q))]

section
variable (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n))
include hf

theorem svF_eq (e : ParSpec.Nd) (env : Env) (sp : Nat) (H : Hp) : toO (svF K fsX e env sp H) = sv K e env sp H :=
  congrFun (congrFun (congrFun (oW_sv K fsX hf e) env) sp) H
theorem svLF_eq (cs : List ParSpec.Nd) (env : Env) (sp : Nat) (H : Hp) :
    toO (svLF K fsX cs env sp H) = svL K cs env sp H :=
  congrFun (congrFun (congrFun (oW_svL K fsX hf cs) env) sp) H
theorem svF_ex {e : ParSpec.Nd} {env : Env} {H : Hp} (h : Ex (sv K e env) H) : Ex (fun sp H => toO (svF K fsX e env sp H)) H :=
  ex_of_eq (fun sp => (svF_eq K fsX hf e env sp H).symm) h
theorem svF_mo' (hFM : ∀ i args, Mo (K.fs i args)) (e : ParSpec.Nd) (env : Env) :
    Mo (fun sp H => toO (svF K fsX e env sp H)) := by
  intro sp sp' H r h h1 h2; dsimp only at h ⊢; rw [svF_eq K fsX hf] at h ⊢; exact sv_mo K hFM e env sp sp' H r h h1 h2
theorem letVF_eq (o : Option Nat) (e : ParSpec.Nd) (env : Env) (sp : Nat) (H : Hp) :
    toO (letVF K.hb o (svF K fsX e) env sp H) = letV K.hb o (sv K e) env sp H := by
  have := congrFun (congrFun (congrFun (oW_letV K.hb o (svF K fsX e)) env) sp) H
  rw [oW_sv K fsX hf] at this; exact this
theorem letVF_ex {o : Option Nat} {e : ParSpec.Nd} {env : Env} {H : Hp} (h : Ex (letV K.hb o (sv K e) env) H) : Ex (fun sp H => toO (letVF K.hb o (svF K fsX e) env sp H)) H :=
  ex_of_eq (fun sp => (letVF_eq K fsX hf o e env sp H).symm) h
theorem letVF_mo' (hFM : ∀ i args, Mo (K.fs i args)) (o : Option Nat) (e : ParSpec.Nd) (env : Env) :
    Mo (fun sp H => toO (letVF K.hb o (svF K fsX e) env sp H)) := by
  intro sp sp' H r h h1 h2; dsimp only at h ⊢; rw [letVF_eq K fsX hf] at h ⊢; exact letV_mo (sv_mo K hFM e) env sp sp' H r h h1 h2
theorem svLF_ex {cs : List ParSpec.Nd} {env : Env} {H : Hp} (h : Ex (svL K cs env) H) :
    Ex (fun sp H => toO (svLF K fsX cs env sp H)) H :=
  ex_of_eq (fun sp => (svLF_eq K fsX hf cs env sp H).symm) h
theorem svLF_mo' (hFM : ∀ i args, Mo (K.fs i args)) (cs : List ParSpec.Nd) (env : Env) :
    Mo (fun sp H => toO (svLF K fsX cs env sp H)) := by
  intro sp sp' H r h h1 h2; dsimp only at h ⊢; rw [svLF_eq K fsX hf] at h ⊢; exact svL_mo K hFM cs env sp sp' H r h h1 h2
theorem pairF_eq (a b : ParSpec.Nd) (env : Env) (sp : Nat) (H : Hp) :
    toO (pairF 1 (svF K fsX a) (rightF b (svF K fsX b)) env sp H) = pairS 1 (sv K a) (rightS b (sv K b)) env sp H := by
  rw [← oW_sv K fsX hf a, ← oW_sv K fsX hf b, ← oW_right, ← oW_pair]; rfl
theorem pairF_ex {a b : ParSpec.Nd} {env : Env} {H : Hp} (h : Ex (pairS 1 (sv K a) (rightS b (sv K b)) env) H) :
    Ex (fun sp H => toO (pairF 1 (svF K fsX a) (rightF b (svF K fsX b)) env sp H)) H := by
  exact ex_of_eq (fun sp => (pairF_eq K fsX hf a b env sp H).symm) h
theorem pairF_mo' (hFM : ∀ i args, Mo (K.fs i args)) (a b : ParSpec.Nd) (env : Env) :
    Mo (fun sp H => toO (pairF 1 (svF K fsX a) (rightF b (svF K fsX b)) env sp H)) := by
  intro sp sp' H r h h1 h2; dsimp only at h ⊢; rw [pairF_eq K fsX hf] at h ⊢; exact pairS_mo (sv_mo K hFM a) (rightS_mo b (sv_mo K hFM b)) env sp sp' H r h h1 h2
end

/-- the value-mode cap claim -/
def CkExC (xk : EStop) (ck : List Bool → Option (List Bool × List Nat)) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ H, TyG D G True Γ none e ks →
    ck F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → evF cx e env = .error xk.s → ExC xk (svF K fsX e ew) H
def NodeExC (xk : EStop) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop := CkExC xk (OwnSpec.chk oc e) cx K fsX oc D G e

theorem exc_const (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (c : UInt64) :
    NodeExC xk cx K fsX oc D G (.const c) := by
  intro _ _ Γ ks F F' es env ew σ H _ _ _ _ _ _ _ hev; simp [evF] at hev

theorem exc_loc (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (s w : Nat) :
    NodeExC xk cx K fsX oc D G (.loc s w) := by
  intro _ _ Γ ks F F' es env ew σ H _ _ _ _ _ _ _ hev
  simp only [evF] at hev; split at hev <;> simp_all

theorem pairF_excL {wa : Nat} {SA SB : SemWX} {env : Env} {H : Hp} (h : ExC xk (SA env) H) : ExC xk (pairF wa SA SB env) H := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun sp a b => by simp only [pairF, hN sp a b]; rfl⟩

/-- a leaf right operand never stops with `cap` -/
theorem rightF_exc {K : SC} {fsX : Nat → SemDX} {b : ParSpec.Nd} {env : Env} {H : Hp} (h : ExC xk (svF K fsX b env) H) :
    ExC xk (rightF b (svF K fsX b) env) H := by
  cases hl : leafR b with
  | none => rw [rightF_none hl]; exact h
  | some V =>
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun sp h1 h2 => absurd (hN sp h1 h2) ?_⟩
    unfold leafR at hl; split at hl
    · simp only [svF, leafF]; split <;> simp
    · simp only [svF]; rw [locF1_eq]; split <;> simp
    · cases hl

theorem pairF_excR {wa : Nat} {SA SB : SemWX} {env : Env} {H : Hp} (hA : Ex (fun sp H => toO (SA env sp H)) H)
    (hM : Mo (fun sp H => toO (SA env sp H)))
    (hB : ∀ sp r1, sp < 2 ^ 62 → SA env sp H = .ok r1 → ExC xk (SB env) r1.2) : ExC xk (pairF wa SA SB env) H :=
  exc_seq (T := fun (r1 : List UInt64 × Hp) sp' H' =>
      (SB env sp' H').bind fun (r2 : List UInt64 × Hp) => (.ok (r1.1 ++ r2.1, r2.2) : Except Fail (List UInt64 × Hp)))
    (8 * wa) Prod.snd hA hM
    (fun sp r1 h0 h1 => by obtain ⟨N, hN⟩ := hB sp r1 h0 h1; exact ⟨N, fun sp' a b => by simp only [hN sp' a b]; rfl⟩)

/-- the operand pair of BIN / IF stops with `cap` when one of the operands does -/
theorem operands_exc {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx}
    {D : List Sig} {a b : ParSpec.Nd}
    (hNa : NodeOK cx K oc D G a) (hEa : NodeEx cx K oc D G a) (hCa : NodeExC xk cx K fsX oc D G a) (hCb : NodeExC xk cx K fsX oc D G b)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    {Γ : List (Option Kd)} {F : List Bool} {env : List W} {ew : Env} {σ : AH} {H : Hp}
    (ta : TyG D G True Γ none a [.w]) (tb : TyG D G True Γ none b [.w]) {a0 b0 : List Bool × List Nat}
    (hca : OwnSpec.chk oc a F = some a0) (hcb : OwnSpec.chk oc b a0.1 = some b0)
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F)
    (hev : val (evF cx a env) = .error xk.s ∨ ∃ va, val (evF cx a env) = .ok va ∧ val (evF cx b env) = .error xk.s) :
    ExC xk (pairF 1 (svF K fsX a) (rightF b (svF K fsX b)) ew) H := by
  rcases hev with ea | ⟨va, ea, eb⟩
  · exact pairF_excL (hCa hC hK2 Γ _ F _ _ env ew σ H ta hca hE hA h8 hhb hr (val_cap ea))
  · refine pairF_excR (svF_ex K fsX hf (hEa hC hK2 Γ _ F _ _ env ew σ H va ta hca hE hA h8 hhb hr (val_ok_of ea)))
        (svF_mo' K fsX hf hFM a ew) fun sp r1 _ h1 => ?_
    have h1' : sv K a ew sp H = some r1 := by rw [← svF_eq K fsX hf, h1]; rfl
    obtain ⟨σ1, v1, -, hA1, -, hE1, -, -, h81, hb1, -, -⟩ :=
      hNa hC hK2 Γ _ F _ _ env ew σ sp H r1.1 r1.2 ta hca hE hA h8 hhb hr h1'
    exact rightF_exc (hCb hC hK2 Γ _ _ _ _ env ew σ1 r1.2 tb hcb hE1 hA1 h81 hb1 (hr.keep (chk_keep hK2 hW ta rfl _ _ _ hca).1)
      (val_cap eb))

theorem exc_bind_of {α β : Type} {S : Nat → Hp → Except Fail α} {T : Nat → Hp → Except Fail β} {g : Nat → α → Except Fail β}
    {H : Hp} (h : ExC xk S H) (e : ∀ sp, T sp H = (S sp H).bind (g sp)) : ExC xk T H := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun sp a b => by rw [e, hN sp a b]; rfl⟩

/-- where a BIN / IF head's cap comes from -/
theorem head_cap {cx : Ctx} {a b : ParSpec.Nd} {env : List W} {β : Type}
    {k : List W → List W → Except Stop β} (hk : ∀ x y, k x y ≠ .error xk.s)
    (h : (do let x ← val (evF cx a env); let y ← val (evF cx b env); k x y) = .error xk.s) :
    val (evF cx a env) = .error xk.s ∨ ∃ va, val (evF cx a env) = .ok va ∧ val (evF cx b env) = .error xk.s := by
  simp only [bind, Except.bind] at h
  cases ea : val (evF cx a env) with
  | error e => rw [ea] at h; cases h; exact Or.inl rfl
  | ok va =>
    cases eb : val (evF cx b env) with
    | error e => rw [ea, eb] at h; cases h; exact Or.inr ⟨va, rfl, rfl⟩
    | ok vb => rw [ea, eb] at h; exact absurd h (hk va vb)

theorem exc_bin (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (op : Nat) (a b : ParSpec.Nd) (hNa : NodeOK cx K oc D G a)
    (hEa : NodeEx cx K oc D G a) (hCa : NodeExC xk cx K fsX oc D G a) (hCb : NodeExC xk cx K fsX oc D G b) :
    NodeExC xk cx K fsX oc D G (.bin op a b) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  cases hT with
  | bin o1 ta tb =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨a0, hca, b0, hcb, y, hy, -⟩ := hc
    simp only [evF] at hev
    have hh := head_cap (fun x y => by
      intro h
      split at h
      · simp only [bind, Except.bind] at h; split at h
        · rename_i e he; cases h; unfold binop at he; split at he <;> cases he
        · cases h
      · simp at h) hev
    have hp := operands_exc hf hNa hEa hCa hCb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr hh
    simp only [svF]
    exact exc_bind_of hp (fun sp => rfl)

theorem exc_ite (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a)
    (hNb : NodeOK cx K oc D G b) (hEa : NodeEx cx K oc D G a) (hEb : NodeEx cx K oc D G b) (hCa : NodeExC xk cx K fsX oc D G a)
    (hCb : NodeExC xk cx K fsX oc D G b) (hCt : NodeExC xk cx K fsX oc D G t) (hCe : NodeExC xk cx K fsX oc D G e) :
    NodeExC xk cx K fsX oc D G (.ite c a b t e) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  suffices hU : ExC xk (ifF c (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) (svF K fsX t) (svF K fsX e) ew) H by
    simp only [svF]
    cases hsig : sigS c a b with
    | none => exact hU
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      obtain ⟨N, hN⟩ := hU
      exact ⟨N + 24, fun sp h1 h2 => by
        show ifF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) (svF K fsX t) (svF K fsX e) ew sp H = _
        rw [sig_eqF K fsX s s' _ sig_cmp _ _ ew sp H (by omega)]; exact hN sp (by omega) h2⟩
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
    | error e' =>
      rw [ea] at hev; cases hev
      exact exc_bind_of (operands_exc hf hNa hEa hCa hCb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (Or.inl ea))
        (fun sp => rfl)
    | ok va =>
      cases eb : val (evF cx b env) with
      | error e' =>
        rw [ea, eb] at hev; cases hev
        exact exc_bind_of (operands_exc hf hNa hEa hCa hCb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr
          (Or.inr ⟨va, ea, eb⟩)) (fun sp => rfl)
      | ok vb =>
        have hp := operands_ex hNa hEa hEb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (val_ok_of ea) (val_ok_of eb)
        have := exc_seq (T := fun r1 sp' H' => match r1.1 with
            | [x, z] => if cmpF c x z then svF K fsX t ew sp' H' else svF K fsX e ew sp' H' | _ => .error .stuck) 0
          Prod.snd (pairF_ex K fsX hf hp) (pairF_mo' K fsX hf hFM a b ew) (fun sp r1 _ hr1 => by
            have hr1' : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r1.1, r1.2) := by
              rw [← pairF_eq K fsX hf, hr1]; rfl
            obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
              hE hA h8 hhb hr hr1'
            have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
              evF_ite_w hc12 eva evb
            rw [hev'] at hev0
            simp only [hu]
            by_cases hcmp : cmpF c x1 x2
            · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)] at hev0
              obtain ⟨N, hN⟩ := hCt hC hK2 Γ ks _ _ _ env ew σ2 r1.2 tt h1 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_true]; exact hN sp' a b⟩
            · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))] at hev0
              obtain ⟨N, hN⟩ := hCe hC hK2 Γ ks _ _ _ env ew σ2 r1.2 te h3 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_false]; exact hN sp' a b⟩)
        exact exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this

theorem hd_exc {cx : Ctx} {K : SC} {fsX : Nat → SemDX} {oc : OwnSpec.Cx} {D : List Sig} {v : ParSpec.Nd} (h : ∀ ds, CkExC xk (OwnSpec.chkV oc ds v) cx K fsX oc D G v) {w : Nat} {ds : List Nat}
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {Γ ks F F' es env ew σ H} (hT : TyGH D G True Γ v ks) (hc : OwnSpec.chkV oc ds v F = some (F', es))
    (hE : EnvI σ oc.K F Γ env ew) (hA : AHeap K.hb K.κ H σ) (h8 : H.top % 8 = 0) (hhb : K.hb ≤ H.top) (hr : R2 oc.K F) (hev : evF cx v env = .error xk.s) :
    ExC xk (letVF K.hb (frV w v) (svF K fsX v) ew) H := by
  cases hT with
  | val hT => rw [hT.frV w]; exact h ds hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  | free hj hb => cases hb trivial; rw [evF_free (by rw [hE.len]; exact (List.getElem?_eq_some_iff.1 hj).1)] at hev; cases hev

theorem exc_let (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v)
    (hEv : ∀ ds, CkEx (OwnSpec.chkV oc ds v) cx K oc D G v) (hCv : ∀ ds, CkExC xk (OwnSpec.chkV oc ds v) cx K fsX oc D G v) (hCb : NodeExC xk cx K fsX oc D G b) :
    NodeExC xk cx K fsX oc D G (.letE s w v b) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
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
      simp only [svF]
      cases ea : val (evF cx v env) with
      | error e' =>
        rw [ea] at hev; cases hev
        exact exc_bind_of (hd_exc hCv hC hK2 hv hcv hE hA h8 hhb hr (val_cap ea)) (fun sp => rfl)
      | ok x0 =>
        have evx := val_ok_of ea
        have := exc_seq (T := fun r1 sp' H' => svF K fsX b (setW ew s w r1.1) sp' H') 0 Prod.snd
          (letVF_ex K fsX hf (hd_ex hEv hC hK2 hv htv hcv hE hA h8 hhb hr evx)) (letVF_mo' K fsX hf hFM _ v ew)
          (fun sp r1 _ hs1 => by
            have hs1' : letV K.hb (frV w v) (sv K v) ew sp H = some r1 := by rw [← letVF_eq K fsX hf, hs1]; rfl
            obtain ⟨σ1, x, evv, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
              hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1'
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
            exact hCb hC hK2 _ ks _ _ _ _ _ σ1 r1.2 hb hcb hEb' hA1 h81 hb1 hrv hev0)
        exact exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this
    · cases hc

/-- argument lists -/
def ClaimExC (xk : EStop) (K : SC) (oc : OwnSpec.Cx) (T : List (Option Kd) → List Kd → Prop) (cs : List ParSpec.Nd)
    (E : List W → Except Stop (List W)) (S : SemWX) : Prop :=
    ∀ {Γ ks ds F F1 es0 esA env ew σ H}, T Γ ks → OwnSpec.lstA oc cs ds F es0 = some (F1, esA) →
    EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top → R2 oc.K F →
    E env = .error xk.s → ExC xk (S ew) H
def LstExC (xk : EStop) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (cs : List ParSpec.Nd) : Prop :=
  ClaimExC xk K oc (fun Γ ks => TyGL D G True Γ cs ks) cs (evFL cx cs) (svLF K fsX cs)
def ItemExC (xk : EStop) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (n : ParSpec.Nd) : Prop :=
  ClaimExC xk K oc (fun Γ ks => TyG D G True Γ none n ks) [n] (fun env => val (evF cx n env)) (svF K fsX n)

theorem lst_exc2 (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) :
    (∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) → LstExC xk cx K fsX oc D G cs) ∧
    ∀ n, (∀ m ∈ flat oc.ids [n], NodeOK cx K oc D G m ∧ NodeEx cx K oc D G m ∧ NodeExC xk cx K fsX oc D G m) → ItemExC xk cx K fsX oc D G n := by
  refine flat_ind ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hev; simp [evFL] at hev
  · intro n r hN hn ih Γ ks ds F F1 es0 esA env ew σ H hT hl hE hA h8 hb hr hev
    cases hT with
    | cons tn tr _ =>
      rw [OwnSpec.lstA_split] at hl
      obtain ⟨x, hcn, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [evFL, bind, Except.bind] at hev
      simp only [svLF]
      cases en : val (evF cx n env) with
      | error e =>
        rw [en] at hev; cases hev
        exact pairF_excL (hn tn hcn hE hA h8 hb hr en)
      | ok vn =>
        cases er : evFL cx r env with
        | error e =>
          rw [en, er] at hev; cases hev
          have hx := (lst_ex2 cx K oc D hC hK2 hW hFM).2 n (fun m hm => ⟨(hN m hm).1, (hN m hm).2.1⟩) tn hcn hE hA h8 hb hr en
          refine pairF_excR (svF_ex K fsX hf hx) (svF_mo' K fsX hf hFM n ew) fun sp r1 _ h1 => ?_
          have h1' : sv K n ew sp H = some (r1.1, r1.2) := by rw [← svF_eq K fsX hf, h1]; rfl
          obtain ⟨σ1, v1, -, -, -, hA1, -, hE1, -, -, h81, hb1, -, -⟩ := (lst_ok2 cx K oc D hC hK2 hW).2 n (fun m hm => (hN m hm).1)
            tn hcn hE hA h8 hb hr h1'
          exact ih tr hl hE1 hA1 h81 hb1 (hr.keep (item_keep hK2 hW tn hcn).1) er
        | ok vr => rw [en, er] at hev; cases hev
  · intro cs ih Γ ks ds F F1 es0 esA env ew σ H hT hl hE hA h8 hb hr hev
    cases hT with
    | pair tl =>
      rw [OwnSpec.lstA_pair] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx cs env with
      | ok vl => rw [el] at hev; cases hev
      | error e => rw [el] at hev; cases hev; rw [svF]; exact ih tl hx hE hA h8 hb hr el
  · intro i as hi hN ih Γ ks ds F F1 es0 esA env ew σ H hT hl hE hA h8 hb hr hev
    cases hT with
    | call tl hd hgi =>
      rw [OwnSpec.lstA_id _ hi] at hl
      obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hl
      obtain ⟨⟨f, hf, hfa⟩, -⟩ := hW.id _ _ _ (by simp only [OwnSpec.idc, Bool.and_eq_true] at hi; exact hi.2) hd
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx as env with
      | ok vl => rw [el, hf] at hev; simp only [hfa vl ((evFL_ok hC tl env hE.ty).2 vl el)] at hev; cases hev
      | error e =>
        rw [el] at hev; cases hev; rw [svF]
        exact exc_bind_of (ih tl hx hE hA h8 hb hr el) (fun sp => rfl)
  · intro n hp hi hN Γ ks ds F F1 es0 esA env ew σ H tn hl hE hA h8 hb hr hev
    rw [OwnSpec.lstA_cons _ hp hi] at hl
    obtain ⟨x, hcn, -⟩ := Option.bind_eq_some_iff.1 hl
    exact hN.2.2 hC hK2 Γ _ F _ _ env ew σ H tn hcn hE hA h8 hb hr (val_cap hev)

theorem lst_exc (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) :
    ∀ cs, (∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) → LstExC xk cx K fsX oc D G cs :=
  (lst_exc2 cx K fsX hf oc D hC hK2 hW hFM).1

theorem exc_pair (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (cs : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) :
    NodeExC xk cx K fsX oc D G (.pair cs) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  cases hT with
  | pair tl =>
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := hc
    simp only [evF, bind, Except.bind] at hev
    cases el : evFL cx cs env with
    | error e =>
      rw [el] at hev; cases hev
      simp only [svF]
      exact lst_exc cx K fsX hf oc D hC hK2 hW hFM cs hN tl hl hE hA h8 hhb hr el
    | ok vl => rw [el] at hev; cases hev

/-- the value of a `let` (`letv_ok`) -/
theorem letv_exc {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx} {D : List Sig}
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) {v : ParSpec.Nd} (h1 : NodeExC xk cx K fsX oc D G v)
    (h2 : ∀ cs, v = .pair cs → ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n)
    (ds : List Nat) : CkExC xk (OwnSpec.chkV oc ds v) cx K fsX oc D G v := by
  cases v with
  | pair cs =>
    intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
    cases hT with
    | pair tl =>
      simp only [evF, bind, Except.bind] at hev
      cases el : evFL cx cs env with
      | error e =>
        rw [el] at hev; cases hev
        simp only [svF]; exact lst_exc cx K fsX hf oc D hC hK2 hW hFM cs (h2 cs rfl) tl hc hE hA h8 hhb hr el
      | ok vl => rw [el] at hev; cases hev
  | _ => exact h1

/- [MainConvX3] the cap half — prims (a full buffer's push reports `cap`) and calls. -/
/-- a prim whose arguments stop with `cap` stops with `cap` -/
theorem prim_args_exc {K : SC} {fsX : Nat → SemDX} {pn : Nat} {as : List ParSpec.Nd} {ew : Env} {H : Hp}
    (h13 : ¬ (pn = 1 ∨ pn = 3)) (h5 : pn ≠ 5) (h : ExC xk (svLF K fsX as ew) H) : ExC xk (primSF K pn (svLF K fsX as) ew) H := by
  simp only [primSF, ite_eq_right h13, ite_eq_right h5]
  split
  · exact exc_bind_of h (fun sp => rfl)
  · split
    · exact exc_bind_of h (fun sp => rfl)
    · exact exc_bind_of h (fun sp => rfl)

/-- a PRIM's cap half on `primSF` -/
theorem exc_prim0 (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hX : CtxR cx K) (hFM : ∀ i args, Mo (K.fs i args)) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) :
    CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ ks F F' es env ew σ H, TyG D G True Γ none (.prim p as) ks →
    OwnSpec.chk oc (.prim p as) F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 →
    K.hb ≤ H.top → R2 oc.K F → evF cx (.prim p as) env = .error xk.s → ExC xk (primSF K p (svLF K fsX as) ew) H := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  cases hT with
  | prim tl hpk hnil =>
    rename_i ps
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨⟨x1, x2⟩, hl, ⟨yF, yE⟩, hfn, -⟩ := hc
    obtain ⟨-, hk⟩ := evFL_ok hC tl env hE.ty
    obtain ⟨-, hfc, hfb⟩ := fin_some (OwnSpec.finP_fin hfn)
    simp only [evF, bind, Except.bind] at hev
    cases el : evFL cx as env with
    | error e =>
      rw [el] at hev; cases hev
      have LC := lst_exc cx K fsX hf oc D hC hK2 hW hFM as hN tl hl hE hA h8 hhb hr el
      rcases kinds_cases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | exact prim_args_exc (by decide) (by decide) LC
        | (have := hnil (by decide); subst this; simp [evFL] at el)
    | ok va =>
      by_cases h10 : 10 < p
      · -- `+ - *` on Nats
        obtain ⟨hp3, rfl, rfl⟩ := nat_kinds h10 hpk
        rw [el] at hev
        have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
        have hNE : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n := fun n h => ⟨(hN n h).1, (hN n h).2.1⟩
        have LE := lst_ex cx K oc D hC hK2 hW hFM as hNE tl hl hE hA h8 hhb hr el
        rw [primSF_nat K h10]
        refine exc_of_eq (fun sp => by rfl) (exc_seq (T := fun r1 sp' H' => match r1.1 with
          | [a, b] => (ofO .big ((natW p a b).map (·, H'))).map fun x => ([x.1], x.2) | _ => .error .stuck) 0 Prod.snd
          (svLF_ex K fsX hf LE) (svLF_mo' K fsX hf hFM as ew) fun sp r1 _ h1 => ?_)
        have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        rw [el] at evl'; cases evl'
        simp only [List.nil_append] at hesA; subst hesA
        obtain ⟨a, b, hu, rfl, rfl⟩ := nat_args hp3 hR1 hE1 (hk _ el) hok hfc
        simp only [primF_nat cx hp3] at hev
        cases hw : natW p a b with
        | some w => rw [hw] at hev; cases hev
        | none =>
          rw [hw] at hev
          have hxk : xk = .big := by (cases xk with | big => rfl | cap => cases hev)
          subst hxk
          exact ⟨0, fun sp' _ _ => by simp only [hu, hw]; rfl⟩
      rcases kinds_cases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      rotate_left 9
      · exact absurd (by decide) h10
      · exact absurd (by decide) h10
      · exact absurd (by decide) h10
      · rw [el] at hev; exfalso
        have e : va = [] := by have := hk va el; simpa [kOf] using this
        subst e
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev; exfalso
        obtain ⟨x, rfl⟩ := kOf_w (hk va el)
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev; exfalso
        have e : va = [] := by have := hk va el; simpa [kOf] using this
        subst e
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev
        have hxk : xk = .cap := by
          cases xk with
          | cap => rfl
          | big =>
            exfalso; obtain ⟨l, x, rfl⟩ := kOf_bw (hk va el)
            simp only [primF, prim, push] at hev; simp (config := { decide := true }) only [ite_false] at hev
            by_cases hlt : l.length < cx.κ <;> simp [hlt, EStop.s, pure, Except.pure] at hev
        subst hxk
        simp only [primSF, show ¬ (4 = 1 ∨ 4 = 3) by decide, show (4 : Nat) ≠ 5 by decide, show ¬ (4 = 2 ∨ 4 = 6) by decide,
          show (4 : Nat) ≠ 8 by decide, ite_false]
        have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
        have hNE : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n := fun n h => ⟨(hN n h).1, (hN n h).2.1⟩
        have LE := lst_ex cx K oc D hC hK2 hW hFM as hNE tl hl hE hA h8 hhb hr el
        have kv := hk va el
        refine exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (exc_seq (T := fun r1 sp' H' => match r1.1 with
          | [a, b] => (primF2F K 4 a b (sp' - 16) H').map fun x => ([x.1], x.2) | _ => .error .stuck) 0 Prod.snd
          (svLF_ex K fsX hf LE) (svLF_mo' K fsX hf hFM as ew) fun sp r1 _ h1 => ?_)
        have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        rw [el] at evl'; cases evl'
        simp only [List.nil_append] at hesA; subst hesA
        have ln := hR1.len
        obtain ⟨l, x, rfl⟩ := kOf_bw kv
        obtain ⟨a, xw, hu⟩ := len2 (show r1.1.length = 2 by simp at ln; omega)
        obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have hd : OwnSpec.dest (some (OwnSpec.dsP 4)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
        obtain ⟨hσ, -, -⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl (by rw [hu]; rfl) hG
        have hge : K.κ ≤ l.length := by
          rcases Nat.lt_or_ge l.length cx.κ with h | h
          · exfalso; simp [primF, prim, push, h, pure, Except.pure] at hev
          · rw [hX.κ]; exact h
        exact ⟨0, fun sp' _ _ => by
          simp (config := { decide := true }) only [hu, primF2F, ite_false]
          rw [hA1.push_cap hσ hge]; rfl⟩
      · rw [el] at hev; exfalso
        have e : va = [] := by have := hk va el; simpa [kOf] using this
        subst e
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev; exfalso
        obtain ⟨l, rfl⟩ := kOf_b (hk va el)
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev; exfalso
        obtain ⟨l, x, rfl⟩ := kOf_bw (hk va el)
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev; exfalso
        obtain ⟨l, x, y, rfl⟩ := kOf_bww (hk va el)
        simp [primF, prim, pure, Except.pure] at hev
      · rw [el] at hev
        have hxk : xk = .cap := by
          cases xk with
          | cap => rfl
          | big =>
            exfalso; obtain ⟨l, x, rfl⟩ := kOf_bw (hk va el)
            simp only [primF, prim, push] at hev; simp (config := { decide := true }) only [ite_false] at hev
            by_cases hlt : l.length < cx.κ <;> simp [hlt, EStop.s, pure, Except.pure] at hev
        subst hxk
        simp only [primSF, show ¬ (9 = 1 ∨ 9 = 3) by decide, show (9 : Nat) ≠ 5 by decide, show ¬ (9 = 2 ∨ 9 = 6) by decide,
          show (9 : Nat) ≠ 8 by decide, ite_false]
        have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
        have hNE : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n := fun n h => ⟨(hN n h).1, (hN n h).2.1⟩
        have LE := lst_ex cx K oc D hC hK2 hW hFM as hNE tl hl hE hA h8 hhb hr el
        have kv := hk va el
        refine exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) (exc_seq (T := fun r1 sp' H' => match r1.1 with
          | [a, b] => (primF2F K 9 a b (sp' - 16) H').map fun x => ([x.1], x.2) | _ => .error .stuck) 0 Prod.snd
          (svLF_ex K fsX hf LE) (svLF_mo' K fsX hf hFM as ew) fun sp r1 _ h1 => ?_)
        have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
        obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
          lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
        rw [el] at evl'; cases evl'
        simp only [List.nil_append] at hesA; subst hesA
        have ln := hR1.len
        obtain ⟨l, x, rfl⟩ := kOf_bw kv
        obtain ⟨a, xw, hu⟩ := len2 (show r1.1.length = 2 by simp at ln; omega)
        obtain ⟨e0, e1, rfl⟩ := len2 (show x2.length = 2 by simp at ln; omega)
        obtain ⟨G, hG⟩ := hok 0 e0 rfl
        simp only [OwnSpec.dest, OwnSpec.dsP, List.length_nil, Nat.zero_add] at hG
        simp at hG
        have hd : OwnSpec.dest (some (OwnSpec.dsP 9)) 0 = 1 := by simp [OwnSpec.dest, OwnSpec.dsP]
        obtain ⟨hσ, -, -⟩ := own0 hR1 hE1 hS1 hM1 hfc hd (e0 := e0) (l := l) (a := a) rfl rfl (by rw [hu]; rfl) hG
        have hge : K.κ ≤ l.length := by
          rcases Nat.lt_or_ge l.length cx.κ with h | h
          · exfalso; simp [primF, prim, push, h, pure, Except.pure] at hev
          · rw [hX.κ]; exact h
        exact ⟨0, fun sp' _ _ => by
          simp (config := { decide := true }) only [hu, primF2F, ite_false]
          rw [hA1.push_cap hσ hge]; rfl⟩

theorem exc_prim (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hX : CtxR cx K) (hFM : ∀ i args, Mo (K.fs i args)) (p : Nat) (as : List ParSpec.Nd)
    (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) : NodeExC xk cx K fsX oc D G (.prim p as) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  have h0 := exc_prim0 cx K fsX hf oc D hW hX hFM p as hN hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  simp only [svF]; exact h0

/-- a def's cap contract: on related arguments, if `SemF`'s meaning stops with `cap`, so does E's kinded def -/
def DefExC (xk : EStop) (hb κ : Nat) (Pk : List Kd) (P : List Nat) (f : List W → Except Stop (List W)) (g : SemDX) : Prop :=
  ∀ σ args ws H, AHeap hb κ H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws →
    f args = .error xk.s → ExC xk (g ws) H

def CallExC (xk : EStop) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) : Prop :=
  ∀ (i : Nat) P R, oc.ps[i]? = some P → oc.rs[i]? = some R → ∃ f, cx.defs[i]? = some f ∧
    (G i → ∀ sg, D[i]? = some sg → DefExC xk K.hb K.κ sg.1 P f (fsX i))

theorem exc_call (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx)
    (D : List Sig) (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (hCC : CallExC xk cx K fsX oc D G) (i : Nat)
    (as : List ParSpec.Nd) (hN : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) :
    NodeExC xk cx K fsX oc D G (.call i as) := by
  intro hC hK2 Γ ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  cases hT with
  | call tl hd hgi =>
    simp only [OwnSpec.chk] at hc
    split at hc
    · rename_i P R hP hRr
      obtain ⟨⟨x1, x2⟩, hl, h⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨⟨yF, yE⟩, hfn, -⟩ := Option.map_eq_some_iff.1 h
      simp only [evF, bind, Except.bind] at hev
      simp only [svF]
      cases el : evFL cx as env with
      | error e =>
        rw [el] at hev; cases hev
        exact exc_bind_of (lst_exc cx K fsX hf oc D hC hK2 hW hFM as hN tl hl hE hA h8 hhb hr el) (fun sp => rfl)
      | ok va =>
      rw [el] at hev
      obtain ⟨f, hfd, hDC⟩ := hCC i P R hP hRr
      rw [hfd] at hev
      simp only at hev
      cases ef : f va with
      | ok res => rw [ef] at hev; cases hev
      | error e =>
      rw [ef] at hev; cases hev
      have hNO : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n := fun n h => (hN n h).1
      have hNE : ∀ n ∈ flat oc.ids as, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n := fun n h => ⟨(hN n h).1, (hN n h).2.1⟩
      have LE := lst_ex cx K oc D hC hK2 hW hFM as hNE tl hl hE hA h8 hhb hr el
      refine exc_of_eq (fun sp => rfl) (exc_seq (T := fun (r1 : List UInt64 × Hp) sp' H' => fsX i r1.1 sp' H')
        (8 * K.npwOf i) Prod.snd (svLF_ex K fsX hf LE) (svLF_mo' K fsX hf hFM as ew) fun sp r1 _ h1 => ?_)
      have h1' : svL K as ew sp H = some (r1.1, r1.2) := by rw [← svLF_eq K fsX hf, h1]; rfl
      obtain ⟨σ1, v', esN, hesA, evl', hA1, hR1, hE1, hCh1, hM1, h81, hb1, hS1, -, hok⟩ :=
        lst_ok cx K oc D hC hK2 hW as hNO tl hl hE hA h8 hhb hr h1'
      rw [el] at evl'; cases evl'
      simp only [List.nil_append] at hesA; subst hesA
      have hr1 : R2 oc.K x1 := hr.keep (lstA_keep hK2 hW tl _ _ _ _ _ hl (fun _ h => by simp at h)).1
      obtain ⟨hlP, hfc, hfb⟩ := fin_some hfn
      simp only at hlP hfc hfb
      obtain ⟨hArgs, -, -⟩ := fin_args hR1 hE1 hr1 hS1 hM1 hfc hfb hlP (fun i e he => by simpa using hok i e he)
      exact hDC (hgi trivial) _ hd σ1 va r1.1 r1.2 hA1 h81 hb1 ((evFL_ok hC tl env hE.ty).2 va el) hArgs ef
    · split at hc
      · rename_i hsR; rw [hW.w.1] at hsR; cases hsR
      · cases hc

mutual
/-- **value mode, every node**: `evF` stopping with `cap` ⇒ E's kinded semantics reports `cap` given enough room -/
theorem exc_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G)
    (hCC : CallExC xk cx K fsX oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ e : ParSpec.Nd, NodeExC xk cx K fsX oc D G e
  | .const c => exc_const cx K fsX oc D c
  | .loc s w => exc_loc cx K fsX oc D s w
  | .bin op a b => exc_bin cx K fsX hf oc D hW hFM op a b (node_all cx K oc D hRs hW hX hCR a)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ a) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ b)
  | .ite c a b t e => exc_ite cx K fsX hf oc D hW hFM c a b t e (node_all cx K oc D hRs hW hX hCR a)
      (node_all cx K oc D hRs hW hX hCR b) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a)
      (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ a) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ b) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ t)
      (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ e)
  | .letE s w v b => exc_let cx K fsX hf oc D hW hFM s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_ex hW hFM (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ v) fun cs _ => exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs) (letv_exc hf hW hFM (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ v) fun cs e => by subst e; exact excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ cs) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ b)
  | .pair cs => exc_pair cx K fsX hf oc D hW hFM cs (excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ cs)
  | .call i as => exc_call cx K fsX hf oc D hW hFM hCC i as (excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ as)
  | .prim p as => exc_prim cx K fsX hf oc D hW hX hFM p as (excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ as)
  | .loop z s => fun _ _ Γ ks F F' es env ew σ H _ hc => by simp [OwnSpec.chk] at hc
  | .cont e => fun _ _ Γ ks F F' es env ew σ H hT => by cases hT
theorem excs_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G)
    (hCC : CallExC xk cx K fsX oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ cs : List ParSpec.Nd, ∀ n ∈ flat oc.ids cs, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n
  | [] => fun _ h => by simp [flat] at h
  | c :: cs => mem_flat (fun d e n hn => by subst e; exact excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ d n hn) (fun _ d e n hn => by subst e; exact excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ d n hn)
      ⟨node_all cx K oc D hRs hW hX hCR c, ex_all cx K oc D hRs hW hX hCR hCE hFM hκ c, exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ c⟩
      (excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ cs)
end

/- [MainConvX4] the cap half — tail mode (loop arms). -/
def TailExC (xk : EStop) (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) (e : ParSpec.Nd) : Prop :=
  CtxOK cx D → (∀ s, oc.K.getD s 0 ≤ 2) → ∀ Γ sk ks F F' es env ew σ H, TyG D G True Γ (some sk) e ks →
    OwnSpec.chk oc e F = some (F', es) → EnvI σ oc.K F Γ env ew → AHeap K.hb K.κ H σ → H.top % 8 = 0 → K.hb ≤ H.top →
    R2 oc.K F → evF cx e env = .error xk.s → ExC xk (stF K fsX e ew) H

theorem texc_exit {cx : Ctx} {K : SC} {fsX : Nat → SemDX} {oc : OwnSpec.Cx} {D : List Sig} {e : ParSpec.Nd}
    (hN : NodeExC xk cx K fsX oc D G e) (hT' : ∀ Γ sk ks, TyG D G True Γ (some sk) e ks → TyG D G True Γ none e ks)
    (hst : ∀ env sp H, stF K fsX e env sp H = exitF (svF K fsX e) env sp H) : TailExC xk cx K fsX oc D G e := by
  intro hC hK2 Γ sk ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  exact exc_of_eq (fun sp => (hst ew sp H).symm) (exc_map (hN hC hK2 Γ ks F F' es env ew σ H (hT' Γ sk ks hT) hc hE hA
    h8 hhb hr hev))

theorem texc_cont {cx : Ctx} {K : SC} {fsX : Nat → SemDX} (hf : ∀ n, K.fs n = oD (fsX n)) {oc : OwnSpec.Cx}
    {D : List Sig} (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args))
    (hAll : ∀ n, NodeOK cx K oc D G n ∧ NodeEx cx K oc D G n ∧ NodeExC xk cx K fsX oc D G n) (e : ParSpec.Nd) :
    TailExC xk cx K fsX oc D G (.cont e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  cases hT with
  | cont te =>
    simp only [evF, bind, Except.bind] at hev
    cases ee : val (evF cx e env) with
    | ok x => rw [ee] at hev; cases hev
    | error x =>
    rw [ee] at hev; cases hev
    simp only [stF]
    refine exc_map (f := fun (r : List UInt64 × Hp) => ((Sum.inr r.1 : TRes), r.2)) ?_
    rw [OwnSpec.chk_cont] at hc
    obtain ⟨⟨x1, x2⟩, hl, -⟩ := Option.bind_eq_some_iff.1 hc
    exact (lst_exc2 cx K fsX hf oc D hC hK2 hW hFM).2 e (fun n _ => hAll n) te hl hE hA h8 hhb hr ee

theorem texc_ite (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (c : Nat) (a b t e : ParSpec.Nd) (hNa : NodeOK cx K oc D G a)
    (hNb : NodeOK cx K oc D G b) (hEa : NodeEx cx K oc D G a) (hEb : NodeEx cx K oc D G b) (hCa : NodeExC xk cx K fsX oc D G a)
    (hCb : NodeExC xk cx K fsX oc D G b) (hCt : TailExC xk cx K fsX oc D G t) (hCe : TailExC xk cx K fsX oc D G e) :
    TailExC xk cx K fsX oc D G (.ite c a b t e) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
  suffices hU : ExC xk (ifTF c (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) (stF K fsX t) (stF K fsX e) ew) H by
    simp only [stF]
    cases hsig : sigS c a b with
    | none => exact hU
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      obtain ⟨N, hN⟩ := hU
      exact ⟨N + 24, fun sp h1 h2 => by
        show ifTF 3 (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) (stF K fsX t) (stF K fsX e) ew sp H = _
        rw [sig_eqTF K fsX s s' _ sig_cmp _ _ ew sp H (by omega)]; exact hN sp (by omega) h2⟩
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
    | error e' =>
      rw [ea] at hev; cases hev
      exact exc_bind_of (operands_exc hf hNa hEa hCa hCb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (Or.inl ea))
        (fun sp => rfl)
    | ok va =>
      cases eb : val (evF cx b env) with
      | error e' =>
        rw [ea, eb] at hev; cases hev
        exact exc_bind_of (operands_exc hf hNa hEa hCa hCb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr
          (Or.inr ⟨va, ea, eb⟩)) (fun sp => rfl)
      | ok vb =>
        have hp := operands_ex hNa hEa hEb hC hK2 hW hFM ta tb hca hcb hE hA h8 hhb hr (val_ok_of ea) (val_ok_of eb)
        have := exc_seq (T := fun r1 sp' H' => match r1.1 with
            | [x, z] => if cmpF c x z then stF K fsX t ew sp' H' else stF K fsX e ew sp' H' | _ => .error .stuck) 0
          Prod.snd (pairF_ex K fsX hf hp) (pairF_mo' K fsX hf hFM a b ew) (fun sp r1 _ hr1 => by
            have hr1' : pairS 1 (sv K a) (rightS b (sv K b)) ew sp H = some (r1.1, r1.2) := by
              rw [← pairF_eq K fsX hf, hr1]; rfl
            obtain ⟨σ2, x1, x2, eva, evb, hu, hA2, hE2, -, -, h82, hb2⟩ := operands2 hNa hNb hC hK2 hW ta tb hca hcb hy
              hE hA h8 hhb hr hr1'
            have hev' : evF cx (ParSpec.Nd.ite c a b t e) env = (if CmpTab.sem c x1 x2 then evF cx t env else evF cx e env) :=
              evF_ite_w hc12 eva evb
            rw [hev'] at hev0
            simp only [hu]
            by_cases hcmp : cmpF c x1 x2
            · rw [ite_eq_left ((cmpF_iff c x1 x2).1 hcmp)] at hev0
              obtain ⟨N, hN⟩ := hCt hC hK2 Γ sk ks _ _ _ env ew σ2 r1.2 tt h1 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_true]; exact hN sp' a b⟩
            · rw [ite_eq_right (fun h => hcmp ((cmpF_iff c x1 x2).2 h))] at hev0
              obtain ⟨N, hN⟩ := hCe hC hK2 Γ sk ks _ _ _ env ew σ2 r1.2 te h3 hE2 hA2 h82 hb2 hry hev0
              exact ⟨N, fun sp' a b => by simp only [hcmp, ite_false]; exact hN sp' a b⟩)
        exact exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this

theorem texc_let (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hW : RsX cx K oc D) (hFM : ∀ i args, Mo (K.fs i args)) (s w : Nat) (v b : ParSpec.Nd) (hNv : ∀ ds, CkOK (OwnSpec.chkV oc ds v) cx K oc D G v)
    (hEv : ∀ ds, CkEx (OwnSpec.chkV oc ds v) cx K oc D G v) (hCv : ∀ ds, CkExC xk (OwnSpec.chkV oc ds v) cx K fsX oc D G v) (hCb : TailExC xk cx K fsX oc D G b) :
    TailExC xk cx K fsX oc D G (.letE s w v b) := by
  intro hC hK2 Γ sk ks F F' es env ew σ H hT hc hE hA h8 hhb hr hev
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
      simp only [stF]
      cases ea : val (evF cx v env) with
      | error e' =>
        rw [ea] at hev; cases hev
        exact exc_bind_of (hd_exc hCv hC hK2 hv hcv hE hA h8 hhb hr (val_cap ea)) (fun sp => rfl)
      | ok x0 =>
        have evx := val_ok_of ea
        have := exc_seq (T := fun r1 sp' H' => stF K fsX b (setW ew s w r1.1) sp' H') 0 Prod.snd
          (letVF_ex K fsX hf (hd_ex hEv hC hK2 hv htv hcv hE hA h8 hhb hr evx)) (letVF_mo' K fsX hf hFM _ v ew)
          (fun sp r1 _ hs1 => by
            have hs1' : letV K.hb (frV w v) (sv K v) ew sp H = some r1 := by rw [← letVF_eq K fsX hf, hs1]; rfl
            obtain ⟨σ1, x, evv, hA1, hR1, hE1, -, hM1, h81, hb1, -, hsh1⟩ :=
              hd_ok hNv _ hC hK2 Γ tv F _ _ env ew σ sp H r1.1 r1.2 hv htv hcv hE hA h8 hhb hr hs1'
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
            exact hCb hC hK2 _ sk ks _ _ _ _ _ σ1 r1.2 hb hcb hEb' hA1 h81 hb1 hrv hev0)
        exact exc_of_eq (fun sp => by simp only [Nat.sub_zero]; rfl) this
    · cases hc

/-- **tail mode, every node** -/
theorem texc_all (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G)
    (hCC : CallExC xk cx K fsX oc D G) (hFM : ∀ i args, Mo (K.fs i args)) (hκ : IniOk K.κ) :
    ∀ e : ParSpec.Nd, TailExC xk cx K fsX oc D G e
  | .ite c a b t e => texc_ite cx K fsX hf oc D hW hFM c a b t e (node_all cx K oc D hRs hW hX hCR a) (node_all cx K oc D hRs hW hX hCR b) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ a) (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ b)
      (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ a) (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ b) (texc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ t) (texc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ e)
  | .letE s w v b => texc_let cx K fsX hf oc D hW hFM s w v b (letv_ok hW (node_all cx K oc D hRs hW hX hCR v) fun cs _ => nodes_all cx K oc D hRs hW hX hCR cs)
      (letv_ex hW hFM (ex_all cx K oc D hRs hW hX hCR hCE hFM hκ v) fun cs _ => exs_all cx K oc D hRs hW hX hCR hCE hFM hκ cs) (letv_exc hf hW hFM (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ v) fun cs _ => excs_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ cs) (texc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ b)
  | .cont e => texc_cont hf hW hFM (fun n => ⟨node_all cx K oc D hRs hW hX hCR n, ex_all cx K oc D hRs hW hX hCR hCE hFM hκ n, exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ n⟩) e
  | .loop z s => fun _ _ Γ sk ks F F' es env ew σ H _ hc => by simp [OwnSpec.chk] at hc
  | .const v => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _) (fun _ _ _ h => by cases h; exact .const) (fun _ _ _ => by simp only [stF])
  | .loc s w => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _)
      (fun _ _ _ h => by cases h with | loc hk => exact .loc hk) (fun _ _ _ => by simp only [stF])
  | .bin op a b => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _)
      (fun _ _ _ h => by cases h with | bin o1 ta tb => exact .bin o1 ta tb) (fun _ _ _ => by simp only [stF])
  | .pair cs => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _)
      (fun _ _ _ h => by cases h with | pair tl => exact .pair tl) (fun _ _ _ => by simp only [stF])
  | .call i as => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _)
      (fun _ _ _ h => by cases h with | call tl hd hgi => exact .call tl hd hgi) (fun _ _ _ => by simp only [stF])
  | .prim p as => texc_exit (exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ _)
      (fun _ _ _ h => by cases h with | prim tl hp hn => exact .prim tl hp hn) (fun _ _ _ => by simp only [stF])

/- [MainConvX5] the cap half — the fuel loop. -/

theorem stF_eq (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (e : ParSpec.Nd) (env : Env) (sp : Nat)
    (H : Hp) : toO (stF K fsX e env sp H) = st K e env sp H :=
  congrFun (congrFun (congrFun (oT_st K fsX hf e) env) sp) H

theorem loop_exc (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsX cx K oc D)
    (hX : CtxR cx K) (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hCC : CallExC xk cx K fsX oc D G)
    (hFM : ∀ i args, Mo (K.fs i args))
    (hκ : IniOk K.κ) (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2)
    {sk : List Kd} {m : Nat} {ks : List Kd} {z s : ParSpec.Nd} {z0 s0 : List Bool × List Nat}
    (hlen : oc.K.length = 1 + sk.length + m) (hp : K.p = 1 + sk.length) (hnpw : oc.npw = 1 + sk.length)
    (tz : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) none z ks)
    (ts : TyG D G True (some Kd.w :: sk.map some ++ List.replicate m none) (some sk) s ks)
    (hz0 : OwnSpec.chk oc z (List.replicate (1 + sk.length + m) false) = some z0)
    (hs0 : OwnSpec.chk oc s (List.replicate (1 + sk.length + m) false) = some s0) (σ0 : AH) (OA : UInt64 → Prop) :
    ∀ N σ H env ew, LI σ0 OA oc.K (some Kd.w :: sk.map some ++ List.replicate m none)
      (List.replicate (1 + sk.length + m) false) K.hb K.κ σ H env ew → (ew 0).toNat = N → env[0]? = some (.w (ew 0)) →
      loopRun (evF cx z) (evF cx s) N env = .error xk.s →
      ExC xk (fun sp H => loopGoF K.p (stF K fsX z) (stF K fsX s) sp N ew H) H := by
  have hr0 := r2_init (Kk := oc.K) hlen
  obtain ⟨ks0, ts0⟩ := chk_keep_tail hK2 hW ts _ _ _ hs0
  intro N
  induction N with
  | zero =>
    intro σ H env ew hI h0 he0 hrun
    have hz : ew 0 = 0 := UInt64.toNat_inj.1 (by simpa using h0)
    simp only [loopRun] at hrun
    have E := exc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ z hC hK2 _ ks _ _ _ env ew σ H tz hz0 hI.E hI.A hI.t8
      hI.tb hr0 (val_cap hrun)
    obtain ⟨N0, hN0⟩ := E
    refine ⟨N0, fun sp a b => ?_⟩
    unfold loopGoF; dsimp only; rw [ite_eq_left hz, NanoMain.stF_none' K fsX tz rfl]
    simp only [exitF, hN0 sp a b]; rfl
  | succ N ih =>
    intro σ H env ew hI h0 he0 hrun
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
    | error e =>
      rw [evo] at hrun; cases hrun
      have EC := texc_all cx K fsX hf oc D hRs hW hX hCR hCE hCC hFM hκ s hC hK2 _ sk ks _ _ _ _ _ σ H ts hs0 hE1 hI.A
        hI.t8 hI.tb hr0 evo
      exact exc_bind_of EC (fun sp => by unfold loopGoF; rw [ite_eq_right hnz])
    | ok out0 =>
    rw [evo] at hrun
    have ES := tex_all cx K oc D hRs hW hX hCR hCE hFM hκ s hC hK2 _ sk ks _ _ _ _ _ σ H out0 ts hs0 hE1 hI.A hI.t8
      hI.tb hr0 evo
    have ESF : Ex (fun sp H => toO (stF K fsX s (decE ew) sp H)) H :=
      ex_of_eq (fun sp => (stF_eq K fsX hf s _ sp H).symm) ES
    have MSF : Mo (fun sp H => toO (stF K fsX s (decE ew) sp H)) := by
      intro sp sp' H r h h1 h2; dsimp only at h ⊢; rw [stF_eq K fsX hf] at h ⊢; exact st_mo K hFM s _ sp sp' H r h h1 h2
    refine exc_of_eq (fun sp => ?_) (exc_seq (T := fun (r1 : TRes × Hp) sp' H' => match r1.1 with
        | .inl vs => .ok (vs, H')
        | .inr st' => loopGoF K.p (stF K fsX z) (stF K fsX s) sp' N (setW (decE ew) 1 (K.p - 1) st') H') 0 Prod.snd ESF
      MSF fun sp r1 _ hssF => ?_)
    · conv => rhs; rw [loopGoF.eq_def]
      dsimp only; rw [ite_eq_right hnz]; simp only [Nat.sub_zero]; rfl
    have hss : st K s (decE ew) sp H = some r1 := by rw [← stF_eq K fsX hf, hssF]; rfl
    obtain ⟨σ2, out, evs, hA2, hE2, hCh2, hM2, h82, hb2, hout⟩ :=
      tail_all cx K oc D hRs hW hX hCR s hC hK2 _ sk ks _ _ _ _ _ σ sp H r1.1 r1.2 ts hs0 hE1 hI.A hI.t8 hI.tb hr0 hss
    rw [evo] at evs; cases evs
    have hFr := frame_step hI.Fr hCh2 ks0 hO1
    rcases hout with ⟨v', vs', rfl, hr1, -⟩ | ⟨st', ws, rfl, hr1, hst⟩
    · simp only at hrun; cases hrun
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
      exact ih σ2 r1.2 _ _ hIn (by rw [hw0]; exact toNat_ofNat_lt (by have := (ew 0).toNat_lt; omega))
          (by simp [hw0]) hrun

/- [MainConvX6] the cap half — a def. -/
theorem defSF_exc {p nl : Nat} {Sb : SemWX} {ws : List UInt64} {H : Hp} (h : ExC xk (Sb (argEnv p ws)) H) :
    ExC xk (defSF p nl Sb ws) H := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 2016 + 8 * (nl - p), fun sp a b => ?_⟩
  simp only [defSF]; rw [ite_eq_left (by omega)]; exact hN _ (by omega) (by omega)

theorem def_exc (cx : Ctx) (K : SC) (fsX : Nat → SemDX) (hf' : ∀ n, K.fs n = oD (fsX n)) (oc : OwnSpec.Cx) (D : List Sig)
    (hRs : RsOK oc D) (hW : RsX cx K oc D) (hX : CtxR cx K)
    (hCR : CallR cx K oc D G) (hCE : CallEx cx K oc D G) (hCC : CallExC xk cx K fsX oc D G) (hFM : ∀ i args, Mo (K.fs i args))
    (hκ : IniOk K.κ)
    (hC : CtxOK cx D) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (d : ParSpec.DefA) (sg : Sig) (R : List Nat)
    (hTy : TyGDef D G True d sg) {ids0 : List Bool} (ps0 rs0 : List (List Nat)) (hpl : ps0.length = rs0.length)
    (hdo : OwnSpec.defOk ids0 ps0 rs0 oc.K d = some R)
    (hoc : oc = ({ ps := ps0, rs := rs0, K := oc.K, npw := d.npw, ids := ids0 } : OwnSpec.Cx).view R) (hp : K.p = d.npw) :
    DefExC xk K.hb K.κ sg.1 (oc.K.take d.npw) (defMeanF cx.inp cx.κ cx.defs d) (defSF d.npw d.nslots (svF K fsX d.body)) := by
  intro σ args ws H hA h8 hhb hk hArgs hf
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
    refine defSF_exc ?_
    have hdm : defMeanF cx.inp cx.κ cx.defs d = fun ps =>
        if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
          let v ← val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
          if v.length = d.nres then pure v else .error .stuck
        else .error .stuck := rfl
    rw [hdm] at hf
    simp only [hal, t2, and_self, ite_true, bind, Except.bind] at hf
    cases evb : val (evF ⟨cx.inp, cx.κ, cx.defs⟩ d.body (args ++ List.replicate (d.nslots - d.npw) (.w 0))) with
    | ok v => rw [evb] at hf; simp only at hf; split at hf <;> first | cases hf | (simp at hf; done)
    | error e =>
    rw [evb] at hf; cases hf
    have evb' := val_cap evb
    generalize hbd : d.body = body at t4 hr evb' ⊢
    cases t4 with
    | plain tb =>
      split at hr
      · cases tb
      · obtain ⟨⟨x1, x2⟩, hx, -⟩ := Option.bind_eq_some_iff.1 hr
        replace hx := V none (.inl rfl) _ _ _ hx
        exact exc_all cx K fsX hf' oc D hRs hW hX hCR hCE hCC hFM hκ _ hC hK2 _ sg.2 _ _ _ _ _ σ H tb hx hE0 hA h8 hhb hr0 evb'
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
      | ok v' => rw [hlr] at evb'; cases evb'
      | error e =>
      rw [hlr] at evb'; cases evb'
      have E := loop_exc cx K fsX hf' oc D hRs hW hX hCR hCE hCC hFM hκ hC hK2 (by omega) (by omega) (by omega) tz ts hz0
        hs0 σ _ n0.toNat σ H _ _ hLI (by rw [hw0]) (by simp [hw0]) hlr
      simp only [svF]
      exact exc_of_eq (fun sp => by simp only [loopF, hw0]) E
  · cases hdo

/- [MainConvX7] the cap half — the program: every def meets the cap contract too, and when `SemF`
stops with `cap`, main's kinded E semantics reports `cap` given enough room (`main_cap`, uniform: `main_capR`). -/
/-- with enough room the routines report a full list where the defs do -/
abbrev OvExC xk (ov : Nat → Option HandRun) (κ : Nat) := OvP (fun hb g sg Pk _ f => DefExC xk hb κ sg.1 Pk f (g.run hb)) ov κ

set_option maxHeartbeats 1000000 in
/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_three (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hve : OvEx P.ov P.κ inp sigs Ks ds) (hvc : OvExC xk P.ov P.κ inp sigs Ks ds) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧ modesTo Ks ds n = some (ps, rs) ∧
      OwnSpec.progI ((ds.take n).map OwnSpec.isId) ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i, i < n → ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (meansF inp P.κ [] ds)[i]? = some f ∧
          (G i → DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i) ∧
          DefEx P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAt P ds i) ∧
          DefExC xk P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAtF P ds i)) := by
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
        · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨hdr, -, -⟩ := hgg hgi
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
      have hCE : ∀ (f : List W → Except Stop (List W)) (g : SemD),
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          CallEx (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) G := fun f g hfg i P' R' hp hr => by
        obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
        refine ⟨f', hf', fun hgi sg' hs => ?_⟩
        rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨-, hde, -⟩ := hgg hgi
          rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
          rw [List.getElem?_take_of_lt (by omega)] at hs
          have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
          rw [this] at hde
          have hfs : (scW P ds n low g).fs i = semAt P ds i := by simp [scW, low, hi]
          rw [hfs]; exact hde
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          have hfs : (scW P ds i low g).fs i = g := by simp [scW]
          rw [hfs]; exact hfg
      have hFM : ∀ (g : SemD), (∀ a, Mo (g a)) → ∀ i args, Mo ((scW P ds n low g).fs i args) := fun g hg i a => by
        simp only [scW, low]
        split
        · exact semAt_mo P ds i a
        · split
          · exact hg a
          · exact dflt_mo a
      -- DefR and DefEx, at every self-call depth
      have stepRE : G n → ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] → (∀ a, Mo (g a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g → DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (scW P ds n low g) (dA ds n).body)) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (scW P ds n low g) (dA ds n).body)) := by
        intro hgn f g hf hgm hfr hfe
        have hC' := hDt ▸ ctx_snoc (ctxOK_take hC n) hf
        have hDR := def_ok (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) hRs (hW f g) (hX f g) (hCR f g hfr)
          hC' hK2' ds[n] sigs[n] R ps rs hpl (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) hd rfl (hp' g)
        have hDE := def_ex (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) hRs (hW f g) (hX f g) (hCR f g hfr)
          (hCE f g hfe) (hFM g hgm) (by simpa [scW] using hκ) hC' hK2' ds[n] sigs[n] R (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) ps rs hpl hd rfl
          (hp' g)
        rw [← hda] at hDR hDE ⊢; exact ⟨hDR, hDE⟩
      have hJ : G n → ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro hgn j
        induction j with
        | zero =>
          rw [defMeanRF, semAtD_zero]
          exact stepRE hgn _ dflt (resp_cap _) dflt_mo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        | succ j ih =>
          rw [defMeanRF, semAtD_succ]
          exact stepRE hgn _ _ (defMeanRF_ok (ctxOK_take hC n) hT1 j) (semAtD_mo P ds n j) ih.1 ih.2
      -- DefExC, for a self entry pair meeting all four contracts
      have stepC : G n → ∀ (f : List W → Except Stop (List W)) (X : SemDX), Resp f sigs[n] → (∀ a, Mo (oD X a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f (oD X) →
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f (oD X) →
          DefExC xk P.hb P.κ sigs[n].1 (K.take ds[n].npw) f X →
          DefExC xk P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanF inp P.κ ((meansF inp P.κ [] ds).take n ++ [f]) ds[n]) (bodyX P ds n X) := by
        intro hgn f X hf hxm hfr hfe hfc
        have hfX : ∀ m, (scW P ds n low (oD X)).fs m = oD (fsS P ds n X m) := by
          intro m; simp only [scW, low, fsS]
          by_cases hm : m < n
          · simp only [hm, ite_true]; exact (oD_semAt P ds m).symm
          · simp only [hm, ite_false]; split <;> rfl
        have hCC : CallExC xk (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) oc (sigs.take (n + 1)) G :=
          fun i P' R' hp hr => by
            obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
            refine ⟨f', hf', fun hgi sg' hs => ?_⟩
            rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · obtain ⟨R1, h1, -, -, -, f1, hf1, hgg⟩ := hall i hi; obtain ⟨-, -, hdc⟩ := hgg hgi
              rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
              rw [List.getElem?_take_of_lt (by omega)] at hs
              have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
              rw [this] at hdc
              simp only [fsS, dite_eq_left hi]; exact hdc
            · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
              simp only [fsS, dite_eq_right (Nat.lt_irrefl i), ite_true]; exact hfc
        have hDC := def_exc (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) hfX oc (sigs.take (n + 1)) hRs (hW f (oD X))
          (hX f (oD X)) (hCR f (oD X) hfr) (hCE f (oD X) hfe) hCC (hFM (oD X) hxm) (by simpa [scW] using hκ)
          (hDt ▸ ctx_snoc (ctxOK_take hC n) hf) hK2' ds[n] sigs[n] R (TyGDef.tru ⟨t1, t2, t3, t4⟩ hgn) ps rs hpl hd rfl (hp' (oD X))
        have e : svF (scW P ds n low (oD X)) (fsS P ds n X) ds[n].body = svF (scAt P ds n) (fsS P ds n X) ds[n].body :=
          svF_fs (scAt P ds n) _ _ _
        rw [e] at hDC; unfold bodyX; rw [hda]; exact hDC
      have hSOn : SelfOK n ds[n] = true := hSO n ds[n] (List.getElem?_eq_getElem _)
      have hms : ((meansF inp P.κ [] ds).take n).length = n := hmn
      have capMo : ∀ a, Mo (oD capF a) := fun _ _ _ _ _ h => by simp [oD, capF, toO] at h
      have capC : DefExC xk P.hb P.κ sigs[n].1 (K.take ds[n].npw) (fun _ => .error .cap) capF :=
        fun _ _ _ _ _ _ _ _ _ h => by
          cases xk with
          | cap => exact ⟨0, fun _ _ _ => rfl⟩
          | big => cases h
      -- the bounded cap contract, by induction on the depth (guarded self entries)
      have hB : G n → ∀ j σ args ws H, AHeap P.hb P.κ H σ → H.top % 8 = 0 → P.hb ≤ H.top →
          kOf args = sigs[n].1 → ArgsR σ (K.take ds[n].npw) args ws → depthUD (dA ds n) ws ≤ j →
          defMeanRF inp P.κ ((meansF inp P.κ [] ds).take n) ds[n] j args = .error xk.s →
          ExC xk (semAtDF P ds n j ws) H := by
        intro hgn j
        induction j with
        | zero =>
          intro σ args ws H a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_zero_body]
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
              rw [defMeanRF_noself_any hT1 inp P.κ _ (by rw [hms]; exact hcl) 0 (fun _ => .error .cap)] at hx
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) dfltF capF]
              exact stepC hgn _ capF (resp_cap _) capMo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) capC σ args ws H a1 a2 a3 a4 a5 hx
        | succ j ih =>
          intro σ args ws H a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_succ_body]
          cases hb : ds[n].body with
          | loop z s =>
            have hSO' := hSOn
            unfold SelfOK at hSO'; rw [hb] at hSO'
            simp only [Bool.and_eq_true] at hSO'
            have hdm := depth_match (σ := σ) (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            have hdu : depthUD (dA ds n) ws = depthU ws := by simp only [depthUD, hda, hb]
            have hdo : depthD ds[n] args = depthOf args := by simp only [depthD, hb]
            rw [bodyX_guard P ds n (by rw [hda, hb]) hSO'.1 hSO'.2 j ws (by omega)]
            rw [defMeanRF_guard hT1 inp P.κ _ hb (by rw [hms]; exact hSO'.1) (by rw [hms]; exact hSO'.2) j args
              (by have h' := hdm; rw [hdo, ← hda] at h'; omega)] at hx
            refine stepC hgn _ _ ?_ ?_ ?_ ?_ ?_ σ args ws H a1 a2 a3 a4 a5 hx
            · intro xs hk
              simp only [gS]; split
              · exact defMeanRF_ok (ctxOK_take hC n) hT1 j xs hk
              · exact resp_cap _ xs hk
            · intro a
              by_cases hle : depthUD (dA ds n) a ≤ j
              · rw [oD_gE_in hle, oD_semAtD]; exact semAtD_mo P ds n j a
              · rw [oD_gE_out hle]; exact fun _ _ _ _ h => by cases h
            · intro σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [oD_gE_in hle, oD_semAtD] at hs
                obtain ⟨σ'', res, h1, rest⟩ := (hJ hgn j).1 σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
                exact ⟨σ'', res, by rw [gS_in (by rw [hdm']; exact hle)]; exact h1, rest⟩
              · rw [oD_gE_out hle] at hs; cases hs
            · intro σ' a' w' H0 res b1 b2 b3 b4 b5 hf
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [gS_in (by rw [hdm']; exact hle)] at hf
                rw [oD_gE_in hle, oD_semAtD]
                exact (hJ hgn j).2 σ' a' w' H0 res b1 b2 b3 b4 b5 hf
              · rw [gS_out (by rw [hdm']; exact hle)] at hf; cases hf
            · intro σ' a' w' H0 b1 b2 b3 b4 b5 hf
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [gS_in (by rw [hdm']; exact hle)] at hf
                rw [show gE (dA ds n) j (semAtDF P ds n j) w' = semAtDF P ds n j w' from gE_in hle]
                exact ih σ' a' w' H0 b1 b2 b3 b4 b5 hle hf
              · rw [show gE (dA ds n) j (semAtDF P ds n j) w' = capF w' from gE_out hle]
                rw [gS_out (by rw [hdm']; exact hle)] at hf
                cases xk with
                | cap => exact ⟨0, fun sp _ _ => rfl⟩
                | big => cases hf
          | _ =>
            all_goals
              have hcl : callsLt n ds[n].body = true := by
                unfold SelfOK at hSOn; rw [hb] at hSOn ⊢; exact hSOn
              rw [defMeanRF_noself_any hT1 inp P.κ _ (by rw [hms]; exact hcl) (j + 1) (fun _ => .error .cap)] at hx
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) _ capF]
              exact stepC hgn _ capF (resp_cap _) capMo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) capC σ args ws H a1 a2 a3 a4 a5 hx
      clear stepRE stepC capC capMo hCE hFM callee hCR hRs hW hW0 hK2' hX hp'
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
            have := And.intro ((hv i g ho).2 P.hb R _ hres hmg) (And.intro ((hve i g ho).2 P.hb R _ hres hmg) ((hvc i g ho).2 P.hb R _ hres hmg))
            rwa [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn], hKn, hda] at this
          | none =>
          refine ⟨fun σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs => ?_, fun σ args ws H res a1 a2 a3 a4 a5 hf => ?_,
            fun σ args ws H a1 a2 a3 a4 a5 hf => ?_⟩
          · rw [semAt_eq P ds ho, hda] at hs
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep]
            exact (hJ hgi _).1 σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep] at hf
            obtain ⟨N, hN⟩ := (hJ hgi _).2 σ args ws H res a1 a2 a3 a4 a5 hf
            exact ⟨N, fun sp h1 h2 => by rw [semAt_eq P ds ho, hda]; exact hN sp h1 h2⟩
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanXF, hdep] at hf
            obtain ⟨N, hN⟩ := hB hgi _ σ args ws H a1 a2 a3 a4 a5 (by rw [hda]; exact Nat.le_refl _) hf
            exact ⟨N, fun sp h1 h2 => by rw [semAtF_eq P ds ho, hda]; exact hN sp h1 h2⟩
    · simp at hpo

/-- **main, cap**: if `SemF` stops with `cap`, main's kinded E semantics reports `cap` given enough room -/
theorem main_cap (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : IniOk P.κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (hv : OvR P.ov P.κ inp sigs Ks ds) (hve : OvEx P.ov P.κ inp sigs Ks ds) (hvc : OvExC xk P.ov P.κ inp sigs Ks ds) (H : Hp) (hA0 : AHeap P.hb P.κ H (fun _ => none)) (hS : SemF P.κ ds inp = .error xk.s) :
    ExC xk (semAtF P ds (ds.length - 1) []) H := by
  obtain ⟨hsl, hts, hlast, hgm⟩ := id hTy
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, -, hall⟩ := prog_three P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hSO hv hve hvc ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, -, -, f, hf, hgg⟩ := hall (ds.length - 1) hk; obtain ⟨-, -, hDC⟩ := hgg hgm
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  rw [hsg] at hDC
  obtain ⟨t1, -, -, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDC
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hf' : (meansF inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  unfold SemF at hS
  rw [List.getLast?_eq_getElem?, hml, hf'] at hS
  have hfc : f [] = .error xk.s := by
    simp only at hS; split at hS
    · cases hS
    · simp at hS
    · rename_i e he; cases hS; exact he
  exact hDC _ [] [] H hA0 hA0.top.1 hA0.top.2 rfl hAr hfc

mutual
theorem svF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, svF { K with T := T' } fsX e = svF K fsX e
  | .const _ => by simp only [svF]
  | .loc _ _ => by simp only [svF]
  | .bin op a b => by simp only [svF]; rw [svF_T K fsX T' a, svF_T K fsX T' b]
  | .ite c a b t e => by simp only [svF]; rw [svF_T K fsX T' a, svF_T K fsX T' b, svF_T K fsX T' t, svF_T K fsX T' e]
  | .letE s w v b => by simp only [svF]; rw [svF_T K fsX T' v, svF_T K fsX T' b]
  | .pair cs => by simp only [svF]; rw [svLF_T K fsX T' cs]
  | .call id as => by simp only [svF]; rw [svLF_T K fsX T' as]
  | .prim pn as => by simp only [svF]; rw [svLF_T K fsX T' as]; rfl
  | .loop z s => by simp only [svF]; rw [stF_T K fsX T' z, stF_T K fsX T' s]
  | .cont _ => by simp only [svF]
theorem stF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, stF { K with T := T' } fsX e = stF K fsX e
  | .ite c a b t e => by simp only [stF]; rw [svF_T K fsX T' a, svF_T K fsX T' b, stF_T K fsX T' t, stF_T K fsX T' e]
  | .letE s w v b => by simp only [stF]; rw [svF_T K fsX T' v, stF_T K fsX T' b]
  | .cont e => by simp only [stF]; rw [svF_T K fsX T' e]
  | .const _ => by simp only [stF]; rw [svF_T K fsX T' (.const _)]
  | .loc _ _ => by simp only [stF]; rw [svF_T K fsX T' (.loc _ _)]
  | .bin op a b => by simp only [stF]; rw [svF_T K fsX T' (.bin op a b)]
  | .pair cs => by simp only [stF]; rw [svF_T K fsX T' (.pair cs)]
  | .call id as => by simp only [stF]; rw [svF_T K fsX T' (.call id as)]
  | .prim pn as => by simp only [stF]; rw [svF_T K fsX T' (.prim pn as)]
  | .loop z s => by simp only [stF]; rw [svF_T K fsX T' (.loop z s)]
theorem svLF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) :
    ∀ cs : List ParSpec.Nd, svLF { K with T := T' } fsX cs = svLF K fsX cs
  | [] => by simp only [svLF]
  | c :: cs => by simp only [svLF]; rw [svF_T K fsX T' c, svLF_T K fsX T' cs, wd_T K T' c]
end

/-- `semAtF` does not depend on the def table T -/
theorem semAtF_T (P : Templates.PC) (T' : Nat → Nat) (ds : List ParSpec.DefA) :
    ∀ k, semAtF { P with T := T' } ds k = semAtF P ds k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    -- G5: at every self-call depth (svF ignores the context's `fs`)
    have hD : ∀ j, semAtDF { P with T := T' } ds k j = semAtDF P ds k j := by
      intro j
      induction j with
      | zero =>
        rw [semAtDF, semAtDF]
        have e : ∀ f, svF (scAt { P with T := T' } ds k) f = svF { scAt P ds k with T := T' } f :=
          fun f => funext fun b => svF_fs { scAt P ds k with T := T' } f (scAt { P with T := T' } ds k).fs b
        have e2 : (fun n => if _h : n < k then semAtF { P with T := T' } ds n else dfltF) =
            (fun n => if _h : n < k then semAtF P ds n else dfltF) := by
          funext n; split
          · exact ih n ‹_›
          · rfl
        rw [e, e2, svF_T]
      | succ j ihj =>
        rw [semAtDF, semAtDF]
        have e : ∀ f, svF (scW { P with T := T' } ds k
              (fun n => if _h : n < k then semAt { P with T := T' } ds n else dflt)
              (semAtD { P with T := T' } ds k j)) f = svF { scAt P ds k with T := T' } f :=
          fun f => funext fun b => svF_fs { scAt P ds k with T := T' } f
            (scW { P with T := T' } ds k
              (fun n => if _h : n < k then semAt { P with T := T' } ds n else dflt)
              (semAtD { P with T := T' } ds k j)).fs b
        have e' : ∀ f, svF (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) f =
            svF (scAt P ds k) f :=
          fun f => funext fun b => svF_fs (scAt P ds k) f
            (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)).fs b
        have e2 : (fun n => if _h : n < k then semAtF { P with T := T' } ds n
              else if n = k then semAtDF { P with T := T' } ds k j else dfltF) =
            (fun n => if _h : n < k then semAtF P ds n else if n = k then semAtDF P ds k j else dfltF) := by
          funext n; split
          · exact ih n ‹_›
          · rw [ihj]
        rw [e, e', e2, svF_T]
    cases ho : P.ov k with
    | some g => rw [semAtF_ov P ds ho, semAtF_ov { P with T := T' } ds ho]
    | none =>
    funext xs
    rw [semAtF_eq P ds ho, semAtF_eq { P with T := T' } ds ho, hD]

/-- **the cap theorem, E's form**: if `SemF` stops with `cap`, one room bound `R` (independent of the work block's base
and of the def table) makes main's kinded E semantics report `cap` -/
theorem main_capR (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyGProg ds sigs G) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hil : inp.length < 2 ^ 64) (κ : Nat) (hκ : IniOk κ)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true) (hS : SemF κ ds inp = .error xk.s)
    (ov : Nat → Option HandRun) (hv : OvR ov κ inp sigs Ks ds) (hve : OvEx ov κ inp sigs Ks ds) (hvc : OvExC xk ov κ inp sigs Ks ds) :
    ∃ R, ∀ (P : Templates.PC) (base len : Nat), P.κ = κ → P.hb = base + 16 → P.c29 = UInt64.ofNat inp.length →
      P.inp = inpW inp → P.ov = ov → base % 8 = 0 → base + len ≤ 2 ^ 32 → R ≤ len →
      semAtF P ds (ds.length - 1) [] ((base + len) / 8 * 8) (startH (base + 16)) = .error xk.f := by
  let P0 : Nat → Templates.PC := fun b => ⟨κ, b + 16, UInt64.ofNat inp.length, inpW inp, fun _ => 0, ov⟩
  let Q : Nat → Nat → Prop := fun b N => ∀ len, b % 8 = 0 → b + len ≤ 2 ^ 32 → N ≤ len →
    semAtF (P0 b) ds (ds.length - 1) [] ((b + len) / 8 * 8) (startH (b + 16)) = .error xk.f
  have hmono : ∀ b N N', N ≤ N' → Q b N → Q b N' := fun b N N' hle hQ len h1 h2 h3 => hQ len h1 h2 (by omega)
  obtain ⟨R, hR⟩ := unif_fin Q hmono (2 ^ 32 + 1) (fun b hb0 => by
    by_cases h8 : b % 8 = 0
    · obtain ⟨N, hN⟩ := main_cap (P0 b) ds sigs Ks inp hTy hO hK2 rfl rfl hil hκ hSO hv hve hvc (startH (b + 16))
        (AHeap.start (hb := b + 16) (by omega) (by unfold nSizes; omega) (by omega)) hS
      refine ⟨N + 256, fun len _ h2 h3 => hN _ ?_ ?_⟩
      · show b + 16 + 8 * nSizes + 8 + N ≤ (b + len) / 8 * 8; unfold nSizes; omega
      · omega
    · exact ⟨0, fun len h1 => absurd h1 h8⟩)
  refine ⟨R, fun P base len e1 e2 e3 e4 e5 h8 h2 h3 => ?_⟩
  have hP : P = { P0 base with T := P.T } := by
    cases P; simp only [P0] at *; subst e1 e2 e3 e4 e5; rfl
  rw [hP, semAtF_T (P0 base) P.T ds]
  exact hR base (by omega) len h8 h2 h3

end NanoMain
