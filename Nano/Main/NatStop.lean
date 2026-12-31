/- Nano/Main/NatStop: **the stop for a Nat of 2^64 or more, in the meaning of a program**.
* `prim_big`: the operations stop so exactly if the exact result is 2^64 or more; else they give it.
* `sem_no_big`: a program without `+` and `*` between Nats never stops so (`UsesNat`, computed from the text).
* `big_of_code`: where the program that Gen gets (with its frees) stops so, the program of the text does, too, if its lists may be long enough: `NoBig`.
How: `Clos P`: a property of a value that depends on the capacity κ (the length a list may have) and that every step of the evaluator keeps; three such properties are used. -/
import Nano.SelfHost.Bridge.TyFree
import Nano.Main.SemStable
namespace NanoMain
open ParSpec

/-! ## one operation -/
/-- **the stop comes exactly if the exact result is 2^64 or more**; `-` never stops -/
theorem prim_big (cx : Ctx) (a b : UInt64) :
    ((prim cx 11 [.w a, .w b] = .error .big) ↔ (2 ^ 64 ≤ a.toNat + b.toNat)) ∧ (prim cx 12 [.w a, .w b] ≠ .error .big) ∧
    ((prim cx 13 [.w a, .w b] = .error .big) ↔ (2 ^ 64 ≤ a.toNat * b.toNat)) := by
  refine ⟨?_, by simp [prim], ?_⟩ <;> (simp only [prim]; split <;> simp <;> omega)
/-- **and else it is Lean's**: `+`, `-`, `*` on Nats -/
theorem prim_lean (cx : Ctx) (a b c : UInt64) :
    ((prim cx 11 [.w a, .w b] = .ok [.w c]) → c.toNat = a.toNat + b.toNat) ∧ ((prim cx 12 [.w a, .w b] = .ok [.w c]) → c.toNat = a.toNat - b.toNat) ∧
    ((prim cx 13 [.w a, .w b] = .ok [.w c]) → c.toNat = a.toNat * b.toNat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [prim] at h; split at h
    · cases h; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by assumption)
    · cases h
  · simp only [prim] at h; cases h
    split
    · rename_i q; rw [UInt64.lt_iff_toNat_lt] at q; show 0 = _; omega
    · rename_i q; rw [UInt64.lt_iff_toNat_lt] at q; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
  · simp only [prim] at h; split at h
    · cases h; rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by assumption)
    · cases h

/-! ## the text's `+` and `*` between Nats -/
mutual
/-- no `+` or `*` between Nats in the node -/
def nb : Nd → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => nb a && nb b
  | .ite _ a b t e => nb a && nb b && nb t && nb e
  | .letE _ _ v b => nb v && nb b
  | .pair cs => nbL cs
  | .call _ as => nbL as
  | .prim p as => p != 11 && p != 13 && nbL as
  | .loop z s => nb z && nb s
  | .cont e => nb e
def nbL : List Nd → Bool
  | [] => true
  | c :: cs => nb c && nbL cs
end

/-! ## the evaluator keeps a property -/
/-- a property of values that depend on the capacity κ, kept by each step; `Q`: the stop for a big Nat has it -/
structure Clos (P : {α : Type} → (Nat → Except Stop α) → Prop) (Q : Prop) : Prop where
  ok : ∀ {α : Type} (a : α), P fun _ => .ok a
  stuck : ∀ {α : Type}, P (α := α) fun _ => .error .stuck
  bind : ∀ {α β : Type} {x : Nat → Except Stop α} {f : Nat → α → Except Stop β}, P x → (∀ a, P fun κ => f κ a) → P fun κ => x κ >>= f κ
  push : ∀ l v, P fun κ => push κ l v
  big : Q → P (α := List W) fun _ => .error .big

section
variable {P : {α : Type} → (Nat → Except Stop α) → Prop} {Q : Prop} (C : Clos P Q)
include C

theorem Clos.val {x : Nat → Out} (h : P x) : P fun κ => val (x κ) := by
  have e : (fun κ => NanoMain.val (x κ)) = fun κ => x κ >>= fun r => match r with | .inl v => (.ok v : Except Stop (List W)) | .inr _ => .error .stuck := by
    funext κ; cases x κ with
    | error e => rfl
    | ok r => cases r <;> rfl
  rw [e]
  refine C.bind h fun a => ?_
  cases a
  · exact C.ok _
  · exact C.stuck

/-- a context at every capacity: the input, and the meanings of the defs -/
def cxG (inp : List UInt8) (F : List (Nat → List W → Except Stop (List W))) (κ : Nat) : Ctx := ⟨inp, κ, F.map (· κ)⟩

theorem prim_P (inp : List UInt8) (F : List (Nat → List W → Except Stop (List W))) (p : Nat) (as : List W) (h : Q ∨ (p ≠ 11 ∧ p ≠ 13)) :
    P fun κ => prim (cxG inp F κ) p as := by
  unfold prim
  split
  case h_10 =>
    split
    · exact C.ok _
    · exact C.big (h.resolve_right fun q => q.1 rfl)
  case h_12 =>
    split
    · exact C.ok _
    · exact C.big (h.resolve_right fun q => q.2 rfl)
  all_goals first | exact C.ok _ | exact C.stuck | exact C.push _ _ | (simp only [cxG]; exact C.ok _)

theorem set_P (env : List W) (k : Nat) (v : List W) : P fun _ => setSlots env k v := by
  unfold setSlots; split
  · exact C.ok _
  · exact C.stuck

theorem loop_P {fz fs : Nat → List W → Out} (hz : ∀ env, P fun κ => fz κ env) (hs : ∀ env, P fun κ => fs κ env) :
    ∀ (n : Nat) (env : List W), P fun κ => loopRun (fz κ) (fs κ) n env
  | 0, env => by simp only [loopRun]; exact C.val (hz env)
  | n + 1, env => by
    simp only [loopRun]
    refine C.bind (set_P C _ _ _) fun e1 => C.bind (hs e1) fun r => ?_
    cases r with
    | inl v => exact C.ok _
    | inr st => exact C.bind (set_P C _ _ _) fun e2 => loop_P hz hs n e2

mutual
theorem ev_P {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} (hF : ∀ f ∈ F, ∀ xs, P fun κ => f κ xs) :
    ∀ (e : Nd), (Q ∨ nb e = true) → ∀ env, P fun κ => ev (cxG inp F κ) e env
  | .const v, _, env => by simp only [ev]; exact C.ok _
  | .loc s w, _, env => by
    simp only [ev]; split
    · exact C.ok _
    · exact C.stuck
  | .bin op a b, h, env => by
    simp only [nb, Bool.and_eq_true] at h
    simp only [ev]
    refine C.bind (C.val (ev_P hF a (h.imp_right (·.1)) env)) fun x => C.bind (C.val (ev_P hF b (h.imp_right (·.2)) env)) fun y => ?_
    split
    · refine C.bind ?_ fun z => C.ok _
      unfold binop; split
      · exact C.ok _
      · exact C.stuck
    · exact C.stuck
  | .ite c a b t e, h, env => by
    simp only [nb, Bool.and_eq_true] at h
    simp only [ev]
    refine C.bind (C.val (ev_P hF a (h.imp_right (·.1.1.1)) env)) fun x => C.bind (C.val (ev_P hF b (h.imp_right (·.1.1.2)) env)) fun y => ?_
    split
    · split
      · split
        · exact ev_P hF t (h.imp_right (·.1.2)) env
        · exact ev_P hF e (h.imp_right (·.2)) env
      · exact C.stuck
    · exact C.stuck
  | .letE s w v b, h, env => by
    simp only [nb, Bool.and_eq_true] at h
    simp only [ev]
    refine C.bind (C.val (ev_P hF v (h.imp_right (·.1)) env)) fun x => ?_
    split
    · exact C.bind (set_P C _ _ _) fun e2 => ev_P hF b (h.imp_right (·.2)) e2
    · exact C.stuck
  | .pair cs, h, env => by
    simp only [nb] at h
    simp only [ev]; exact C.bind (evL_P hF cs h env) fun _ => C.ok _
  | .call i as, h, env => by
    simp only [nb] at h
    simp only [ev]
    refine C.bind (evL_P hF as h env) fun xs => ?_
    simp only [cxG, List.getElem?_map]
    cases hf : F[i]? with
    | none => exact C.stuck
    | some f => exact C.bind (hF f (List.mem_of_getElem? hf) xs) fun _ => C.ok _
  | .prim p as, h, env => by
    simp only [nb, Bool.and_eq_true, bne_iff_ne] at h
    simp only [ev]
    exact C.bind (evL_P hF as (h.imp_right (·.2)) env) fun xs => C.bind (prim_P C inp F p xs (h.imp_right (·.1))) fun _ => C.ok _
  | .loop z s, h, env => by
    simp only [nb, Bool.and_eq_true] at h
    simp only [ev]
    split
    · exact C.bind (loop_P C (fz := fun κ e => ev (cxG inp F κ) z e) (fs := fun κ e => ev (cxG inp F κ) s e) (ev_P hF z (h.imp_right (·.1))) (ev_P hF s (h.imp_right (·.2))) _ _) fun _ => C.ok _
    · exact C.stuck
  | .cont e, h, env => by
    simp only [nb] at h
    simp only [ev]; exact C.bind (C.val (ev_P hF e h env)) fun _ => C.ok _
theorem evL_P {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} (hF : ∀ f ∈ F, ∀ xs, P fun κ => f κ xs) :
    ∀ (cs : List Nd), (Q ∨ nbL cs = true) → ∀ env, P fun κ => evL (cxG inp F κ) cs env
  | [], _, env => by simp only [evL]; exact C.ok _
  | c :: cs, h, env => by
    simp only [nbL, Bool.and_eq_true] at h
    simp only [evL]
    exact C.bind (C.val (ev_P hF c (h.imp_right (·.1)) env)) fun _ => C.bind (evL_P hF cs (h.imp_right (·.2)) env) fun _ => C.ok _
end

/-! ## defs -/
theorem defMean_P {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} (hF : ∀ f ∈ F, ∀ xs, P fun κ => f κ xs) {d : DefA}
    (h : Q ∨ nb d.body = true) (ps : List W) : P fun κ => defMean inp κ (F.map (· κ)) d ps := by
  unfold defMean
  split
  · refine C.bind (C.val (ev_P C (inp := inp) hF d.body h _)) fun v => ?_
    split
    · exact C.ok _
    · exact C.stuck
  · exact C.stuck

/-- the def itself at the calls that a loop makes, and `stuck` at the others -/
def selfG (inp : List UInt8) (F : List (Nat → List W → Except Stop (List W))) (d : DefA) : Nat → Nat → List W → Except Stop (List W)
  | 0, _, _ => .error .stuck
  | j + 1, κ, xs => if depthOf xs ≤ j then defMeanR inp κ (F.map (· κ)) d j xs else .error .stuck

omit C in
theorem defMeanR_self {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} {d : DefA} {z s : Nd} (hb : d.body = .loop z s)
    (hz : callsLt F.length z = true) (hs : selfOkS F.length s = true) {j : Nat} {ps : List W} (hj : depthOf ps ≤ j) (κ : Nat) :
    defMeanR inp κ (F.map (· κ)) d j ps = defMean inp κ (F.map (· κ) ++ [selfG inp F d j κ]) d ps := by
  have hl : (F.map (· κ)).length = F.length := List.length_map ..
  rw [defMeanR_eq]
  suffices hev : ∀ k : Nat, ev ⟨inp, κ, F.map (· κ) ++ [selfE inp κ (F.map (· κ)) d j]⟩ d.body (ps ++ List.replicate k (.w 0)) =
      ev ⟨inp, κ, F.map (· κ) ++ [selfG inp F d j κ]⟩ d.body (ps ++ List.replicate k (.w 0)) by simp only [defMean, hev]
  intro k
  rw [hb]; simp only [ev]
  split
  · rename_i n rest' henv
    rw [loopRun_self (hl ▸ hz) (hl ▸ hs) n.toNat ?_ n.toNat (Nat.le_refl _)]
    intro m hm rest
    rcases ps with _ | ⟨p, ps'⟩
    · rcases k with _ | k
      · cases henv
      · simp only [List.nil_append, List.replicate_succ, List.cons.injEq, W.w.injEq] at henv
        rw [← henv.1] at hm; simp at hm
    · simp only [List.cons_append, List.cons.injEq] at henv
      rw [henv.1] at hj
      have hj : n.toNat + 1 ≤ j := hj
      have hm64 : m < 2 ^ 64 := by have := n.toNat_lt; omega
      have hdep : depthOf (.w (UInt64.ofNat m) :: rest) = m + 1 := by simp only [depthOf, UInt64.toNat_ofNat_of_lt' hm64]
      obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
      simp only [selfE, selfG, hdep]
      rw [ite_eq_left (by omega)]
  · rfl

theorem defMeanR_P {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} (hF : ∀ f ∈ F, ∀ xs, P fun κ => f κ xs) {d : DefA}
    (h : Q ∨ nb d.body = true) {z s : Nd} (hb : d.body = .loop z s) (hz : callsLt F.length z = true) (hs : selfOkS F.length s = true) :
    ∀ (j : Nat) (ps : List W), depthOf ps ≤ j → P fun κ => defMeanR inp κ (F.map (· κ)) d j ps := by
  intro j
  induction j with
  | zero =>
    intro ps hj
    rw [show (fun κ => defMeanR inp κ (F.map (· κ)) d _ ps) = _ from funext fun κ => defMeanR_self hb hz hs hj κ]
    have := defMean_P C (inp := inp) (F := F ++ [selfG inp F d 0]) (fun f hf xs => by
      rcases List.mem_append.1 hf with hf | hf
      · exact hF f hf xs
      · obtain rfl := List.mem_singleton.1 hf; exact C.stuck) h ps
    simpa only [List.map_append, List.map_cons, List.map_nil] using this
  | succ j ih =>
    intro ps hj
    rw [show (fun κ => defMeanR inp κ (F.map (· κ)) d _ ps) = _ from funext fun κ => defMeanR_self hb hz hs hj κ]
    have := defMean_P C (inp := inp) (F := F ++ [selfG inp F d (j + 1)]) (fun f hf xs => by
      rcases List.mem_append.1 hf with hf | hf
      · exact hF f hf xs
      · obtain rfl := List.mem_singleton.1 hf
        simp only [selfG]
        split
        · rename_i q; exact ih xs q
        · exact C.stuck) h ps
    simpa only [List.map_append, List.map_cons, List.map_nil] using this

theorem defMeanX_P {inp : List UInt8} {F : List (Nat → List W → Except Stop (List W))} (hF : ∀ f ∈ F, ∀ xs, P fun κ => f κ xs) {d : DefA}
    (h : Q ∨ nb d.body = true) (hS : SelfOK F.length d = true) (ps : List W) : P fun κ => defMeanX inp κ (F.map (· κ)) d ps := by
  unfold SelfOK at hS
  split at hS
  · rename_i z s hb
    simp only [Bool.and_eq_true] at hS
    have e : depthD d ps = depthOf ps := by unfold depthD; rw [hb]
    unfold defMeanX; rw [e]
    exact defMeanR_P C hF h hb hS.1 hS.2 _ _ (Nat.le_refl _)
  · have e : (fun κ => defMeanX inp κ (F.map (· κ)) d ps) = fun κ => defMean inp κ (F.map (· κ)) d ps := by
      funext κ; rw [defMeanX_noself inp κ (F.map (· κ)) d (by rw [List.length_map]; exact hS)]
    rw [e]; exact defMean_P C hF h ps

theorem means_P {inp : List UInt8} : ∀ (p : List DefA) {F : List (Nat → List W → Except Stop (List W))}, (∀ f ∈ F, ∀ xs, P fun κ => f κ xs) →
    (∀ d ∈ p, Q ∨ nb d.body = true) → (∀ (i : Nat) d, p[i]? = some d → SelfOK (F.length + i) d = true) →
    ∃ F' : List (Nat → List W → Except Stop (List W)), (∀ f ∈ F', ∀ xs, P fun κ => f κ xs) ∧ ∀ κ, means inp κ (F.map (· κ)) p = F'.map (· κ)
  | [], F, hF, _, _ => ⟨F, hF, fun _ => rfl⟩
  | d :: r, F, hF, h, hS => by
    obtain ⟨F', h1, h2⟩ := means_P (inp := inp) r (F := F ++ [fun κ => defMeanX inp κ (F.map (· κ)) d]) (fun f hf xs => by
        rcases List.mem_append.1 hf with hf | hf
        · exact hF f hf xs
        · obtain rfl := List.mem_singleton.1 hf; exact defMeanX_P C hF (h d (by simp)) (hS 0 d rfl) xs)
      (fun d hd => h d (by simp [hd])) fun i d hd => by
        have := hS (i + 1) d hd
        rw [List.length_append, List.length_singleton, show F.length + 1 + i = F.length + (i + 1) by omega]; exact this
    refine ⟨F', h1, fun κ => ?_⟩
    rw [← h2 κ]; simp only [means, List.map_append, List.map_cons, List.map_nil]

/-- **the meaning of a program has the property** -/
theorem sem_P {p : List DefA} (h : ∀ d ∈ p, Q ∨ nb d.body = true) (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true) (inp : List UInt8) :
    P fun κ => Sem κ p inp := by
  obtain ⟨F, h1, h2⟩ := means_P C (inp := inp) p (F := []) (by simp) h (by simpa using hS)
  have h2 : ∀ κ, means inp κ [] p = F.map (· κ) := h2
  simp only [Sem, h2, List.getLast?_map]
  cases hl : F.getLast? with
  | none => exact C.stuck
  | some f =>
    have e : (fun κ => Except.bind (f κ []) fun r => match r with | [.b l] => (.ok (l.map UInt64.toUInt8) : Except Stop (List UInt8)) | _ => .error .stuck) =
        fun κ => match f κ [] with | .ok [.b l] => .ok (l.map UInt64.toUInt8) | .ok _ => .error .stuck | .error e => .error e := by
      funext κ
      cases f κ [] with
      | error e => rfl
      | ok r => rcases r with _ | ⟨_ | l, _ | _⟩ <;> rfl
    simp only [Option.map_some]
    have g := C.bind (f := fun _ r => match r with | [.b l] => (.ok (l.map UInt64.toUInt8) : Except Stop (List UInt8)) | _ => .error .stuck) (h1 f (List.mem_of_getLast? hl) []) fun r => by
      split
      · exact C.ok _
      · exact C.stuck
    exact (e ▸ g : P fun κ => match f κ [] with | .ok [.b l] => .ok (l.map UInt64.toUInt8) | .ok _ => .error .stuck | .error e => .error e)
end

/-! ## the two properties -/
/-- **without `+` and `*` between Nats there is no such stop** -/
theorem sem_no_big {p : List DefA} (h : ∀ d ∈ p, nb d.body = true) (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true) (κ : Nat) (inp : List UInt8) :
    Sem κ p inp ≠ .error .big :=
  sem_P (P := fun x => ∀ κ, x κ ≠ .error .big) (Q := False) {
    ok := fun a κ h => by cases h
    stuck := fun κ h => by cases h
    bind := fun {α β x f} h1 h2 κ h => by
      simp only at h
      cases hx : x κ with
      | error e => rw [hx] at h; cases h; exact h1 κ hx
      | ok a => rw [hx] at h; exact h2 a κ h
    push := fun l v κ h => by simp only [push] at h; split at h <;> cases h
    big := False.elim } (fun d hd => .inr (h d hd)) hS inp κ

/-- the result settles: from some capacity on no list is full, and a result that is no full list stays as it is with more capacity -/
def Settles {α : Type} (x : Nat → Except Stop α) : Prop := (∃ K, x K ≠ .error .cap) ∧ ∀ κ κ', κ ≤ κ' → x κ ≠ .error .cap → x κ' = x κ
theorem Settles.const {α : Type} (a : Except Stop α) (h : a ≠ .error .cap) : Settles fun _ => a := ⟨⟨0, h⟩, fun _ _ _ _ => rfl⟩

theorem sem_settles {p : List DefA} (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true) (inp : List UInt8) : Settles fun κ => Sem κ p inp :=
  sem_P (P := Settles) (Q := True) {
    ok := fun a => .const _ (by simp)
    stuck := .const _ (by simp)
    bind := fun {α β x f} h1 h2 => by
      obtain ⟨⟨K, hK⟩, h1⟩ := h1
      refine ⟨?_, fun κ κ' hk hc => ?_⟩
      · cases hx : x K with
        | error e => exact ⟨K, by simp only [hx]; intro h; cases h; exact hK hx⟩
        | ok a =>
          obtain ⟨⟨K2, h3⟩, h4⟩ := h2 a
          have e1 := h1 K (max K K2) (Nat.le_max_left ..) hK
          have e2 := h4 K2 (max K K2) (Nat.le_max_right ..) h3
          refine ⟨max K K2, ?_⟩
          simp only [e1, hx]
          show f _ a ≠ _
          exact fun h => h3 (e2.symm.trans h)
      · simp only at hc ⊢
        have hn : x κ ≠ .error .cap := fun e => hc (by rw [e]; rfl)
        rw [h1 κ κ' hk hn]
        cases hx : x κ with
        | error e => rfl
        | ok a => rw [hx] at hc; exact (h2 a).2 κ κ' hk hc
    push := fun l v => by
      refine ⟨⟨l.length + 1, by simp only [push]; rw [ite_eq_left (by omega)]; simp⟩, fun κ κ' hk hc => ?_⟩
      simp only [push] at hc ⊢
      split at hc
      · rename_i q; rw [ite_eq_left q, ite_eq_left (by omega)]
      · exact absurd rfl hc
    big := fun _ => .const _ (by simp) } (fun _ _ => .inl trivial) hS inp

/-- **the program reaches a Nat of 2^64 or more on this input**, if its lists may be long enough (a full list could only hide this stop) -/
def BigNat (p : List DefA) (inp : List UInt8) : Prop := ∃ κ, Sem κ p inp = .error .big

/-- then it has no value, at any capacity -/
theorem BigNat.not_ok {p : List DefA} {inp : List UInt8} (h : BigNat p inp) (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true) (κ : Nat) (out : List UInt8) :
    Sem κ p inp ≠ .ok out := by
  obtain ⟨κ', h⟩ := h; intro ho
  have e1 := (sem_settles hS inp).2 κ (max κ κ') (Nat.le_max_left ..) (by simp only [ho]; simp)
  have e2 := (sem_settles hS inp).2 κ' (max κ κ') (Nat.le_max_right ..) (by simp only [h]; simp)
  simp only [ho, h] at e1 e2; rw [e1] at e2; cases e2

/-- two programs that give the same values stop for a big Nat together: a full list only hides which stop comes first, and with more capacity none is full -/
theorem big_same {p p' : List DefA} {inp : List UInt8} (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true)
    (hS' : ∀ (i : Nat) d, p'[i]? = some d → SelfOK i d = true) (ns : ∀ κ, Sem κ p inp ≠ .error .stuck)
    (sem : ∀ κ out, Sem κ p' inp = .ok out ↔ Sem κ p inp = .ok out) {κ : Nat} (hb : Sem κ p' inp = .error .big) : BigNat p inp := by
  obtain ⟨⟨K, hK⟩, h1⟩ := sem_settles hS inp
  have e := h1 K (max K κ) (Nat.le_max_left ..) hK
  have e' := (sem_settles hS' inp).2 κ (max K κ) (Nat.le_max_right ..) (by simp only [hb]; simp)
  simp only at hK e e'
  refine ⟨max K κ, ?_⟩
  rcases hx : Sem (max K κ) p inp with s | out
  · cases s with
    | cap => rw [hx] at e; exact absurd e.symm hK
    | stuck => exact absurd hx (ns _)
    | big => rfl
  · rw [(sem _ out).2 hx, hb] at e'; cases e'

/-! ## `free` for 0 keeps the calls -/
mutual
theorem callsLt_un {k : Nat} : ∀ e, callsLt k e = true → callsLt k (unF e) = true
  | .const _, _ => rfl
  | .loc _ _, _ => rfl
  | .bin _ a b, h => by simp only [callsLt, unF, Bool.and_eq_true] at h ⊢; exact ⟨callsLt_un a h.1, callsLt_un b h.2⟩
  | .ite _ a b t e, h => by
    simp only [callsLt, unF, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨callsLt_un a h.1.1.1, callsLt_un b h.1.1.2⟩, callsLt_un t h.1.2⟩, callsLt_un e h.2⟩
  | .letE _ _ v b, h => by
    simp only [callsLt, unF, Bool.and_eq_true] at h ⊢
    refine ⟨?_, callsLt_un b h.2⟩
    split
    · rfl
    · exact callsLt_un v h.1
  | .pair cs, h => by simp only [callsLt, unF] at h ⊢; exact callsLtL_un cs h
  | .call _ as, h => by simp only [callsLt, unF, Bool.and_eq_true] at h ⊢; exact ⟨h.1, callsLtL_un as h.2⟩
  | .prim _ as, h => by simp only [callsLt, unF] at h ⊢; exact callsLtL_un as h
  | .loop z s, h => by simp only [callsLt, unF, Bool.and_eq_true] at h ⊢; exact ⟨callsLt_un z h.1, callsLt_un s h.2⟩
  | .cont e, h => by simp only [callsLt, unF] at h ⊢; exact callsLt_un e h
theorem callsLtL_un {k : Nat} : ∀ cs, callsLtL k cs = true → callsLtL k (unFL cs) = true
  | [], _ => rfl
  | c :: cs, h => by simp only [callsLtL, unFL, Bool.and_eq_true] at h ⊢; exact ⟨callsLt_un c h.1, callsLtL_un cs h.2⟩
end
mutual
theorem selfOkS_un {k : Nat} : ∀ e, selfOkS k e = true → selfOkS k (unF e) = true
  | .const _, _ => rfl
  | .loc _ _, _ => rfl
  | .bin _ a b, h => by simp only [selfOkS, unF, Bool.and_eq_true] at h ⊢; exact ⟨selfOkS_un a h.1, selfOkS_un b h.2⟩
  | .ite _ a b t e, h => by
    simp only [selfOkS, unF, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨selfOkS_un a h.1.1.1, selfOkS_un b h.1.1.2⟩, selfOkS_un t h.1.2⟩, selfOkS_un e h.2⟩
  | .letE _ _ v b, h => by
    simp only [selfOkS, unF, Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1, ?_⟩, selfOkS_un b h.2⟩
    split
    · rfl
    · exact selfOkS_un v h.1.2
  | .pair cs, h => by simp only [selfOkS, unF] at h ⊢; exact selfOkSL_un cs h
  | .call i as, h => by
    rw [selfOkS_call] at h
    simp only [unF]
    rw [selfOkS_call]
    split at h
    · rename_i hi
      have hasL : selfOkSL k as = true := by obtain ⟨rest, e, hr⟩ := selfArgs h; rw [e]; simp [selfOkSL, selfOkS, hr]
      have hu := selfOkSL_un as hasL
      obtain ⟨rest, rfl, -⟩ := selfArgs h
      rw [ite_eq_left hi]
      simp only [unFL, unF, selfOkSL, selfOkS, Bool.true_and] at hu ⊢; exact hu
    · rename_i hi
      rw [ite_eq_right hi]
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, selfOkSL_un as h.2⟩
  | .prim _ as, h => by simp only [selfOkS, unF] at h ⊢; exact selfOkSL_un as h
  | .loop _ _, h => by simp only [selfOkS] at h; cases h
  | .cont e, h => by simp only [selfOkS, unF] at h ⊢; exact selfOkS_un e h
theorem selfOkSL_un {k : Nat} : ∀ cs, selfOkSL k cs = true → selfOkSL k (unFL cs) = true
  | [], _ => rfl
  | c :: cs, h => by simp only [selfOkSL, unFL, Bool.and_eq_true] at h ⊢; exact ⟨selfOkS_un c h.1, selfOkSL_un cs h.2⟩
end
theorem SelfOK_un {k : Nat} {d : DefA} (h : SelfOK k d = true) : SelfOK k (unD d) = true := by
  unfold SelfOK at h ⊢
  unfold unD
  cases hb : d.body <;> simp only [hb] at h ⊢ <;>
    first | (simp only [unF, Bool.and_eq_true] at h ⊢; exact ⟨callsLt_un _ h.1, selfOkS_un _ h.2⟩) | exact callsLt_un _ h

/-- **the program with frees and the program of the text stop together for a big Nat**, whatever the frees change in the order of the steps -/
theorem big_code {p p' : List DefA} {sigs : List Sig} {G : Nat → Prop} (ht : TyGProg p' sigs G) (hS' : ∀ (i : Nat) d, p'[i]? = some d → SelfOK i d = true)
    (hS : ∀ (i : Nat) d, p[i]? = some d → SelfOK i d = true) {inp : List UInt8} (ns : ∀ κ, Sem κ p inp ≠ .error .stuck)
    (sem : ∀ κ out, SemF κ p' inp = .ok out ↔ Sem κ p inp = .ok out) {κ : Nat} (hb : SemF κ p' inp = .error .big) : BigNat p inp := by
  refine big_same (p' := p'.map unD) hS (fun i d hd => ?_) ns (fun κ out => by rw [← SemF_un ht]; exact sem κ out) (κ := κ) (by rw [← SemF_un ht]; exact hb)
  rw [List.getElem?_map] at hd
  obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 hd
  exact SelfOK_un (hS' i d0 h0)
end NanoMain
