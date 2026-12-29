/- Nano/SelfHost/Bridge/EraseSem: **the eraser's theorem**: a program with inserted names and frees means what the program without them means.
`SemF` is the meaning of a program that may use prim 10 = `free` (it gives 0); it differs from `Sem` (SemCore, unchanged) only there.  `Er new old`: new without its
names and frees is old, where an inserted name stands for a value that the old node computes in any case (`Dem`).  `sem_same`: then both give the same, or both stop. -/
import Nano.Run.NdSem
import Nano.Main.SemCore
namespace NanoMain
open ParSpec Templates

/-- two environments of one length agree on the slots of `P` -/
def Agr (P : Nat → Prop) (e1 e2 : List W) : Prop := e1.length = e2.length ∧ ∀ k, P k → e1[k]? = e2[k]?

theorem Agr.mono {P Q : Nat → Prop} {e1 e2 : List W} (h : Agr P e1 e2) (hq : ∀ k, Q k → P k) : Agr Q e1 e2 := ⟨h.1, fun k hk => h.2 k (hq k hk)⟩

theorem setSlots_get {env env' : List W} {s : Nat} {x : List W} (h : setSlots env s x = .ok env') :
    env'.length = env.length ∧ (∀ k, ¬ (s ≤ k ∧ k < s + x.length) → env'[k]? = env[k]?) ∧ ∀ j, j < x.length → env'[s + j]? = x[j]? := by
  unfold setSlots at h; split at h
  · rename_i hl; cases h
    have ht : (env.take s).length = s := by simp; omega
    refine ⟨by simp; omega, fun k hk => ?_, fun j hj => ?_⟩
    · by_cases h1 : k < s
      · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, ht, List.getElem?_drop]
        rw [show s + x.length + (k - (s + x.length)) = k by omega]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), ht, List.getElem?_append_left (by omega)]; congr 1; omega
  · cases h

theorem setSlots_fits {env : List W} {s : Nat} {x : List W} (h : s + x.length ≤ env.length) : ∃ e, setSlots env s x = .ok e :=
  ⟨_, by unfold setSlots; rw [ite_eq_left h]⟩

/-- writing the same values keeps the agreement, on the slots written too -/
theorem setSlots_agr {P : Nat → Prop} {e1 e2 : List W} {s : Nat} {x : List W} (h : Agr (fun k => P k ∧ ¬ (s ≤ k ∧ k < s + x.length)) e1 e2) :
    (setSlots e1 s x = .error .stuck ∧ setSlots e2 s x = .error .stuck) ∨ ∃ f1 f2, setSlots e1 s x = .ok f1 ∧ setSlots e2 s x = .ok f2 ∧ Agr P f1 f2 := by
  by_cases hl : s + x.length ≤ e1.length
  · have hl2 : s + x.length ≤ e2.length := h.1 ▸ hl
    refine .inr ⟨_, _, by unfold setSlots; rw [ite_eq_left hl], by unfold setSlots; rw [ite_eq_left hl2], ?_⟩
    have g1 := setSlots_get (env := e1) (s := s) (x := x) (by unfold setSlots; rw [ite_eq_left hl])
    have g2 := setSlots_get (env := e2) (s := s) (x := x) (by unfold setSlots; rw [ite_eq_left hl2])
    refine ⟨by rw [g1.1, g2.1, h.1], fun k hk => ?_⟩
    by_cases hc : s ≤ k ∧ k < s + x.length
    · have a := g1.2.2 (k - s) (by omega); have b := g2.2.2 (k - s) (by omega)
      rw [show s + (k - s) = k by omega] at a b; rw [a, b]
    · rw [g1.2.1 k hc, g2.2.1 k hc]; exact h.2 k ⟨hk, hc⟩
  · exact .inl ⟨by unfold setSlots; rw [ite_eq_right hl], by unfold setSlots; rw [ite_eq_right (h.1 ▸ hl)]⟩

theorem slice_agr {e1 e2 : List W} {s w : Nat} (h : Agr (fun k => s ≤ k ∧ k < s + w) e1 e2) : (e1.drop s).take w = (e2.drop s).take w := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 (s + j) (by omega)
  · rfl

mutual
/-- **the value of a node depends only on the slots that it reads** -/
theorem ev_agree (cx : Ctx) : ∀ (e : Nd) {e1 e2 : List W}, Agr (rd e) e1 e2 → ev cx e e1 = ev cx e e2
  | .const _, _, _, _ => by simp only [ev]
  | .loc s w, e1, e2, h => by simp only [ev, h.1, slice_agr h]
  | .bin _ a b, _, _, h => by simp only [ev, ev_agree cx a (h.mono fun _ => .inl), ev_agree cx b (h.mono fun _ => .inr)]
  | .ite _ a b t e, _, _, h => by
    simp only [ev, ev_agree cx a (h.mono fun _ x => .inl (.inl x)), ev_agree cx b (h.mono fun _ x => .inl (.inr x)),
      ev_agree cx t (h.mono fun _ x => .inr (.inl x)), ev_agree cx e (h.mono fun _ x => .inr (.inr x))]
  | .letE s w v b, e1, e2, h => by
    simp only [ev, ev_agree cx v (h.mono fun _ => .inl)]
    cases hx : val (ev cx v e2) with
    | error _ => rfl
    | ok x =>
      simp only [bind, Except.bind]
      split
      · rename_i hw
        rcases setSlots_agr (P := rd b) (x := x) (s := s) (h.mono fun k hk => .inr ⟨hk.1, hw ▸ hk.2⟩) with ⟨a1, a2⟩ | ⟨f1, f2, a1, a2, a3⟩
        · rw [a1, a2]
        · rw [a1, a2]; exact ev_agree cx b a3
      · rfl
  | .pair cs, _, _, h => by simp only [ev, evL_agree cx cs h]
  | .call _ as, _, _, h => by simp only [ev, evL_agree cx as h]
  | .prim _ as, _, _, h => by simp only [ev, evL_agree cx as h]
  | .loop z s, e1, e2, h => by
    have h0 : e1[0]? = e2[0]? := h.2 0 (.inr (.inr rfl))
    have key : ∀ (n : Nat) {f1 f2 : List W}, Agr (fun k => rd z k ∨ rd s k) f1 f2 →
        loopRun (fun e => ev cx z e) (fun e => ev cx s e) n f1 = loopRun (fun e => ev cx z e) (fun e => ev cx s e) n f2 := by
      intro n
      induction n with
      | zero => intro f1 f2 hf; simp only [loopRun, ev_agree cx z (hf.mono fun _ => .inl)]
      | succ n ih =>
        intro f1 f2 hf
        simp only [loopRun]
        rcases setSlots_agr (P := fun k => rd z k ∨ rd s k) (x := [.w (UInt64.ofNat n)]) (s := 0) (hf.mono fun k hk => hk.1) with ⟨a1, a2⟩ | ⟨g1, g2, a1, a2, a3⟩
        · rw [a1, a2]
        · rw [a1, a2]; simp only [bind, Except.bind, ev_agree cx s (a3.mono fun _ => .inr)]
          split
          · rfl
          · split
            · rfl
            · rename_i st _
              rcases setSlots_agr (P := fun k => rd z k ∨ rd s k) (x := st) (s := 1) (a3.mono fun k hk => hk.1) with ⟨b1, b2⟩ | ⟨g1, g2, b1, b2, b3⟩
              · rw [b1, b2]
              · rw [b1, b2]; exact ih b3
    simp only [ev]
    cases e1 with
    | nil => cases e2 with
      | nil => rfl
      | cons => have := h.1; simp at this
    | cons x l => cases e2 with
      | nil => have := h.1; simp at this
      | cons y l' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
        cases x with
        | b _ => rfl
        | w n => simp only [key n.toNat (h.mono fun _ hk => hk.elim .inl fun hk => .inr (.inl hk))]
  | .cont e, _, _, h => by simp only [ev, ev_agree cx e h]
theorem evL_agree (cx : Ctx) : ∀ (l : List Nd) {e1 e2 : List W}, Agr (rdL l) e1 e2 → evL cx l e1 = evL cx l e2
  | [], _, _, _ => by simp only [evL]
  | n :: r, _, _, h => by simp only [evL, ev_agree cx n (h.mono fun _ => .inl), evL_agree cx r (h.mono fun _ => .inr)]
end

/-! ## a value that is computed in any case -/
/-- `v` is computed whenever `o` is, with the slots that `v` reads as they were -/
inductive Dem (v : Nd) : Nd → Prop
  | self : Dem v v
  | binL {op a b} : Dem v a → Dem v (.bin op a b)
  | binR {op a b} : Dem v b → Dem v (.bin op a b)
  | iteL {c a b t e} : Dem v a → Dem v (.ite c a b t e)
  | iteR {c a b t e} : Dem v b → Dem v (.ite c a b t e)
  | letV {s w x b} : Dem v x → Dem v (.letE s w x b)
  | letB {s w x b} : Dem v b → (∀ k, rd v k → ¬ (s ≤ k ∧ k < s + w)) → Dem v (.letE s w x b)
  | pair {cs c} : c ∈ cs → Dem v c → Dem v (.pair cs)
  | call {i as c} : c ∈ as → Dem v c → Dem v (.call i as)
  | prim {p as c} : c ∈ as → Dem v c → Dem v (.prim p as)
  | cont {e} : Dem v e → Dem v (.cont e)

def Err {α : Type} (x : Except Stop α) : Prop := ∃ e, x = .error e

theorem err_bind {α β : Type} {x : Except Stop α} {f : α → Except Stop β} (h : Err x) : Err (x >>= f) := by obtain ⟨e, rfl⟩ := h; exact ⟨e, rfl⟩
theorem err_bind2 {α β : Type} {x : Except Stop α} {f : α → Except Stop β} (h : ∀ a, x = .ok a → Err (f a)) : Err (x >>= f) := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact h a rfl
theorem err_val {r : Out} (h : Err r) : Err (val r) := by obtain ⟨e, rfl⟩ := h; exact ⟨e, rfl⟩

theorem evL_err {cx : Ctx} {env : List W} {c : Nd} (hc : Err (ev cx c env)) : ∀ {cs : List Nd}, c ∈ cs → Err (evL cx cs env)
  | [], h => by cases h
  | n :: r, h => by
    simp only [evL]
    rcases List.mem_cons.1 h with rfl | h
    · exact err_bind (err_val hc)
    · exact err_bind2 fun _ _ => err_bind (evL_err hc h)

/-- if `v` cannot be computed, `o` cannot -/
theorem dem_err {cx : Ctx} {v o : Nd} (h : Dem v o) : ∀ {env : List W}, Err (ev cx v env) → Err (ev cx o env) := by
  induction h with
  | self => exact fun h => h
  | binL _ ih => intro env h; simp only [ev]; exact err_bind (err_val (ih h))
  | binR _ ih => intro env h; simp only [ev]; exact err_bind2 fun _ _ => err_bind (err_val (ih h))
  | iteL _ ih => intro env h; simp only [ev]; exact err_bind (err_val (ih h))
  | iteR _ ih => intro env h; simp only [ev]; exact err_bind2 fun _ _ => err_bind (err_val (ih h))
  | letV _ ih => intro env h; simp only [ev]; exact err_bind (err_val (ih h))
  | letB _ hr ih =>
    intro env h; simp only [ev]
    refine err_bind2 fun x _ => ?_
    split
    · rename_i hw
      refine err_bind2 fun env2 h2 => ih ?_
      have g := setSlots_get h2
      rw [ev_agree cx v (e2 := env) ⟨g.1, fun k hk => g.2.1 k (hw ▸ hr k hk)⟩]; exact h
    · exact ⟨_, rfl⟩
  | pair hc _ ih => intro env h; simp only [ev]; exact err_bind (evL_err (ih h) hc)
  | call hc _ ih => intro env h; simp only [ev]; exact err_bind (evL_err (ih h) hc)
  | prim hc _ ih => intro env h; simp only [ev]; exact err_bind (evL_err (ih h) hc)
  | cont _ ih => intro env h; simp only [ev]; exact err_bind (err_val (ih h))

/-! ## the meaning of a program with frees -/
/-- the prims, and 10 = `free`, which gives 0 (that its operand is a live list of its own is the ownership check's business) -/
def primF (cx : Ctx) (p : Nat) (as : List W) : Except Stop (List W) :=
  if p = 10 then (match as with | [_] => .ok [.w 0] | _ => .error .stuck) else prim cx p as

mutual
/-- `ev` with `primF` for `prim` -/
def evF (cx : Ctx) : Nd → List W → Out
  | .const v, _ => .ok (.inl [.w v])
  | .loc s w, env => if s + w ≤ env.length then .ok (.inl ((env.drop s).take w)) else .error .stuck
  | .bin op a b, env => do
    match ← val (evF cx a env), ← val (evF cx b env) with
    | [.w x], [.w y] => return .inl [.w (← binop op x y)]
    | _, _ => .error .stuck
  | .ite c a b t e, env => do
    match ← val (evF cx a env), ← val (evF cx b env) with
    | [.w x], [.w y] =>
      if CmpTab.CmpOk c then (if CmpTab.sem c x y then evF cx t env else evF cx e env) else .error .stuck
    | _, _ => .error .stuck
  | .letE s w v b, env => do
    let x ← val (evF cx v env)
    if x.length = w then evF cx b (← setSlots env s x) else .error .stuck
  | .pair cs, env => return .inl (← evFL cx cs env)
  | .call i as, env => do
    let xs ← evFL cx as env
    match cx.defs[i]? with
    | some f => return .inl (← f xs)
    | none => .error .stuck
  | .prim p as, env => do return .inl (← primF cx p (← evFL cx as env))
  | .loop z s, env =>
    match env with
    | .w n :: _ => return .inl (← loopRun (fun e => evF cx z e) (fun e => evF cx s e) n.toNat env)
    | _ => .error .stuck
  | .cont e, env => do return .inr (← val (evF cx e env))
def evFL (cx : Ctx) : List Nd → List W → Except Stop (List W)
  | [], _ => .ok []
  | n :: r, env => do return (← val (evF cx n env)) ++ (← evFL cx r env)
end

/-! ## the relation: `new` without its names and frees is `old` -/
/-- a named value: its slots from `r` on, their number, the old node that it stands for -/
abbrev Nm := Nat × Nat × Nd

/-- the old node gives `w` words, and no CONTINUE -/
def Gives (cx : Ctx) (o : Nd) (w : Nat) : Prop := ∀ env r, ev cx o env = .ok r → ∃ v, r = .inl v ∧ v.length = w

mutual
/-- slots below `b` are the old def's, those from `b` to `n` are new; `G o w`: `o` gives `w` words (`Gives`) -/
inductive Er (G : Nd → Nat → Prop) (b n : Nat) : List Nm → Nd → Nd → Prop
  | const {σ v} : Er G b n σ (.const v) (.const v)
  | loc {σ s w} : s + w ≤ b → Er G b n σ (.loc s w) (.loc s w)
  | use {σ r w o} : (r, w, o) ∈ σ → Er G b n σ (.loc r w) o
  | name {σ r w v bd v0 o} : b ≤ r → r + w ≤ n → (∀ x ∈ σ, x.1 + x.2.1 ≤ r ∨ r + w ≤ x.1) → Er G b n σ v v0 → G v0 w → Dem v0 o →
      Er G b n ((r, w, v0) :: σ) bd o → Er G b n σ (.letE r w v bd) o
  | free {σ z q bd o} : b ≤ z → z + 1 ≤ n → q + 1 ≤ n → (∀ x ∈ σ, x.1 + x.2.1 ≤ z ∨ z + 1 ≤ x.1) → Er G b n σ bd o →
      Er G b n σ (.letE z 1 (.prim 10 [.loc q 1]) bd) o
  | one {σ v o w} : Er G b n σ v o → G o w → Er G b n σ (.pair [v]) o
  | bin {σ op x y x' y'} : Er G b n σ x x' → Er G b n σ y y' → Er G b n σ (.bin op x y) (.bin op x' y')
  | ite {σ c x y t e x' y' t' e'} : Er G b n σ x x' → Er G b n σ y y' → Er G b n σ t t' → Er G b n σ e e' →
      Er G b n σ (.ite c x y t e) (.ite c x' y' t' e')
  | letE {σ s w v bd v' bd'} : s + w ≤ b → (∀ x ∈ σ, ∀ k, rd x.2.2 k → ¬ (s ≤ k ∧ k < s + w)) → Er G b n σ v v' → Er G b n σ bd bd' →
      Er G b n σ (.letE s w v bd) (.letE s w v' bd')
  | pair {σ cs cs'} : ErL G b n σ cs cs' → Er G b n σ (.pair cs) (.pair cs')
  | call {σ i as as'} : ErL G b n σ as as' → Er G b n σ (.call i as) (.call i as')
  | prim {σ p as as'} : p ≠ 10 → ErL G b n σ as as' → Er G b n σ (.prim p as) (.prim p as')
  | cont {σ e e'} : Er G b n σ e e' → Er G b n σ (.cont e) (.cont e')
inductive ErL (G : Nd → Nat → Prop) (b n : Nat) : List Nm → List Nd → List Nd → Prop
  | nil {σ} : ErL G b n σ [] []
  | cons {σ x x' l l'} : Er G b n σ x x' → ErL G b n σ l l' → ErL G b n σ (x :: l) (x' :: l')
end

/-- the new environment has the old slots, and in the new ones the values of what they stand for -/
structure Env2 (cx : Ctx) (b n : Nat) (σ : List Nm) (env env' : List W) : Prop where
  l1 : env.length = b
  l2 : env'.length = n
  le : b ≤ n
  old : ∀ q, q < b → env'[q]? = env[q]?
  new : ∀ x ∈ σ, (b ≤ x.1 ∧ x.1 + x.2.1 ≤ n) ∧ ∃ v, ev cx x.2.2 env = .ok (.inl v) ∧ v.length = x.2.1 ∧ ∀ j, j < x.2.1 → env'[x.1 + j]? = v[j]?

/-- the same result, or both stop -/
def SameE {α : Type} (x y : Except Stop α) : Prop := x = y ∨ (Err x ∧ Err y)

theorem same_bind {α β : Type} {x y : Except Stop α} {f g : α → Except Stop β} (h : SameE x y) (hf : ∀ a, y = .ok a → SameE (f a) (g a)) :
    SameE (x >>= f) (y >>= g) := by
  rcases h with rfl | ⟨h1, h2⟩
  · cases x with
    | error e => exact .inl rfl
    | ok a => exact hf a rfl
  · exact .inr ⟨err_bind h1, err_bind h2⟩
theorem same_val {x y : Out} (h : SameE x y) : SameE (val x) (val y) := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · exact .inr ⟨err_val h1, err_val h2⟩
theorem same_refl {α : Type} (x : Except Stop α) : SameE x x := .inl rfl

theorem slice_of {env' v : List W} {r w : Nat} (hv : v.length = w) (hl : r + w ≤ env'.length) (h : ∀ j, j < w → env'[r + j]? = v[j]?) :
    (env'.drop r).take w = v := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj; exact h j hj
  · rw [List.getElem?_eq_none (by omega)]

/-- the defs' meanings agree in the two contexts, and `G` holds only of nodes that give so many words -/
structure CtxS (G : Nd → Nat → Prop) (cx' cx : Ctx) : Prop where
  prim : ∀ p as, NanoMain.prim cx' p as = NanoMain.prim cx p as
  defs : ∀ i : Nat, (cx'.defs[i]? = none ∧ cx.defs[i]? = none) ∨ ∃ (f' f : List W → Except Stop (List W)), cx'.defs[i]? = some f' ∧ cx.defs[i]? = some f ∧ ∀ xs, SameE (f' xs) (f xs)
  gives : ∀ o w, G o w → Gives cx o w

mutual
/-- **the eraser's theorem**: with `free` as a prim that gives 0, `new` gives what `old` gives, and stops when `old` stops -/
theorem er_same {cx' cx : Ctx} {G : Nd → Nat → Prop} {b n : Nat} (hf : CtxS G cx' cx) : ∀ {σ : List Nm} {e o : Nd}, Er G b n σ e o →
    ∀ {env env' : List W}, Env2 cx b n σ env env' → SameE (evF cx' e env') (ev cx o env)
  | _, _, _, .const, _, _, _ => .inl (by simp only [evF, ev])
  | _, _, _, .loc (s := s) (w := w) h, env, env', H => .inl (by
      have := H.l1; have := H.l2; have := H.le
      simp only [evF, ev, show s + w ≤ env'.length by omega, show s + w ≤ env.length by omega, ite_true]
      congr 2; apply List.ext_getElem?; intro j
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · exact H.old _ (by omega)
      · rfl)
  | _, _, _, .use h, env, env', H => .inl (by
      obtain ⟨h1, v, h2, h3, h4⟩ := H.new _ h
      have hl := H.l2; have h5 := h1.2; simp only at h2 h3 h4 h5
      simp only [evF, ev]
      rw [ite_eq_left (by omega), slice_of h3 (by omega) h4]; exact h2.symm)
  | _, _, _, .name (r := r) (w := w) (v0 := v0) hb hn hs hv hg hd hbd, env, env', H => by
      have hV := er_same hf hv H
      simp only [evF, ev]
      cases hx : ev cx v0 env with
      | error e =>
        refine .inr ⟨err_bind ?_, dem_err hd ⟨e, hx⟩⟩
        rcases hV with hV | hV
        · rw [hV, hx]; exact ⟨e, rfl⟩
        · exact err_val hV.1
      | ok y =>
        obtain ⟨x, rfl, hw⟩ := hf.gives _ _ hg env y hx
        rcases hV with hV | ⟨-, e, he⟩
        · rw [hV, hx]
          simp only [val, bind, Except.bind, hw, ite_true]
          have hl : r + x.length ≤ env'.length := by rw [H.l2]; omega
          obtain ⟨e2, hs'⟩ := setSlots_fits hl
          have g := setSlots_get hs'
          rw [hs']
          refine er_same hf hbd ⟨H.l1, by rw [g.1]; exact H.l2, H.le, fun q hq => ?_, fun y hy => ?_⟩
          · rw [g.2.1 q (by omega)]; exact H.old q hq
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨⟨hb, hn⟩, x, hx, hw, fun j hj => g.2.2 j (by simp only at hj; omega)⟩
            · obtain ⟨a1, v, a2, a3, a4⟩ := H.new y hy
              refine ⟨a1, v, a2, a3, fun j hj => ?_⟩
              have := hs y hy
              rw [g.2.1 _ (by omega)]; exact a4 j hj
        · rw [hx] at he; cases he
  | _, _, _, .free (z := z) (q := q) (bd := bd) hb hz hq hs hbd, env, env', H => by
      have hl := H.l2
      obtain ⟨y, hy⟩ : ∃ y, (env'.drop q).take 1 = [y] := by
        have : ((env'.drop q).take 1).length = 1 := by simp; omega
        match h : (env'.drop q).take 1, this with
        | [y], _ => exact ⟨y, rfl⟩
      have h1 : z + [W.w 0].length ≤ env'.length := by simp; omega
      obtain ⟨e2, hs'⟩ := setSlots_fits h1
      have g := setSlots_get hs'
      have hd : evF cx' (.letE z 1 (.prim 10 [.loc q 1]) bd) env' = evF cx' bd e2 := by
        simp only [evF, evFL, show q + 1 ≤ env'.length by omega, ite_true, val, bind, Except.bind, pure, Except.pure, hy, List.append_nil, primF, List.length_singleton, hs']
      rw [hd]
      refine er_same hf hbd ⟨H.l1, by rw [g.1]; exact hl, H.le, fun q hq => ?_, fun y hy => ?_⟩
      · rw [g.2.1 q (by simp only [List.length_singleton]; omega)]; exact H.old q hq
      · obtain ⟨a1, v, a2, a3, a4⟩ := H.new y hy
        refine ⟨a1, v, a2, a3, fun j hj => ?_⟩
        have := hs y hy
        rw [g.2.1 _ (by simp only [List.length_singleton]; omega)]; exact a4 j hj
  | _, _, o, .one h hg, env, env', H => by
      have hV := er_same hf h H
      simp only [evF, evFL]
      rcases hV with hV | ⟨h1, h2⟩
      · rw [hV]
        cases hx : ev cx o env with
        | error e => exact .inr ⟨⟨e, rfl⟩, ⟨e, rfl⟩⟩
        | ok y => obtain ⟨x, rfl, -⟩ := hf.gives _ _ hg env y hx; exact .inl (by simp [val, bind, Except.bind, pure, Except.pure])
      · exact .inr ⟨err_bind (err_bind (err_val h1)), h2⟩
  | _, _, _, .bin h1 h2, env, env', H => by
      simp only [evF, ev]
      exact same_bind (same_val (er_same hf h1 H)) fun a _ => same_bind (same_val (er_same hf h2 H)) fun c _ => same_refl _
  | _, _, _, .ite (c := c) h1 h2 h3 h4, env, env', H => by
      simp only [evF, ev]
      refine same_bind (same_val (er_same hf h1 H)) fun a _ => same_bind (same_val (er_same hf h2 H)) fun a2 _ => ?_
      split
      · dsimp only
        by_cases hc : CmpTab.CmpOk c
        · rw [ite_eq_left hc, ite_eq_left hc]
          split
          · exact er_same hf h3 H
          · exact er_same hf h4 H
        · rw [ite_eq_right hc, ite_eq_right hc]; exact same_refl _
      · rename_i hne
        split
        · exact (hne _ _ rfl rfl).elim
        · exact same_refl _
  | _, _, _, .letE (s := s) (w := w) hs hr h1 h2, env, env', H => by
      simp only [evF, ev]
      refine same_bind (same_val (er_same hf h1 H)) fun x _ => ?_
      split
      · rename_i hw
        have l1 := H.l1; have l2 := H.l2; have le := H.le
        obtain ⟨f1, e1⟩ := setSlots_fits (env := env') (s := s) (x := x) (by omega)
        obtain ⟨f2, e2⟩ := setSlots_fits (env := env) (s := s) (x := x) (by omega)
        have g1 := setSlots_get e1; have g2 := setSlots_get e2
        rw [e1, e2]
        refine er_same hf h2 ⟨by rw [g2.1]; exact l1, by rw [g1.1]; exact l2, le, fun q hq => ?_, fun y hy => ?_⟩
        · by_cases hc : s ≤ q ∧ q < s + x.length
          · have a := g1.2.2 (q - s) (by omega); have b := g2.2.2 (q - s) (by omega)
            rw [show s + (q - s) = q by omega] at a b; rw [a, b]
          · rw [g1.2.1 q hc, g2.2.1 q hc]; exact H.old q hq
        · obtain ⟨a1, v, a2, a3, a4⟩ := H.new y hy
          refine ⟨a1, v, ?_, a3, fun j hj => ?_⟩
          · rw [ev_agree cx y.2.2 (e2 := env) ⟨g2.1, fun k hk => g2.2.1 k (hw ▸ hr y hy k hk)⟩]; exact a2
          · rw [g1.2.1 _ (by omega)]; exact a4 j hj
      · exact same_refl _
  | _, _, _, .pair h, env, env', H => by simp only [evF, ev]; exact same_bind (erL_same hf h H) fun _ _ => same_refl _
  | _, _, _, .call (i := i) h, env, env', H => by
      simp only [evF, ev]
      refine same_bind (erL_same hf h H) fun xs _ => ?_
      rcases hf.defs i with ⟨e1, e2⟩ | ⟨f', f, e1, e2, e3⟩
      · rw [e1, e2]; exact same_refl _
      · rw [e1, e2]; exact same_bind (e3 xs) fun _ _ => same_refl _
  | _, _, _, .prim hp h, env, env', H => by
      simp only [evF, ev]
      exact same_bind (erL_same hf h H) fun xs _ => by simp only [primF, hp, ite_false, hf.prim]; exact same_refl _
  | _, _, _, .cont h, env, env', H => by simp only [evF, ev]; exact same_bind (same_val (er_same hf h H)) fun _ _ => same_refl _
theorem erL_same {cx' cx : Ctx} {G : Nd → Nat → Prop} {b n : Nat} (hf : CtxS G cx' cx) : ∀ {σ : List Nm} {e o : List Nd}, ErL G b n σ e o →
    ∀ {env env' : List W}, Env2 cx b n σ env env' → SameE (evFL cx' e env') (evL cx o env)
  | _, _, _, .nil, _, _, _ => same_refl _
  | _, _, _, .cons h1 h2, env, env', H => by
      simp only [evFL, evL]
      exact same_bind (same_val (er_same hf h1 H)) fun _ _ => same_bind (erL_same hf h2 H) fun _ _ => same_refl _
end

/-! ## loops, definitions, programs -/
/-- a CONTINUE of the old node fits into the old def's slots -/
def GivesC (cx : Ctx) (o : Nd) (b : Nat) : Prop := ∀ env st, ev cx o env = .ok (.inr st) → 1 + st.length ≤ b

theorem env2_set {cx cx2 : Ctx} {b n : Nat} {env env' : List W} (H : Env2 cx b n [] env env') {k : Nat} {x : List W} (h : k + x.length ≤ b) :
    ∃ f f', setSlots env k x = .ok f ∧ setSlots env' k x = .ok f' ∧ Env2 cx2 b n [] f f' := by
  have l1 := H.l1; have l2 := H.l2; have le := H.le
  obtain ⟨f', e1⟩ := setSlots_fits (env := env') (s := k) (x := x) (by omega)
  obtain ⟨f, e2⟩ := setSlots_fits (env := env) (s := k) (x := x) (by omega)
  have g1 := setSlots_get e1; have g2 := setSlots_get e2
  refine ⟨f, f', e2, e1, by rw [g2.1]; exact l1, by rw [g1.1]; exact l2, le, fun q hq => ?_, fun y hy => by cases hy⟩
  by_cases hc : k ≤ q ∧ q < k + x.length
  · have a := g1.2.2 (q - k) (by omega); have c := g2.2.2 (q - k) (by omega)
    rw [show k + (q - k) = q by omega] at a c; rw [a, c]
  · rw [g1.2.1 q hc, g2.2.1 q hc]; exact H.old q hq

theorem loop_same {cx' cx : Ctx} {G : Nd → Nat → Prop} {b n : Nat} (hf : CtxS G cx' cx) {z s z0 s0 : Nd} (hz : Er G b n [] z z0) (hs : Er G b n [] s s0)
    (hc : GivesC cx s0 b) (hb : 1 ≤ b) : ∀ (k : Nat) {env env' : List W}, Env2 cx b n [] env env' →
    SameE (loopRun (fun e => evF cx' z e) (fun e => evF cx' s e) k env') (loopRun (fun e => ev cx z0 e) (fun e => ev cx s0 e) k env)
  | 0, _, _, H => by simp only [loopRun]; exact same_val (er_same hf hz H)
  | k + 1, env, env', H => by
    obtain ⟨f, f', a1, a2, a3⟩ := env2_set (cx2 := cx) H (k := 0) (x := [.w (UInt64.ofNat k)]) (by simpa using hb)
    simp only [loopRun, a1, a2]
    show SameE (evF cx' s f' >>= _) (ev cx s0 f >>= _)
    refine same_bind (er_same hf hs a3) fun r hr => ?_
    cases r with
    | inl _ => exact same_refl _
    | inr st =>
      obtain ⟨g, g', b1, b2, b3⟩ := env2_set (cx2 := cx) a3 (k := 1) (x := st) (hc _ _ hr)
      simp only [b1, b2]
      exact loop_same hf hz hs hc hb k b3

/-- the new body without its names and frees is the old one: a loop stays a loop -/
inductive ErB (G : Nd → Nat → Prop) (C : Nd → Prop) (b n : Nat) : Nd → Nd → Prop
  | loop {z s z0 s0} : 1 ≤ b → Er G b n [] z z0 → Er G b n [] s s0 → C s0 → ErB G C b n (.loop z s) (.loop z0 s0)
  | body {e o} : (∀ z s, e ≠ .loop z s) → (∀ z s, o ≠ .loop z s) → Er G b n [] e o → ErB G C b n e o
/-- the same for a def: more slots, nothing else -/
structure ErD (G : Nd → Nat → Prop) (C : Nd → Prop) (d' d : DefA) : Prop where
  npw : d'.npw = d.npw
  nres : d'.nres = d.nres
  le : d.nslots ≤ d'.nslots
  par : d.npw ≤ d.nslots
  body : ErB G C d.nslots d'.nslots d'.body d.body

/-- `defMean`, `defMeanR`, `defMeanX`, `means`, `Sem` of SemCore, with `evF` for `ev` -/
def defMeanF (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) : List W → Except Stop (List W) := fun ps =>
  if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
    let v ← val (evF ⟨inp, κ, ms⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
    if v.length = d.nres then pure v else .error .stuck
  else .error .stuck
def defMeanRF (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) : Nat → List W → Except Stop (List W)
  | 0 => defMeanF inp κ (ms ++ [fun (_ : List W) => (Except.error Stop.cap : Except Stop (List W))]) d
  | j + 1 => defMeanF inp κ (ms ++ [defMeanRF inp κ ms d j]) d
def defMeanXF (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) : List W → Except Stop (List W) :=
  fun ps => defMeanRF inp κ ms d (depthD d ps) ps
def meansF (inp : List UInt8) (κ : Nat) : List (List W → Except Stop (List W)) → List DefA → List (List W → Except Stop (List W))
  | ms, [] => ms
  | ms, d :: r => meansF inp κ (ms ++ [defMeanXF inp κ ms d]) r
/-- **the meaning of a program that may use `free`** -/
def SemF (κ : Nat) (p : List DefA) (inp : List UInt8) : Except Stop (List UInt8) :=
  match (meansF inp κ [] p).getLast? with
  | some f => match f [] with
    | .ok [.b l] => .ok (l.map UInt64.toUInt8)
    | .ok _ => .error .stuck
    | .error e => .error e
  | none => .error .stuck

/-- two lists of meanings agree -/
def MsS (ms' ms : List (List W → Except Stop (List W))) : Prop :=
  ms'.length = ms.length ∧ ∀ (i : Nat) f' f, ms'[i]? = some f' → ms[i]? = some f → ∀ xs, SameE (f' xs) (f xs)

theorem MsS.snoc {ms' ms : List (List W → Except Stop (List W))} (h : MsS ms' ms) {g' g : List W → Except Stop (List W)} (hg : ∀ xs, SameE (g' xs) (g xs)) :
    MsS (ms' ++ [g']) (ms ++ [g]) := by
  refine ⟨by simp [h.1], fun i f' f h1 h2 => ?_⟩
  by_cases hi : i < ms.length
  · rw [List.getElem?_append_left (by rw [h.1]; exact hi)] at h1; rw [List.getElem?_append_left hi] at h2; exact h.2 i f' f h1 h2
  · have hi' : i = ms.length := by
      have := (List.getElem?_eq_some_iff.1 h2).1; simp at this; omega
    subst hi'
    rw [← h.1, List.getElem?_concat_length] at h1; rw [List.getElem?_concat_length] at h2
    cases h1; cases h2; exact hg

theorem MsS.ctx {ms' ms : List (List W → Except Stop (List W))} (h : MsS ms' ms) {G : Nd → Nat → Prop} {inp : List UInt8} {κ : Nat}
    (hG : ∀ o w, G o w → Gives ⟨inp, κ, ms⟩ o w) : CtxS G ⟨inp, κ, ms'⟩ ⟨inp, κ, ms⟩ := by
  refine ⟨fun p as => ?_, fun i => ?_, hG⟩
  · unfold prim; rfl
  · by_cases hi : i < ms.length
    · refine .inr ⟨ms'[i]'(by rw [h.1]; exact hi), ms[i], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_⟩
      exact h.2 i _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
    · exact .inl ⟨List.getElem?_eq_none (by simp only; rw [h.1]; omega), List.getElem?_eq_none (by simp only; omega)⟩

theorem defMeanF_same {G : Nd → Nat → Prop} {C : Nd → Prop} {inp : List UInt8} {κ : Nat} {ms' ms : List (List W → Except Stop (List W))} {d' d : DefA}
    (hd : ErD G C d' d) (h : MsS ms' ms) (hG : ∀ o w, G o w → Gives ⟨inp, κ, ms⟩ o w) (hC : ∀ o, C o → GivesC ⟨inp, κ, ms⟩ o d.nslots) (ps : List W) :
    SameE (defMeanF inp κ ms' d' ps) (defMean inp κ ms d ps) := by
  have hle := hd.le; have hpar := hd.par
  unfold defMeanF defMean
  rw [hd.npw, hd.nres]
  by_cases hp : ps.length = d.npw
  · rw [ite_eq_left ⟨hp, by omega⟩, ite_eq_left ⟨hp, hpar⟩]
    refine same_bind (same_val ?_) fun _ _ => same_refl _
    have cxs := h.ctx hG
    generalize henv : ps ++ List.replicate (d.nslots - d.npw) (.w 0) = env
    generalize henv' : ps ++ List.replicate (d'.nslots - d.npw) (.w 0) = env'
    have H : Env2 ⟨inp, κ, ms⟩ d.nslots d'.nslots [] env env' := by
      subst henv; subst henv'
      refine ⟨by simp; omega, by simp; omega, hle, fun q hq => ?_, fun y hy => by cases hy⟩
      by_cases h1 : q < ps.length
      · rw [List.getElem?_append_left h1, List.getElem?_append_left h1]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_replicate, List.getElem?_replicate,
          ite_eq_left (by omega), ite_eq_left (by omega)]
    have hb := hd.body
    generalize d'.body = e' at hb; generalize d.body = e at hb
    cases hb with
    | body _ _ h1 => exact er_same cxs h1 H
    | loop h0 hz hs hc =>
      simp only [evF, ev]
      have h00 := H.old 0 h0
      have l1 := H.l1; have l2 := H.l2
      match env', env, h00, l1, l2 with
      | [], _, _, _, l2 => simp at l2; omega
      | _ :: _, [], _, l1, _ => simp at l1; omega
      | x :: l', y :: l, h00, _, _ =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h00; subst h00
        cases x with
        | b _ => exact same_refl _
        | w k => exact same_bind (loop_same cxs hz hs (hC _ hc) h0 k.toNat H) fun _ _ => same_refl _
  · rw [ite_eq_right (fun h => hp h.1), ite_eq_right (fun h => hp h.1)]; exact same_refl _

/-- the contexts that a def's body is run in: the defs before it, and itself at some depth -/
def InCx (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) (cx : Ctx) : Prop :=
  cx = ⟨inp, κ, ms ++ [fun (_ : List W) => (Except.error Stop.cap : Except Stop (List W))]⟩ ∨ ∃ j, cx = ⟨inp, κ, ms ++ [defMeanR inp κ ms d j]⟩

theorem defMeanR_same {G : Nd → Nat → Prop} {C : Nd → Prop} {inp : List UInt8} {κ : Nat} {ms' ms : List (List W → Except Stop (List W))} {d' d : DefA}
    (hd : ErD G C d' d) (h : MsS ms' ms) (hG : ∀ cx, InCx inp κ ms d cx → ∀ o w, G o w → Gives cx o w)
    (hC : ∀ cx, InCx inp κ ms d cx → ∀ o, C o → GivesC cx o d.nslots) : ∀ (j : Nat) (ps : List W), SameE (defMeanRF inp κ ms' d' j ps) (defMeanR inp κ ms d j ps)
  | 0, ps => defMeanF_same hd (h.snoc fun _ => same_refl _) (hG _ (.inl rfl)) (hC _ (.inl rfl)) ps
  | j + 1, ps => defMeanF_same hd (h.snoc (defMeanR_same hd h hG hC j)) (hG _ (.inr ⟨j, rfl⟩)) (hC _ (.inr ⟨j, rfl⟩)) ps

theorem depthD_same {G : Nd → Nat → Prop} {C : Nd → Prop} {d' d : DefA} (hd : ErD G C d' d) (ps : List W) : depthD d' ps = depthD d ps := by
  have hb := hd.body
  unfold depthD
  generalize d'.body = e' at hb; generalize d.body = e at hb
  cases hb with
  | loop => rfl
  | body h1 h2 _ =>
    clear hd
    cases e' <;> first
      | exact absurd rfl (h1 _ _)
      | (cases e <;> first | rfl | exact absurd rfl (h2 _ _))

/-- the same for a program; `ms` = the meanings of the old defs before it.  What the relation asks of the old nodes (`Gives`, `GivesC`) is asked in the contexts
that they are run in -/
inductive ErP (inp : List UInt8) (κ : Nat) : List (List W → Except Stop (List W)) → List DefA → List DefA → Prop
  | nil {ms} : ErP inp κ ms [] []
  | cons {ms d' d r' r} : ErD (fun o w => ∀ cx, InCx inp κ ms d cx → Gives cx o w) (fun o => ∀ cx, InCx inp κ ms d cx → GivesC cx o d.nslots) d' d →
      ErP inp κ (ms ++ [defMeanX inp κ ms d]) r' r → ErP inp κ ms (d' :: r') (d :: r)

theorem means_same {inp : List UInt8} {κ : Nat} {ms : List (List W → Except Stop (List W))} {p' p : List DefA} (h : ErP inp κ ms p' p) :
    ∀ {ms' : List (List W → Except Stop (List W))}, MsS ms' ms → MsS (meansF inp κ ms' p') (means inp κ ms p) := by
  induction h with
  | nil => exact fun h => h
  | cons hd _ ih =>
    intro ms' hm
    refine ih (hm.snoc fun ps => ?_)
    unfold defMeanXF defMeanX
    rw [depthD_same hd]
    exact defMeanR_same hd hm (fun cx hcx o w ho => ho cx hcx) (fun cx hcx o ho => ho cx hcx) _ ps

/-- **the eraser's theorem for programs** -/
theorem sem_same {inp : List UInt8} {κ : Nat} {p' p : List DefA} (h : ErP inp κ [] p' p) : SameE (SemF κ p' inp) (Sem κ p inp) := by
  have hm := means_same h (ms' := []) ⟨rfl, fun i f' f h1 _ => by simp at h1⟩
  unfold SemF Sem
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, hm.1]
  cases h1 : (meansF inp κ [] p')[(means inp κ [] p).length - 1]? with
  | none =>
    have : (means inp κ [] p)[(means inp κ [] p).length - 1]? = none := by
      have := List.getElem?_eq_none_iff.1 h1; rw [hm.1] at this; exact List.getElem?_eq_none this
    rw [this]; exact same_refl _
  | some f' =>
    have hi := (List.getElem?_eq_some_iff.1 h1).1; rw [hm.1] at hi
    have h2 := List.getElem?_eq_getElem hi
    rw [h2]
    have e := hm.2 _ _ _ h1 h2 []
    simp only
    rcases e with e | ⟨⟨a, ea⟩, ⟨c, ec⟩⟩
    · rw [e]; exact same_refl _
    · rw [ea, ec]; exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- a value of the old program is the new program's value, and the other way round -/
theorem sem_ok_iff {inp : List UInt8} {κ : Nat} {p' p : List DefA} (h : ErP inp κ [] p' p) (out : List UInt8) : SemF κ p' inp = .ok out ↔ Sem κ p inp = .ok out := by
  rcases sem_same h with e | ⟨⟨a, ea⟩, ⟨c, ec⟩⟩
  · rw [e]
  · rw [ea, ec]; simp

/-! ## the relation holds of a real pair, and what it forbids matters -/
/-- `bpush bnew (bsize bnew)` -/
def exOld : DefA := ⟨0, 0, 0, 0, 1, .prim 9 [.prim 5 [], .prim 6 [.prim 5 []]]⟩
/-- `let t := bnew; let r := bpush bnew (bsize t); let z := free t; r` -/
def exNew : DefA := ⟨0, 0, 3, 0, 1, .letE 0 1 (.prim 5 []) (.letE 1 1 (.prim 9 [.prim 5 [], .prim 6 [.loc 0 1]]) (.letE 2 1 (.prim 10 [.loc 0 1]) (.loc 1 1)))⟩

theorem ex_erP (inp : List UInt8) (κ : Nat) : ErP inp κ [] [exNew] [exOld] := by
  have g5 : ∀ cx, Gives cx (.prim 5 []) 1 := fun cx env r h => by
    simp [ev, evL, prim, bind, Except.bind, pure, Except.pure] at h; exact ⟨_, h.symm, rfl⟩
  have g9 : ∀ cx, Gives cx (.prim 9 [.prim 5 [], .prim 6 [.prim 5 []]]) 1 := fun cx env r h => by
    simp only [ev, evL, prim, val, push, bind, Except.bind, pure, Except.pure, List.append_nil, List.cons_append, List.nil_append] at h
    by_cases h0 : ([] : List UInt64).length < cx.κ
    · rw [ite_eq_left h0] at h; cases h; exact ⟨_, rfl, rfl⟩
    · rw [ite_eq_right h0] at h; cases h
  refine .cons ⟨rfl, rfl, by decide, by decide, .body (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_⟩ .nil
  refine .name (by decide) (by decide) (by simp) (.prim (by decide) .nil) (fun cx _ => g5 cx) (.prim (c := .prim 5 []) (by simp) .self) ?_
  refine .name (by decide) (by decide) (by simp) (.prim (by decide) (.cons (.prim (by decide) .nil) (.cons (.prim (by decide) (.cons (.use (by simp)) .nil)) .nil)))
    (fun cx _ => g9 cx) .self ?_
  exact .free (by decide) (by decide) (by decide) (by simp) (.use (by simp [exOld]))

example : SemF 5 [exNew] [] = .ok [0] ∧ Sem 5 [exOld] [] = .ok [0] := ⟨rfl, rfl⟩
/-- a name for a full list's `bpush` that nothing uses: the new program stops where the old one does not (`Dem`) -/
example : SemF 0 [⟨0, 0, 1, 0, 1, .letE 0 1 (.prim 9 [.prim 5 [], .const 7]) (.prim 5 [])⟩] [] = .error .cap ∧ Sem 0 [⟨0, 0, 0, 0, 1, .prim 5 []⟩] [] = .ok [] := ⟨rfl, rfl⟩
end NanoMain
