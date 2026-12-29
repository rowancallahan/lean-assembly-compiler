/- Nano/SelfHost/Bridge/EraseSem: a program with inserted names and frees means what the program without them means.  `ev_agree`: the value of a node depends only on
the slots that it reads.  `er_same`: with an inserted `free` that gives 0, and with every inserted name standing for a value that the old node computes in any case
(`Dem`), the new node gives the same, and stops exactly when the old one stops. -/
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

theorem setSlots_ok {env : List W} {s : Nat} {x : List W} (h : s + x.length ≤ env.length) : ∃ e, setSlots env s x = .ok e :=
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

/-! ## the relation: `new` without its names and frees is `old` -/
/-- a named value: its slots from `r` on, their number, the old node that it stands for -/
abbrev Nm := Nat × Nat × Nd

/-- the old node gives `w` words, and no CONTINUE -/
def Gives (cx : Ctx) (o : Nd) (w : Nat) : Prop := ∀ env r, ev cx o env = .ok r → ∃ v, r = .inl v ∧ v.length = w

mutual
/-- slots below `b` are the old def's, those from `b` to `n` are new -/
inductive Er (cx : Ctx) (b n : Nat) : List Nm → Nd → Nd → Prop
  | const {σ v} : Er cx b n σ (.const v) (.const v)
  | loc {σ s w} : s + w ≤ b → Er cx b n σ (.loc s w) (.loc s w)
  | use {σ r w o} : (r, w, o) ∈ σ → Er cx b n σ (.loc r w) o
  | name {σ r w v bd v0 o} : b ≤ r → r + w ≤ n → (∀ x ∈ σ, x.1 + x.2.1 ≤ r) → Er cx b n σ v v0 → Gives cx v0 w → Dem v0 o →
      Er cx b n ((r, w, v0) :: σ) bd o → Er cx b n σ (.letE r w v bd) o
  | free {σ z q bd o} : b ≤ z → z + 1 ≤ n → q + 1 ≤ n → (∀ x ∈ σ, x.1 + x.2.1 ≤ z) → Er cx b n σ bd o →
      Er cx b n σ (.letE z 1 (.prim 10 [.loc q 1]) bd) o
  | one {σ v o w} : Er cx b n σ v o → Gives cx o w → Er cx b n σ (.pair [v]) o
  | bin {σ op x y x' y'} : Er cx b n σ x x' → Er cx b n σ y y' → Er cx b n σ (.bin op x y) (.bin op x' y')
  | ite {σ c x y t e x' y' t' e'} : Er cx b n σ x x' → Er cx b n σ y y' → Er cx b n σ t t' → Er cx b n σ e e' →
      Er cx b n σ (.ite c x y t e) (.ite c x' y' t' e')
  | letE {σ s w v bd v' bd'} : s + w ≤ b → (∀ x ∈ σ, ∀ k, rd x.2.2 k → ¬ (s ≤ k ∧ k < s + w)) → Er cx b n σ v v' → Er cx b n σ bd bd' →
      Er cx b n σ (.letE s w v bd) (.letE s w v' bd')
  | pair {σ cs cs'} : ErL cx b n σ cs cs' → Er cx b n σ (.pair cs) (.pair cs')
  | call {σ i as as'} : ErL cx b n σ as as' → Er cx b n σ (.call i as) (.call i as')
  | prim {σ p as as'} : ErL cx b n σ as as' → Er cx b n σ (.prim p as) (.prim p as')
  | cont {σ e e'} : Er cx b n σ e e' → Er cx b n σ (.cont e) (.cont e')
inductive ErL (cx : Ctx) (b n : Nat) : List Nm → List Nd → List Nd → Prop
  | nil {σ} : ErL cx b n σ [] []
  | cons {σ x x' l l'} : Er cx b n σ x x' → ErL cx b n σ l l' → ErL cx b n σ (x :: l) (x' :: l')
end

/-- the new environment has the old slots, and in the new ones the values of what they stand for -/
structure Env2 (cx : Ctx) (b n : Nat) (σ : List Nm) (env env' : List W) : Prop where
  l1 : env.length = b
  l2 : env'.length = n
  le : b ≤ n
  old : ∀ q, q < b → env'[q]? = env[q]?
  new : ∀ x ∈ σ, (b ≤ x.1 ∧ x.1 + x.2.1 ≤ n) ∧ ∃ v, ev cx x.2.2 env = .ok (.inl v) ∧ v.length = x.2.1 ∧ ∀ j, j < x.2.1 → env'[x.1 + j]? = v[j]?

/-- the same result, or both stop -/
def Same {α : Type} (x y : Except Stop α) : Prop := x = y ∨ (Err x ∧ Err y)

theorem same_bind {α β : Type} {x y : Except Stop α} {f g : α → Except Stop β} (h : Same x y) (hf : ∀ a, y = .ok a → Same (f a) (g a)) :
    Same (x >>= f) (y >>= g) := by
  rcases h with rfl | ⟨h1, h2⟩
  · cases x with
    | error e => exact .inl rfl
    | ok a => exact hf a rfl
  · exact .inr ⟨err_bind h1, err_bind h2⟩
theorem same_val {x y : Out} (h : Same x y) : Same (val x) (val y) := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · exact .inr ⟨err_val h1, err_val h2⟩
theorem same_refl {α : Type} (x : Except Stop α) : Same x x := .inl rfl

theorem slice_of {env' v : List W} {r w : Nat} (hv : v.length = w) (hl : r + w ≤ env'.length) (h : ∀ j, j < w → env'[r + j]? = v[j]?) :
    (env'.drop r).take w = v := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj; exact h j hj
  · rw [List.getElem?_eq_none (by omega)]

mutual
/-- **the eraser's theorem**: with `free` as a prim that gives 0, `new` gives what `old` gives, and stops when `old` stops -/
theorem er_same {cx : Ctx} {b n : Nat} (hf : ∀ x, prim cx 10 [x] = .ok [.w 0]) : ∀ {σ : List Nm} {e o : Nd}, Er cx b n σ e o →
    ∀ {env env' : List W}, Env2 cx b n σ env env' → Same (ev cx e env') (ev cx o env)
  | _, _, _, .const, _, _, _ => .inl (by simp only [ev])
  | _, _, _, .loc (s := s) (w := w) h, env, env', H => .inl (by
      have := H.l1; have := H.l2; have := H.le
      simp only [ev, show s + w ≤ env'.length by omega, show s + w ≤ env.length by omega, ite_true]
      congr 2; apply List.ext_getElem?; intro j
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · exact H.old _ (by omega)
      · rfl)
  | _, _, _, .use h, env, env', H => .inl (by
      obtain ⟨h1, v, h2, h3, h4⟩ := H.new _ h
      have hl := H.l2; have h5 := h1.2; simp only at h2 h3 h4 h5
      simp only [ev]
      rw [ite_eq_left (by omega), slice_of h3 (by omega) h4]; exact h2.symm)
  | _, _, _, .name (r := r) (w := w) (v0 := v0) hb hn hs hv hg hd hbd, env, env', H => by
      have hV := er_same hf hv H
      simp only [ev]
      cases hx : ev cx v0 env with
      | error e =>
        refine .inr ⟨err_bind ?_, dem_err hd ⟨e, hx⟩⟩
        rcases hV with hV | hV
        · rw [hV, hx]; exact ⟨e, rfl⟩
        · exact err_val hV.1
      | ok y =>
        obtain ⟨x, rfl, hw⟩ := hg env y hx
        rcases hV with hV | ⟨-, e, he⟩
        · rw [hV, hx]
          simp only [val, bind, Except.bind, hw, ite_true]
          have hl : r + x.length ≤ env'.length := by rw [H.l2]; omega
          obtain ⟨e2, hs'⟩ := setSlots_ok hl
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
  | _, _, _, .free (z := z) (q := q) hb hz hq hs hbd, env, env', H => by
      have hl := H.l2
      obtain ⟨y, hy⟩ : ∃ y, (env'.drop q).take 1 = [y] := by
        have : ((env'.drop q).take 1).length = 1 := by simp; omega
        match h : (env'.drop q).take 1, this with
        | [y], _ => exact ⟨y, rfl⟩
      have h1 : z + [W.w 0].length ≤ env'.length := by simp; omega
      obtain ⟨e2, hs'⟩ := setSlots_ok h1
      have g := setSlots_get hs'
      simp only [ev, evL, show q + 1 ≤ env'.length by omega, ite_true, val, bind, Except.bind, pure, Except.pure, hy, List.append_nil, hf, List.length_singleton, hs']
      refine er_same hf hbd ⟨H.l1, by rw [g.1]; exact hl, H.le, fun q hq => ?_, fun y hy => ?_⟩
      · rw [g.2.1 q (by simp only [List.length_singleton]; omega)]; exact H.old q hq
      · obtain ⟨a1, v, a2, a3, a4⟩ := H.new y hy
        refine ⟨a1, v, a2, a3, fun j hj => ?_⟩
        have := hs y hy
        rw [g.2.1 _ (by simp only [List.length_singleton]; omega)]; exact a4 j hj
  | _, _, o, .one h hg, env, env', H => by
      have hV := er_same hf h H
      simp only [ev, evL]
      rcases hV with hV | ⟨h1, h2⟩
      · rw [hV]
        cases hx : ev cx o env with
        | error e => exact .inr ⟨⟨e, rfl⟩, ⟨e, rfl⟩⟩
        | ok y => obtain ⟨x, rfl, -⟩ := hg env y hx; exact .inl (by simp [val, bind, Except.bind, pure, Except.pure])
      · exact .inr ⟨err_bind (err_bind (err_val h1)), h2⟩
  | _, _, _, .bin h1 h2, env, env', H => by
      simp only [ev]
      exact same_bind (same_val (er_same hf h1 H)) fun a _ => same_bind (same_val (er_same hf h2 H)) fun c _ => same_refl _
  | _, _, _, .ite h1 h2 h3 h4, env, env', H => by
      simp only [ev]
      refine same_bind (same_val (er_same hf h1 H)) fun a _ => same_bind (same_val (er_same hf h2 H)) fun c _ => ?_
      split
      · split
        · split
          · exact er_same hf h3 H
          · exact er_same hf h4 H
        · exact same_refl _
      · exact same_refl _
  | _, _, _, .letE (s := s) (w := w) hs hr h1 h2, env, env', H => by
      simp only [ev]
      refine same_bind (same_val (er_same hf h1 H)) fun x _ => ?_
      split
      · rename_i hw
        have l1 := H.l1; have l2 := H.l2; have le := H.le
        obtain ⟨f1, e1⟩ := setSlots_ok (env := env') (s := s) (x := x) (by omega)
        obtain ⟨f2, e2⟩ := setSlots_ok (env := env) (s := s) (x := x) (by omega)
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
  | _, _, _, .pair h, env, env', H => by simp only [ev]; exact same_bind (erL_same hf h H) fun _ _ => same_refl _
  | _, _, _, .call h, env, env', H => by simp only [ev]; exact same_bind (erL_same hf h H) fun _ _ => same_refl _
  | _, _, _, .prim h, env, env', H => by simp only [ev]; exact same_bind (erL_same hf h H) fun _ _ => same_refl _
  | _, _, _, .cont h, env, env', H => by simp only [ev]; exact same_bind (same_val (er_same hf h H)) fun _ _ => same_refl _
theorem erL_same {cx : Ctx} {b n : Nat} (hf : ∀ x, prim cx 10 [x] = .ok [.w 0]) : ∀ {σ : List Nm} {e o : List Nd}, ErL cx b n σ e o →
    ∀ {env env' : List W}, Env2 cx b n σ env env' → Same (evL cx e env') (evL cx o env)
  | _, _, _, .nil, _, _, _ => same_refl _
  | _, _, _, .cons h1 h2, env, env', H => by
      simp only [evL]
      exact same_bind (same_val (er_same hf h1 H)) fun _ _ => same_bind (erL_same hf h2 H) fun _ _ => same_refl _
end
end NanoMain
