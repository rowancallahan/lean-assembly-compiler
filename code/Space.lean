-- SPDX-License-Identifier: GPL-2.0-only
import Nano.Main.Compile
import Nano.Main.TopOn
import TextFast
import Nano.Expr.Chk
/-! # How much work memory a program needs, for every input
`cost` reads it off the program: how many bytes of stack and heap an expression needs at most, and how many it leaves on the heap. A loop may leave something only when it ends, not from one round to the next: otherwise there is no answer. A function that calls itself in another place than the last has an answer where it is called with a number as its counter, `dec 20 ..`: then this is how deep it goes. `work_memory`: this is enough in nano's model of the compiled code (`semAtF`), whatever the input. -/
namespace Space
open Templates ParSpec NanoMain
/-! ## The checker -/
abbrev Cost := Nat × Nat      -- needed, left
/-- as nano's `wd`: how many words a value has -/
structure Sizes where
  nres : Nat → Nat
  npw : Nat → Nat
  q : Nat
  callee : Nat → Option Nat → Option Cost      -- which function, and how deep it goes if that is known
/-- the depth, if the counter is a number in the text -/
def deep : List Nd → Option Nat | .const v :: _ => some (v.toNat + 1) | _ => none
mutual
def wid (z : Sizes) : Nd → Nat
  | .const _ => 1 | .loc _ w => w | .bin _ _ _ => 1 | .ite _ _ _ t _ => wid z t | .letE _ _ _ b => wid z b
  | .pair cs => widL z cs | .call id _ => z.nres id | .prim _ _ => 1 | .loop _ _ => z.q | .cont _ => 0
termination_by structural e => e
def widL (z : Sizes) : List Nd → Nat
  | [] => 0 | c :: cs => wid z c + widL z cs
termination_by structural cs => cs
end
def seq (a : Cost) (gap : Nat) (b : Cost) : Cost := (max a.1 (a.2 + gap + b.1), a.2 + b.2)
def alt (a b : Cost) : Cost := (max a.1 b.1, max a.2 b.2)
def bufB : Nat := 8 * (κC + 2)
mutual
def cost (z : Sizes) : Nd → Option Cost
  | .const _ => some (8, 0)
  | .loc _ w => some (8 * w, 0)
  | .bin _ a b => do some (seq (← cost z a) 8 (← cost z b))
  | .ite _ a b t e => do some (seq (alt (16, 0) (seq (← cost z a) 8 (← cost z b))) 0 (alt (← cost z t) (← cost z e)))
  | .letE _ _ v b => do some (seq (← cost z v) 0 (← cost z b))
  | .pair cs => costL z cs
  | .call id as => do some (seq (← costL z as) (8 * z.npw id) (← z.callee id (deep as)))
  | .prim pn as => do let c ← costL z as; some (if pn = 5 then (bufB + 16, bufB) else (c.1 + 16, c.2))
  | .loop a s => do let (a, _) ← costT z a; let (s, c) ← costT z s; if c = 0 then some (alt a s) else none
  | .cont _ => some (0, 0)
termination_by structural e => e
/-- in the last place of a loop: also what a round leaves that goes on -/
def costT (z : Sizes) : Nd → Option (Cost × Nat)
  | .ite _ a b t e => do
    let c := alt (16, 0) (seq (← cost z a) 8 (← cost z b)); let (t, t') ← costT z t; let (e, e') ← costT z e
    some (seq c 0 (alt t e), c.2 + max t' e')
  | .letE _ _ v b => do let v ← cost z v; let (b, b') ← costT z b; some (seq v 0 b, v.2 + b')
  | .cont e => do let c ← cost z e; some ((c.1, 0), c.2)
  | .const _ => some ((8, 0), 0)
  | .loc _ w => some ((8 * w, 0), 0)
  | .bin _ a b => do some (seq (← cost z a) 8 (← cost z b), 0)
  | .pair cs => do some (← costL z cs, 0)
  | .call id as => do some (seq (← costL z as) (8 * z.npw id) (← z.callee id (deep as)), 0)
  | .prim pn as => do let c ← costL z as; some (if pn = 5 then (bufB + 16, bufB) else (c.1 + 16, c.2), 0)
  | .loop _ _ => none
termination_by structural e => e
def costL (z : Sizes) : List Nd → Option Cost
  | [] => some (0, 0)
  | c :: cs => do some (seq (← cost z c) (8 * wid z c) (← costL z cs))
termination_by structural cs => cs
end
abbrev Entry := Option Nat → Option Cost
def get (t : List Entry) (n : Nat) : Entry := (t[n]?).getD fun _ => none
def sizes (ds : List DefA) (k : Nat) (t : List Entry) (self : Option Cost) : Sizes := ⟨fun n => (dA ds n).nres, fun n => (dA ds n).npw, (dA ds k).nres, fun n d => if n = k then self else get t n d⟩
/-- function `k`, if a call of itself costs `self` -/
def one (ds : List DefA) (k : Nat) (t : List Entry) (self : Option Cost) : Option Cost := (cost (sizes ds k t self) (dA ds k).body).map fun c => (16 + 8 * ((dA ds k).nslots - (dA ds k).npw) + c.1, c.2)
/-- `j` calls deep; one more is never made -/
def deeper (ds : List DefA) (k : Nat) (t : List Entry) : Nat → Option Cost
  | 0 => one ds k t (some (0, 0))
  | j + 1 => one ds k t (deeper ds k t j)
/-- the same for great depths, in one step: each level needs at most what the first one needs beside its call. Only if a call leaves nothing -/
def deepest (ds : List DefA) (k : Nat) (t : List Entry) (j : Nat) : Option Cost := (one ds k t (some (0, 0))).bind fun c => if c.2 = 0 then some ((j + 1) * c.1, 0) else none
def isLoop : Nd → Bool | .loop _ _ => true | _ => false
def entry (ds : List DefA) (k : Nat) (t : List Entry) : Entry := fun d => match one ds k t none with
  | some c => some c
  | none => if isLoop (dA ds k).body then d.bind (fun j => if j ≤ 64 then deeper ds k t j else deepest ds k t j) else none
/-- the first `k` functions, each may call the ones before it -/
def costs (ds : List DefA) : Nat → List Entry
  | 0 => []
  | k + 1 => let t := costs ds k; t ++ [entry ds k t]
def bound (ds : List DefA) : Option Nat := (get (costs ds ds.length) (ds.length - 1) none).map (·.1 + 23)

/-! ## The depth in one step -/
/-- `c'` leaves the same and needs at most `d` more -/
def More (d : Nat) (c c' : Cost) : Prop := c'.2 = c.2 ∧ c'.1 ≤ c.1 + d
structure Dearer (d : Nat) (z z' : Sizes) : Prop where
  nres : z'.nres = z.nres
  npw : z'.npw = z.npw
  q : z'.q = z.q
  callee : ∀ n k c, z.callee n k = some c → ∃ c', z'.callee n k = some c' ∧ More d c c'
theorem More.seq {d a a' b b' g} (h : More d a a') (h' : More d b b') : More d (seq a g b) (seq a' g b') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; unfold More Space.seq; dsimp only; rw [h1, h3]; exact ⟨rfl, by omega⟩
theorem More.alt {d a a' b b'} (h : More d a a') (h' : More d b b') : More d (alt a b) (alt a' b') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; unfold More Space.alt; dsimp only; rw [h1, h3]; exact ⟨rfl, by omega⟩
theorem More.refl (d : Nat) (c : Cost) : More d c c := ⟨rfl, by omega⟩
mutual
theorem wid_same {d z z'} (R : Dearer d z z') : ∀ e, wid z' e = wid z e
  | .const _ => rfl | .loc _ _ => rfl | .bin _ _ _ => rfl | .prim _ _ => rfl | .cont _ => rfl
  | .ite _ _ _ t _ => by simp only [wid]; exact wid_same R t
  | .letE _ _ _ b => by simp only [wid]; exact wid_same R b
  | .pair cs => by simp only [wid]; exact widL_same R cs
  | .call id _ => by simp only [wid]; rw [R.nres]
  | .loop _ _ => by simp only [wid]; exact R.q
termination_by structural e => e
theorem widL_same {d z z'} (R : Dearer d z z') : ∀ es, widL z' es = widL z es
  | [] => rfl
  | e :: es => by simp only [widL]; rw [wid_same R e, widL_same R es]
termination_by structural es => es
end
mutual
theorem cost_more {d z z'} (R : Dearer d z z') : ∀ e c, cost z e = some c → ∃ c', cost z' e = some c' ∧ More d c c'
  | .const _, c, h => ⟨c, h, .refl d c⟩
  | .loc _ _, c, h => ⟨c, h, .refl d c⟩
  | .bin _ a b, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R a x hx; obtain ⟨y', e2, m2⟩ := cost_more R b y hy; exact ⟨_, ⟨x', e1, y', e2, rfl⟩, m1.seq m2⟩
  | .ite _ a b t e, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, y, hy, u, hu, w, hw, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R a x hx; obtain ⟨y', e2, m2⟩ := cost_more R b y hy; obtain ⟨u', e3, m3⟩ := cost_more R t u hu; obtain ⟨w', e4, m4⟩ := cost_more R e w hw
    exact ⟨_, ⟨x', e1, y', e2, u', e3, w', e4, rfl⟩, ((More.refl d _).alt (m1.seq m2)).seq (m3.alt m4)⟩
  | .letE _ _ v b, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R v x hx; obtain ⟨y', e2, m2⟩ := cost_more R b y hy; exact ⟨_, ⟨x', e1, y', e2, rfl⟩, m1.seq m2⟩
  | .pair cs, c, h => by simp only [cost] at h ⊢; exact costL_more R cs c h
  | .call id as, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := costL_more R as x hx; obtain ⟨y', e2, m2⟩ := R.callee _ _ y hy; exact ⟨_, ⟨x', e1, y', e2, rfl⟩, by rw [R.npw]; exact m1.seq m2⟩
  | .prim pn as, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', e1, m1, m2⟩ := costL_more R as x hx; refine ⟨_, ⟨x', e1, rfl⟩, ?_⟩; split
    · exact .refl d _
    · exact ⟨m1, by dsimp only; omega⟩
  | .loop a s, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢; obtain ⟨⟨x, g⟩, hx, ⟨y, k⟩, hy, h⟩ := h
    obtain ⟨x', g', e1, m1, _⟩ := costT_more R a x g hx; obtain ⟨y', k', e2, m2, n2⟩ := costT_more R s y k hy; subst n2
    dsimp only at h; split at h
    · rename_i q; cases h; exact ⟨_, ⟨_, e1, _, e2, by dsimp only; rw [if_pos q]⟩, m1.alt m2⟩
    · cases h
  | .cont _, c, h => ⟨c, h, .refl d c⟩
termination_by structural e => e
theorem costT_more {d z z'} (R : Dearer d z z') : ∀ e c g, costT z e = some (c, g) → ∃ c' g', costT z' e = some (c', g') ∧ More d c c' ∧ g' = g
  | .ite _ a b t e, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, y, hy, ⟨u, u2⟩, hu, ⟨w, w2⟩, hw, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R a x hx; obtain ⟨y', e2, m2⟩ := cost_more R b y hy; obtain ⟨u', _, e3, m3, rfl⟩ := costT_more R t u u2 hu; obtain ⟨w', _, e4, m4, rfl⟩ := costT_more R e w w2 hw
    have m := (More.refl d (16, 0)).alt (m1.seq (g := 8) m2)
    exact ⟨_, _, ⟨x', e1, y', e2, _, e3, _, e4, rfl, rfl⟩, m.seq (m3.alt m4), by rw [m.1]⟩
  | .letE _ _ v b, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, ⟨y, y2⟩, hy, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R v x hx; obtain ⟨y', _, e2, m2, rfl⟩ := costT_more R b y y2 hy; exact ⟨_, _, ⟨x', e1, _, e2, rfl, rfl⟩, m1.seq m2, by rw [m1.1]⟩
  | .cont e, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R e x hx; exact ⟨_, _, ⟨x', e1, rfl, rfl⟩, ⟨rfl, m1.2⟩, m1.1⟩
  | .const _, c, g, h => ⟨c, g, h, .refl d c, rfl⟩
  | .loc _ _, c, g, h => ⟨c, g, h, .refl d c, rfl⟩
  | .bin _ a b, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R a x hx; obtain ⟨y', e2, m2⟩ := cost_more R b y hy; exact ⟨_, _, ⟨x', e1, y', e2, rfl, rfl⟩, m1.seq m2, rfl⟩
  | .pair cs, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := costL_more R cs x hx; exact ⟨_, _, ⟨x', e1, rfl, rfl⟩, m1, rfl⟩
  | .call id as, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := costL_more R as x hx; obtain ⟨y', e2, m2⟩ := R.callee _ _ y hy; exact ⟨_, _, ⟨x', e1, y', e2, rfl, rfl⟩, by rw [R.npw]; exact m1.seq m2, rfl⟩
  | .prim pn as, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨x, hx, rfl, rfl⟩ := h
    obtain ⟨x', e1, m1, m2⟩ := costL_more R as x hx; refine ⟨_, _, ⟨x', e1, rfl, rfl⟩, ?_, rfl⟩; split
    · exact .refl d _
    · exact ⟨m1, by dsimp only; omega⟩
  | .loop _ _, c, g, h => by simp [costT] at h
termination_by structural e => e
theorem costL_more {d z z'} (R : Dearer d z z') : ∀ es c, costL z es = some c → ∃ c', costL z' es = some c' ∧ More d c c'
  | [], c, h => ⟨c, h, .refl d c⟩
  | e :: es, c, h => by
    simp only [costL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢; obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨x', e1, m1⟩ := cost_more R e x hx; obtain ⟨y', e2, m2⟩ := costL_more R es y hy; exact ⟨_, ⟨x', e1, y', e2, rfl⟩, by rw [wid_same R]; exact m1.seq m2⟩
termination_by structural es => es
end
theorem deepest_le {ds k t} : ∀ j c, deepest ds k t j = some c → ∃ c0, deeper ds k t j = some c0 ∧ c0.1 ≤ c.1 ∧ c0.2 = 0 ∧ c.2 = 0 := by
  intro j c h; unfold deepest at h; obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases b2 : b.2 = 0
  case neg => rw [if_neg b2] at h; cases h
  rw [if_pos b2] at h; cases h; clear h; induction j with
  | zero => exact ⟨b, hb, by simp, b2, rfl⟩
  | succ j ih =>
    obtain ⟨c0, e0, l0, z0, _⟩ := ih; rw [deeper, e0]; unfold one at hb ⊢; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hb
    have R : Dearer c0.1 (sizes ds k t (some (0, 0))) (sizes ds k t (some c0)) := ⟨rfl, rfl, rfl, fun n d c hc => by
      unfold sizes at hc ⊢; dsimp only at hc ⊢; split at hc
      · rename_i q; rw [if_pos q]; cases hc; exact ⟨c0, rfl, z0, by dsimp only; omega⟩
      · rename_i q; rw [if_neg q]; exact ⟨c, hc, .refl _ c⟩⟩
    obtain ⟨x', e', m1, m2⟩ := cost_more R _ x hx
    refine ⟨_, by rw [e']; rfl, ?_, by dsimp only at *; omega, rfl⟩
    dsimp only at *; rw [Nat.succ_mul (j + 1)]; omega
/-! ## It is enough -/
def Fit (S : SemWX) (c : Cost) : Prop := ∀ env sp H, H.top + c.1 ≤ sp → sp < 2 ^ 62 → S env sp H ≠ .error .room ∧ ∀ r, S env sp H = .ok r → r.2.top ≤ H.top + c.2
def FitT (S : SemTX) (c : Cost) (g : Nat) : Prop := ∀ env sp H, H.top + c.1 ≤ sp → sp < 2 ^ 62 → S env sp H ≠ .error .room ∧ ∀ r, S env sp H = .ok r → r.2.top ≤ H.top + (match r.1 with | .inl _ => c.2 | .inr _ => g)
/-- for a call as deep as `d` says -/
def FitD (S : SemDX) (d : Option Nat) (c : Cost) : Prop := ∀ args sp H, (∀ k, d = some k → depthU args = k) → H.top + c.1 ≤ sp → sp < 2 ^ 62 → S args sp H ≠ .error .room ∧ ∀ r, S args sp H = .ok r → r.2.top ≤ H.top + c.2
theorem bind_fit {α β : Type} {x : Except Fail α} {f : α → Except Fail β} {R : β → Prop} (h1 : x ≠ .error .room) (h2 : ∀ a, x = .ok a → f a ≠ .error .room ∧ ∀ r, f a = .ok r → R r) :
    x.bind f ≠ .error .room ∧ ∀ r, x.bind f = .ok r → R r := by
  cases x with
  | error e => exact ⟨fun h => h1 (by cases h; rfl), fun r h => by cases h⟩
  | ok a => exact h2 a rfl
theorem map_fit {α β : Type} {x : Except Fail α} {f : α → β} {R : β → Prop} (h1 : x ≠ .error .room) (h2 : ∀ a, x = .ok a → R (f a)) : x.map f ≠ .error .room ∧ ∀ r, x.map f = .ok r → R r := by
  cases x with
  | error e => exact ⟨fun h => h1 (by cases h; rfl), fun r h => by cases h⟩
  | ok a => exact ⟨by simp [Except.map], fun r h => by cases h; exact h2 a rfl⟩
theorem Fit.mono {S c c'} (h : Fit S c) (h1 : c.1 ≤ c'.1) (h2 : c.2 ≤ c'.2) : Fit S c' := fun env sp H a b => ⟨(h env sp H (by omega) b).1, fun r e => by have := (h env sp H (by omega) b).2 r e; omega⟩
theorem ok_fit {f : Env → List UInt64} (c : Cost) : Fit (fun env _ H => .ok (f env, H)) c := fun _ _ H _ _ => ⟨by simp, fun r h => by cases h; exact Nat.le_add_right _ _⟩
theorem leaf_fit (V : Env → UInt64) : Fit (leafF V) (8, 0) := fun env sp H h _ => by
  unfold leafF; rw [if_pos h]; exact ⟨by simp, fun r h => by cases h; exact Nat.le_refl _⟩
theorem pair_fit {wa S S' a b} (h : Fit S a) (h' : Fit S' b) : Fit (pairF wa S S') (seq a (8 * wa) b) := fun env sp H q q' => by
  simp only [seq] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h' env (sp - 8 * wa) r1.2 (by omega) (by omega)
  refine bind_fit g3 fun r2 e2 => ⟨by simp, fun r h => ?_⟩
  cases h; have := g4 r2 e2; simp only [seq]; omega
theorem local_fit (w : Nat) : ∀ k, Fit (localF k w) (8 * w, 0) := by
  induction w with
  | zero => intro k; exact ok_fit (f := fun _ => []) _
  | succ w ih => intro k; exact (pair_fit (leaf_fit _) (ih (k + 1))).mono (by simp only [seq]; omega) (by simp [seq])
theorem right_fit {b S c} (h : Fit S c) : Fit (rightF b S) c := by
  unfold rightF; split
  · exact ok_fit _
  · exact h
theorem let_fit {k w S S' a b} (h : Fit S a) (h' : Fit S' b) : Fit (letF k w S S') (seq a 0 b) := fun env sp H q q' => by
  simp only [seq] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h' (setW env k w r1.1) sp r1.2 (by omega) q'
  exact ⟨g3, fun r e => by have := g4 r e; simp only [seq]; omega⟩
theorem if_fit {c SP ST SE p t e} (h : Fit SP p) (h1 : Fit ST t) (h2 : Fit SE e) : Fit (ifF c SP ST SE) (seq p 0 (alt t e)) := fun env sp H q q' => by
  simp only [seq, alt] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h1 env sp r1.2 (by omega) q'; obtain ⟨g5, g6⟩ := h2 env sp r1.2 (by omega) q'
  split
  · split
    · exact ⟨g3, fun r e => by have := g4 r e; simp only [seq, alt]; omega⟩
    · exact ⟨g5, fun r e => by have := g6 r e; simp only [seq, alt]; omega⟩
  · exact ⟨by simp, fun r h => by cases h⟩
theorem ifT_fit {c SP ST SE p t e t' e'} (h : Fit SP p) (h1 : FitT ST t t') (h2 : FitT SE e e') : FitT (ifTF c SP ST SE) (seq p 0 (alt t e)) (p.2 + max t' e') := fun env sp H q q' => by
  simp only [seq, alt] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h1 env sp r1.2 (by omega) q'; obtain ⟨g5, g6⟩ := h2 env sp r1.2 (by omega) q'
  split
  · split
    · exact ⟨g3, fun r e => by have := g4 r e; obtain ⟨r1 | r1, r2⟩ := r <;> simp only [seq, alt] at this ⊢ <;> omega⟩
    · exact ⟨g5, fun r e => by have := g6 r e; obtain ⟨r1 | r1, r2⟩ := r <;> simp only [seq, alt] at this ⊢ <;> omega⟩
  · exact ⟨by simp, fun r h => by cases h⟩
theorem letT_fit {k w S S' a b b'} (h : Fit S a) (h' : FitT S' b b') : FitT (letTF k w S S') (seq a 0 b) (a.2 + b') := fun env sp H q q' => by
  simp only [seq] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h' (setW env k w r1.1) sp r1.2 (by omega) q'
  exact ⟨g3, fun r e => by have := g4 r e; obtain ⟨r1 | r1, r2⟩ := r <;> simp only [seq] at this ⊢ <;> omega⟩
theorem exit_fit {S c g} (h : Fit S c) : FitT (exitF S) c g := fun env sp H q q' => map_fit (h env sp H q q').1 fun a e => (h env sp H q q').2 a e
theorem cont_fit {S c} (h : Fit S c) : FitT (contF S) (c.1, 0) c.2 := fun env sp H q q' => map_fit (h env sp H q q').1 fun a e => (h env sp H q q').2 a e
theorem call_fit {pa S D a d k} (h : Fit S a) (hd : ∀ env sp H r, S env sp H = .ok r → ∀ j, k = some j → depthU r.1 = j) (h' : FitD D k d) : Fit (callF pa S D) (seq a (8 * pa) d) := fun env sp H q q' => by
  simp only [seq] at q; obtain ⟨g1, g2⟩ := h env sp H (by omega) q'
  refine bind_fit g1 fun r1 e1 => ?_
  have t1 := g2 r1 e1; obtain ⟨g3, g4⟩ := h' r1.1 (sp - 8 * pa) r1.2 (hd _ _ _ _ e1) (by omega) (by omega)
  exact ⟨g3, fun r e => by have := g4 r e; simp only [seq]; omega⟩
theorem def_fit {p nl S c d} (h : Fit S c) : FitD (defSF p nl S) d (16 + 8 * (nl - p) + c.1, c.2) := fun args sp H _ q q' => by
  simp only at q; unfold defSF; rw [if_pos (by omega)]; exact h _ _ H (by omega) (by omega)
/-- a loop: each round begins with as much on the heap as the one before -/
theorem loop_fit {p SZ SS a s z'} (h : FitT SZ a z') (h' : FitT SS s 0) : Fit (loopF p SZ SS) (alt a s) := fun env sp H q q' => by
  simp only [alt] at q; unfold loopF; generalize (env 0).toNat = n
  suffices ∀ n env H', H'.top ≤ H.top → loopGoF p SZ SS sp n env H' ≠ .error .room ∧ ∀ r, loopGoF p SZ SS sp n env H' = .ok r → r.2.top ≤ H.top + (alt a s).2 from this n env H (Nat.le_refl _)
  have last : ∀ env H', H'.top ≤ H.top → (SZ env sp H').bind exitOnlyF ≠ .error .room ∧ ∀ r, (SZ env sp H').bind exitOnlyF = .ok r → r.2.top ≤ H.top + (alt a s).2 := fun env H' l => by
    obtain ⟨g1, g2⟩ := h env sp H' (by omega) q'
    refine bind_fit g1 fun r e => ?_
    have t := g2 r e; obtain ⟨r1, r2⟩ := r; cases r1 with
    | inl vs => exact ⟨by simp [exitOnlyF], fun r h => by cases h; simp only [alt] at *; omega⟩
    | inr st => exact ⟨by simp [exitOnlyF], fun r h => by cases h⟩
  intro n; induction n with
  | zero =>
    intro env H' l; unfold loopGoF; split
    · exact last env H' l
    · exact ⟨by simp, fun r h => by cases h⟩
  | succ n ih =>
    intro env H' l; unfold loopGoF; split
    · exact last env H' l
    · obtain ⟨g1, g2⟩ := h' (decE env) sp H' (by omega) q'
      refine bind_fit g1 fun r e => ?_
      have t := g2 r e; obtain ⟨r1, r2⟩ := r; cases r1 with
      | inl vs => exact ⟨by simp, fun r h => by cases h; simp only [alt] at *; omega⟩
      | inr st => exact ih _ r2 (by simpa using Nat.le_trans t (by simpa using l))
/-! ### The primitives: only a new list needs room -/
theorem stuck_ok {o : Option (UInt64 × Hp)} : ofO .stuck o ≠ .error .room := by cases o <;> simp [ofO]
theorem stuck_top {o : Option (UInt64 × Hp)} {r} (h : ofO .stuck o = .ok r) : o = some r := by cases o <;> simp [ofO] at h ⊢; exact h
theorem top1 (K : SC) (pn : Nat) (a : UInt64) (sp : Nat) (H : Hp) (r) (h : primF1 K pn a sp H = some r) : r.2.top = H.top := by
  unfold primF1 at h; split at h
  · unfold rdF1 at h; repeat' split at h
    all_goals first | (cases h; rfl) | cases h | skip
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem top_set (hb : Nat) (a b c : UInt64) (sp : Nat) (H : Hp) (r) (h : bsetF hb a b c sp H = some r) : r.2.top = H.top := by
  obtain ⟨lc, _, h⟩ := Option.bind_eq_some_iff.1 h; repeat' split at h
  all_goals first | (cases h; rfl) | cases h
theorem top_push (hb : Nat) (a b : UInt64) (sp : Nat) (H : Hp) (r) (h : bpushF hb a b sp H = some r) : r.2.top = H.top := by
  obtain ⟨lc, _, h⟩ := Option.bind_eq_some_iff.1 h; repeat' split at h
  all_goals first | (cases h; rfl) | cases h
theorem top_get (hb : Nat) (a b : UInt64) (sp : Nat) (H : Hp) (r) (h : bgetF hb a b sp H = some r) : r.2.top = H.top := by
  obtain ⟨lc, _, h⟩ := Option.bind_eq_some_iff.1 h; split at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  · cases h; rfl
theorem prim2 (K : SC) (pn : Nat) (a b : UInt64) (sp : Nat) (H : Hp) : primF2F K pn a b sp H ≠ .error .room ∧ ∀ r, primF2F K pn a b sp H = .ok r → r.2.top = H.top := by
  unfold primF2F; split
  · exact ⟨stuck_ok, fun r h => top_get _ _ _ _ _ _ (stuck_top h)⟩
  · unfold bpushFF; split
    · exact ⟨by simp, fun r h => by cases h⟩
    · split
      · exact ⟨stuck_ok, fun r h => top_push _ _ _ _ _ _ (stuck_top h)⟩
      · exact ⟨by simp, fun r h => by cases h⟩
theorem fin2_fit {S F c} (h : Fit S c) (hF : ∀ a b sp H, F a b sp H ≠ .error .room ∧ ∀ r, F a b sp H = .ok r → r.2.top = H.top) : Fit (fin2F S F) c := fun env sp H q q' => by
  obtain ⟨g1, g2⟩ := h env sp H q q'; refine bind_fit g1 fun r1 e1 => ?_
  have t := g2 r1 e1; split
  · exact map_fit (hF _ _ _ _).1 fun a e => by have := (hF _ _ _ _).2 a e; simp only; omega
  · exact ⟨by simp, fun r h => by cases h⟩
theorem prim_fit {K : SC} (hκ : K.κ = κC) {pn S c} (h : Fit S c) : Fit (primSF K pn S) (if pn = 5 then (bufB + 8, bufB) else (c.1 + 8, c.2)) := by
  unfold primSF; split
  · rename_i q; rw [if_neg (by omega)]; exact (leaf_fit _).mono (Nat.le_add_left _ _) (Nat.zero_le _)
  split
  · intro env sp H q1 q2
    have : bnewF K.κ env sp H = .ok (UInt64.ofNat H.top, ⟨H.top + 8 * (κC + 2), fun a => if a = H.top then some 0 else if a = H.top + 8 then some (UInt64.ofNat κC) else if a < H.top then H.m a else none⟩) := by
      unfold bnewF bnewS; rw [hκ, if_pos ⟨by simp only [bufB] at q1; omega, q2, by decide⟩]; rfl
    unfold oneF; rw [this]; exact ⟨by simp [Except.map], fun r h => by cases h; exact Nat.le_refl _⟩
  split
  · refine Fit.mono (c := c) (fun env sp H q q' => ?_) (Nat.le_add_right _ _) (Nat.le_refl _)
    obtain ⟨g1, g2⟩ := h env sp H q q'; refine bind_fit g1 fun r1 e1 => ?_
    have t := g2 r1 e1; split
    · exact map_fit stuck_ok fun a e => by have := top1 _ _ _ _ _ _ (stuck_top e); simp only; omega
    · exact ⟨by simp, fun r h => by cases h⟩
  split
  · refine Fit.mono (c := c) (fun env sp H q q' => ?_) (Nat.le_add_right _ _) (Nat.le_refl _)
    obtain ⟨g1, g2⟩ := h env sp H q q'; refine bind_fit g1 fun r1 e1 => ?_
    have t := g2 r1 e1; split
    · exact map_fit stuck_ok fun a e => by have := top_set _ _ _ _ _ _ _ (stuck_top e); simp only; omega
    · exact ⟨by simp, fun r h => by cases h⟩
  · exact (fin2_fit h (prim2 K pn)).mono (Nat.le_add_right _ _) (Nat.le_refl _)
theorem rel_fit {b S c} (h : Fit S c) : Fit (relF b S) (c.1 + 8, c.2) := by
  cases b
  · exact h.mono (Nat.le_add_right _ _) (Nat.le_refl _)
  · intro env sp H q q'; simp only at q; rw [relF_true]; unfold freeF; rw [if_pos (by omega)]
    exact map_fit (h env (sp - 8) H (by omega) (by omega)).1 fun a e => Nat.le_add_right _ _

/-! ### The whole program -/
section
variable {K : SC} {z : Sizes} {fs : Nat → SemDX} (hκ : K.κ = κC) (h1 : K.nresOf = z.nres) (h2 : K.npwOf = z.npw) (h3 : K.q = z.q) (hf : ∀ n d c, z.callee n d = some c → FitD (fs n) d c)
include h1 h3 in
mutual
theorem wid_eq : ∀ e : Nd, wd K e = wid z e
  | .const _ | .loc _ _ | .bin _ _ _ | .prim _ _ => by simp only [wd, wid]
  | .ite _ _ _ t _ => by simp only [wd, wid, wid_eq t]
  | .letE _ _ _ b => by simp only [wd, wid, wid_eq b]
  | .pair cs => by simp only [wd, wid, widL_eq cs]
  | .call _ _ => by simp only [wd, wid, h1]
  | .loop _ _ => by simp only [wd, wid, h3]
  | .cont _ => by simp only [wd, wid]
theorem widL_eq : ∀ cs : List Nd, wdL K cs = widL z cs
  | [] => by simp only [wdL, widL]
  | c :: cs => by simp only [wdL, widL, wid_eq c, widL_eq cs]
end
theorem deep_ok (as : List Nd) (env : Env) (sp : Nat) (H : Hp) (r) (h : svLF K fs as env sp H = .ok r) (j : Nat) (hj : deep as = some j) : depthU r.1 = j := by
  cases as with
  | nil => cases hj
  | cons e cs =>
    cases e <;> simp only [deep, Option.some.injEq, reduceCtorEq] at hj
    subst hj; rw [svLF, svF] at h; unfold pairF leafF at h; simp only at h; split at h
    · simp only [Except.bind] at h; split at h
      · cases h
      · cases h; rfl
    · cases h
theorem alu (op : Nat) (a b : UInt64) (sp : Nat) (H : Hp) : ofO .stuck (aluF2 op a b sp H) ≠ .error .room ∧ ∀ r, ofO .stuck (aluF2 op a b sp H) = .ok r → r.2.top = H.top :=
  ⟨stuck_ok, fun r h => by have := stuck_top h; cases this; rfl⟩
theorem prim_all (hκ : K.κ = κC) {pn as S c} (h : Fit S c) : Fit (relF (relP pn as) (primSF K pn S)) (if pn = 5 then (bufB + 16, bufB) else (c.1 + 16, c.2)) :=
  (rel_fit (prim_fit hκ h)).mono (by split <;> simp) (by split <;> simp)
theorem cond {c a b S S' x y} (h : Fit S x) (h' : Fit S' y) : ∀ s s', sigS c a b = some (s, s') → Fit (pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))) (alt (16, 0) (seq x 8 y)) := fun s s' _ =>
  (pair_fit (local_fit 1 s) (right_fit (local_fit 1 s'))).mono (by simp only [alt, seq]; omega) (by simp [alt, seq])
theorem cond' {b S S' x y} (h : Fit S x) (h' : Fit S' y) : Fit (pairF 1 S (rightF b S')) (alt (16, 0) (seq x 8 y)) := (pair_fit h (right_fit h')).mono (by simp only [alt, Nat.mul_one]; omega) (by simp only [alt, Nat.mul_one]; omega)
include hκ h1 h2 h3 hf in
mutual
theorem cost_fit : ∀ (e : Nd) (c : Cost), cost z e = some c → Fit (svF K fs e) c
  | .const v, c, h => by simp only [cost, Option.some.injEq] at h; subst h; rw [svF]; exact leaf_fit _
  | .loc s w, c, h => by simp only [cost, Option.some.injEq] at h; subst h; rw [svF]; exact local_fit w s
  | .bin op a b, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [svF]; exact fin2_fit (pair_fit (cost_fit a x hx) (right_fit (cost_fit b y hy))) (alu op)
  | .ite c a b t e, k, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, y, hy, u, hu, w, hw, rfl⟩ := h
    have a1 := cost_fit a x hx; have a2 := cost_fit b y hy; have a3 := cost_fit t u hu; have a4 := cost_fit e w hw
    rw [svF]; split
    · rename_i s s' q; exact if_fit (cond a1 a2 s s' q) a3 a4
    · exact if_fit (cond' a1 a2) a3 a4
  | .letE s w v b, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [svF]; exact let_fit (cost_fit v x hx) (cost_fit b y hy)
  | .pair cs, c, h => by rw [cost] at h; rw [svF]; exact costL_fit cs c h
  | .call id as, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [svF, h2]; exact call_fit (costL_fit as x hx) (deep_ok as) (hf id _ y hy)
  | .prim pn as, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, rfl⟩ := h
    rw [svF]; exact prim_all hκ (costL_fit as x hx)
  | .loop a s, c, h => by
    simp only [cost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨⟨x, x'⟩, hx, ⟨y, y'⟩, hy, h⟩ := h
    simp only at h; split at h
    · rename_i q; subst q; cases h; rw [svF]; exact loop_fit (costT_fit a x x' hx) (costT_fit s y 0 hy)
    · cases h
  | .cont _, c, h => by rw [svF]; exact fun _ _ _ _ _ => ⟨by simp, fun r h => by cases h⟩
theorem costT_fit : ∀ (e : Nd) (c : Cost) (g : Nat), costT z e = some (c, g) → FitT (stF K fs e) c g
  | .ite c a b t e, k, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, y, hy, ⟨u, u'⟩, hu, ⟨w, w'⟩, hw, rfl, rfl⟩ := h
    have a1 := cost_fit a x hx; have a2 := cost_fit b y hy; have a3 := costT_fit t u u' hu; have a4 := costT_fit e w w' hw
    rw [stF]; split
    · rename_i s s' q; exact ifT_fit (cond a1 a2 s s' q) a3 a4
    · exact ifT_fit (cond' a1 a2) a3 a4
  | .letE s w v b, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, ⟨y, y'⟩, hy, rfl, rfl⟩ := h
    rw [stF]; exact letT_fit (cost_fit v x hx) (costT_fit b y y' hy)
  | .cont e, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, rfl, rfl⟩ := h
    rw [stF]; exact cont_fit (cost_fit e x hx)
  | .const v, c, g, h => by
    simp only [costT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp only [stF, svF]; exact exit_fit (leaf_fit _)
  | .loc s w, c, g, h => by
    simp only [costT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp only [stF, svF]; exact exit_fit (local_fit w s)
  | .bin op a b, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    simp only [stF, svF]; exact exit_fit (fin2_fit (pair_fit (cost_fit a x hx) (right_fit (cost_fit b y hy))) (alu op))
  | .pair cs, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, rfl, rfl⟩ := h
    simp only [stF, svF]; exact exit_fit (costL_fit cs x hx)
  | .call id as, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    simp only [stF, svF, h2]; exact exit_fit (call_fit (costL_fit as x hx) (deep_ok as) (hf id _ y hy))
  | .prim pn as, c, g, h => by
    simp only [costT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨x, hx, rfl, rfl⟩ := h
    simp only [stF, svF]; exact exit_fit (prim_all hκ (costL_fit as x hx))
  | .loop _ _, c, g, h => by simp only [costT] at h; cases h
theorem costL_fit : ∀ (cs : List Nd) (c : Cost), costL z cs = some c → Fit (svLF K fs cs) c
  | [], c, h => by simp only [costL, Option.some.injEq] at h; subst h; rw [svLF]; exact ok_fit (f := fun _ => []) _
  | e :: cs, c, h => by
    simp only [costL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [svLF, wid_eq h1 h3 e]; exact pair_fit (cost_fit e x hx) (costL_fit cs y hy)
end
end
theorem costs_len (ds : List DefA) (k : Nat) : (costs ds k).length = k := by induction k with | zero => rfl | succ k ih => simp [costs, ih]
theorem get_low (ds : List DefA) (k n : Nat) (d) (c) (h : get (costs ds k) n d = some c) : n < k := by
  by_cases l : n < k
  · exact l
  · unfold get at h; rw [List.getElem?_eq_none (by rw [costs_len]; omega)] at h; cases h
/-- every function has the room that `costs` says -/
theorem costs_fit (P : PC) (hκ : P.κ = κC) (ds : List DefA) (k : Nat) : ∀ n d c, get (costs ds k) n d = some c → FitD (semAtF P ds n) d c := by
  induction k with
  | zero => intro n d c h; simp [costs, get] at h
  | succ k ih =>
    intro n d c h; have l := get_low ds _ n d c h; unfold get at h; rw [costs] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q | rfl
    · rw [List.getElem?_append_left (by rw [costs_len]; exact q)] at h; exact ih n d c h
    rw [List.getElem?_append_right (by rw [costs_len]; exact Nat.le_refl _), costs_len, Nat.sub_self] at h
    simp only [List.getElem?_cons_zero, Option.getD_some] at h
    have body : ∀ (K : SC) (fs : Nat → SemDX) (self : Option Cost) (c : Cost) (d : Option Nat), K.κ = κC → K.nresOf = (fun n => (dA ds n).nres) → K.npwOf = (fun n => (dA ds n).npw) → K.q = (dA ds n).nres → (∀ m, m < n → fs m = semAtF P ds m) →
        (∀ b, self = some b → ∀ d, FitD (fs n) d b) → one ds n (costs ds n) self = some c → FitD (defSF (dA ds n).npw (dA ds n).nslots (svF K fs (dA ds n).body)) d c := fun K fs self c d a1 a2 a3 a4 a5 a6 e => by
      unfold one at e; obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
      refine def_fit (cost_fit (z := sizes ds n (costs ds n) self) a1 a2 a3 a4 (fun m d c hm => ?_) _ b hb)
      simp only [sizes] at hm; split at hm
      · rename_i e; subst e; exact a6 c hm d
      · rw [a5 m (get_low ds n m d c hm)]; exact ih m d c hm
    have at0 : ∀ self c d, (∀ b, self = some b → b = (0, 0)) → one ds n (costs ds n) self = some c → FitD (semAtDF P ds n 0) d c := fun self c d hs e => by
      rw [semAtDF]; refine body _ _ self c d hκ rfl rfl rfl (fun m l => by simp only [dif_pos l]) (fun b hb d => ?_) e
      rw [hs b hb]; simp only [Nat.lt_irrefl, dite_false]; exact fun _ _ _ _ _ _ => ⟨by simp [dfltF], fun r h => by cases h⟩
    have up : ∀ j self c d, (∀ b, self = some b → ∀ d, FitD (semAtDF P ds n j) d b) → one ds n (costs ds n) self = some c → FitD (semAtDF P ds n (j + 1)) d c := fun j self c d hs e => by
      rw [semAtDF]; refine body _ _ self c d hκ rfl rfl rfl (fun m l => by simp only [dif_pos l]) (fun b hb d => ?_) e
      simp only [Nat.lt_irrefl, dite_false, if_true]; exact hs b hb d
    intro args sp H hd q1 q2; rw [semAtF_eq]; unfold entry at h
    split at h
    · rename_i c' e; cases h
      cases depthUD (dA ds n) args with
      | zero => exact at0 none c none (fun b hb => by cases hb) e args sp H (fun _ hk => by cases hk) q1 q2
      | succ j => exact up j none c none (fun b hb => by cases hb) e args sp H (fun _ hk => by cases hk) q1 q2
    · split at h
      · rename_i lp; obtain ⟨j, rfl, hj⟩ := Option.bind_eq_some_iff.1 h
        have dj : depthUD (dA ds n) args = j := by rw [← hd j rfl]; unfold depthUD; unfold isLoop at lp; split at lp <;> simp_all
        have all : ∀ j c d, deeper ds n (costs ds n) j = some c → FitD (semAtDF P ds n j) d c := by
          intro j; induction j with
          | zero => intro c d e; exact at0 _ c d (fun b hb => by cases hb; rfl) e
          | succ j ihj => intro c d e; exact up j _ c d (fun b hb d => ihj b d hb) e
        rw [dj]; split at hj
        · exact all j c none hj args sp H (fun _ hk => by cases hk) q1 q2
        · obtain ⟨c0, e0, l1, z0, z1⟩ := deepest_le j c hj
          have F := all j c0 none e0 args sp H (fun _ hk => by cases hk) (by omega) q2
          rw [z0] at F; rw [z1]; exact F
      · cases h
/-- **Enough work memory for every input:** if the checker gives `B` for the program that a text denotes, nano's work bound is at most `B`, whatever the input is. -/
theorem work_memory {src : List UInt8} {p : List DefA} {B : Nat} (hp : pOf src = some p) (hB : bound p = some B) (small : B ≤ 2 ^ 32) (x : List UInt8) : spaceC src x ≤ B := by
  unfold bound at hB; obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hB
  have good : GoodU p x c.1 := fun T hb _ _ h32 => by
    unfold RS; exact (costs_fit _ rfl p p.length (p.length - 1) none c hc [] (hb + c.1) ⟨hb, fun _ => none⟩ (fun _ hk => by cases hk) (Nat.le_refl _) (by omega)).1
  have := lfind_le (GoodU p x) (2 ^ 32) 0 c.1 (Nat.zero_le _) (by omega) good
  unfold spaceC; rw [hp]; simp only; unfold Msp thr; omega
/-- nano's compilers for its machines are all `compileGen gen`, also the one for x86-64 (`compileNanoX86`, not looked at here): they report this bound. -/
theorem gen_space {gen : List UInt8 → List UInt8} {src : List UInt8} {c : Proven.Top.Alloc.CompiledA} (h : compileGen gen (SrcC.mk src) = some c) (x : List UInt8) : Proven.Top.Alloc.memoryNeeded c x = spaceC src x := by
  unfold compileGen at h; split at h
  · cases h; simp [Proven.Top.Alloc.memoryNeeded, Proven.Top.Alloc.peak, Proven.Top.Alloc.inUse]
  · cases h
/-- what nano's proof tool has shown on the way to `emitXs src = .ok ..`: which program the text denotes -/
theorem denotes {src : List UInt8} {w ts : List UInt64} {k : List Tok} {ds : List DefI} {as : List DefA} (h1 : ExprSpec.lexN src = some w) (h2 : DsSpec.ds w = some ts) (h3 : tokens ts = some k)
    (h4 : pDefs (8 * k.length + 8) (k.length + 1) [] k = some (ds, as)) (h5 : (match ds.getLast? with | some d => isMain d | none => false) = true) (h6 : NumSpec.numOkP as = true) : pOf src = some as :=
  pOf_eq ⟨_, ExprSpec.lexN_sound h1, h2⟩ (by unfold ParsesProgram refParse; rw [h3]; simp only [Option.bind_some, h4]; cases h : ds.getLast? with
    | none => rw [h] at h5; cases h5
    | some d => rw [h] at h5; simp only at h5 ⊢; rw [if_pos h5]) h6
open Lean Meta in
/-- `work_memory_of NAME`: the theorem `NAME.work_memory : ∀ x, spaceC NAME.src x ≤ B`, from what the tool left in NAME -/
elab "work_memory_of" n:ident : command => Elab.Command.liftTermElabM do
  let v := (← getConstInfo (n.getId ++ `reads)).value! (allowOpaque := true)
  let a := v.getAppArgs
  unless v.isAppOf ``TextFast.reads_of && a.size > 13 do throwError "not made by reads_of"
  let src := a[0]!
  let p := a[5]!
  let b ← mkAppM ``Option.getD #[mkApp (mkConst ``bound) p, mkNatLit 0]
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} b)
  let .lit (.natVal k) := r | throwError "no number"
  if k = 0 then throwError "the checker finds no bound"
  let n32 := mkRawNatLit (2 ^ 32)
  let small := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit k) n32 (← mkEqRefl (mkConst ``true))
  let e := mkAppN (mkConst ``work_memory) #[src, p, mkRawNatLit k, mkAppN (mkConst ``denotes) (a.extract 0 6 ++ a.extract 7 13), ← mkEqRefl (← mkAppM ``some #[mkRawNatLit k]), small]
  let ty ← withLocalDeclD `x (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) fun x => do mkForallFVars #[x] (← mkAppM ``LE.le #[mkApp2 (mkConst ``spaceC) src x, mkNatLit k])
  addDecl (.thmDecl { name := n.getId ++ `work_memory, levelParams := [], type := ty, value := e })
  logInfo m!"work memory: {k} bytes"
end Space
