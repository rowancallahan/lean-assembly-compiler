-- SPDX-License-Identifier: GPL-2.0-only
import Grow
/-! # Programs that only make their output longer: a checker, and its proof
A table says for each function: it makes no list (`N`), or its result begins as long as one of its arguments was and nothing that it makes is ever thrown away (`A`). Then no list is longer than the output, whatever the input is; so if the output is not over nano's limit, nothing is (`fits`). -/
namespace Keep
open Grow ExprSpec NanoMain
/-- functions with the number of their arguments; in `A`: which argument is made longer, if any -/
abbrev Bare := List (String × Nat)
abbrev Longer := List (String × Nat × Option Nat)
/-! ## The checker -/
def cond (f : X → Bool) (x : X) : Bool := match spine x with
  | (.c "Eq" _, [_, q, _]) => match spine q with | (.c "BEq.beq" _, [_, _, a, b]) => f a && f b | _ => false
  | (.c "LT.lt" _, [_, _, a, b]) => f a && f b
  | _ => false
/-- no list is made -/
def bare (P : Prog) (N : Bare) : Nat → X → Bool
  | 0, _ => false
  | n + 1, x => match spine x with
    | (.bv _, []) => true
    | (.lt _ _ a b, []) => bare P N n a && bare P N n b
    | (.c f _, as) =>
      if (P.lookup f).isSome then N.lookup f = some as.length && as.all (bare P N n) else
      match f, as with
        | "OfNat.ofNat", [_, .nat _, _] => true
        | "List.nil", [_] => true
        | "ite", [_, c, _, t, e] => cond (bare P N n) c && (bare P N n t && bare P N n e)
        | "Nat.casesOn", [_, d, z, .lam _ s] => bare P N n d && (bare P N n z && bare P N n s)
        | "Prod.mk", [_, _, a, b] => bare P N n a && bare P N n b
        | "Prod.casesOn", [_, _, _, a, .lam _ (.lam _ b)] => bare P N n a && bare P N n b
        | "len", as => as.all (bare P N n)
        | "len'", as => as.all (bare P N n)
        | "rd", as => as.all (bare P N n)
        | "bnew", as => as.all (bare P N n)
        | "bsize", as => as.all (bare P N n)
        | "bget", as => as.all (bare P N n)
        | "bset", as => as.all (bare P N n)
        | f, [_, _, _, _, a, b] => bins.contains f && (bare P N n a && bare P N n b)
        | _, _ => false
    | _ => false
/-- the arguments of a call: number k makes a list, the others do not -/
def args (f g : X → Bool) : Option Nat → List X → Bool
  | _, [] => true
  | some 0, a :: as => f a && args f g none as
  | some (k + 1), a :: as => g a && args f g (some k) as
  | none, a :: as => g a && args f g none as
/-- the result is at least as long as variable `i`, and nothing is thrown away -/
def longer (P : Prog) (N : Bare) (A : Longer) : Nat → Option Nat → X → Bool
  | 0, _, _ => false
  | n + 1, i, x => match spine x with
    | (.bv j, []) => i = none ∨ i = some j
    | (.lt _ _ a b, []) => (bare P N deep a && longer P N A n (i.map (· + 1)) b) || (longer P N A n i a && longer P N A n (some 0) b)
    | (.c f _, as) =>
      if (P.lookup f).isSome then match A.lookup f with
        | some (l, k) => l = as.length && ((i = none || (match k with | some k => k < l | none => false)) && args (longer P N A n i) (bare P N deep) k as)
        | none => false
      else match f, as with
        | "List.nil", [_] => i = none
        | "ite", [_, c, _, t, e] => cond (bare P N deep) c && (longer P N A n i t && longer P N A n i e)
        | "Nat.casesOn", [_, d, z, .lam _ s] => bare P N deep d && (longer P N A n i z && longer P N A n (i.map (· + 1)) s)
        | "Prod.casesOn", [_, _, _, a, .lam _ (.lam _ b)] => bare P N deep a && longer P N A n (i.map (· + 2)) b
        | "put", [o, c] => longer P N A n i o && bare P N deep c
        | "bnew", [] => i = none
        | "bpush", [o, c] => longer P N A n i o && bare P N deep c
        | _, _ => false
    | _ => false
/-- the tables are right for the program -/
def ok (P : Prog) (N : Bare) (A : Longer) : Bool := ((own ++ bins).all fun n => (P.lookup n).isNone) && P.all fun (n, x) =>
  (match N.lookup n with | none => true | some a => match strip a x with | none => false | some b => bare P N deep b) &&
  match A.lookup n with | none => true | some (a, k) => match strip a x with | none => false | some b => longer P N A deep (k.map (a - 1 - ·)) b
/-! ## The checker is right -/
section
variable {P : Prog} {N : Bare} {A : Longer} (hT : ok P N A = true)
include hT
theorem mine {n : String} (h : (own ++ bins).contains n = true) : P.lookup n = none := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT; simpa using hT.1 n (by simpa using h)
theorem body {n x a} (h : P.lookup n = some x) (t : N.lookup n = some a) : ∃ b, strip a x = some b ∧ bare P N deep b = true := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT; have := (hT.2 _ (mem_of_lookup h)).1; simp only [t] at this
  split at this
  · cases this
  · exact ⟨_, by assumption, this⟩
theorem body' {n x a k} (h : P.lookup n = some x) (t : A.lookup n = some (a, k)) : ∃ b, strip a x = some b ∧ longer P N A deep (k.map (a - 1 - ·)) b = true := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT; have := (hT.2 _ (mem_of_lookup h)).2; simp only [t] at this
  split at this
  · cases this
  · exact ⟨_, by assumption, this⟩
theorem bare_bin {k n ls t1 t2 t3 i a b} (h : bins.contains n = true) (o : P.lookup n = none) : bare P N (k + 1) (apps (.c n ls) [t1, t2, t3, i, a, b]) = (bare P N k a && bare P N k b) := by
  have : n = "HAdd.hAdd" ∨ n = "HSub.hSub" ∨ n = "HMul.hMul" ∨ n = "HAnd.hAnd" ∨ n = "HOr.hOr" ∨ n = "HShiftLeft.hShiftLeft" ∨ n = "HShiftRight.hShiftRight" ∨ n = "HXor.hXor" ∨ n = "HDiv.hDiv" ∨ n = "HMod.hMod" := by simpa [bins] using h
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [bare, Grow.spine_apps, o]; rfl)
theorem small_cons {env : List V} {u : V} (s : small u) (h : ∀ u ∈ env, small u) : ∀ w ∈ u :: env, small w := fun w hw => by rcases List.mem_cons.1 hw with rfl | hw; exact s; exact h w hw
set_option maxHeartbeats 2000000
mutual
theorem none_made : ∀ {env x w}, Ev P env x w → ∀ n, bare P N n x = true → (∀ u ∈ env, small u) → Cap.Ev P env x w ∧ small w
  | _, _, _, h, 0, hc, _ => by cases hc
  | _, _, _, .bv h, n + 1, _, s => ⟨.bv h, s _ (List.mem_of_getElem? h)⟩
  | _, _, _, .lt a b, n + 1, hc, s => by
    simp only [bare, spine, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made a n hc.1 s; obtain ⟨b1, b2⟩ := none_made b n hc.2 (small_cons hT a2 s); exact ⟨.lt a1 b1, b2⟩
  | _, _, _, .litU, n + 1, _, _ => ⟨.litU, trivial⟩
  | _, _, _, .litN, n + 1, _, _ => ⟨.litN, trivial⟩
  | _, _, _, .bin h a b, n + 1, hc, s => by
    obtain ⟨o1, o2⟩ := bin_ok h; rw [bare_bin hT o2 (mine hT o1), Bool.and_eq_true] at hc; exact ⟨.bin h (none_made a n hc.1 s).1 (none_made b n hc.2 s).1, trivial⟩
  | _, _, _, .iteT c t, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made t n hc.2.1 s; exact ⟨.iteT (none_madeB c n hc.1 s) a1, a2⟩
  | _, _, _, .iteF c t, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made t n hc.2.2 s; exact ⟨.iteF (none_madeB c n hc.1 s) a1, a2⟩
  | _, _, _, .mk a b, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "Prod.mk") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨a1, a2⟩ := none_made a n hc.1 s; obtain ⟨b1, b2⟩ := none_made b n hc.2 s; exact ⟨.mk a1 b1, a2, b2⟩
  | _, _, _, .cases a b, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "Prod.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨a1, a2, a3⟩ := none_made a n hc.1 s; obtain ⟨b1, b2⟩ := none_made b n hc.2 (small_cons hT a3 (small_cons hT a2 s)); exact ⟨.cases a1 b1, b2⟩
  | _, _, _, .natZ a b, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨b1, b2⟩ := none_made b n hc.2.1 s; exact ⟨.natZ (none_made a n hc.1 s).1 b1, b2⟩
  | _, _, _, .natS a b, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨b1, b2⟩ := none_made b n hc.2.2 (small_cons hT (u := .n _) trivial s); exact ⟨.natS (none_made a n hc.1 s).1 b1, b2⟩
  | _, _, _, .nil, n + 1, _, _ => ⟨.nil, by simp [small]⟩
  | _, _, _, .prim a h, n + 1, hc, s => by
    have ga := none_madeL a n; have o := mine hT (prim_ok h)
    unfold ExprSpec.prim at h; split at h <;> cases h <;> simp only [bare, Grow.spine_apps, o, Option.isSome, Bool.false_eq_true, if_false] at hc
    all_goals first
      | (obtain ⟨a1, a2⟩ := ga hc s; exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), trivial⟩)
      | (obtain ⟨a1, a2⟩ := ga hc s; exact ⟨.prim a1 rfl (.len (a2 _ (List.mem_cons_self ..))), trivial⟩)
      | (cases a with | cons _ a => cases a with | cons _ a => cases a; simp at hc)
  | _, _, _, .call a h1 h2 b, n + 1, hc, s => by
    simp only [bare, Grow.spine_apps, h1, Option.isSome_some, if_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨b', g2, g3⟩ := body hT h1 hc.1; obtain ⟨a1, a2⟩ := none_madeL a n hc.2 s; rw [evL_len a, h2] at g2; cases g2
    obtain ⟨b1, b2⟩ := none_made b deep g3 (fun u hu => a2 u (List.mem_reverse.1 hu)); exact ⟨.call a1 h1 h2 b1, b2⟩
theorem none_madeB : ∀ {env x q}, EvB P env x q → ∀ n, cond (bare P N n) x = true → (∀ u ∈ env, small u) → Cap.EvB P env x q
  | _, _, _, .eq a b, n, hc, s => by simp only [cond, Grow.spine_apps, Bool.and_eq_true] at hc; exact .eq (none_made a n hc.1 s).1 (none_made b n hc.2 s).1
  | _, _, _, .lt a b, n, hc, s => by simp only [cond, Grow.spine_apps, Bool.and_eq_true] at hc; exact .lt (none_made a n hc.1 s).1 (none_made b n hc.2 s).1
  | _, _, _, .eqN a b, n, hc, s => by simp only [cond, Grow.spine_apps, Bool.and_eq_true] at hc; exact .eqN (none_made a n hc.1 s).1 (none_made b n hc.2 s).1
  | _, _, _, .ltN a b, n, hc, s => by simp only [cond, Grow.spine_apps, Bool.and_eq_true] at hc; exact .ltN (none_made a n hc.1 s).1 (none_made b n hc.2 s).1
theorem none_madeL : ∀ {env xs ws}, EvL P env xs ws → ∀ n, xs.all (bare P N n) = true → (∀ u ∈ env, small u) → Cap.EvL P env xs ws ∧ ∀ u ∈ ws, small u
  | _, _, _, .nil, _, _, _ => ⟨.nil, by simp⟩
  | _, _, _, .cons a b, n, hc, s => by
    simp only [List.all_cons, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made a n hc.1 s; obtain ⟨b1, b2⟩ := none_madeL b n hc.2 s; exact ⟨.cons a1 b1, small_cons hT a2 b2⟩
end
/-! ### The result is as long as what it began with -/
theorem no_bin {n a b z x y ls t1 t2 t3 j k i} (h : binV n a b = some z) : longer P N A (k + 1) i (apps (.c n ls) [t1, t2, t3, j, x, y]) = false := by
  obtain ⟨o1, o2⟩ := bin_ok h; have o := mine hT o1
  have : n = "HAdd.hAdd" ∨ n = "HSub.hSub" ∨ n = "HMul.hMul" ∨ n = "HAnd.hAnd" ∨ n = "HOr.hOr" ∨ n = "HShiftLeft.hShiftLeft" ∨ n = "HShiftRight.hShiftRight" ∨ n = "HXor.hXor" ∨ n = "HDiv.hDiv" ∨ n = "HMod.hMod" := by simpa [bins] using o2
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [longer, Grow.spine_apps, o]; rfl)
/-- of nano's own functions only these make a list or a `Buf` -/
theorem is_put {env f as vs w n i} (a : EvL P env as vs) (h : ExprSpec.prim f vs = some w) (hc : longer P N A (n + 1) i (apps (.c f []) as) = true) :
    (∃ (l : List UInt8) (k : UInt64), f = "put" ∧ vs = [.l l, .w k] ∧ w = .l (l ++ [k.toUInt8]) ∧ args (longer P N A n i) (bare P N deep) (some 0) as = true) ∨ (f = "bnew" ∧ as = [] ∧ vs = [] ∧ w = .b [] ∧ i = none) ∨
    ∃ (l : List UInt64) (k : UInt64), f = "bpush" ∧ vs = [.b l, .w k] ∧ w = .b (l ++ [k]) ∧ args (longer P N A n i) (bare P N deep) (some 0) as = true := by
  have o := mine hT (prim_ok h)
  unfold ExprSpec.prim at h; split at h <;> cases h <;> simp only [longer, Grow.spine_apps, o, Option.isSome, Bool.false_eq_true, if_false] at hc
  all_goals first
    | (simp at hc; done)
    | (cases a; exact .inr (.inl ⟨rfl, rfl, rfl, rfl, by simpa using hc⟩))
    | (cases a with | cons a b => cases b with | cons b d => cases d with | nil => first
        | exact .inl ⟨_, _, rfl, rfl, rfl, by simpa [args] using hc⟩
        | exact .inr (.inr ⟨_, _, rfl, rfl, rfl, by simpa [args] using hc⟩))
theorem last {vs : List V} {k l : Nat} {z : V} (h : vs[k]? = some z) (e : l = vs.length) : vs.reverse[l - 1 - k]? = some z := by
  subst e; have := (List.getElem?_eq_some_iff.1 h).1; rw [List.getElem?_reverse (by omega), show vs.length - 1 - (vs.length - 1 - k) = k by omega]; exact h
/-- variable `i` is not longer than `w` -/
def Within (env : List V) (i : Option Nat) (w : V) : Prop := ∀ j u, i = some j → env[j]? = some u → size u ≤ size w
theorem Within.up {env i w u} (h : Within (u :: env) (i.map (· + 1)) w) : Within env i w := fun j z hj hz => by subst hj; exact h (j + 1) z rfl hz
mutual
theorem grows : ∀ {env x w}, Ev P env x w → ∀ n i, longer P N A n i x = true → Within env i w
  | _, _, _, h, 0, _, hc => by cases hc
  | _, _, _, .bv h, n + 1, i, hc => by
    simp only [longer, spine, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq] at hc; intro j u hj hu; subst hj; rcases hc with hc | hc
    · cases hc
    · cases hc; rw [h] at hu; cases hu; exact Nat.le_refl _
  | _, _, _, .lt a b, n + 1, i, hc => by
    simp only [longer, spine, Bool.and_eq_true, Bool.or_eq_true] at hc; rcases hc with hc | hc
    · exact (grows b n _ hc.2).up hT
    · exact fun j u hj hu => Nat.le_trans (grows a n i hc.1 j u hj hu) (grows b n (some 0) hc.2 0 _ rfl rfl)
  | _, _, _, .iteT c t, n + 1, i, hc => by simp only [longer, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; exact grows t n i hc.2.1
  | _, _, _, .iteF c t, n + 1, i, hc => by simp only [longer, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; exact grows t n i hc.2.2
  | _, _, _, .natZ a b, n + 1, i, hc => by simp only [longer, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; exact grows b n i hc.2.1
  | _, _, _, .natS a b, n + 1, i, hc => by simp only [longer, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; exact (grows b n _ hc.2.2).up hT
  | _, _, _, .nil, n + 1, i, hc => by
    simp only [longer, spine, mine hT (n := "List.nil") rfl, Option.isSome, Bool.false_eq_true, if_false, List.nil_append, decide_eq_true_eq] at hc; subst hc; exact fun j u hj => by cases hj
  | _, _, _, .litU, n + 1, i, hc => by simp [longer, Grow.spine_apps, mine hT (n := "OfNat.ofNat") rfl] at hc
  | _, _, _, .litN, n + 1, i, hc => by simp [longer, Grow.spine_apps, mine hT (n := "OfNat.ofNat") rfl] at hc
  | _, _, _, .mk a b, n + 1, i, hc => by simp [longer, Grow.spine_apps, mine hT (n := "Prod.mk") rfl] at hc
  | _, _, _, .cases a b, n + 1, i, hc => by
    simp only [longer, Grow.spine_apps, mine hT (n := "Prod.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; exact fun j u hj hu => by subst hj; exact grows b n _ hc.2 (j + 2) u rfl hu
  | _, _, _, .bin h a b, n + 1, i, hc => by rw [no_bin hT h] at hc; cases hc
  | _, _, _, .prim a h, n + 1, i, hc => by
    have ga := growsL a n i 0; obtain ⟨l, k, rfl, rfl, rfl, a1⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨l, k, rfl, rfl, rfl, a1⟩ := is_put hT a h hc
    case inr.inl => exact fun j u hj => by cases hj
    all_goals exact fun j u hj hu => by have := ga a1 _ rfl j u hj hu; simp only [size, List.length_append, List.length_singleton] at *; omega
  | _, _, _, .call a h1 h2 b, n + 1, i, hc => by
    simp only [longer, Grow.spine_apps, h1, Option.isSome_some, if_true] at hc; split at hc
    · rename_i l k ht; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨b', g2, g3⟩ := body' hT h1 ht; have e := evL_len a; rw [hc.1, e, h2] at g2; cases g2
      rcases hc.2.1 with r | r
      · subst r; exact fun j u hj => by cases hj
      · cases k with
        | none => cases r
        | some k =>
          have r := of_decide_eq_true r; have q := growsL a n i k hc.2.2; have kl : k < _ := Nat.lt_of_lt_of_eq r (hc.1.trans e); have hz := List.getElem?_eq_getElem kl
          exact fun j u hj hu => Nat.le_trans (q _ hz j u hj hu) (grows b deep _ g3 _ _ rfl (last hT hz (by omega)))
    · cases hc
theorem growsL : ∀ {env xs ws}, EvL P env xs ws → ∀ n i k, args (longer P N A n i) (bare P N deep) (some k) xs = true → ∀ z, ws[k]? = some z → Within env i z
  | _, _, _, .nil, _, _, _, _, _, hz => by simp at hz
  | _, _, _, .cons a b, n, i, 0, hc, z, hz => by simp only [args, Bool.and_eq_true] at hc; cases hz; exact grows a n i hc.1
  | _, _, _, .cons a b, n, i, k + 1, hc, z, hz => by simp only [args, Bool.and_eq_true] at hc; exact growsL b n i k hc.2 z hz
end
/-! ### If the output is not over the limit, nothing is -/
mutual
theorem keeps : ∀ {env x w}, Ev P env x w → ∀ n i, longer P N A n i x = true → (∀ u ∈ env, small u) → size w ≤ 2 ^ 21 → Cap.Ev P env x w ∧ small w
  | _, _, _, h, 0, _, hc, _, _ => by cases hc
  | _, _, _, .bv h, n + 1, i, hc, s, _ => ⟨.bv h, s _ (List.mem_of_getElem? h)⟩
  | _, _, _, .lt a b, n + 1, i, hc, s, hw => by
    simp only [longer, spine, Bool.and_eq_true, Bool.or_eq_true] at hc; rcases hc with hc | hc
    · obtain ⟨a1, a2⟩ := none_made hT a deep hc.1 s; obtain ⟨b1, b2⟩ := keeps b n _ hc.2 (small_cons hT a2 s) hw; exact ⟨.lt a1 b1, b2⟩
    · obtain ⟨a1, a2⟩ := keeps a n i hc.1 s (Nat.le_trans (grows hT b n (some 0) hc.2 0 _ rfl rfl) hw); obtain ⟨b1, b2⟩ := keeps b n _ hc.2 (small_cons hT a2 s) hw; exact ⟨.lt a1 b1, b2⟩
  | _, _, _, .iteT c t, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := keeps t n i hc.2.1 s hw; exact ⟨.iteT (none_madeB hT c deep hc.1 s) a1, a2⟩
  | _, _, _, .iteF c t, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, mine hT (n := "ite") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := keeps t n i hc.2.2 s hw; exact ⟨.iteF (none_madeB hT c deep hc.1 s) a1, a2⟩
  | _, _, _, .natZ a b, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨b1, b2⟩ := keeps b n i hc.2.1 s hw; exact ⟨.natZ (none_made hT a deep hc.1 s).1 b1, b2⟩
  | _, _, _, .natS a b, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, mine hT (n := "Nat.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨b1, b2⟩ := keeps b n _ hc.2.2 (small_cons hT (u := .n _) trivial s) hw; exact ⟨.natS (none_made hT a deep hc.1 s).1 b1, b2⟩
  | _, _, _, .nil, n + 1, _, _, _, _ => ⟨.nil, by simp [small]⟩
  | _, _, _, .litU, n + 1, _, _, _, _ => ⟨.litU, trivial⟩
  | _, _, _, .litN, n + 1, _, _, _, _ => ⟨.litN, trivial⟩
  | _, _, _, .mk a b, n + 1, i, hc, _, _ => by simp [longer, Grow.spine_apps, mine hT (n := "Prod.mk") rfl] at hc
  | _, _, _, .cases a b, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, mine hT (n := "Prod.casesOn") rfl, Option.isSome, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
    obtain ⟨a1, a2, a3⟩ := none_made hT a deep hc.1 s; obtain ⟨b1, b2⟩ := keeps b n _ hc.2 (small_cons hT a3 (small_cons hT a2 s)) hw; exact ⟨.cases a1 b1, b2⟩
  | _, _, _, .bin h a b, n + 1, i, hc, _, _ => by rw [no_bin hT h] at hc; cases hc
  | _, _, _, .prim a h, n + 1, i, hc, s, hw => by
    have ga := keepsL a n i (some 0); obtain ⟨l, k, rfl, rfl, rfl, a1⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨l, k, rfl, rfl, rfl, a1⟩ := is_put hT a h hc
    case inl =>
      simp only [size, List.length_append, List.length_singleton] at hw
      exact ⟨.prim (ga a1 s (fun j z hj hz => by cases hj; cases hz; simp only [size]; omega)).1 rfl (.put (show _ < 2 ^ 21 by omega)), by simp only [small, List.length_append, List.length_singleton]; omega⟩
    case inr.inl =>
      exact ⟨.prim .nil rfl (.no (by decide) (by decide) (by decide) (by decide)), trivial⟩
    case inr.inr =>
      simp only [size, List.length_append, List.length_singleton] at hw
      exact ⟨.prim (ga a1 s (fun j z hj hz => by cases hj; cases hz; simp only [size]; omega)).1 rfl (.push (show _ < 2 ^ 21 by omega)), trivial⟩
  | _, _, _, .call a h1 h2 b, n + 1, i, hc, s, hw => by
    simp only [longer, Grow.spine_apps, h1, Option.isSome_some, if_true] at hc; split at hc
    · rename_i l k ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨b', g2, g3⟩ := body' hT h1 ht; have e := evL_len a; rw [hc.1, e, h2] at g2; cases g2
      obtain ⟨a1, a2⟩ := keepsL a n i k hc.2.2 s fun j z hj hz => by
        subst hj; have := (List.getElem?_eq_some_iff.1 hz).1; exact Nat.le_trans (grows hT b deep _ g3 _ z rfl (last hT hz (by omega))) hw
      obtain ⟨b1, b2⟩ := keeps b deep _ g3 (fun u hu => a2 u (List.mem_reverse.1 hu)) hw; exact ⟨.call a1 h1 h2 b1, b2⟩
    · cases hc
theorem keepsL : ∀ {env xs ws}, EvL P env xs ws → ∀ n i k, args (longer P N A n i) (bare P N deep) k xs = true → (∀ u ∈ env, small u) → (∀ j z, k = some j → ws[j]? = some z → size z ≤ 2 ^ 21) → Cap.EvL P env xs ws ∧ ∀ u ∈ ws, small u
  | _, _, _, .nil, _, _, _, _, _, _ => ⟨.nil, by simp⟩
  | _, _, _, .cons a b, n, i, some 0, hc, s, hz => by
    simp only [args, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := keeps a n i hc.1 s (hz 0 _ rfl rfl); obtain ⟨b1, b2⟩ := keepsL b n i none hc.2 s (fun j z hj => by cases hj); exact ⟨.cons a1 b1, small_cons hT a2 b2⟩
  | _, _, _, .cons a b, n, i, some (k + 1), hc, s, hz => by
    simp only [args, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made hT a deep hc.1 s; obtain ⟨b1, b2⟩ := keepsL b n i (some k) hc.2 s (fun j z hj h => by cases hj; exact hz (k + 1) z rfl h); exact ⟨.cons a1 b1, small_cons hT a2 b2⟩
  | _, _, _, .cons a b, n, i, none, hc, s, hz => by
    simp only [args, Bool.and_eq_true] at hc; obtain ⟨a1, a2⟩ := none_made hT a deep hc.1 s; obtain ⟨b1, b2⟩ := keepsL b n i none hc.2 s (fun j z hj => by cases hj); exact ⟨.cons a1 b1, small_cons hT a2 b2⟩
end
/-- **if the output is not over nano's limit, no list of the program is** -/
theorem fits {src : List UInt8} {o} {x : List UInt8} {f : List UInt8 → List UInt8} (read : emitXs src = .ok o) (hP : P = progOf o) (hv : Ev P [.l x] mainX (.l (f x))) (hx : x.length < 2 ^ 64)
    (hc : longer P N A 9 none mainX = true) (out : (f x).length ≤ 2 ^ 21) : NoCap src x := by
  subst hP; exact noCap_of read hx (keeps hT hv 9 none hc (fun u hu => by cases List.mem_singleton.1 hu; exact hx) out).1
end
/-- `NoCap` for the program that nano's proof tool made, from the two tables; `h`: the output is not over the limit -/
macro "keep " n:term:max a:term:max x:term:max hx:term:max h:term:max : tactic => `(tactic| exact fits (N := $n) (A := $a) (by decide +kernel) $(Lean.mkIdent `NanoUser.nano.reads) rfl ($(Lean.mkIdent `NanoUser.nano.computes) $x) (Nat.lt_of_le_of_lt $hx (by decide)) (by decide +kernel) $h)
end Keep
