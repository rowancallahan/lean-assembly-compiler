/- Nano/Expr/DdLow: **every `ite` the emitter writes has the emitter's decision term** (`emit_dd`): the check `ddAllB` of `emitXs` never fails.
The decision term of a `<` holds the operands with their leading unused `let`s dropped (`X.dropHead`), so the work is to show that dropping a `let` (lowering the
variables above it) keeps the property. -/
import Nano.Expr.ExprSpec
import Nano.Parser.ParInduct
namespace ExprSpec
open ParSpec

/-- lower the variables above `k` (used only where `k` does not occur) -/
abbrev low (k : Nat) (e : X) : X := X.inst (.bv 0) k e

theorem uses_low_lt : ∀ (e : X) (j k : Nat), j < k → e.uses k = false → (low k e).uses j = e.uses j
  | .bv i, j, k, hj, h => by
    simp only [X.uses, decide_eq_false_iff_not] at h
    simp only [low, X.inst, h, ite_false, X.uses]; split <;> simp <;> omega
  | .c _ _, _, _, _, _ | .nat _, _, _, _, _ => rfl
  | .app f a, j, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_lt f j k hj h.1, uses_low_lt a j k hj h.2]
  | .lam t b, j, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_lt t j k hj h.1, uses_low_lt b (j + 1) (k + 1) (by omega) h.2]
  | .pi t b, j, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_lt t j k hj h.1, uses_low_lt b (j + 1) (k + 1) (by omega) h.2]
  | .lt nd t v b, j, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_lt t j k hj h.1.1, uses_low_lt v j k hj h.1.2, uses_low_lt b (j + 1) (k + 1) (by omega) h.2]

theorem uses_low_ge : ∀ (e : X) (i k : Nat), i ≤ k → e.uses i = false → (low i e).uses k = e.uses (k + 1)
  | .bv j, i, k, hj, h => by
    simp only [X.uses, decide_eq_false_iff_not] at h
    simp only [low, X.inst, h, ite_false, X.uses]; split <;> simp <;> omega
  | .c _ _, _, _, _, _ | .nat _, _, _, _, _ => rfl
  | .app f a, i, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_ge f i k hj h.1, uses_low_ge a i k hj h.2]
  | .lam t b, i, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_ge t i k hj h.1, uses_low_ge b (i + 1) (k + 1) (by omega) h.2]
  | .pi t b, i, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_ge t i k hj h.1, uses_low_ge b (i + 1) (k + 1) (by omega) h.2]
  | .lt nd t v b, i, k, hj, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at h
    simp only [low, X.inst, X.uses]; rw [uses_low_ge t i k hj h.1.1, uses_low_ge v i k hj h.1.2, uses_low_ge b (i + 1) (k + 1) (by omega) h.2]

theorem low_low : ∀ (e : X) (i k : Nat), i ≤ k → e.uses i = false → e.uses (k + 1) = false → low i (low (k + 1) e) = low k (low i e)
  | .bv j, i, k, hj, h, h' => by
    simp only [X.uses, decide_eq_false_iff_not] at h h'
    simp only [low, X.inst, h, h', ite_false]
    by_cases h1 : j < k + 1 <;> by_cases h2 : j < i <;> simp only [h1, h2, ite_true, ite_false, X.inst] <;> (repeat' split) <;> first | omega | (congr 1; omega) | rfl
  | .c _ _, _, _, _, _, _ | .nat _, _, _, _, _, _ => rfl
  | .app f a, i, k, hj, h, h' => by
    simp only [X.uses, Bool.or_eq_false_iff] at h h'
    have h1 := low_low f i k hj h.1 h'.1; have h2 := low_low a i k hj h.2 h'.2
    simp only [low, X.inst] at h1 h2 ⊢; rw [h1, h2]
  | .lam t b, i, k, hj, h, h' => by
    simp only [X.uses, Bool.or_eq_false_iff] at h h'
    have h1 := low_low t i k hj h.1 h'.1; have h2 := low_low b (i + 1) (k + 1) (by omega) h.2 h'.2
    simp only [low, X.inst] at h1 h2 ⊢; rw [h1, h2]
  | .pi t b, i, k, hj, h, h' => by
    simp only [X.uses, Bool.or_eq_false_iff] at h h'
    have h1 := low_low t i k hj h.1 h'.1; have h2 := low_low b (i + 1) (k + 1) (by omega) h.2 h'.2
    simp only [low, X.inst] at h1 h2 ⊢; rw [h1, h2]
  | .lt nd t v b, i, k, hj, h, h' => by
    simp only [X.uses, Bool.or_eq_false_iff] at h h'
    have h1 := low_low t i k hj h.1.1 h'.1.1; have h2 := low_low v i k hj h.1.2 h'.1.2; have h3 := low_low b (i + 1) (k + 1) (by omega) h.2 h'.2
    simp only [low, X.inst] at h1 h2 h3 ⊢; rw [h1, h2, h3]

theorem uses_drop : ∀ (e : X) (k : Nat), e.uses k = false → e.dropHead.uses k = false
  | .lt nd t v b, k, h => by
    simp only [X.dropHead]
    split
    · exact h
    · rename_i h0
      simp only [X.uses, Bool.or_eq_false_iff] at h
      rw [Bool.not_eq_true] at h0
      exact (uses_low_ge _ 0 k (Nat.zero_le _) (uses_drop b 0 h0)).trans (uses_drop b (k + 1) h.2)
  | .bv _, _, h | .c _ _, _, h | .nat _, _, h | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => h

theorem low_drop : ∀ (e : X) (k : Nat), e.uses k = false → (low k e).dropHead = low k e.dropHead
  | .lt nd t v b, k, h => by
    have h' := h
    simp only [X.uses, Bool.or_eq_false_iff] at h
    have h1 : (low (k + 1) b).uses 0 = b.uses 0 := uses_low_lt b 0 (k + 1) (by omega) h.2
    show (X.lt nd (low k t) (low k v) (low (k + 1) b)).dropHead = _
    simp only [X.dropHead, h1]
    split
    · rfl
    · rename_i h0
      rw [Bool.not_eq_true] at h0
      rw [low_drop b (k + 1) h.2]
      exact low_low _ 0 k (Nat.zero_le _) (uses_drop b 0 h0) (uses_drop b (k + 1) h.2)
  | .bv i, k, h => by simp only [X.uses, decide_eq_false_iff_not] at h; simp only [low, X.inst, h, ite_false, X.dropHead]
  | .c _ _, _, _ | .nat _, _, _ | .app _ _, _, _ | .lam _ _, _, _ | .pi _ _, _, _ => rfl

theorem shape_low {c dd : X} {k : Nat} (h : ddShapeB c dd = true) (hc : c.uses k = false) : ddShapeB (low k c) (low k dd) = true := by
  unfold ddShapeB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    simp only [X.uses, Bool.or_eq_false_iff] at hc
    simp only [low, X.inst, ddShapeB, h1, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    exact ⟨(low_drop _ k hc.1.2).symm, (low_drop _ k hc.2).symm⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [low, X.inst, ddShapeB]
  · cases h

theorem low_head {k : Nat} {e : X} {n : String} {ls : List Nat} (hu : e.uses k = false) (h : low k e = .c n ls) : e = .c n ls := by
  cases e <;> simp only [low, X.inst] at h <;> first | cases h; done | exact h | skip
  simp only [X.uses, decide_eq_false_iff_not] at hu; simp only [hu, ite_false] at h; split at h <;> cases h
theorem low_appd {k : Nat} {e f a : X} (hu : e.uses k = false) (h : low k e = .app f a) : ∃ f' a', e = .app f' a' ∧ low k f' = f ∧ low k a' = a ∧ f'.uses k = false := by
  cases e <;> simp only [low, X.inst] at h <;> try (cases h; done)
  · simp only [X.uses, decide_eq_false_iff_not] at hu; simp only [hu, ite_false] at h; split at h <;> cases h
  · simp only [X.app.injEq] at h; simp only [X.uses, Bool.or_eq_false_iff] at hu; exact ⟨_, _, rfl, h.1, h.2, hu.1⟩

theorem dd_low : ∀ (e : X) (k : Nat), e.uses k = false → ddAllB e = true → ddAllB (low k e) = true
  | .bv i, k, h, _ => by simp only [X.uses, decide_eq_false_iff_not] at h; simp only [low, X.inst, h, ite_false]; rfl
  | .c _ _, _, _, h | .nat _, _, _, h => h
  | .pi _ _, _, _, _ => rfl
  | .lam t b, k, hu, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu; simp only [ddAllB] at h
    exact dd_low b (k + 1) hu.2 h
  | .lt nd t v b, k, hu, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu; simp only [ddAllB, Bool.and_eq_true] at h
    simp only [low, X.inst, ddAllB, Bool.and_eq_true]; exact ⟨dd_low v k hu.1.2 h.1, dd_low b (k + 1) hu.2 h.2⟩
  | .app f a, k, hu, h => by
    by_cases hp : ∃ ls T c dd t, f = .app (.app (.app (.app (.c "ite" ls) T) c) dd) t
    · obtain ⟨ls, T, c, dd, t, rfl⟩ := hp
      rw [ddAllB.eq_1] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      simp only [X.uses, Bool.or_eq_false_iff] at hu
      obtain ⟨⟨⟨⟨⟨_, u1⟩, u2⟩, u3⟩, u4⟩, u5⟩ := hu
      show ddAllB (.app (.app (.app (.app (.app (.c "ite" ls) (low k T)) (low k c)) (low k dd)) (low k t)) (low k a)) = true
      rw [ddAllB.eq_1]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨shape_low h1 u2, dd_low T k u1 h2⟩, dd_low c k u2 h3⟩, dd_low dd k u3 h4⟩, dd_low t k u4 h5⟩, dd_low a k u5 h6⟩
    · rw [ddAllB.eq_2 _ _ (fun ls T c dd t hh => hp ⟨ls, T, c, dd, t, hh⟩)] at h
      simp only [Bool.and_eq_true] at h
      simp only [X.uses, Bool.or_eq_false_iff] at hu
      show ddAllB (.app (low k f) (low k a)) = true
      rw [ddAllB.eq_2]
      · simp only [Bool.and_eq_true]; exact ⟨dd_low f k hu.1 h.1, dd_low a k hu.2 h.2⟩
      · intro ls T c dd t hh
        obtain ⟨f1, a1, rfl, h1, _, u1⟩ := low_appd hu.1 hh
        obtain ⟨f2, a2, rfl, h2, _, u2⟩ := low_appd u1 h1
        obtain ⟨f3, a3, rfl, h3, _, u3⟩ := low_appd u2 h2
        obtain ⟨f4, a4, rfl, h4, _, u4⟩ := low_appd u3 h3
        have := low_head u4 h4; subst this
        exact hp ⟨_, _, _, _, _, rfl⟩

theorem dd_drop : ∀ (e : X), ddAllB e = true → ddAllB e.dropHead = true
  | .lt nd t v b, h => by
    simp only [X.dropHead]
    split
    · exact h
    · rename_i h0
      rw [Bool.not_eq_true] at h0
      simp only [ddAllB, Bool.and_eq_true] at h
      exact dd_low _ 0 (uses_drop b 0 h0) (dd_drop b h.2)
  | .bv _, h | .c _ _, h | .nat _, h | .app _ _, h | .lam _ _, h | .pi _ _, h => h

/-! ## the emitter -/
/-- the head constant of an application -/
def hd : X → Option String | .app f _ => hd f | .c n _ => some n | _ => none
theorem hd_apps : ∀ (zs : List X) (f : X), hd (apps f zs) = hd f
  | [], _ => rfl
  | z :: zs, f => hd_apps zs (.app f z)

theorem dd_apps {n : String} (hn : n ≠ "ite") : ∀ (xs : List X) (f : X), (∀ x ∈ xs, ddAllB x = true) → ddAllB f = true → hd f = some n → ddAllB (apps f xs) = true
  | [], f, _, hf, _ => hf
  | x :: xs, f, hx, hf, hh => by
    refine dd_apps hn xs (.app f x) (fun y hy => hx y (by simp [hy])) ?_ hh
    rw [ddAllB.eq_2 _ _ (fun ls T c dd t h => by rw [h] at hh; simp only [hd, Option.some.injEq] at hh; exact hn hh.symm)]; simp [hf, hx x (by simp)]

/-- an application of a constant other than `ite` -/
theorem dd_app {n : String} {ls : List Nat} {xs : List X} (hn : n ≠ "ite") (h : ∀ x ∈ xs, ddAllB x = true) : ddAllB (apps (.c n ls) xs) = true :=
  dd_apps hn xs _ h rfl rfl

theorem dd_shTy : ∀ s : Sh, ddAllB (shTy s) = true
  | .uw | .bf | .nt | .ls | .b8 | .big | .w32 | .huge | .any => rfl
  | .p a b => dd_app (by decide) (by simp [dd_shTy a, dd_shTy b])

theorem dd_iteC {r : Sh} {n : Bool} {cmp : Nat} {a b t e : X} (ha : ddAllB a = true) (hb : ddAllB b = true) (ht : ddAllB t = true) (he : ddAllB e = true) :
    ddAllB (iteC r n cmp a b t e) = true := by
  have hT : ddAllB (if n = true then X.c "Nat" [] else U) = true := by cases n <;> rfl
  unfold iteC
  simp only
  split
  · have hq : ddAllB (apps (.c "BEq.beq" [0]) [if n = true then X.c "Nat" [] else U, if n = true then apps (.c "instBEqOfDecidableEq" [0])
        [if n = true then X.c "Nat" [] else U, .c "instDecidableEqNat" []] else beqInstU, a, b]) = true := by
      refine dd_app (by decide) (fun x hx => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hT
      · cases n <;> rfl
      · exact ha
      · exact hb
    show ddAllB (.app (.app (.app (.app (.app (.c "ite" [1]) _) _) _) _) _) = true
    rw [ddAllB.eq_1]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by simp [apps, ddShapeB], dd_shTy r⟩, ?_⟩, ?_⟩, ht⟩, he⟩
    · exact dd_app (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> first | exact hq | rfl)
    · exact dd_app (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> first | exact hq | rfl)
  · show ddAllB (.app (.app (.app (.app (.app (.c "ite" [1]) _) _) _) _) _) = true
    rw [ddAllB.eq_1]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by cases n <;> simp [apps, ddShapeB], dd_shTy r⟩, ?_⟩, ?_⟩, ht⟩, he⟩
    · refine dd_app (by decide) (fun x hx => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hT
      · rfl
      · exact ha
      · exact hb
    · refine dd_app (by cases n <;> decide) (fun x hx => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact dd_drop _ ha
      · exact dd_drop _ hb

theorem dd_ite {r : Sh} {n : Bool} {cmp : Nat} {a b t e : X} (ha : ddAllB a = true) (hb : ddAllB b = true) (ht : ddAllB t = true) (he : ddAllB e = true) :
    ddAllB (iteX r n cmp a b t e) = true := by
  unfold iteX; split
  · exact dd_iteC hb ha ht he
  · exact dd_iteC ha hb ht he

theorem dd_binN {op : Nat} {a b : X} (ho : NatOp op) (ha : ddAllB a = true) (hb : ddAllB b = true) : ddAllB (binN op a b) = true := by
  rcases ho with rfl | rfl | rfl | rfl | rfl <;>
    (refine dd_app (by decide) (fun x hx => ?_)
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact ha | exact hb)

theorem dd_bin {op : Nat} {a b : X} (ho : OpTab.OpOk op) (ha : ddAllB a = true) (hb : ddAllB b = true) : ddAllB (binX op a b) = true := by
  have h1 : (OpTab.row op).lc.1 ≠ "ite" ∧ (OpTab.row op).lc.2.1 ≠ "ite" := by
    revert ho; unfold OpTab.OpOk; intro ho; have : op < 11 := by omega
    revert ho; revert this; revert op; decide
  unfold binX
  refine dd_app h1.1 (fun x hx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact dd_app h1.2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> rfl)
  · exact ha
  · exact hb

theorem inps_dd {bs : Bs} : ∀ {ps : List Ps} {xs : List X}, inps bs ps = some xs → ∀ x ∈ xs, ddAllB x = true
  | [], xs, h => by simp only [inps, Option.some.injEq] at h; subst h; simp
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, h3⟩ := h; cases h3
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h1
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact inps_dd h2 x hx
  | .fuel :: _, _, h | .sh _ :: _, _, h => by simp [inps] at h

theorem inpX_dd {bs : Bs} {x : X} (h : inpX bs = some x) : ddAllB x = true := by obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM g = some ys → ∀ y ∈ ys, ∃ q ∈ l, g q = some y
  | [], ys, h => by simp at h; subst h; simp
  | q :: l, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    intro y hy; rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨q, by simp, h1⟩
    · obtain ⟨r, h3, h4⟩ := mapM_mem h2 y hy; exact ⟨r, by simp [h3], h4⟩

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : α} (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; cases h

section
variable {cx : Cx} (hd1 : ∀ d ∈ cx.defs, nameS d.name ≠ "ite") (hd2 : cx.self.1 ≠ "ite")
include hd1 hd2
mutual
theorem emit_dd : ∀ (a : Na) (bs : Bs) (exp : Option Sh) (x : X) (sh : Option Sh), emit cx bs exp a = some (x, sh) → ddAllB x = true
  | .const v, bs, exp, x, sh, h => by
    simp only [emit, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    cases exp with
    | none => rfl
    | some s => cases s <;> rfl
  | .loc s w, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, s1⟩, _, h⟩ := h
    simp only at h; split at h <;> cases h; rfl
  | .bin op a b, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, ⟨x2, s2⟩, h2, h⟩ := h
    simp only at h; split at h
    · rename_i ho; cases h; exact dd_bin ho.2.2 (emit_dd a _ _ _ _ h1) (emit_dd b _ _ _ _ h2)
    · cases h
  | .nat op a b, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, ⟨x2, s2⟩, h2, h⟩ := h
    simp only at h; split at h
    · rename_i ho; cases h; exact dd_binN ho.2.2 (emit_dd a _ _ _ _ h1) (emit_dd b _ _ _ _ h2)
    · cases h
  | .ite c a b t e, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, ⟨x2, s2⟩, h2, ⟨x3, s3⟩, h3, ⟨x4, s4⟩, h4, r, _, h⟩ := h
    have d1 := emit_dd a _ _ _ _ h1; have d2 := emit_dd b _ _ _ _ h2; have d3 := emit_dd t _ _ _ _ h3; have d4 := emit_dd e _ _ _ _ h4
    obtain ⟨-, h⟩ := ite_some h
    cases h; exact dd_ite d1 d2 d3 d4
  | .letE pr s w v b, bs, exp, x, sh, h => by
    simp only [emit] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, vsh, _, h⟩ := h
    have d1 := emit_dd v _ _ _ _ h1
    simp only at h
    split at h
    · cases h
    split at h
    · split at h
      · obtain ⟨⟨x2, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        have d2 := emit_dd b _ _ _ _ h2
        obtain ⟨R, _, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h; split at h
        · cases h
          refine dd_app (by decide) (fun y hy => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact dd_shTy _
          · exact dd_shTy _
          · exact dd_shTy _
          · exact d1
          · exact d2
        · cases h
      · cases h
    · obtain ⟨⟨x2, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      have d2 := emit_dd b _ _ _ _ h2
      cases h; simp [ddAllB, d1, d2]
  | .pair [], _, _, _, _, h => by simp [emit] at h
  | .pair [_], _, _, _, _, h => by simp [emit] at h
  | .pair (_ :: _ :: _ :: _), _, _, _, _, h => by simp [emit] at h
  | .pair [a, b], bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, ⟨x2, s2⟩, h2, A, _, B, _, h⟩ := h
    have d1 := emit_dd a _ _ _ _ h1; have d2 := emit_dd b _ _ _ _ h2
    simp only at h; split at h
    · cases h; exact dd_app (by decide) (by simp [dd_shTy, d1, d2])
    · cases h
  | .call i as, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    have hn := hd1 d (List.mem_of_getElem? hd)
    split at h
    · split at h
      · cases h
      · exact self_dd as _ _ hn _ _ h
    · obtain ⟨xs, h1, h⟩ := Option.bind_eq_some_iff.1 h
      cases h; exact dd_app hn (fun y hy => args_dd as _ _ _ h1 y (mv_mem.1 hy))
  | .nil l, _, _, x, _, h => by
    simp only [emit, Option.some.injEq] at h; cases l <;> cases h <;> rfl
  | .prim p as, bs, exp, x, sh, h => by
    simp only [emit] at h
    split at h
    · cases h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨xs, h1, h⟩ := h
      cases h
      refine dd_app ?_ (args_dd as _ _ _ h1)
      unfold primInfo; split <;> decide
  | .blt p as, bs, exp, x, sh, h => by
    simp only [emit] at h
    split at h
    · cases h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨xs, h1, h⟩ := h
      cases h
      refine dd_app ?_ (args_dd as _ _ _ h1)
      unfold primInfo; split <;> decide
  | .con _ e, bs, exp, x, sh, h => by
    simp only [emit, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, h⟩ := h
    simp only at h; split at h
    · cases h; exact emit_dd e _ _ _ _ h1
    · cases h
  | .loop _ _, _, _, _, _, h => by simp [emit] at h
  | .cont e, bs, exp, x, sh, h => by
    rw [emit.eq_def] at h
    simp only at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨fi, _, h⟩ := h
    split at h
    · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨x1, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have d1 := emit_dd e _ _ _ _ h1
      simp only at h; split at h
      · cases h
      obtain ⟨xs, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      refine dd_app hd2 (fun y hy => ?_)
      rcases List.mem_cons.1 (mv_mem.1 hy) with rfl | hy
      · rfl
      · obtain ⟨q, _, h3⟩ := mapM_mem h2 y hy
        split at h3
        · exact inpX_dd h3
        · cases h3; exact d1
    · split at h
      · rename_i cs
        obtain ⟨xs, h2, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        refine dd_app hd2 (fun y hy => ?_)
        rcases List.mem_cons.1 (mv_mem.1 hy) with rfl | hy
        · rfl
        · exact args_dd cs _ _ _ h2 y hy
      · cases h
theorem args_dd : ∀ (as : List Na) (ps : List Ps) (bs : Bs) (xs : List X), args cx bs ps as = some xs → ∀ x ∈ xs, ddAllB x = true
  | [], ps, bs, xs, h => by simp only [args] at h; exact inps_dd h
  | a :: as, ps, bs, xs, h => by
    simp only [args] at h
    split at h
    · rename_i n p ps' _
      have key : ∃ ix, ddAllB ix = true ∧ ((emit cx bs (some (psSh p)) a).bind fun y => if y.2 ≠ some (psSh p) then none else
          (args cx bs ps' as).bind fun z => some (List.replicate n ix ++ y.1 :: z)) = some xs := by
        simp only [bind] at h
        split at h
        · exact ⟨_, rfl, h⟩
        · obtain ⟨ix, h1, h⟩ := Option.bind_eq_some_iff.1 h; exact ⟨ix, inpX_dd h1, h⟩
      obtain ⟨ix, h0, h⟩ := key
      obtain ⟨⟨x1, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have d1 := emit_dd a _ _ _ _ h1
      simp only at h; split at h
      · cases h
      obtain ⟨zs, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · rw [(List.mem_replicate.1 hy).2]; exact h0
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact d1
        · exact args_dd as _ _ _ h2 y hy
    · cases h
theorem self_dd : ∀ (as : List Na) (bs : Bs) (d : DefI), nameS d.name ≠ "ite" → ∀ (x : X) (sh : Option Sh), emitSelf cx bs d as = some (x, sh) → ddAllB x = true
  | [], _, _, _, _, _, h => by simp [emitSelf] at h
  | a0 :: rest, bs, d, hn, x, sh, h => by
    simp only [emitSelf] at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨fi, _, b, _, h⟩ := h
    split at h
    · cases h
    obtain ⟨xs, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine dd_app hn (fun y hy => ?_)
    rcases List.mem_cons.1 (mv_mem.1 hy) with rfl | hy
    · rfl
    · exact args_dd rest _ _ _ h1 y hy
end
end

theorem dd_lamX : ∀ (ps : List Ps) (b : X), ddAllB b = true → ddAllB (lamX ps b) = true
  | [], _, h => h
  | _ :: ps, b, h => dd_lamX ps b h

theorem emitDef_dd {ds : List DefI} {di : DefI} {b : Na} {t v : X} (hn : ∀ d ∈ ds, nameS d.name ≠ "ite") (hi : di ∈ ds)
    (h : emitDef ds di b = some (t, v)) : ddAllB v = true := by
  unfold emitDef at h
  split at h
  · split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, ⟨x2, s2⟩, h2, h⟩ := h
    have d1 := emit_dd hn (hn di hi) _ _ _ _ _ h1; have d2 := emit_dd hn (hn di hi) _ _ _ _ _ h2
    simp only at h; split at h
    · cases h
      refine dd_lamX _ _ (dd_app (by decide) (fun y hy => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact dd_shTy _
      · rfl
      · exact d1
      · exact d2
    · cases h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, s1⟩, h1, h⟩ := h
    have d1 := emit_dd hn (hn di hi) _ _ _ _ _ h1
    simp only at h; split at h
    · cases h; exact dd_lamX _ _ d1
    · cases h

theorem emitAll_dd {ds : List DefI} (hn : ∀ d ∈ ds, nameS d.name ≠ "ite") : ∀ (as : List DefA) (i : Nat) (st : Sd) (o : List (String × X × X)),
    emitAll ds i as st = some o → (o.all fun e => ddAllB e.2.2) = true
  | [], _, st, o, h => by
    rw [emitAll.eq_def] at h; split at h <;> simp_all
  | da :: as, i, st, o, h => by
    simp only [emitAll] at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, st'⟩, _, di, h2, ⟨t, v⟩, h3, r, h4, h5⟩ := h
    cases h5
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨emitDef_dd hn (List.mem_of_getElem? h2) h3, emitAll_dd hn as _ _ _ h4⟩

end ExprSpec
