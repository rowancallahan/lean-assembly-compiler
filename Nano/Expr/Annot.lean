/- Nano/Expr/Annot: what `annot` (ExprSpec) makes of a primitive, of `a &&& b` and of a pair: the node itself, or `rd`, `len`, `len'` of a built list (`bltNd`). -/
import Nano.Expr.ExprSpec
namespace ExprSpec
open ParSpec

theorem annot_prim {p : Nat} (h : p ≠ 5 ∧ p < 11) (as : List Nd) (st : Sd) :
    annot (.prim p as) st = (annotL as st).map fun x => (.prim p x.1, x.2) := by
  rw [annot.eq_def]; split <;> simp_all; cases annotL _ _ <;> rfl

theorem annot_bin_some {op : Nat} {a c : Nd} {st st' : Sd} {b : Na} (h : annot (.bin op a c) st = some (b, st')) :
    (∃ a' s1 c', annot a st = some (a', s1) ∧ annot c s1 = some (c', st') ∧ b = .bin op a' c') ∨
    (op = 4 ∧ c = .pair [.const 255] ∧ ∃ as as', a = .prim 7 as ∧ annot (.prim 7 as) st = some (.prim 7 as', st') ∧ b = .blt 2 as') := by
  rw [annot.eq_def] at h
  split at h <;> (try (rename_i e; cases e; done)) <;> (try (rename_i e _; cases e; done))
  all_goals (try contradiction)
  · rename_i st0 as e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨as', s1⟩, h1, rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl, as, as', rfl, by cases as <;> simp [annot, h1], rfl⟩
  · rename_i e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a', s1⟩, h1, ⟨c', s2⟩, h2, rfl, rfl⟩ := h
    exact .inl ⟨a', s1, c', h1, h2, rfl⟩

theorem annot_pair_some {cs : List Nd} {st st' : Sd} {b : Na} (h : annot (.pair cs) st = some (b, st')) :
    (∃ cs', annotL cs st = some (cs', st') ∧ b = .pair cs') ∨
    (∃ a a', cs = [.pair [.pair [a]]] ∧ annot a st = some (a', st') ∧ b = .con true a') ∨
    (∃ op x y a', cs = [.bin op x y] ∧ annot (.bin op x y) st = some (a', st') ∧ b = .con false a') ∨
    (∃ as as', cs = [.prim 6 as] ∧ annotL [.prim 6 as] st = some ([.prim 6 as'], st') ∧ b = .blt 3 as') ∨
    (∃ as as', cs = [.pair [.prim 6 as]] ∧ annotL [.pair [.prim 6 as]] st = some ([.blt 3 as'], st') ∧ b = .blt 1 as') ∨
    (∃ op a c a' s1 c', (op = 9 ∨ op = 10) ∧ cs = [.bin op a c] ∧ annot a st = some (a', s1) ∧ annot c s1 = some (c', st') ∧ b = .nat op a' c') := by
  rw [annot.eq_def] at h
  split at h <;> (try contradiction)
  · rename_i st0 a e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a', s1⟩, h1, rfl, rfl⟩ := h
    exact .inr (.inl ⟨a, a', rfl, h1, rfl⟩)
  iterate 2
    · rename_i st0 a c e; cases e
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨a', s1⟩, h1, ⟨c', s2⟩, h2, rfl, rfl⟩ := h
      exact .inr (.inr (.inr (.inr (.inr ⟨_, a, c, a', s1, c', by decide, rfl, h1, h2, rfl⟩))))
  · rename_i st0 op x y _ _ e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a', s1⟩, h1, rfl, rfl⟩ := h
    exact .inr (.inr (.inl ⟨op, x, y, a', rfl, h1, rfl⟩))
  · rename_i st0 as e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨as', s1⟩, h1, rfl, rfl⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨as, as', rfl, by simp [annotL, annot, h1], rfl⟩))))
  · rename_i st0 as e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨as', s1⟩, h1, rfl, rfl⟩ := h
    exact .inr (.inr (.inr (.inl ⟨as, as', rfl, by simp only [annotL, annot_prim (p := 6) (by decide), h1]; rfl, rfl⟩)))
  · rename_i e; cases e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨cs', s1⟩, h1, rfl, rfl⟩ := h
    exact .inl ⟨cs', h1, rfl⟩

/-- a primitive: an operator between two Nats, or the node itself -/
theorem annot_prim_some {p : Nat} {as : List Nd} (h5 : ¬ ((p = 5) ∧ (as = []))) {st st' : Sd} {b : Na} (h : annot (.prim p as) st = some (b, st')) :
    (∃ as', annotL as st = some (as', st') ∧ b = .prim p as') ∨
    (∃ op a c a' s1 c', (op = 1 ∨ op = 2 ∨ op = 3) ∧ p = 10 + op ∧ as = [a, c] ∧ annot a st = some (a', s1) ∧ annot c s1 = some (c', st') ∧ b = .nat op a' c') := by
  rw [annot.eq_def] at h
  split at h <;> (try contradiction)
  iterate 3
    · rename_i st0 a c e; cases e
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨a', s1⟩, h1, ⟨c', s2⟩, h2, rfl, rfl⟩ := h
      exact .inr ⟨_, a, c, a', s1, c', by decide, rfl, rfl, h1, h2, rfl⟩
  · rename_i e; cases e; exact absurd ⟨rfl, rfl⟩ h5
  · rename_i heq _ _; injection heq with e1 e2; subst e1 e2
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨as', s1⟩, h1, rfl, rfl⟩ := h
    exact .inl ⟨as', h1, rfl⟩

/-- an operator between two Nats -/
theorem annot_nat {op : Nat} (h : NatOp op) (a c : Nd) (st : Sd) :
    annot (if op = 9 ∨ op = 10 then .pair [.bin op a c] else .prim (10 + op) [a, c]) st =
      (annot a st).bind fun x => (annot c x.2).map fun y => (.nat op x.1 y.1, y.2) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [annot, bind, pure] <;> cases annot a st <;> simp <;> cases annot c _ <;> rfl

end ExprSpec
