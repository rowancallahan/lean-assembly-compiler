/- Nano/Run/NdFs (G5): the side conditions and templates of a node do not read the callee semantics `SC.fs`
(only `sv` / `st` do). So the facts proved for `scAt` (self entry `dflt`) hold for `scW … self` at every depth. -/
import Nano.Run.NdProg
import Nano.Run.NdRun
namespace Templates
open CallProbe ParSpec

section
variable (K : SC) (g : Nat → List UInt64 → Nat → Hp → Option (List UInt64 × Hp))

mutual
theorem wd_fs : ∀ e, wd { K with fs := g } e = wd K e
  | .const _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loc _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .bin _ _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .ite _ _ _ t _ => by simp only [wd, wd_fs t]
  | .letE _ _ _ b => by simp only [wd, wd_fs b]
  | .pair cs => by simp only [wd, wdL_fs cs]
  | .call _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .prim _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loop _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .cont _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
theorem wdT_fs : ∀ e, wdT { K with fs := g } e = wdT K e
  | .ite _ _ _ t _ => by simp only [wdT, wdT_fs t]
  | .letE _ _ _ b => by simp only [wdT, wdT_fs b]
  | .cont _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .const _ => by simp only [wdT, wd_fs]
  | .loc _ _ => by simp only [wdT, wd_fs]
  | .bin _ _ _ => by simp only [wdT, wd_fs]
  | .pair _ => by simp only [wdT, wd_fs]
  | .call _ _ => by simp only [wdT, wd_fs]
  | .prim _ _ => by simp only [wdT, wd_fs]
  | .loop _ _ => by simp only [wdT, wd_fs]
theorem wdL_fs : ∀ es, wdL { K with fs := g } es = wdL K es
  | [] => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | c :: cs => by simp only [wdL, wd_fs c, wdL_fs cs]
end

mutual
theorem lnV_fs : ∀ e, lnV { K with fs := g } e = lnV K e
  | .const _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loc _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .bin _ a b => by simp only [lnV, lnV_fs a, lnV_fs b]
  | .ite _ a b t e => by simp only [lnV, lnV_fs a, lnV_fs b, lnV_fs t, lnV_fs e]
  | .letE _ _ v b => by simp only [lnV, lnV_fs v, lnV_fs b]
  | .pair cs => by simp only [lnV, lnL_fs cs]
  | .call _ as => by simp only [lnV, lnL_fs as]
  | .prim _ as => by simp only [lnV, lnL_fs as]; rfl
  | .loop z s => by simp only [lnV, lnT_fs z, lnT_fs s]
  | .cont _ => by simp only [lnV]
theorem lnT_fs : ∀ e, lnT { K with fs := g } e = lnT K e
  | .ite _ a b t e => by simp only [lnT, lnV_fs a, lnV_fs b, lnT_fs t, lnT_fs e]
  | .letE _ _ v b => by simp only [lnT, lnV_fs v, lnT_fs b]
  | .cont e => by simp only [lnT, lnV_fs e]
  | .const c => by simp only [lnT, lnV_fs (.const c)]
  | .loc s w => by simp only [lnT, lnV_fs (.loc s w)]
  | .bin o a b => by simp only [lnT, lnV_fs (.bin o a b)]
  | .pair cs => by simp only [lnT, lnV_fs (.pair cs)]
  | .call i as => by simp only [lnT, lnV_fs (.call i as)]
  | .prim pn as => by simp only [lnT, lnV_fs (.prim pn as)]
  | .loop z s => by simp only [lnT, lnV_fs (.loop z s)]
theorem lnL_fs : ∀ es, lnL { K with fs := g } es = lnL K es
  | [] => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | c :: cs => by simp only [lnL, lnV_fs c, lnL_fs cs]
end

mutual
theorem tm_fs : ∀ e h, tm { K with fs := g } e h = tm K e h
  | .const _, _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loc _ _, _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .bin _ a b, h => by simp only [tm, tm_fs a, tm_fs b, lnV_fs]
  | .ite c a b t e, h => by
    simp only [tm, tm_fs a, tm_fs b, tm_fs t, tm_fs e, lnV_fs]
  | .letE _ _ v b, h => by simp only [tm, tm_fs v, tm_fs b, lnV_fs]
  | .pair cs, h => by simp only [tm, tmL_fs cs]
  | .call _ as, h => by simp only [tm, tmL_fs as, lnL_fs]
  | .prim _ as, h => by simp only [tm, tmL_fs as, lnL_fs]; rfl
  | .loop z s, h => by simp only [tm, tmT_fs z, tmT_fs s, lnT_fs]
  | .cont _, _ => by simp only [tm]
theorem tmT_fs : ∀ e h X Hd, tmT { K with fs := g } e h X Hd = tmT K e h X Hd
  | .ite c a b t e, h, X, Hd => by
    simp only [tmT, tm_fs a, tm_fs b, tmT_fs t, tmT_fs e, lnV_fs, lnT_fs]
  | .letE _ _ v b, h, X, Hd => by simp only [tmT, tm_fs v, tmT_fs b, lnV_fs]
  | .cont e, h, X, Hd => by simp only [tmT, tm_fs e, lnV_fs]
  | .const c, h, X, Hd => by simp only [tmT, tm_fs (.const c) h, lnV_fs]
  | .loc s w, h, X, Hd => by simp only [tmT, tm_fs (.loc s w) h, lnV_fs]
  | .bin o a b, h, X, Hd => by simp only [tmT, tm_fs (.bin o a b) h, lnV_fs]
  | .pair cs, h, X, Hd => by simp only [tmT, tm_fs (.pair cs) h, lnV_fs]
  | .call i as, h, X, Hd => by simp only [tmT, tm_fs (.call i as) h, lnV_fs]
  | .prim pn as, h, X, Hd => by simp only [tmT, tm_fs (.prim pn as) h, lnV_fs]
  | .loop z s, h, X, Hd => by simp only [tmT, tm_fs (.loop z s) h, lnV_fs]
theorem tmL_fs : ∀ es h, tmL { K with fs := g } es h = tmL K es h
  | [], _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | c :: cs, h => by simp only [tmL, tm_fs c, tmL_fs cs, lnV_fs]
end

mutual
theorem OkV_fs : ∀ e, OkV { K with fs := g } e = OkV K e
  | .const _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loc _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .bin _ a b => by simp only [OkV, OkV_fs a, OkV_fs b, wd_fs]
  | .ite _ a b t e => by simp only [OkV, OkV_fs a, OkV_fs b, OkV_fs t, OkV_fs e, wd_fs]
  | .letE _ _ v b => by simp only [OkV, OkV_fs v, OkV_fs b, wd_fs]
  | .pair cs => by simp only [OkV, OkL_fs cs]
  | .call _ as => by simp only [OkV, OkL_fs as, wdL_fs]
  | .prim _ as => by simp only [OkV, OkL_fs as, wdL_fs]
  | .loop z s => by simp only [OkV, OkT_fs z, OkT_fs s]
  | .cont _ => by simp only [OkV]
theorem OkT_fs : ∀ e w, OkT { K with fs := g } e w = OkT K e w
  | .ite _ a b t e, w => by simp only [OkT, OkV_fs a, OkV_fs b, OkT_fs t, OkT_fs e, wd_fs]
  | .letE _ _ v b, w => by simp only [OkT, OkV_fs v, OkT_fs b, wd_fs]
  | .cont e, _ => by simp only [OkT, OkV_fs e, wd_fs]
  | .const c, w => by simp only [OkT, OkV_fs (.const c), wd_fs]
  | .loc s w', w => by simp only [OkT, OkV_fs (.loc s w'), wd_fs]
  | .bin o a b, w => by simp only [OkT, OkV_fs (.bin o a b), wd_fs]
  | .pair cs, w => by simp only [OkT, OkV_fs (.pair cs), wd_fs]
  | .call i as, w => by simp only [OkT, OkV_fs (.call i as), wd_fs]
  | .prim pn as, w => by simp only [OkT, OkV_fs (.prim pn as), wd_fs]
  | .loop z s, w => by simp only [OkT, OkV_fs (.loop z s), wd_fs]
theorem OkL_fs : ∀ es, OkL { K with fs := g } es = OkL K es
  | [] => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | c :: cs => by simp only [OkL, OkV_fs c, OkL_fs cs]
end

theorem defT_fs (e : Nd) (f q : Nat) : defT { K with fs := g } e f q = defT K e f q := by
  simp only [defT, tm_fs]
end

end Templates
