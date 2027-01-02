/- Nano/Run/NdCx: the side conditions and the lengths of a def's code do not read the def table T, the heap's base or the input; its code does not read the
heap's base or the input.  So the layout of a program (`compileWith`, Nano/Main/ByHand.lean) is a function of the program alone. -/
import Nano.Run.NdFs
namespace Templates
open CallProbe ParSpec

section
variable (K : SC) (T' : Nat → Nat) (h' : Nat) (c' : UInt64) (i' : Nat → UInt64)

mutual
theorem wd_cx : ∀ e, wd { K with T := T', hb := h', c29 := c', inp := i' } e = wd K e
  | .const _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loc _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .bin _ _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .ite _ _ _ t _ => by simp only [wd, wd_cx t]
  | .letE _ _ _ b => by simp only [wd, wd_cx b]
  | .pair cs => by simp only [wd, wdL_cx cs]
  | .call _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .prim _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .loop _ _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | .cont _ => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
theorem wdL_cx : ∀ es, wdL { K with T := T', hb := h', c29 := c', inp := i' } es = wdL K es
  | [] => by first | rfl | simp only [wd, wdT, wdL, lnV, lnT, lnL, tm, tmT, tmL, OkV, OkT, OkL]
  | c :: cs => by simp only [wdL, wd_cx c, wdL_cx cs]
end

mutual
theorem Dp_cx : ∀ e, Dp { K with T := T', hb := h', c29 := c', inp := i' } e = Dp K e
  | .const _ => rfl
  | .loc _ _ => rfl
  | .bin _ a b => by simp only [Dp, Dp_cx a, Dp_cx b]
  | .ite _ a b t e => by simp only [Dp, Dp_cx a, Dp_cx b, Dp_cx t, Dp_cx e]
  | .letE _ _ v b => by simp only [Dp, Dp_cx v, Dp_cx b]
  | .pair cs => by simp only [Dp, DpL_cx cs]
  | .call _ as => by simp only [Dp, DpL_cx as]
  | .prim _ as => by simp only [Dp, DpL_cx as]
  | .loop z s => by simp only [Dp, Dp_cx z, Dp_cx s]
  | .cont e => by simp only [Dp, Dp_cx e]
theorem DpL_cx : ∀ es, DpL { K with T := T', hb := h', c29 := c', inp := i' } es = DpL K es
  | [] => rfl
  | c :: cs => by simp only [DpL, Dp_cx c, DpL_cx cs, wd_cx]
end

mutual
theorem lnV_cx : ∀ e, lnV { K with T := T', hb := h', c29 := c', inp := i' } e = lnV K e
  | .const _ => by first | rfl | simp only [lnV]
  | .loc _ _ => by first | rfl | simp only [lnV]
  | .bin _ a b => by simp only [lnV, lnV_cx a, lnV_cx b]
  | .ite _ a b t e => by simp only [lnV, lnV_cx a, lnV_cx b, lnV_cx t, lnV_cx e]
  | .letE _ _ v b => by simp only [lnV, lnV_cx v, lnV_cx b]
  | .pair cs => by simp only [lnV, lnR_cx cs]
  | .call _ as => by simp only [lnV, lnR_cx as]
  | .prim _ as => by simp only [lnV, lnR_cx as]; rfl
  | .loop z s => by simp only [lnV, lnT_cx z, lnT_cx s]
  | .cont _ => by simp only [lnV]
theorem lnT_cx : ∀ e, lnT { K with T := T', hb := h', c29 := c', inp := i' } e = lnT K e
  | .ite _ a b t e => by simp only [lnT, lnV_cx a, lnV_cx b, lnT_cx t, lnT_cx e]
  | .letE _ _ v b => by simp only [lnT, lnV_cx v, lnT_cx b]
  | .cont e => by simp only [lnT, lnV_cx e]
  | .const c => by simp only [lnT, lnV_cx (.const c)]
  | .loc s w => by simp only [lnT, lnV_cx (.loc s w)]
  | .bin o a b => by simp only [lnT, lnV_cx (.bin o a b)]
  | .pair cs => by simp only [lnT, lnV_cx (.pair cs)]
  | .call i as => by simp only [lnT, lnV_cx (.call i as)]
  | .prim pn as => by simp only [lnT, lnV_cx (.prim pn as)]
  | .loop z s => by simp only [lnT, lnV_cx (.loop z s)]
theorem lnR_cx : ∀ es m, lnR { K with T := T', hb := h', c29 := c', inp := i' } es m = lnR K es m
  | [], _ => by first | rfl | simp only [lnR]
  | _ :: cs, m + 1 => by simp only [lnR, lnR_cx cs]
  | c :: cs, 0 => by simp only [lnR, lnV_cx c, lnR_cx cs]
end
theorem lnL_cx (es : List Nd) : lnL { K with T := T', hb := h', c29 := c', inp := i' } es = lnL K es := by simp only [lnL, lnR_cx]

mutual
theorem OkV_cx : ∀ e, OkV { K with T := T', hb := h', c29 := c', inp := i' } e = OkV K e
  | .const _ => by first | rfl | simp only [OkV]
  | .loc _ _ => by first | rfl | simp only [OkV]
  | .bin _ a b => by simp only [OkV, OkV_cx a, OkV_cx b, wd_cx]
  | .ite _ a b t e => by simp only [OkV, OkV_cx a, OkV_cx b, OkV_cx t, OkV_cx e, wd_cx]
  | .letE _ _ v b => by simp only [OkV, OkV_cx v, OkV_cx b, wd_cx]
  | .pair cs => by simp only [OkV, OkL_cx cs]
  | .call _ as => by simp only [OkV, OkL_cx as, wdL_cx]
  | .prim _ as => by simp only [OkV, OkL_cx as, wdL_cx]
  | .loop z s => by simp only [OkV, OkT_cx z, OkT_cx s]
  | .cont _ => by simp only [OkV]
theorem OkT_cx : ∀ e w, OkT { K with T := T', hb := h', c29 := c', inp := i' } e w = OkT K e w
  | .ite _ a b t e, w => by simp only [OkT, OkV_cx a, OkV_cx b, OkT_cx t, OkT_cx e, wd_cx]
  | .letE _ _ v b, w => by simp only [OkT, OkV_cx v, OkT_cx b, wd_cx]
  | .cont e, _ => by simp only [OkT, OkV_cx e, wd_cx]
  | .const c, w => by simp only [OkT, OkV_cx (.const c), wd_cx]
  | .loc s w', w => by simp only [OkT, OkV_cx (.loc s w'), wd_cx]
  | .bin o a b, w => by simp only [OkT, OkV_cx (.bin o a b), wd_cx]
  | .pair cs, w => by simp only [OkT, OkV_cx (.pair cs), wd_cx]
  | .call i as, w => by simp only [OkT, OkV_cx (.call i as), wd_cx]
  | .prim pn as, w => by simp only [OkT, OkV_cx (.prim pn as), wd_cx]
  | .loop z s, w => by simp only [OkT, OkV_cx (.loop z s), wd_cx]
theorem OkL_cx : ∀ es, OkL { K with T := T', hb := h', c29 := c', inp := i' } es = OkL K es
  | [] => by first | rfl | simp only [OkL]
  | c :: cs => by simp only [OkL, OkV_cx c, OkL_cx cs, wd_cx]
end

end

section
variable (K : SC) (h' : Nat) (c' : UInt64) (i' : Nat → UInt64)

mutual
theorem lnV_hb : ∀ e, lnV { K with hb := h', c29 := c', inp := i' } e = lnV K e
  | .const _ => by first | rfl | simp only [lnV]
  | .loc _ _ => by first | rfl | simp only [lnV]
  | .bin _ a b => by simp only [lnV, lnV_hb a, lnV_hb b]
  | .ite _ a b t e => by simp only [lnV, lnV_hb a, lnV_hb b, lnV_hb t, lnV_hb e]
  | .letE _ _ v b => by simp only [lnV, lnV_hb v, lnV_hb b]
  | .pair cs => by simp only [lnV, lnR_hb cs]
  | .call _ as => by simp only [lnV, lnR_hb as]
  | .prim _ as => by simp only [lnV, lnR_hb as]; rfl
  | .loop z s => by simp only [lnV, lnT_hb z, lnT_hb s]
  | .cont _ => by simp only [lnV]
theorem lnT_hb : ∀ e, lnT { K with hb := h', c29 := c', inp := i' } e = lnT K e
  | .ite _ a b t e => by simp only [lnT, lnV_hb a, lnV_hb b, lnT_hb t, lnT_hb e]
  | .letE _ _ v b => by simp only [lnT, lnV_hb v, lnT_hb b]
  | .cont e => by simp only [lnT, lnV_hb e]
  | .const c => by simp only [lnT, lnV_hb (.const c)]
  | .loc s w => by simp only [lnT, lnV_hb (.loc s w)]
  | .bin o a b => by simp only [lnT, lnV_hb (.bin o a b)]
  | .pair cs => by simp only [lnT, lnV_hb (.pair cs)]
  | .call i as => by simp only [lnT, lnV_hb (.call i as)]
  | .prim pn as => by simp only [lnT, lnV_hb (.prim pn as)]
  | .loop z s => by simp only [lnT, lnV_hb (.loop z s)]
theorem lnR_hb : ∀ es m, lnR { K with hb := h', c29 := c', inp := i' } es m = lnR K es m
  | [], _ => by first | rfl | simp only [lnR]
  | _ :: cs, m + 1 => by simp only [lnR, lnR_hb cs]
  | c :: cs, 0 => by simp only [lnR, lnV_hb c, lnR_hb cs]
end
theorem lnL_hb (es : List Nd) : lnL { K with hb := h', c29 := c', inp := i' } es = lnL K es := by simp only [lnL, lnR_hb]

mutual
theorem tm_hb : ∀ e h, tm { K with hb := h', c29 := c', inp := i' } e h = tm K e h
  | .const _, _ => by first | rfl | simp only [tm]
  | .loc _ _, _ => by first | rfl | simp only [tm]
  | .bin _ a b, h => by simp only [tm, tm_hb a, tm_hb b, lnV_hb]
  | .ite c a b t e, h => by
    simp only [tm, tm_hb a, tm_hb b, tm_hb t, tm_hb e, lnV_hb]
  | .letE _ _ v b, h => by simp only [tm, tm_hb v, tm_hb b, lnV_hb]
  | .pair cs, h => by simp only [tm, tmR_hb cs]
  | .call _ as, h => by simp only [tm, tmR_hb as, lnL_hb]
  | .prim _ as, h => by simp only [tm, tmR_hb as, lnL_hb]; rfl
  | .loop z s, h => by simp only [tm, tmT_hb z, tmT_hb s, lnT_hb]
  | .cont _, _ => by simp only [tm]
theorem tmT_hb : ∀ e h X Hd, tmT { K with hb := h', c29 := c', inp := i' } e h X Hd = tmT K e h X Hd
  | .ite c a b t e, h, X, Hd => by
    simp only [tmT, tm_hb a, tm_hb b, tmT_hb t, tmT_hb e, lnV_hb, lnT_hb]
  | .letE _ _ v b, h, X, Hd => by simp only [tmT, tm_hb v, tmT_hb b, lnV_hb]
  | .cont e, h, X, Hd => by simp only [tmT, tm_hb e, lnV_hb]
  | .const c, h, X, Hd => by simp only [tmT, tm_hb (.const c) h, lnV_hb]
  | .loc s w, h, X, Hd => by simp only [tmT, tm_hb (.loc s w) h, lnV_hb]
  | .bin o a b, h, X, Hd => by simp only [tmT, tm_hb (.bin o a b) h, lnV_hb]
  | .pair cs, h, X, Hd => by simp only [tmT, tm_hb (.pair cs) h, lnV_hb]
  | .call i as, h, X, Hd => by simp only [tmT, tm_hb (.call i as) h, lnV_hb]
  | .prim pn as, h, X, Hd => by simp only [tmT, tm_hb (.prim pn as) h, lnV_hb]
  | .loop z s, h, X, Hd => by simp only [tmT, tm_hb (.loop z s) h, lnV_hb]
theorem tmR_hb : ∀ es m h, tmR { K with hb := h', c29 := c', inp := i' } es m h = tmR K es m h
  | [], _, _ => by first | rfl | simp only [tmR]
  | _ :: cs, m + 1, h => by simp only [tmR, tmR_hb cs]
  | c :: cs, 0, h => by simp only [tmR, tm_hb c, tmR_hb cs, lnV_hb]
end

end

end Templates
