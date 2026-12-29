/- Nano/Ownership/OwnSelf (G5): the ownership walk of a loop's step arm, whose self-calls (`call ps.length …`) take the
def's own parameter kinds (`K.take npw`) and result kinds `R` (`selfR`), passes also in the SELF-FREE view where the
def is one more callee (`ps ++ [K.take npw]`, `rs ++ [R]`). The bridge (MainBridge*) works over self-free contexts. -/
import Nano.Ownership.OwnSpec
namespace OwnSpec

/-- the self-free view of a context whose self-calls return `R` -/
def Cx.view (c : Cx) (R : List Nat) : Cx :=
  { ps := c.ps ++ [c.K.take c.npw], rs := c.rs ++ [R], K := c.K, npw := c.npw, ids := c.ids }

section
variable (c : Cx) (R : List Nat) (hl : c.ps.length = c.rs.length) (hs : c.selfR = none ∨ c.selfR = some R)
include hl hs

mutual
theorem chk_view : ∀ (e : ParSpec.Nd) (F : List Bool) x, chk c e F = some x → chk (c.view R) e F = some x
  | .const _, F, x, h => by simpa [chk] using h
  | .loc s w, F, x, h => by simp only [chk, Cx.view] at h ⊢; exact h
  | .bin _ a b, F, x, h => by
    simp only [chk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a0, ha, b0, hb, hy⟩ := h
    exact ⟨a0, chk_view a F a0 ha, b0, chk_view b _ b0 hb, hy⟩
  | .ite _ a b t e, F, x, h => by
    simp only [chk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a0, ha, b0, hb, y, hy, t0, ht, t1, ht1, e0, he, e1, he1, hj⟩ := h
    exact ⟨a0, chk_view a F a0 ha, b0, chk_view b _ b0 hb, y, hy, t0, chk_view t _ t0 ht, t1, ht1,
      e0, chk_view e _ e0 he, e1, he1, hj⟩
  | .letE s w v b, F, x, h => by
    rw [chk_let] at h ⊢
    simp only [Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v0, hv, v1, hv1, h⟩ := h
    refine ⟨v0, ?_, v1, hv1, ?_⟩
    · cases v with
      | pair cs => exact lstA_view cs _ F [] v0 hv
      | _ => exact chk_view _ F v0 hv
    split at h
    · rename_i hc
      simp only [Cx.view, hc, and_self, ite_true]
      obtain ⟨b0, hb, hb1⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨b0, chk_view b _ b0 hb, hb1⟩
    · cases h
  | .pair cs, F, x, h => by
    simp only [chk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, hf⟩ := h
    exact ⟨y, lstA_view cs none F [] y hy, hf⟩
  | .call i as, F, x, h => by
    simp only [chk] at h
    have key : ∀ P R', (c.view R).ps[i]? = some P → (c.view R).rs[i]? = some R' →
        (lstA c as (some P) F []).bind (fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R')) = some x →
        chk (c.view R) (.call i as) F = some x := by
      intro P R' hP hR' h'
      simp only [chk, hP, hR']
      obtain ⟨y, hy, hf⟩ := Option.bind_eq_some_iff.1 h'
      exact Option.bind_eq_some_iff.2 ⟨y, lstA_view as _ F [] y hy, hf⟩
    split at h
    · rename_i P R' hP hR'
      have hi : i < c.ps.length := (List.getElem?_eq_some_iff.1 hP).1
      have hi' : i < c.rs.length := (List.getElem?_eq_some_iff.1 hR').1
      exact key P R' (by simp [Cx.view, List.getElem?_append_left hi, hP])
        (by simp [Cx.view, List.getElem?_append_left hi', hR']) h
    · split at h
      · rename_i R0 hi hsR
        have hi : i = c.ps.length := by simpa using hi
        have hR0 : R0 = R := by rcases hs with hs | hs <;> rw [hs] at hsR <;> cases hsR; rfl
        subst hi hR0
        exact key _ _ (by simp [Cx.view]) (by simp [Cx.view, hl]) h
      · cases h
  | .prim p as, F, x, h => by
    simp only [chk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, hf⟩ := h
    exact ⟨y, lstA_view as _ F [] y hy, hf⟩
  | .loop _ _, _, _, h => by simp [chk] at h
  | .cont e, F, x, h => by
    rw [chk_cont] at h ⊢
    obtain ⟨y, hy, hf⟩ := Option.bind_eq_some_iff.1 h
    refine Option.bind_eq_some_iff.2 ⟨y, item_view e _ F [] y hy, by simp only [Cx.view]; exact hf⟩
theorem lstA_view : ∀ (cs : List ParSpec.Nd) ds (F : List Bool) es x,
    lstA c cs ds F es = some x → lstA (c.view R) cs ds F es = some x
  | [], ds, F, es, x, h => by simpa [lstA] using h
  | n :: r, ds, F, es, x, h => by
    rw [lstA_split] at h ⊢
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨y, item_view n ds F es y hy, lstA_view r ds _ _ x h⟩
theorem item_view : ∀ (n : ParSpec.Nd) ds (F : List Bool) es x,
    lstA c [n] ds F es = some x → lstA (c.view R) [n] ds F es = some x
  | n, ds, F, es, x, h => by
    by_cases hp : ∃ cs, n = .pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [lstA_pair] at h ⊢
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨y, lstA_view cs ds F es y hy, by simpa [lstA] using h⟩
    · have hp : ∀ cs, n ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
      cases hi : idc c.ids n with
      | true =>
        cases n with
        | call i as =>
          rw [lstA_id c hi] at h; rw [lstA_id (c.view R) hi]
          obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
          exact Option.bind_eq_some_iff.2 ⟨y, lstA_view as ds F es y hy, by simpa [lstA] using h⟩
        | _ => simp [idc] at hi
      | false =>
        rw [lstA_cons c hp hi] at h; rw [lstA_cons (c.view R) hp hi]
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
        exact Option.bind_eq_some_iff.2 ⟨y, chk_view n F y hy, by simpa [lstA] using h⟩
end
end

end OwnSpec
