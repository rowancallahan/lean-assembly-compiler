/- Nano/Parser/DefEq: a test whether two trees of the parser are the same, for the kernel and for `compileWith`. -/
import Nano.Parser.ParSpec
namespace NanoMain
open ParSpec
mutual
def ndEq : Nd → Nd → Bool
  | .const a, .const b => a == b
  | .loc a b, .loc c d => a == c && b == d
  | .bin o a b, .bin o' a' b' => o == o' && ndEq a a' && ndEq b b'
  | .ite c a b t e, .ite c' a' b' t' e' => c == c' && ndEq a a' && ndEq b b' && ndEq t t' && ndEq e e'
  | .letE s w v b, .letE s' w' v' b' => s == s' && w == w' && ndEq v v' && ndEq b b'
  | .pair cs, .pair cs' => ndsEq cs cs'
  | .call i as, .call i' as' => i == i' && ndsEq as as'
  | .prim p as, .prim p' as' => p == p' && ndsEq as as'
  | .loop z s, .loop z' s' => ndEq z z' && ndEq s s'
  | .cont e, .cont e' => ndEq e e'
  | _, _ => false
def ndsEq : List Nd → List Nd → Bool
  | [], [] => true
  | a :: r, b :: r' => ndEq a b && ndsEq r r'
  | _, _ => false
end

mutual
theorem ndEq_eq : ∀ a b, ndEq a b = true → a = b
  | .const a, .const b, h => by simp [ndEq] at h; rw [h]
  | .loc a b, .loc c d, h => by simp [ndEq] at h; rw [h.1, h.2]
  | .bin o a b, .bin o' a' b', h => by
    simp only [ndEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, ndEq_eq a a' h.1.2, ndEq_eq b b' h.2]
  | .ite c a b t e, .ite c' a' b' t' e', h => by
    simp only [ndEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, ndEq_eq a a' h.1.1.1.2, ndEq_eq b b' h.1.1.2, ndEq_eq t t' h.1.2, ndEq_eq e e' h.2]
  | .letE s w v b, .letE s' w' v' b', h => by
    simp only [ndEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, ndEq_eq v v' h.1.2, ndEq_eq b b' h.2]
  | .pair cs, .pair cs', h => by simp only [ndEq] at h; rw [ndsEq_eq cs cs' h]
  | .call i as, .call i' as', h => by
    simp only [ndEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, ndsEq_eq as as' h.2]
  | .prim p as, .prim p' as', h => by
    simp only [ndEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, ndsEq_eq as as' h.2]
  | .loop z s, .loop z' s', h => by
    simp only [ndEq, Bool.and_eq_true] at h; rw [ndEq_eq z z' h.1, ndEq_eq s s' h.2]
  | .cont e, .cont e', h => by simp only [ndEq] at h; rw [ndEq_eq e e' h]
  | .const _, .loc _ _, h | .const _, .bin _ _ _, h | .const _, .ite _ _ _ _ _, h | .const _, .letE _ _ _ _, h
  | .const _, .pair _, h | .const _, .call _ _, h | .const _, .prim _ _, h | .const _, .loop _ _, h | .const _, .cont _, h
  | .loc _ _, .const _, h | .loc _ _, .bin _ _ _, h | .loc _ _, .ite _ _ _ _ _, h | .loc _ _, .letE _ _ _ _, h
  | .loc _ _, .pair _, h | .loc _ _, .call _ _, h | .loc _ _, .prim _ _, h | .loc _ _, .loop _ _, h | .loc _ _, .cont _, h
  | .bin _ _ _, .const _, h | .bin _ _ _, .loc _ _, h | .bin _ _ _, .ite _ _ _ _ _, h | .bin _ _ _, .letE _ _ _ _, h
  | .bin _ _ _, .pair _, h | .bin _ _ _, .call _ _, h | .bin _ _ _, .prim _ _, h | .bin _ _ _, .loop _ _, h | .bin _ _ _, .cont _, h
  | .ite _ _ _ _ _, .const _, h | .ite _ _ _ _ _, .loc _ _, h | .ite _ _ _ _ _, .bin _ _ _, h | .ite _ _ _ _ _, .letE _ _ _ _, h
  | .ite _ _ _ _ _, .pair _, h | .ite _ _ _ _ _, .call _ _, h | .ite _ _ _ _ _, .prim _ _, h | .ite _ _ _ _ _, .loop _ _, h
  | .ite _ _ _ _ _, .cont _, h
  | .letE _ _ _ _, .const _, h | .letE _ _ _ _, .loc _ _, h | .letE _ _ _ _, .bin _ _ _, h | .letE _ _ _ _, .ite _ _ _ _ _, h
  | .letE _ _ _ _, .pair _, h | .letE _ _ _ _, .call _ _, h | .letE _ _ _ _, .prim _ _, h | .letE _ _ _ _, .loop _ _, h
  | .letE _ _ _ _, .cont _, h
  | .pair _, .const _, h | .pair _, .loc _ _, h | .pair _, .bin _ _ _, h | .pair _, .ite _ _ _ _ _, h | .pair _, .letE _ _ _ _, h
  | .pair _, .call _ _, h | .pair _, .prim _ _, h | .pair _, .loop _ _, h | .pair _, .cont _, h
  | .call _ _, .const _, h | .call _ _, .loc _ _, h | .call _ _, .bin _ _ _, h | .call _ _, .ite _ _ _ _ _, h
  | .call _ _, .letE _ _ _ _, h | .call _ _, .pair _, h | .call _ _, .prim _ _, h | .call _ _, .loop _ _, h | .call _ _, .cont _, h
  | .prim _ _, .const _, h | .prim _ _, .loc _ _, h | .prim _ _, .bin _ _ _, h | .prim _ _, .ite _ _ _ _ _, h
  | .prim _ _, .letE _ _ _ _, h | .prim _ _, .pair _, h | .prim _ _, .call _ _, h | .prim _ _, .loop _ _, h | .prim _ _, .cont _, h
  | .loop _ _, .const _, h | .loop _ _, .loc _ _, h | .loop _ _, .bin _ _ _, h | .loop _ _, .ite _ _ _ _ _, h
  | .loop _ _, .letE _ _ _ _, h | .loop _ _, .pair _, h | .loop _ _, .call _ _, h | .loop _ _, .prim _ _, h | .loop _ _, .cont _, h
  | .cont _, .const _, h | .cont _, .loc _ _, h | .cont _, .bin _ _ _, h | .cont _, .ite _ _ _ _ _, h | .cont _, .letE _ _ _ _, h
  | .cont _, .pair _, h | .cont _, .call _ _, h | .cont _, .prim _ _, h | .cont _, .loop _ _, h => by simp [ndEq] at h
theorem ndsEq_eq : ∀ a b, ndsEq a b = true → a = b
  | [], [], _ => rfl
  | a :: r, b :: r', h => by
    simp only [ndsEq, Bool.and_eq_true] at h; rw [ndEq_eq a b h.1, ndsEq_eq r r' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ndsEq] at h
end

def defEq (a b : DefA) : Bool :=
  a.id == b.id && a.npw == b.npw && a.nslots == b.nslots && a.kind == b.kind && a.nres == b.nres && ndEq a.body b.body

theorem defEq_eq {a b : DefA} (h : defEq a b = true) : a = b := by
  obtain ⟨ai, an, as, ak, ar, ab⟩ := a; obtain ⟨bi, bn, bs, bk, br, bb⟩ := b
  simp only [defEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [h1, h2, h3, h4, h5, ndEq_eq _ _ h6]

end NanoMain
