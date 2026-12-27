/- Nano/Expr/SrcOrder: the binders of a def in the order of the source.  Inside nano a loop's counter is always the first parameter; `mv j` puts it at its
place `j` among the source's parameters (ParSpec), `srcV j` does the same for a stack of binders or values (innermost first). -/
import Nano.Parser.ParInduct
namespace ExprSpec
open ParSpec

/-- a binder or value stack with the counter at its place among the source's parameters (a stack is the parameter list backwards) -/
abbrev srcV {α : Type} (j : Nat) (l : List α) : List α := (mv j l.reverse).reverse

theorem srcV_zip {α β : Type} (j : Nat) {l : List α} {m : List β} (h : l.length = m.length) (x : α × β) :
    x ∈ List.zip (srcV j l) (srcV j m) ↔ x ∈ List.zip l m := by
  have rev : ∀ {l : List α} {m : List β}, l.length = m.length → List.zip l.reverse m.reverse = (List.zip l m).reverse := fun h => by
    simp only [List.zip]; exact (List.reverse_zipWith h).symm
  rw [rev (by simp [mv_length, h]), List.mem_reverse, mv_zip j _ _ (by simpa using h), mv_mem, rev h, List.mem_reverse]

theorem srcV_mem {α : Type} {j : Nat} {l : List α} {x : α} : x ∈ srcV j l ↔ x ∈ l := by simp [mv_mem]
theorem srcV_zero {α : Type} (l : List α) : srcV 0 l = l := by
  have : mv 0 l.reverse = l.reverse := by cases l.reverse <;> simp [mv]
  show (mv 0 l.reverse).reverse = l; rw [this, List.reverse_reverse]

/-- where the counter's value stands -/
theorem srcV_idx {α : Type} (j : Nat) (l : List α) (x : α) : (srcV j (l.reverse ++ [x]))[l.length - j]? = some x := by
  simp only [srcV, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, mv,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp)]; simp

end ExprSpec
