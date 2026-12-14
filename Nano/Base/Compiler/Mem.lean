/- Model-free memory reasoning for the middle layer: contiguous regions, reading `n` bytes, single-byte
writes and the separation facts the array compiler needs.  (`Nano/Base/Riscv/Direct/MemModel.lean` cannot be imported:
it imports `Spec/Riscv.lean`, hence the Sail model; this is the minimal function-based copy.) -/
import Nano.Base.Compiler.Iface

namespace Proven.Mach

structure Region where
  base : Nat
  len : Nat

def disjoint (r₁ r₂ : Region) : Prop := r₁.base + r₁.len ≤ r₂.base ∨ r₂.base + r₂.len ≤ r₁.base

/-- the `n` bytes at `a` -/
def bytes (m : Mem) (a : Nat) : Nat → List (Option (BitVec 8))
  | 0 => []
  | n + 1 => m a :: bytes m (a + 1) n

/-- memory outside the regions `R` unchanged -/
def Out (R : List Region) (m m' : Mem) : Prop := ∀ a, (∀ r ∈ R, a < r.base ∨ r.base + r.len ≤ a) → m' a = m a

theorem Out.refl (R : List Region) (m : Mem) : Out R m m := fun _ _ => rfl

theorem Out.trans {R : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Out R m₁ m₂) (h₂ : Out R m₂ m₃) : Out R m₁ m₃ :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

theorem Out.of_eq {R : List Region} {m m' : Mem} (h : m' = m) : Out R m m' := fun _ _ => by rw [h]



theorem get_of_bytes {m : Mem} : ∀ {a n : Nat} {l : List (BitVec 8)}, bytes m a n = l.map some →
    ∀ {i : Nat} (hi : i < l.length), m (a + i) = some l[i]
  | _, 0, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, 0, _ :: _, h, _, _ => nomatch h
  | _, _ + 1, [], h, _, _ => nomatch h
  | a, n + 1, x :: l, h, i, hi => by
    have h' : m a = some x ∧ bytes m (a + 1) n = l.map some := List.cons.inj h
    cases i with
    | zero => exact h'.1
    | succ i =>
      have := get_of_bytes h'.2 (i := i) (by simp only [List.length_cons] at hi; omega)
      rw [show a + (i + 1) = a + 1 + i by omega]; exact this

/-! ## Lists of blocks -/


theorem getD_set_ne {α : Type} : ∀ (H : List (List α)) {b b' : Nat} (x : List α), b' ≠ b →
    (H.set b x)[b']? = H[b']?
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: t, b + 1, b' + 1, x, h => getD_set_ne t (b := b) (b' := b') x (fun e => h (by rw [e]))


end Proven.Mach
