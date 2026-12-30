-- SPDX-License-Identifier: GPL-2.0-only
import NanoRight
/-! # What is proved for `Change.m` holds for each program that gives what `Change.m` says, or gives up
The machine code is such a program: files/nano/x86.sh proves it on Kraken's model of x86-64, for every input. So nothing has to be known here about how long the lists get: if it gives up, no order was carried out. -/
namespace Files
/-- `p` gives what `m` says, if it gives anything -/
def Part (p : List UInt8 → Option (List UInt8)) (m : List UInt8 → List UInt8) : Prop := ∀ x l, p x = some l → l = m x
theorem Part.strikes {p : List UInt8 → Option (List UInt8)} {m : List UInt8 → List UInt8} (h : Part p m) {D : Disk} {data : List UInt8} {s : List Order × After} (k : Nat) :
    ∀ x, strikes' p D data k x = some s → strikes m D data k x = some s := by
  induction k with
  | zero => intro x g; cases g
  | succ k ih =>
    intro x g; unfold strikes' at g; cases q : p x with
    | none => rw [q] at g; cases g
    | some o =>
      rw [q] at g; have e := h x o q; subst e; unfold Files.strikes; dsimp only at g ⊢
      split at g
      · rename_i e; rw [e]; exact ih _ g
      · rename_i e; rw [e]; exact g
      · cases g
      · rename_i n1 n2 n3 e; rw [e]; split
        · rename_i e'; cases e'; exact absurd e (n1 _)
        · rename_i e'; cases e'; exact absurd e (n2 _)
        · rename_i e'; cases e'; exact absurd e (n3 _ _)
        · rename_i e'; cases e'; exact g
/-- **the first round in which it writes anything writes exactly the orders of Lean's library, and then comes the end** -/
theorem part_strikes {p : List UInt8 → Option (List UInt8)} (h : Part p Change.m) {n : Nat} {D : Disk} {op : Op} (hD : Full D) (sent : Sent n op) {k : Nat} {os : List Order} {e : After}
    (hr : strikes' p D op.data k (begin' n op) = some (os, e)) : e = .over 0 ∧ change n D op = .ok os := nano_strikes hD sent (h.strikes k _ hr)
end Files
