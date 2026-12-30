-- SPDX-License-Identifier: GPL-2.0-only
import NanoSend
/-! # What is proved for `Change.m` holds for each program that gives what `Change.m` says, or gives up
The machine code is such a program: files/nano/x86.sh proves it on Kraken's model of x86-64, for every input. So nothing has to be known here about how long the lists get: if it gives up, no order was carried out. -/
namespace Files
/-- `p` gives what `m` says, if it gives anything -/
def Follows (p : List UInt8 → Option (List UInt8)) (m : List UInt8 → List UInt8) : Prop := ∀ x l, p x = some l → l = m x
theorem Follows.strikes {p : List UInt8 → Option (List UInt8)} {m : List UInt8 → List UInt8} (h : Follows p m) {D : Disk} {data : List UInt8} {s : List Order × After} (k : Nat) :
    ∀ x, strikes' p D data k x = some s → strikes m D data k x = some s := by
  induction k with
  | zero => intro x g; cases g
  | succ k ih =>
    intro x g; unfold strikes' at g; cases q : p x with
    | none => rw [q] at g; cases g
    | some o =>
      rw [q] at g; have e := h x o q; subst e; unfold Files.strikes; dsimp only at g ⊢
      split at g
      · exact ih _ g
      · exact g
      · exact g
      · exact g
      · cases g
      · exact g
/-- **the first round in which it writes anything writes exactly the orders of Lean's library, and then comes the end** -/
theorem part_strikes {p : List UInt8 → Option (List UInt8)} (h : Follows p Change.m) {n : Nat} {D : Disk} {op : Op} (hD : Full D) (sent : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} {os : List Order} {e : After}
    (hr : strikes' p D op.data k (begin' n op) = some (os, e)) : e = .over 0 ∧ change n D op = .ok os := nano_strikes hD sent nr6 (h.strikes k _ hr)
/-- the same for `read`: the content of the file in the tree -/
theorem part_reads {p : List UInt8 → Option (List UInt8)} (h : Follows p Change.m) {n : Nat} {D : Disk} {q : Path} (hD : Full D) (sent : Sent n (.read q)) {k : Nat} {os : List Order} {e : After}
    (hr : strikes' p D [] k (begin' n (.read q)) = some (os, e)) : ∃ data, os = [] ∧ e = .got data ∧ data.length ≤ most ∧ tree D q = some (.file data) := nano_reads hD sent (h.strikes k _ hr)
end Files
