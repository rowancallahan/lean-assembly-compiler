-- SPDX-License-Identifier: GPL-2.0-only
/-! # The sandbox: what a process may do. First draft; the owner will reshape it. The theorems about it are in proofs/Confined.lean, so that this file stays short. -/
namespace Sandbox
/-- `count` blocks of the disk, from `first` on -/
structure Space where
  first : Nat
  count : Nat
def Space.has (s : Space) (b : Nat) : Prop := (s.first ≤ b) ∧ (b < s.first + s.count)
def Space.inside (s t : Space) : Prop := (t.first ≤ s.first) ∧ (s.first + s.count ≤ t.first + t.count)
instance (s : Space) (b : Nat) : Decidable (s.has b) := inferInstanceAs (Decidable (_ ∧ _))
instance (s t : Space) : Decidable (s.inside t) := inferInstanceAs (Decidable (_ ∧ _))
structure Rights where
  read : List Space
  write : List Space
def may (l : List Space) (b : Nat) : Prop := ∃ s ∈ l, s.has b
def part (l k : List Space) : Prop := ∀ s ∈ l, ∃ t ∈ k, s.inside t
instance (l : List Space) (b : Nat) : Decidable (may l b) := inferInstanceAs (Decidable (∃ s ∈ l, s.has b))
instance (l k : List Space) : Decidable (part l k) := inferInstanceAs (Decidable (∀ s ∈ l, ∃ t ∈ k, s.inside t))
abbrev Block := List UInt8
inductive Ask where
  | read (b : Nat)
  | write (b : Nat) (data : Block)
  | start (r : Rights)
inductive Answer where
  | data (x : Block)
  | ok
  | refused
structure World where
  disk : Nat → Block
  procs : List Rights
/-- what the system does when process `who` asks `a` -/
def serve (w : World) (who : Nat) (a : Ask) : World × Answer :=
  match w.procs[who]? with
  | none => (w, .refused)
  | some r =>
    match a with
    | .read b => if may r.read b then (w, .data (w.disk b)) else (w, .refused)
    | .write b x => if may r.write b then ({ w with disk := fun c => if c = b then x else w.disk c }, .ok) else (w, .refused)
    | .start q => if (part q.read r.read) ∧ (part q.write r.write) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
def run (w : World) : List (Nat × Ask) → World
  | [] => w
  | (who, a) :: l => run (serve w who a).1 l
end Sandbox
