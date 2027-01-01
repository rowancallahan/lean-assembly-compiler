-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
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
def Rights.within (r l : Rights) : Prop := (part r.read l.read) ∧ (part r.write l.write)
instance (r l : Rights) : Decidable (r.within l) := inferInstanceAs (Decidable (_ ∧ _))
abbrev Block := List UInt8
inductive Ask where
  | read (b : Nat)
  | write (b : Nat) (data : Block)
  | start (r : Rights)
  | flush      -- all that was written is to be on the disk when the answer comes
inductive Answer where
  | data (x : Block)
  | ok
  | refused
/-- `limit`: from a table on the disk that is written on another computer; nothing changes it. `procs`: the rights of the processes: what was typed, then what each one gave to the next -/
structure World where
  limit : Rights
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
    | .start q => if q.within r then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
    | .flush => if r.write = [] then (w, .refused) else (w, .ok)
/-- any machine code with any input, and all that it starts: what is asked next, and by which process, after these answers; `none`: it has ended -/
abbrev Program := List Answer → Option (Nat × Ask)
/-- it runs for at most `n` requests; whatever ends it (itself, the time, a key, a mistake) is a smaller `n`. The answers are all that it learns -/
def play (p : Program) : Nat → World → List Answer → World × List Answer
  | 0, w, l => (w, l)
  | n + 1, w, l => match p l with
    | none => (w, l)
    | some (who, a) => play p n (serve w who a).1 (l ++ [(serve w who a).2])
/-- one command: rights `r` are typed; then nothing of it is left but the disk -/
def command (w : World) (r : Rights) (p : Program) (n : Nat) : World :=
  if r.within w.limit then { (play p n { w with procs := [r] } []).1 with procs := [] } else w
/-- the state in which the system waits for a command, and to which it comes back -/
def Safe (w : World) : Prop := w.procs = []
/-- the claim, for one command -/
def Claim : Prop := ∀ (w : World) (r : Rights) (p : Program) (n : Nat), Safe w →
  (Safe (command w r p n) ∧ (command w r p n).limit = w.limit) ∧
  (∀ (b : Nat), ¬ may r.write b → (command w r p n).disk b = w.disk b) ∧
  (∀ (u : World), (∀ (b : Nat), may r.read b → u.disk b = w.disk b) → (play p n { u with procs := [r] } []).2 = (play p n { w with procs := [r] } []).2)
end Sandbox
