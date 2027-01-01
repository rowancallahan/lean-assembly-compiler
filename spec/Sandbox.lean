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
  keys : Bool                 -- may it have the keys, and wait
  screen : Bool               -- may it fill the rectangle
  share : Bool                -- may it give its rights, all or a part of them, to the programs that it starts
def may (l : List Space) (b : Nat) : Prop := ∃ s ∈ l, s.has b
def part (l k : List Space) : Prop := ∀ s ∈ l, ∃ t ∈ k, s.inside t
instance (l : List Space) (b : Nat) : Decidable (may l b) := inferInstanceAs (Decidable (∃ s ∈ l, s.has b))
instance (l k : List Space) : Decidable (part l k) := inferInstanceAs (Decidable (∀ s ∈ l, ∃ t ∈ k, s.inside t))
def Rights.within (r l : Rights) : Prop := (part r.read l.read) ∧ (part r.write l.write)
instance (r l : Rights) : Decidable (r.within l) := inferInstanceAs (Decidable (_ ∧ _))
/-- `q` has nothing that `r` does not have -/
def Rights.partOf (q r : Rights) : Prop := (q.within r) ∧ (q.keys = true → r.keys = true) ∧ (q.screen = true → r.screen = true)
/-- it may compute and print, no more -/
def Rights.nothing (q : Rights) : Prop := (q.read = []) ∧ (q.write = []) ∧ (q.keys = false) ∧ (q.screen = false) ∧ (q.share = false)
instance (q r : Rights) : Decidable (q.partOf r) := inferInstanceAs (Decidable (_ ∧ _))
instance (q : Rights) : Decidable q.nothing := inferInstanceAs (Decidable (_ ∧ _))
abbrev Block := List UInt8
structure Cell where
  letter : UInt8
  colour : Fin 128      -- letter and background: the letter's colour (0 to 15) + 16 * the background's (0 to 7), as UEFI's attribute
inductive Ask where
  | read (b : Nat)
  | write (b : Nat) (data : Block)
  | start (r : Rights)
  | flush      -- all that was written is to be on the disk when the answer comes
  | wait (ms : Nat)                           -- until a key is there or so much time has passed; 0: only look
  | show (row : Nat) (col : Nat) (colour : Fin 128) (letters : List UInt8)      -- no letters: only the cursor goes there
inductive Answer where
  | data (x : Block)
  | ok
  | refused
  | key (k : Nat)
  | timeout
  | size (rows : Nat) (cols : Nat)            -- of the rectangle
/-- `limit`: from a table on the disk that is written on another computer; nothing changes it. `procs`: the rights of the processes: what was typed, then what each one gave to the next -/
structure World where
  limit : Rights
  disk : Nat → Block
  procs : List Rights
  events : List (Option Nat)             -- what the next waits answer: a key, or none: the time has passed. Never how long it took. Ctrl+C is not one: it ends the run (a smaller `n`)
  rows : Nat                             -- the rectangle: the whole screen but two rows, the system's first one and the last one
  cols : Nat
  picture : Nat → Nat → Option Cell      -- what programs have put into the rectangle
  cursor : Nat × Nat
/-- what the system does when process `who` asks `a` -/
def serve (w : World) (who : Nat) (a : Ask) : World × Answer :=
  match w.procs[who]? with
  | none => (w, .refused)
  | some r =>
    match a with
    | .read b => if may r.read b then (w, .data (w.disk b)) else (w, .refused)
    | .write b x => if may r.write b then ({ w with disk := fun c => if c = b then x else w.disk c }, .ok) else (w, .refused)
    | .start q => if ((r.share = true) ∧ (q.partOf r)) ∨ (q.nothing) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
    | .flush => if r.write = [] then (w, .refused) else (w, .ok)
    | .wait ms =>
      if (r.keys = true) ∧ (ms ≤ 10000) then
        match w.events with
        | some k :: t => ({ w with events := t }, .key k)
        | none :: t => ({ w with events := t }, .timeout)
        | [] => (w, .timeout)
      else (w, .refused)
    | .show row col colour letters =>
      if (r.screen = true) ∧ (row < w.rows) ∧ (col + letters.length ≤ w.cols) ∧ (∀ c ∈ letters, 32 ≤ c ∧ c ≤ 126) then
        ({ w with picture := fun y x => if (y = row) ∧ (col ≤ x) ∧ (x < col + letters.length) then letters[x - col]?.map (fun c => ⟨c, colour⟩) else w.picture y x, cursor := (row, col + letters.length) },
          if letters = [] then .size w.rows w.cols else .ok)
      else (w, .refused)
/-- any machine code with any input, and all that it starts: what is asked next, and by which process, after these answers; `none`: it has ended -/
abbrev Program := List Answer → Option (Nat × Ask)
/-- it runs for at most `n` requests; whatever ends it (itself, the time, a key, a mistake) is a smaller `n`. The answers are all that it learns -/
def play (p : Program) : Nat → World → List Answer → World × List Answer
  | 0, w, l => (w, l)
  | n + 1, w, l => match p l with
    | none => (w, l)
    | some (who, a) => play p n (serve w who a).1 (l ++ [(serve w who a).2])
/-- the rectangle is gone: the system draws its own text again -/
def blank : Nat → Nat → Option Cell := fun _ _ => none
/-- one command: rights `r` are typed; then nothing of it is left but the disk. The limit on the disk says nothing about keys and screen -/
def command (w : World) (r : Rights) (p : Program) (n : Nat) : World :=
  if r.within w.limit then { (play p n { w with procs := [r] } []).1 with procs := [], picture := blank, cursor := (0, 0) } else w
/-- the state in which the system waits for a command, and to which it comes back -/
def Safe (w : World) : Prop := (w.procs = []) ∧ (w.picture = blank)
/-- the claim, for one command. It says nothing about how long things take: by many short waits a program can count out when a key came -/
def Claim : Prop := ∀ (w : World) (r : Rights) (p : Program) (n : Nat), Safe w →
  (Safe (command w r p n) ∧ (command w r p n).limit = w.limit) ∧
  (∀ (b : Nat), ¬ may r.write b → (command w r p n).disk b = w.disk b) ∧
  -- without `share`, whatever the program starts has no rights
  (r.share = false → ∀ q ∈ (play p n { w with procs := [r] } []).1.procs.drop 1, q.nothing) ∧
  -- the same answers to the waits (`events`) and the same readable blocks: the same answers to all
  (∀ (u : World), u.events = w.events → u.rows = w.rows → u.cols = w.cols → (∀ (b : Nat), may r.read b → u.disk b = w.disk b) → (play p n { u with procs := [r] } []).2 = (play p n { w with procs := [r] } []).2)
end Sandbox
