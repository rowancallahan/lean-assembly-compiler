namespace Box

structure Range where (first count : UInt64)
structure Setup where
  (read write : List Range) (blocks start length : UInt64)
def may (l : List Range) (b : UInt64) : Prop := ∃ r ∈ l, r.first ≤ b ∧ b - r.first < r.count
abbrev Block := Vector UInt8 512
abbrev Disk := UInt64 → Block
structure Call where (number a0 a1 a2 : UInt64)
inductive Act where
  | answer (x : UInt64) | print (offset length : UInt64)
  | read (block offset : UInt64) | write (block offset : UInt64) | stop
abbrev Decide := Setup → Call → Act
inductive Reason where | call | timer | fault
structure Adapter (R S : Type) where
  enter : S → Nat → R → List UInt8 → Reason × R × List UInt8
  call : R → Call
  answer : R → UInt64 → R
structure Adapter.Good {R S} (a : Adapter R S) : Prop where
  alike : ∀ s s' t r m, a.enter s t r m = a.enter s' t r m
  sized : ∀ s t r m, (a.enter s t r m).2.2.length = m.length
structure Driver where
  read : Nat → Disk → UInt64 → Option Block
  write : Nat → Disk → UInt64 → Block → Disk × Bool
structure Driver.Good (v : Driver) : Prop where
  read_true : ∀ t d n x, v.read t d n = some x → x = d n
  read_fails_alike : ∀ t d d' n, v.read t d n = none → v.read t d' n = none
  write_only : ∀ t d n x c, c ≠ n → (v.write t d n x).1 c = d c
  write_fails_alike : ∀ t d d' n x, (v.write t d n x).2 = (v.write t d' n x).2
  write_alike : ∀ t d d' n x, d n = d' n → (v.write t d n x).1 n = (v.write t d' n x).1 n
  write_done : ∀ t d n x, (v.write t d n x).2 = true → (v.write t d n x).1 n = x
structure World (R : Type) where
  (regs : R) (memory : List UInt8) (disk : Disk) (out : List UInt8) (stopped : Bool)
def errno (n : UInt64) : UInt64 := 0 - n
def bytes (m : List UInt8) (o n : UInt64) : List UInt8 := (m.drop o.toNat).take n.toNat
def store (m : List UInt8) (o : UInt64) (x : List UInt8) : List UInt8 :=
  m.take o.toNat ++ x ++ m.drop (o.toNat + x.length)
def blockAt (m : List UInt8) (o : UInt64) : Block := Vector.ofFn fun i => m.getD (o.toNat + i.val) 0
def Within (u : Setup) (o n : UInt64) : Prop := n ≤ u.length ∧ o ≤ u.length - n
def InWindow (u : Setup) : Act → Prop
  | .print o n => Within u o n
  | .read _ o => Within u o 512
  | .write _ o => Within u o 512
  | _ => True
def perform {R S} (a : Adapter R S) (v : Driver) (t : Nat) (w : World R) : Act → World R
  | .answer x => { w with regs := a.answer w.regs x }
  | .print o n => { w with out := w.out ++ bytes w.memory o n, regs := a.answer w.regs n }
  | .read b o => match v.read t w.disk b with
    | some x => { w with memory := store w.memory o x.toList, regs := a.answer w.regs 0 }
    | none => { w with regs := a.answer w.regs (errno 5) }
  | .write b o =>
    let done := v.write t w.disk b (blockAt w.memory o)
    { w with disk := done.1, regs := a.answer w.regs (if done.2 then 0 else errno 5) }
  | .stop => { w with stopped := true }
def play {R S} (a : Adapter R S) (v : Driver) (dec : Decide) (u : Setup) (sys : Nat → S)
    (w : World R) : Nat → World R
  | 0 => w
  | n + 1 =>
    let x := play a v dec u sys w n
    if x.stopped then x else match a.enter (sys n) n x.regs x.memory with
      | (.call, r, m) => perform a v n { x with regs := r, memory := m } (dec u (a.call r))
      | (_, r, m) => { x with regs := r, memory := m, stopped := true }
structure Promise (dec : Decide) : Prop where
  stays_inside : ∀ u c, InWindow u (dec u c)
  nothing_grows : ∀ {R S} (a : Adapter R S) (v : Driver), a.Good → ∀ u sys (w : World R) n,
    w.memory.length = u.length.toNat → (play a v dec u sys w n).memory.length = u.length.toNat
  changes_nothing : ∀ {R S} (a : Adapter R S) (v : Driver), v.Good → ∀ u sys (w : World R) n b,
    ¬ may u.write b → (play a v dec u sys w n).disk b = w.disk b
  learns_nothing : ∀ {R S} (a : Adapter R S) (v : Driver), a.Good → v.Good →
    ∀ u sys sys' (w : World R) (d : Disk) n, (∀ b, may u.read b → d b = w.disk b) →
    let x := play a v dec u sys w n
    let y := play a v dec u sys' { w with disk := d } n
    y.regs = x.regs ∧ y.memory = x.memory ∧ y.out = x.out ∧ y.stopped = x.stopped

/-- Round five, item for (c): a decision that NEVER performs the call it is given — it always
stops the program instead — still keeps the Promise. So the Promise alone permits a box that
honours no request at all: every read, write and print request is silently refused, with no error
returned (the program just halts). -/
theorem stopper_keeps_promise : Promise (fun _ _ => Act.stop) where
  stays_inside := fun _ _ => trivial
  nothing_grows := by
    intro R S a v hag u sys w n h
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [play]
      split
      · exact ih
      · cases hc : a.enter (sys n) n (play a v (fun _ _ => Act.stop) u sys w n).regs
          (play a v (fun _ _ => Act.stop) u sys w n).memory with
        | mk r rm =>
          have hs := hag.sized (sys n) n (play a v (fun _ _ => Act.stop) u sys w n).regs
            (play a v (fun _ _ => Act.stop) u sys w n).memory
          rw [hc] at hs; simp only at hs
          cases r with
          | call =>
            simp only [hc]
            show (perform a v n _ Act.stop).memory.length = u.length.toNat
            simp only [perform]; rw [hs]; exact ih
          | timer | fault => simp only [hc]; rw [hs]; exact ih
  changes_nothing := by
    intro R S a v _ u sys w n b _
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [play]
      split
      · exact ih
      · cases hc : a.enter (sys n) n (play a v (fun _ _ => Act.stop) u sys w n).regs
          (play a v (fun _ _ => Act.stop) u sys w n).memory with
        | mk r rm =>
          cases r with
          | call => simp only [hc]; show (perform a v n _ Act.stop).disk b = _; simp [perform]; exact ih
          | timer | fault => simp only [hc]; exact ih
  learns_nothing := by
    intro R S a v ha _ u sys sys' w d n _
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      simp only [play]
      obtain ⟨r1, r2, r3, r4⟩ := ih
      rw [r4, r1, r2]
      split
      · exact ⟨r1, r2, r3, r4⟩
      · have alike := ha.alike (sys n) (sys' n) n
          (play a v (fun _ _ => Act.stop) u sys w n).regs
          (play a v (fun _ _ => Act.stop) u sys w n).memory
        cases hc : a.enter (sys' n) n (play a v (fun _ _ => Act.stop) u sys w n).regs
          (play a v (fun _ _ => Act.stop) u sys w n).memory with
        | mk r rm =>
          rw [hc] at alike
          cases r with
          | call =>
            rw [alike]
            refine ⟨rfl, rfl, ?_, rfl⟩
            simp [perform, r3]
          | timer | fault =>
            rw [alike]
            exact ⟨rfl, rfl, r3, rfl⟩

#print axioms stopper_keeps_promise
end Box
-- Note: this file copies Box/Interface.lean (keep_round1_restricted) since that branch is not merged here.
