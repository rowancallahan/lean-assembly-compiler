/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- SERVES: whenever the program comes back, the system does what it was asked, or says why not.
Read `Right` (the cases) and `theorem serves`. The rest is proof. -/
import Restricted.KernelTwo
import Restricted.KernelWitness
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 100000

namespace Restricted.Kernel
open Box

/-- the answer `x` is in `a0` and the program goes on after the call; no other register changed -/
def Says (a b : World (List UInt64)) (x : UInt64) : Prop :=
  b.stopped = false ∧ b.regs = answerP a.regs x

/-- disk, program memory and screen are as before -/
def Untouched (a b : World (List UInt64)) : Prop :=
  b.disk = a.disk ∧ b.memory = a.memory ∧ b.out = a.out

/-- WHAT IS RIGHT. `a` is the world when the program comes back, `b` when the system is done.
`call`: it came back by a system call. `c`: the call's number and arguments. `t`: the round (the disk
may fail in one round and not in another). -/
structure Right (v : Driver) (u : Setup) (t : Nat) (call : Bool) (c : Call)
    (a b : World (List UInt64)) : Prop where
  /-- No system call (a fault, a breakpoint, an illegal instruction, the time limit: any other
  trap): the run ends, and nothing is changed. -/
  trap : call = false → b.stopped = true ∧ Untouched a b
  /-- EXIT. The run ends, and nothing is changed. -/
  exit : call = true → c.number = 93 → b.stopped = true ∧ Untouched a b
  /-- ALLOWED READ of a block on the disk into 512 bytes of the program's memory: the bytes are the
  block and the answer is 0. If the disk fails: the answer is EIO and nothing is changed. -/
  read : call = true → c.number = 0x10000 → c.a0 < u.blocks → may u.read c.a0 →
    Box.Inside u c.a1 512 → b.disk = a.disk ∧ b.out = a.out ∧
    match v.read t a.disk c.a0 with
    | some _ => Says a b 0 ∧ b.memory = store a.memory (c.a1 - u.start) (a.disk c.a0).toList
    | none => Says a b (errno 5) ∧ b.memory = a.memory
  /-- ALLOWED WRITE from 512 bytes of the program's memory: the block holds them, no other block is
  changed, the answer is 0. If the disk fails: the answer is EIO, and that one block may then hold
  anything. -/
  write : call = true → c.number = 0x10001 → c.a0 < u.blocks → may u.write c.a0 →
    Box.Inside u c.a1 512 → b.memory = a.memory ∧ b.out = a.out ∧
    (∀ n, n ≠ c.a0 → b.disk n = a.disk n) ∧
    if (v.write t a.disk c.a0 (blockAt a.memory (c.a1 - u.start))).2 = true
    then Says a b 0 ∧ b.disk c.a0 = blockAt a.memory (c.a1 - u.start)
    else Says a b (errno 5)
  /-- REFUSED: a block on the disk that the rights do not give. The answer is EACCES, and nothing
  is changed. -/
  refused : call = true → c.a0 < u.blocks →
    (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨ (c.number = 0x10001 ∧ ¬ may u.write c.a0) →
    Says a b (errno 13) ∧ Untouched a b
  /-- PRINT of at most 512 bytes of the program's memory: exactly those bytes are added to the
  screen, and the answer is how many. -/
  print : call = true → c.number = 64 → c.a0 = 1 → c.a2 ≤ 512 → Box.Inside u c.a1 c.a2 →
    Says a b c.a2 ∧ b.disk = a.disk ∧ b.memory = a.memory ∧
    b.out = a.out ++ bytes a.memory (c.a1 - u.start) c.a2
  /-- ANYTHING ELSE (an unknown number, a block that is not on the disk, bytes outside the
  program's memory, more than 512 to print): an error number, and nothing is changed. -/
  other : call = true → c.number ≠ 93 →
    ¬ ((c.number = 0x10000 ∨ c.number = 0x10001) ∧ c.a0 < u.blocks ∧
      (Box.Inside u c.a1 512 ∨ (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨
        (c.number = 0x10001 ∧ ¬ may u.write c.a0))) →
    ¬ (c.number = 64 ∧ c.a0 = 1 ∧ c.a2 ≤ 512 ∧ Box.Inside u c.a1 c.a2) →
    (∃ e, 0 < e ∧ e < 4096 ∧ Says a b (errno e)) ∧ Untouched a b

/-- the kernel's function of a world is right -/
theorem perform_right (v : Driver) (good : v.Good) (u : Setup) (t : Nat) (call : Bool) (c : Call)
    (a : World (List UInt64)) (going : a.stopped = false) :
    Right v u t call c a
      (if call then perform answers v t a (decideCall u c) else { a with stopped := true }) := by
  have below : ∀ {x y : UInt64}, x < y → ¬ y ≤ x := fun h => UInt64.not_le.2 h
  have no : call = false → call = true → False := fun h k => by rw [h] at k; cases k
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n
    have d : decideCall u c = .stop := by simp [decideCall, n]
    simp only [h, if_true, d, perform]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n lt m i
    have d : decideCall u c = .read c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    cases r : v.read t a.disk c.a0 with
    | none => refine ⟨?_, ?_, ⟨going, rfl⟩, ?_⟩ <;> first | trivial | rfl
    | some x =>
      have e := good.read_true _ _ _ _ r
      subst e
      refine ⟨?_, ?_, ⟨going, rfl⟩, ?_⟩ <;> first | trivial | rfl
  · intro h n lt m i
    have d : decideCall u c = .write c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    refine ⟨by trivial, by trivial, fun k hk => good.write_only _ _ _ _ _ hk, ?_⟩
    split
    · exact ⟨⟨going, rfl⟩, good.write_done _ _ _ _ ‹_›⟩
    · exact ⟨going, rfl⟩
  · intro h lt w
    have d : decideCall u c = .answer (errno 13) := by
      rcases w with ⟨n, x⟩ | ⟨n, x⟩ <;> simp [decideCall, block, n, below lt, allowed_no _ _ x]
    simp only [h, if_true, d, perform]
    refine ⟨⟨going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n one le i
    have d : decideCall u c = .print (c.a1 - u.start) c.a2 := by
      have : ¬ 512 < c.a2 := UInt64.not_lt.2 le
      simp [decideCall, n, one, this, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    refine ⟨⟨going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h ne nb np
    have err : ∃ e, 0 < e ∧ e < 4096 ∧ decideCall u c = .answer (errno e) := by
      have inside_not : ∀ x y, ¬ Box.Inside u x y → inside u x y = false := fun x y h => by
        unfold Box.inside; exact if_neg h
      unfold decideCall
      rw [if_neg ne]
      split
      · rename_i n64
        split
        · exact ⟨9, by decide, by decide, rfl⟩
        rename_i one
        split
        · exact ⟨22, by decide, by decide, rfl⟩
        rename_i le
        have i : ¬ Box.Inside u c.a1 c.a2 := fun i =>
          np ⟨n64, Classical.not_not.1 one, UInt64.not_lt.1 le, i⟩
        rw [inside_not _ _ i, if_pos rfl]
        exact ⟨14, by decide, by decide, rfl⟩
      have blk : ∀ rights (act : UInt64 → UInt64 → Act),
          (c.number = 0x10000 ∨ c.number = 0x10001) →
          (¬ may rights c.a0 → (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨
            (c.number = 0x10001 ∧ ¬ may u.write c.a0)) →
          ∃ e, 0 < e ∧ e < 4096 ∧ block u c rights act = .answer (errno e) := by
        intro rights act which refuse
        unfold block
        split
        · exact ⟨22, by decide, by decide, rfl⟩
        rename_i on
        have lt : c.a0 < u.blocks := UInt64.not_le.1 on
        split
        · exact ⟨13, by decide, by decide, rfl⟩
        rename_i al
        have m : may rights c.a0 := allowed_may _ _ (by simpa using al)
        have i : ¬ Box.Inside u c.a1 512 := fun i => nb ⟨which, lt, .inl i⟩
        rw [inside_not _ _ i, if_pos rfl]
        exact ⟨14, by decide, by decide, rfl⟩
      split
      · rename_i n
        exact blk _ _ (.inl n) (fun x => .inl ⟨n, x⟩)
      split
      · rename_i n
        exact blk _ _ (.inr n) (fun x => .inr ⟨n, x⟩)
      exact ⟨38, by decide, by decide, rfl⟩
    obtain ⟨e, lo, hi, d⟩ := err
    simp only [h, if_true, d, perform]
    refine ⟨⟨e, lo, hi, going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- SERVES. From any moment at which the program has just given the processor back (`y`), with its
registers `q` and memory `w`: every run gets to a state that shows a world `b` that is right; if the
run goes on it is back at the top of the loop, if not it is at `stop` after a call and at `killed`
after anything else.

NOT promised: that the disk ever succeeds. It all rests on `NanoDoes`, which is not yet shown. -/
theorem serves [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (start : Boot image u program x)
    (reach : Reach image v u.blocks x y) (back : atM y.s afterDown)
    (q : List UInt64) (hq : q.length = 50) (regs : Holds y.s image.P.toNat (words q))
    (w : List UInt8) (wl : w.length = winSize) (win : Holds y.s window w) :
    First v u.blocks (fun z => ∃ b,
      Shows (if reg y.s 10 = 8 then image.stop else image.killed) y.round b z ∧
      Right v u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
        ⟨q, w, y.disk, y.out, false⟩ b) y := by
  refine (one_round v good u program x y fit nano start reach back answers rfl rfl q hq regs w wl
    win).mono (fun z h => ?_)
  obtain ⟨q', w', ended, l1, h1, l2, h2, phase, n, e⟩ := h
  refine ⟨⟨q', w', z.disk, z.out, ended⟩, ⟨l1, h1, l2, h2, rfl, rfl, phase, n⟩, ?_⟩
  rw [← e]
  have r := perform_right v good u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
    ⟨q, w, y.disk, y.out, false⟩ rfl
  simp only [decide_eq_true_eq] at r
  exact r

/- Planted: three systems that `Right` refuses. The setting: one block, all rights, 512 bytes of
memory holding ones, a disk of zeros that does as asked. -/

def pu : Setup := ⟨[⟨0, 1⟩], [⟨0, 1⟩], 1, 0, 512⟩
def pa : World (List UInt64) :=
  ⟨List.replicate 50 0, List.replicate 512 1, fun _ => Vector.replicate 512 0, [], false⟩
def writeCall : Call := ⟨0x10001, 0, 0, 0⟩

theorem writeCall_met : writeCall.number = 0x10001 ∧ writeCall.a0 < pu.blocks ∧
    may pu.write writeCall.a0 ∧ Box.Inside pu writeCall.a1 512 := by
  refine ⟨rfl, by decide, ⟨⟨0, 1⟩, by simp [pu], by decide, by decide⟩, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

/-- a system that refuses everything -/
theorem refuse_all_refused : ¬ Right idealDriver pu 0 true writeCall pa
    { pa with regs := answerP pa.regs (errno 13) } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  have := congrArg (fun l => l.getD 10 0) e.1.2
  simp [pa, answerP, errno] at this
  exact absurd this (by decide)

/-- a system that ends every run -/
theorem end_all_refused : ¬ Right idealDriver pu 0 true writeCall pa { pa with stopped := true } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  cases e.1.1

/-- a system that answers 0 without writing -/
theorem no_write_refused : ¬ Right idealDriver pu 0 true writeCall pa
    { pa with regs := answerP pa.regs 0 } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  have := congrArg (fun b : Block => b[0]) e.2
  simp [pa, writeCall, pu, blockAt] at this

end Restricted.Kernel
