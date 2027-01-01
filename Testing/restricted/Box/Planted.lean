/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A witness, and wrong versions that the promise refuses. -/
import Box.Proof
namespace Box

/-- a driver that does what it is told -/
def honest : Driver := ⟨fun _ d n => some (d n), fun _ d n x => (fun c => if c = n then x else d c, true)⟩

theorem honest_good : honest.Good := by
  refine ⟨fun _ _ _ _ h => (Option.some.inj h).symm, fun _ _ _ _ h => (Option.some_ne_none _ h).elim,
    fun _ _ _ _ _ h => by simp [honest, h], fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp [honest],
    fun _ _ _ _ _ => by simp [honest]⟩

/-- may read block 7, may write block 9; 4096 bytes of memory at 0x80400000 -/
def setup : Setup := ⟨[⟨7, 1⟩], [⟨9, 1⟩], 100, 0x80400000, 4096⟩

/-- a program that always asks the same; its registers are the request and the last answer -/
def asks (c : Call) : Adapter (Call × UInt64) UInt64 :=
  ⟨fun _ _ r m => (.call, r, m), (·.1), fun r x => (r.1, x)⟩

theorem asks_good (c : Call) : (asks c).Good := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

def start (c : Call) : World (Call × UInt64) :=
  ⟨(c, 99), List.replicate 4096 0, fun n => Vector.replicate 512 n.toUInt8, [], false⟩

/-- WITNESS: it asks for an allowed block, and gets it: the answer is 0 and the bytes are there. -/
theorem gets_its_block :
    let c : Call := ⟨0x10000, 7, 0x80400000, 0⟩
    let w := play (asks c) honest decideCall setup (fun _ => 0) (start c) 1
    w.regs.2 = 0 ∧ w.memory.take 512 = List.replicate 512 7 ∧ w.stopped = false := by
  refine ⟨by rfl, by decide +kernel, by rfl⟩

/-- WITNESS: a block that it may not write it does not get. -/
theorem refused :
    let c : Call := ⟨0x10001, 8, 0x80400000, 0⟩
    (play (asks c) honest decideCall setup (fun _ => 0) (start c) 1).regs.2 = errno 13 := by rfl

/-- WRONG decision: the rights are not looked at. -/
def noRights : Decide := fun u c =>
  if c.number = 0x10001 then .write c.a0 (c.a1 - u.start) else .stop

theorem planted_rights_ignored : ¬ Promise noRights := by
  intro p
  have h := p.changes_nothing (asks ⟨0x10001, 8, 0x80400000, 0⟩) honest honest_good setup
    (fun _ => (0 : UInt64)) (start ⟨0x10001, 8, 0x80400000, 0⟩) 1 8
    (by simp [may, setup])
  exact absurd (congrArg (·.toList.head?) h) (by decide +kernel)

/-- WRONG decision: one block too many (`≤` for `<`). -/
def allowedOff : List Range → UInt64 → Bool
  | [], _ => false
  | r :: l, b => if r.first ≤ b ∧ b - r.first ≤ r.count then true else allowedOff l b

def offByOne : Decide := fun u c =>
  if c.number = 0x10001 ∧ allowedOff u.write c.a0 = true then .write c.a0 (c.a1 - u.start)
  else .stop

theorem planted_off_by_one : ¬ Promise offByOne := by
  intro p
  have h := p.changes_nothing (asks ⟨0x10001, 10, 0x80400000, 0⟩) honest honest_good setup
    (fun _ => (0 : UInt64)) (start ⟨0x10001, 10, 0x80400000, 0⟩) 1 10
    (by simp [may, setup])
  exact absurd (congrArg (·.toList.head?) h) (by decide +kernel)

/-- WRONG adapter: it hands the program one value of the system. -/
def leaks : Adapter (Call × UInt64) UInt64 :=
  ⟨fun s _ r m => (.fault, (r.1, s), m), (·.1), fun r x => (r.1, x)⟩

theorem planted_leak_not_good : ¬ leaks.Good := by
  intro g
  have h := g.alike 0 1 0 (⟨0, 0, 0, 0⟩, 0) []
  exact absurd (congrArg (·.2.1.2) h) (by decide)

/-- ... and without that assumption the promise would be false. -/
theorem planted_leak_learns :
    let c : Call := ⟨0, 0, 0, 0⟩
    (play leaks honest decideCall setup (fun _ => 0) (start c) 1).regs ≠
    (play leaks honest decideCall setup (fun _ => 1) (start c) 1).regs := by
  intro c h
  exact absurd (congrArg Prod.snd h) (by decide)

/-- WRONG driver: it writes the next block as well. -/
def spills : Driver :=
  ⟨honest.read, fun _ d n x => (fun c => if c = n ∨ c = n + 1 then x else d c, true)⟩

theorem planted_spill_not_good : ¬ spills.Good := by
  intro g
  have h := g.write_only 0 (fun _ => Vector.replicate 512 0) 9 (Vector.replicate 512 1) 10 (by decide)
  exact absurd (congrArg (·.toList.head?) h) (by decide +kernel)

/-- ... and with it the disk changes outside the rights. -/
theorem planted_spill_changes :
    let c : Call := ⟨0x10001, 9, 0x80400000, 0⟩
    (play (asks c) spills decideCall setup (fun _ => 0) (start c) 1).disk 10 ≠ (start c).disk 10 := by
  intro c h
  exact absurd (congrArg (·.toList.head?) h) (by decide +kernel)

/-- WRONG decision: prints from any place (a program could see the system's memory). -/
def leaky : Decide := fun _ c => .print c.a0 c.a1

theorem planted_print_outside : ¬ Promise leaky := by
  intro p
  have h := p.stays_inside setup ⟨0, 5000, 1, 0⟩
  exact absurd (UInt64.le_iff_toNat_le.1 h.2) (by decide)

/-- WRONG decision: an allowed block, to any place (it would overwrite the system's memory). -/
def wildRead : Decide := fun _ c => .read 7 c.a1

theorem planted_read_outside : ¬ Promise wildRead := by
  intro p
  have h := p.stays_inside setup ⟨0x10000, 7, 4000, 0⟩
  exact absurd (UInt64.le_iff_toNat_le.1 h.2) (by decide)

/-- WRONG decision: everything is refused. It keeps the promise; it does not serve. -/
def refuseAll : Decide := fun _ _ => .answer (errno 13)

theorem planted_refuses_all_promises : Promise refuseAll :=
  promise_of _ (fun _ _ => ⟨fun _ _ h => by simp [refuseAll] at h, fun _ _ h => by simp [refuseAll] at h⟩)
    (fun _ _ => trivial)

theorem planted_refuses_all_serves_not : ¬ Serves refuseAll := by
  intro p
  let c : Call := ⟨0x10000, 7, 0x80400000, 0⟩
  have h := p.reads (asks c) honest setup c 0 (start c) _ rfl (by decide) ⟨⟨7, 1⟩, by simp [setup], by decide⟩
    (by simp [Inside, setup, c]) rfl
  exact absurd (congrArg (fun w => w.memory.head?) h) (by decide +kernel)

end Box
