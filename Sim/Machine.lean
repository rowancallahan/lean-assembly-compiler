/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: a small machine for user programs.
-/
import SEL4.Entry

/-! User programs of a few instructions, each one RISC-V instruction. The simulator runs them against the port; the
assembler text made from the same programs runs on QEMU. -/

namespace Sim
open SEL4 Register

inductive Instr where
  | li (r : Register) (n : Int)
  | add (r : Register) (a : Register) (b : Register)
  | addi (r : Register) (a : Register) (n : Int)
  | j (offset : Int)
  | ecall
deriving Repr, Inhabited

abbrev Prog := List Instr

def regName (r : Register) : String := ((toString (repr r)).splitOn ".").getLast!.toLower

def Instr.asm : Instr → String
  | .li r n => s!"addi {regName r}, zero, {n}"
  | .add r a b => s!"add {regName r}, {regName a}, {regName b}"
  | .addi r a n => s!"addi {regName r}, {regName a}, {n}"
  | .j k => s!"j . + ({k * 4})"
  | .ecall => "ecall"

def programsAsm (ps : List Prog) : String :=
  ".option norvc\n.section .user, \"ax\"\n" ++ String.join ((List.range ps.length).zip ps |>.map fun (i, p) =>
    s!".org {i * 0x400}\n" ++ String.join (p.map (·.asm ++ "\n")))

def int (n : Int) : Word := n.toInt64.toUInt64

/-- seL4's debug system call `SysDebugPutChar`; handled outside the port, in the simulator and in qemu/glue.c. -/
def putCharNumber : Word := int (-9)

def hex (w : Word) : String := "0x" ++ String.ofList (Nat.toDigits 16 w.toNat)

def threadLine (s : KernelState) : String :=
  let r := fun (i : Register) => (sel4Registers s)[i.index]!
  s!"{hex (sel4Current s)} pc={hex (r NextIP)} a0={hex (r A0)} a1={hex (r A1)} a2={hex (r A2)} a3={hex (r A3)} a4={hex (r A4)} a5={hex (r A5)} t0={hex (r T0)}"

/-- What the trap entry prints: event, then the thread that runs next with its registers. -/
def traceLine (kind : Word) (w : Word) (s : KernelState) : String :=
  s!"K {kind} {hex w} -> " ++ threadLine s

instance : Inhabited KernelState := ⟨emptyState⟩
instance : Inhabited UserContext := ⟨newContext⟩

structure Run where
  s : KernelState
  regs : UserContext
  out : Array String := #[]
deriving Inhabited

def ofExcept {α : Type} [Inhabited α] : Except String α → α
  | .ok a => a
  | .error e => panic! e

def current (s : KernelState) : UserContext :=
  match lookupTCB s.ksCurThread.fromPPtr s.ksPSpace with
  | some t => t.tcbContext
  | none => panic! "no current thread"

def trap (m : Run) (kind : Word) (w : Word) : Run :=
  let s := ofExcept (sel4Entry m.s kind w m.regs.fromUC.toArray)
  { s := s, regs := current s, out := m.out.push (traceLine kind w s) }

def get (m : Run) (r : Register) : Word := m.regs.fromUC[r.index]
def set (m : Run) (r : Register) (w : Word) : Run := { m with regs := ⟨m.regs.fromUC.set r.index w⟩ }

/-- One user instruction. `NextIP` is the program counter while the thread runs. -/
def step (ps : List Prog) (m : Run) : Run :=
  let pc := get m NextIP
  let off := (pc - userBase).toNat
  let i := ps[off / 0x400]![off % 0x400 / 4]!
  let next := set m NextIP (pc + 4)
  match i with
  | .li r n => set next r (int n)
  | .add r a b => set next r (get m a + get m b)
  | .addi r a n => set next r (get m a + int n)
  | .j k => set m NextIP (pc + int (4 * k))
  | .ecall =>
    if get m A7 = putCharNumber then { next with out := m.out.push s!"U {hex (get m A0)}" }
    else trap (set next FaultIP pc) 0 (get m A7)

def isIdle (s : KernelState) : Bool := s.ksCurThread == s.ksIdleThread

/-- Run until the idle thread runs. -/
def runUser (ps : List Prog) : Nat → Run → Run
  | 0, m => { m with out := m.out.push "out of fuel" }
  | n + 1, m => if isIdle m.s then { m with out := m.out.push "idle" } else runUser ps n (step ps m)

def boot (system : Word) : Run :=
  let s := ofExcept (sel4Start system)
  { s := s, regs := current s, out := #["boot -> " ++ threadLine s] }

end Sim
