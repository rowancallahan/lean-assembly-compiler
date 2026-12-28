/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: command line of the simulator.
-/
import Sim.Programs
import Sim.LookupCases
import Sim.Check

open SEL4 Sim

/-- `K kind w | registers at the trap`: feeds what QEMU's trap entry saw to the port, and prints what the port says. -/
def replay (lines : List String) : Array String :=
  let word (s : String) : Word := s.toNat!.toUInt64
  (lines.foldl (init := boot 1) fun m l =>
    match (l.splitOn " ").map word with
    | kind :: w :: regs =>
      if h : regs.toArray.size = numRegisters then trap { m with regs := ⟨⟨regs.toArray, h⟩⟩ } kind w
      else panic! "replay: number of registers"
    | _ => panic! "replay: bad line").out

def line (ws : List Word) : String := " ".intercalate (ws.map hex)

/-- Writes the cases for QEMU and prints the port's answers. -/
def writeLookupCases (file : String) : IO Unit := do
  let cases := lookupCases 400
  IO.FS.writeBinFile file (ByteArray.mk (cases.flatMap bytes).toArray)
  for c in cases do
    let answer := line (portAnswer c)
    IO.println answer

def main (args : List String) : IO Unit := do
  match args with
  | ["ipc"] => (runUser ipcPrograms 1000 (boot 0)).out.forM IO.println
  | ["check"] => IO.println (← IO.ofExcept checkAll)
  | ["asm", "ipc"] => IO.print (programsAsm ipcPrograms)
  | ["asm", "spin"] => IO.print (programsAsm spinPrograms)
  | ["replay", file] => (replay (← IO.FS.lines file).toList).forM IO.println
  | ["lookup", file] => writeLookupCases file
  | _ => throw (IO.userError "ipc | check | asm ipc | asm spin | replay FILE | lookup FILE")
