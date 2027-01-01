-- SPDX-License-Identifier: GPL-2.0-only
import Assumed
/-! real_assumed.lean DIR: what sandbox/assumed.py has written there: `meta`, and the memory `r0` .. `r3` at four places of one way into ring 3 and back. Each line of `Handed` and of `Taken` is computed; `files_ok` (Assumed.lean) says that these lines are the assumptions themselves. TEST. -/
open Level Proven.Top X86K JT
/-- r: rax rcx rdx rbx rsp rbp rsi rdi r8 .. r15, rip, flags, cs, ss, cr0 cr3 cr4 efer, gdt gdtLast idt idtLast tr trLast ldt dr7 -/
def stateOf (r : Array Nat) (phys : Nat) (ram : ByteArray) : State MachineData :=
  let g := fun (i : Nat) => UInt64.ofNat r[i]!
  ⟨⟨r[16]!, r[18]!, r[17]!, r[4]!, r[19]!⟩, { regs := { rax := g 0, rcx := g 1, rdx := g 2, rbx := g 3, rsp := g 4, rbp := g 5, rsi := g 6, rdi := g 7, r8 := g 8, r9 := g 9, r10 := g 10, r11 := g 11, r12 := g 12, r13 := g 13, r14 := g 14, r15 := g 15 } },
    ⟨r[20]!, r[21]!, r[22]!, r[23]!, 0, r[24]!, r[25]!, r[26]!, r[27]!, r[28]!, r[29]!, r[30]!, r[31]!, phys⟩, memIn ram, ⟨⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩⟩⟩
def main (a : List String) : IO Unit := do
  let [dir] := a | throw (.userError "real_assumed.lean DIR")
  let l := (← IO.FS.lines (dir ++ "/meta")).map fun l => ((l.splitOn " ").map String.toNat!).toArray
  let #[#[j, R, B, x, phys], s1, s2] := l | throw (.userError "meta")
  let ram := fun (k : Nat) => IO.FS.readBinFile s!"{dir}/r{k}"
  let r0 ← ram 0; let r1 ← ram 1; let r2 ← ram 2; let r3 ← ram 3
  let s := stateOf s1 phys r1; let e := stateOf s2 phys r2
  unless j < 4 ∧ r0.size = r1.size ∧ r0.size = r2.size ∧ r0.size = r3.size ∧ R + 0x12000000 ≤ r0.size ∧ B + 0x200000 ≤ r0.size do throw (.userError "FAIL the files")
  let t := handed phys R B j x (sysIn r0 R B) s (equal r1 r0 R R (fun _ => false)) ++ [("-- and back: ring 0", e.ring == 0), ("rip", e.at'.rip == B + 0x4000 + 0x1017)] ++ taken B j (afterwards R B j r0 r3) e (equal r3 r2 R R (but j)) (same4 R B j r3 r0) (high4 B r3 r0)
  let no := (t.filter fun b => !b.2).map (·.1)
  if !no.isEmpty then
    IO.println s!"firmware, line by line: {firm phys R B j x s}"
    throw (.userError s!"FAIL not true on this image: {no}")
  IO.println s!"ok   process {j}, trap {word e.mem (B + 0x21000 - 56)}: {t.length} lines of Handed and Taken"
