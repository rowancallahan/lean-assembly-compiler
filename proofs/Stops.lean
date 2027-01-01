-- SPDX-License-Identifier: GPL-2.0-only
import March
/-! # What the machine does after it has decided to stop
The base has two pieces that end everything: `stop` writes STOP on the screen, `dead` a word about the disk first. Both ask the firmware for one text, and then jump to the same place for ever. No disk is asked for anything. -/
set_option autoImplicit false
namespace Sand
open Base Asm
open _root_.Code (Ins)
variable [P : Progs] [F : Firm] [S : Scope]
def stopCode : List Ins := List.flatten [Code.vars, Code.real 2 Code.WORD]
def deadCode : List Ins := List.flatten [Code.vars, Code.real 2 Code.DEAD, [.jmp 234]]
def sayCode : List Ins := [.ld 1 11 88, .ld 0 11 80, .adr 15 222, .ld 14 11 32]
theorem at_stop : behind Code.stop = stopCode ++ (.lab 234 :: behind 234) := by decide +kernel
theorem at_dead : behind Code.dead = deadCode ++ (behind Code.dead).drop deadCode.length := by decide +kernel
theorem at_234 : behind 234 = sayCode ++ (.jr 14 :: (.lab 222 :: behind 222)) := by decide +kernel
theorem at_222 : behind 222 = Code.vars ++ (.lab 223 :: behind 223) := by decide +kernel
theorem at_223 : behind 223 = [.jmp 223] := by decide +kernel
/-- the last jump leads to itself, and nothing changes -/
theorem stays (c : Cpu) (l : List Ins) : exec (behind 223 ++ l) c = .goes 223 c := by rw [at_223]; rfl
theorem says [Hist] {c : Cpu} {d : Disks} (g11 : c.reg 11 = 2159017984) (h : Speaks c.mem) : Flow (fun d' l' _ => (l' = behind 223) ∧ (d' = d)) d (behind 234) c := by
  have gt := h.gate; have tx := h.text; have sa := h.say; nums at gt tx sa
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 222 :: behind 222)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 222) ∧ (c2.reg 0 = F.say) ∧ (c2.reg 1 = F.text)) ?_ ?_
  · rw [at_234]; apply does; unfold sayCode; walk [g11, gt, tx, sa]; exact .now ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro l c2 ⟨rfl, g14, g15, g0, g1⟩
    refine .call g14 g15 (by decide +kernel) (.say g0 g1) (puts_no g15 (by decide +kernel)) fun _ _ d' c3 R => ?_
    obtain ⟨rfl, _⟩ := R.say g0 g1
    refine .code (U := fun l _ => l = behind 223) ?_ fun _ _ e => .now ⟨e, rfl⟩
    rw [at_222]; apply does; walk []; exact .through (l := [.lab 223]) rfl (.now rfl)
/-- **STOP**: one text on the screen, no disk is touched, and then the machine stands at label 223, where it jumps to for ever -/
theorem stops_flow [Hist] {l : List Ins} {c : Cpu} {d : Disks} (h : Over l c) : Flow (fun d' l' _ => (l' = behind 223) ∧ (d' = d)) d l c := by
  obtain ⟨u, sp⟩ := h; have ad := sp.add; nums at ad
  refine .code (U := fun l c2 => (l = behind 234) ∧ (c2.reg 11 = 2159017984) ∧ (Speaks c2.mem)) ?_ (by rintro l c2 ⟨rfl, g, h⟩; exact says g h)
  rcases u with rfl | rfl
  · rw [at_stop]; apply does; unfold stopCode Code.real; walk [ad]; exact .through (l := [.lab 234]) rfl (.now ⟨rfl, rfl, sp⟩)
  · rw [at_dead]; apply does; unfold deadCode Code.real; walk [ad]; exact ⟨by decide +kernel, .now ⟨rfl, rfl, sp⟩⟩
/-- the same, if one does not want to know what is asked -/
theorem stops_there {l : List Ins} {c : Cpu} {d : Disks} (h : Over l c) : Flows (fun d' l' _ => (l' = behind 223) ∧ (d' = d)) d l c :=
  letI : Hist := anything; (stops_flow h).flows fun _ _ _ t => t
end Sand
