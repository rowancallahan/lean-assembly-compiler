-- SPDX-License-Identifier: GPL-2.0-only
import Placed86
import Example86
import Reached
import Volume0
/-! # `enter_machine` speaks of something: a machine that meets all its assumptions together
A disk with the mark, limits and two partitions; on the first one a FAT32 volume with the program file `S`, made of the pieces that `Built` asks for; the second one is empty. `sys` has come from its start to the prompt, `r:2 w:2 S a x` is typed, and the key is Enter (`reached`, proofs/Reached.lean). The base stands at the head of its loop. One assumption is left: that nano's compiler, as a function in Lean, takes the text of `change`, and what it gives is at most 0xFE000 bytes long, so that the file has at most 1 MiB. Lean's kernel cannot compute this; the real one gives 171676 bytes (code/change.sh).
What is not shown: that the machine code of the base itself comes from its first instruction to this place. -/
set_option autoImplicit false
namespace Example
open Proven.Top X86K Joined
open Files (Cmd)
/-- the bytes of the program file; between the pieces are zeros -/
def file (cmd : Cmd) (code : List UInt8) : List UInt8 := (List.range (0x2000 + code.length)).map fun i => (Carry.coding cmd code (0x80000000 + i)).getD 0
theorem file_built (cmd : Cmd) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0xFE000) : Built (file cmd comp.code) cmd comp := by
  refine ⟨made, by omega, fun i b h => ?_⟩
  have hi : i < 0x2000 + comp.code.length := Classical.byContradiction fun n => by rw [coding_low _ (by omega)] at h; cases h
  unfold file; rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, h]; rfl
/-- the disk: block 0 and 1, partition 1 from block 8 on, then zeros. There is only one -/
def disk (f : List UInt8) (e q : Nat) : List UInt8 := if e = 0 then (if q = 0 then Sys.mark0 else if q = 1 then Sys.lim0 else if q < 8 then List.replicate 512 0 else Volume0.sector f (q - 8)) else List.replicate 512 0
theorem disk_same (f : List UInt8) (q : Nat) (h : q ≤ 1) : disk f 0 q = Sys.D0 0 q := by
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> rfl
theorem disk_full (f : List UInt8) (q : Nat) : (disk f 0 q).length = 512 := by
  unfold disk; rw [if_pos rfl]; repeat' split
  · decide +kernel
  · decide +kernel
  · exact List.length_replicate
  · exact Volume0.full0 f _
attribute [local irreducible] Sys.M25 Sys.x25 Sys.M0 Sys.m Sys.mark0 Sys.lim0 Sys.n8 Sys.lineOf
/-- **a machine that meets all that `enter_machine` asks for, all of it together**. The programs of nano `P` may be any -/
theorem enter_some [P : Sand.Progs] (cmd : Cmd) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0xFE000) :
    ∃ (F : Sand.Firm) (fetch : Box.X64.Fetch) (b s : Sys.State) (c : Asm.Cpu) (f w : List UInt8) (words : List _root_.Text) (p : Sandbox.Space),
      (Sys.Start b) ∧ (Sand.Head b s.disk c s [] (Sys.m s.next) Sand.Code.REC) ∧ (Sys.phase s = 3) ∧ (Sys.n8 s.mem (Sys.CEL + 16) = 13) ∧ (0 < Sys.n8 s.mem (Sys.CEL + 96)) ∧ (Sys.n8 s.mem (Sys.CEL + 96) ≤ 200) ∧ (0 ∉ Sys.lineOf s) ∧ (Sys.n8 s.mem (Sys.CEL + 80) + 1 < 18446744073709551616) ∧
      (Sys.n8 s.mem (Sys.CEL + 72) < 4294967296) ∧ (∀ (e : Nat), (s.disk (Sys.n8 s.mem (Sys.CEL + 72)) e).length = 512) ∧ (p.count < 2 ^ 32) ∧ (p.first + p.count ≤ 2 ^ 64) ∧
      (Sandbox.line (Sys.layoutOf s) (Sys.lineOf s) = .runs ⟨[p], [p], false, false, false⟩ w words) ∧ (Sandbox.program (Sys.blocks1 s) (Sys.part1 s) w = some f) ∧ (Built f cmd comp) ∧ (Box.X64.Means F fetch) ∧ (Flat.Reads fetch (codeOf cmd comp)) ∧ (Ints fetch) := by
  obtain ⟨fetch, reads, ints⟩ := fetch_some (codeOf cmd comp)
  obtain ⟨F, means, one, whole⟩ := means_some fetch 1
  let f := file cmd comp.code; let D := disk f
  have blocks01 : ∀ (q : Nat), q ≤ 1 → D 0 q = Sys.D0 0 q := disk_same f
  have lf : f.length = 0x2000 + comp.code.length := by simp [f, file]
  let s : Sys.State := ⟨Sys.M25, D, Sys.x25⟩
  obtain ⟨c, fits⟩ := fits_some (F := F) (by omega) s (Nat.le_trans (Sys.m_short _) (by decide))
  have part : Sys.part1 s = Volume0.sector f := funext fun q => (Sys.at_part blocks01 q).trans (by show disk f 0 (8 + q) = _; unfold disk; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left])
  have back : (⟨Sand.view c.mem, s.disk, s.next⟩ : Sys.State) = s := by rw [← fits.mem]
  refine ⟨F, fetch, ⟨Sys.M0, D, Sys.x0⟩, s, c, f, [83], [[97], [120]], ⟨2568, 8⟩, Sys.start0, ⟨Sys.reached blocks01, (List.nil_append _).symm, rfl, by rw [back]; exact .nil _, fits.at', fits.home, rfl, fun e => absurd (Sys.at_phase.symm.trans e) (by decide), fun _ => ⟨by show Sys.n8 Sys.M25 (Sys.CEL + 72) < _; rw [Sys.at_disk, one]; decide, whole _⟩⟩, Sys.at_phase, Sys.at_key, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, Sys.at_means blocks01, ?_, file_built cmd made short, means, reads, ints⟩
  · show 0 < Sys.n8 Sys.M25 (Sys.CEL + 96); rw [Sys.at_long]; decide
  · show Sys.n8 Sys.M25 (Sys.CEL + 96) ≤ 200; rw [Sys.at_long]; decide
  · rw [show Sys.lineOf s = _ from Sys.at_line]; decide +kernel
  · show Sys.n8 Sys.M25 (Sys.CEL + 80) + 1 < _; rw [Sys.at_last]; decide
  · show Sys.n8 Sys.M25 (Sys.CEL + 72) < _; rw [Sys.at_disk]; decide
  · intro e; show (D (Sys.n8 Sys.M25 (Sys.CEL + 72)) e).length = 512; rw [Sys.at_disk]; exact disk_full f e
  · rw [part, show Sys.blocks1 s = 2560 from Sys.at_blocks blocks01]; exact Volume0.program0 f (by omega) (by omega)
/-- **nothing was left out**: with these alone `enter_machine` can be used, and what it says holds of this machine -/
theorem enter_speaks (some_state : X86KState) [P : Sand.Progs] (cmd : Cmd) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0xFE000) :
    ∃ (F : Sand.Firm) (fetch : Box.X64.Fetch) (s : Sys.State) (c : Asm.Cpu) (p : Sandbox.Space) (words : List _root_.Text), Sand.Flows (S := calm) (Entered fetch s (Sys.n8 s.mem (Sys.CEL + 72)) comp p cmd words) s.disk (Sand.behind Sand.Code.loop) c := by
  obtain ⟨F, fetch, b, s, c, f, w, words, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := enter_some cmd made short
  exact ⟨F, fetch, s, c, p, words, enter_machine some_state h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18⟩
end Example
