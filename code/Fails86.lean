-- SPDX-License-Identifier: GPL-2.0-only
import Placed86
import Example86
/-! # The conclusions can be false
A theorem says nothing if its conclusion holds whatever happens; `joined`, `machine_files` and `enter_machine` were such ones once. Here is a disk in a third state, neither the old tree nor the new one, and for it the conclusion of each of them is false, also on a machine that meets all other assumptions. -/
set_option autoImplicit false
namespace Joined
open Proven.Top X86K
open Files (Order Cmd Op Stop done tree wanted)
/-- the first sector of a very small FAT32 volume: sectors of 512 bytes, one in a cluster, the table in sector 1, 8 sectors, the root directory in cluster 2 -/
def boot0 : List UInt8 := (List.range 512).map fun i => if i = 12 then 2 else if i = 13 then 1 else if i = 14 then 1 else if i = 16 then 1 else if i = 32 then 8 else if i = 36 then 1 else if i = 44 then 2 else if i = 510 then 0x55 else if i = 511 then 0xAA else 0
/-- its table: the root directory has one cluster -/
def table0 : List UInt8 := (List.range 512).map fun i => if i < 11 then 0xFF else if i = 11 then 0x0F else 0
/-- the whole disk: the volume begins at block 8; all else is zeros, so the root directory is empty -/
def disk0 : Nat → List UInt8 := fun b => if b = 8 then boot0 else if b = 9 then table0 else List.replicate 512 0
def part0 : Sandbox.Space := ⟨8, 8⟩
/-- `save a.txt x` -/
def words0 : List _root_.Text := [txt "a.txt", txt "x"]
theorem full0 (b : Nat) : (disk0 b).length = 512 := by
  unfold disk0; split
  · simp [boot0]
  split
  · simp [table0]
  · simp
/-- one order that no command gives: zeros into the first sector of the volume -/
def bad0 : List Order := [.write 8 (List.replicate 512 0)]
/-- the disk after it -/
def wiped0 : Nat → List UInt8 := fun b => if b = 8 then List.replicate 512 0 else disk0 b
theorem stop0 : Stop disk0 bad0 wiped0 := .some disk0 bad0 [] wiped0 (fun i => by
  unfold wiped0; by_cases e : i = 8
  · right; subst e; exact List.mem_cons_self ..
  · left; exact if_neg e) (by simp [bad0])
/-- before, there is a root directory -/
theorem root0 : tree (Carry.view disk0 part0) [] = some .dir := by decide +kernel
/-- after it, nothing -/
theorem root_gone : tree (Carry.view wiped0 part0) [] = none := by decide +kernel
/-- **neither old nor new** -/
theorem third : ¬ Kept disk0 wiped0 part0 .save words0 := by
  rintro ⟨e | ⟨old, op, _, w, e⟩, _⟩
  · have := congrFun e []; rw [root0, root_gone] at this; cases this
  · have w0 : wanted old .save words0 = .ok (.write [txt "A       TXT"] (txt "x\n")) := rfl
    rw [w0] at w; injection w with w; subst w
    have := congrFun e []; rw [root_gone] at this
    have a : Op.after (tree (Carry.view disk0 part0)) (.write [txt "A       TXT"] (txt "x\n")) [] = tree (Carry.view disk0 part0) [] := by
      show Files.put _ _ _ [] = _; unfold Files.put; exact if_neg (fun h => List.cons_ne_nil _ _ h.symm)
    rw [a, root0] at this; cases this
/-- a block outside of the partition has changed: also not allowed, whatever the trees are -/
theorem outside {d0 d' : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {b : Nat} (o : ¬ p.has b) (h : d' b ≠ d0 b) : ¬ Kept d0 d' p cmd words := fun k => h (k.2 b o)
/-- the disk that the examples below have -/
def disks0 : Nat → Nat → List UInt8 := fun _ => disk0
/-- **`joined` can fail**: a machine that meets all that it assumes, but for the disk after the cut; and for this disk its conclusion is false -/
theorem joined_fails (some_state : X86KState) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (X : Sys.Mem → Prop) (L Kr : Sandbox.Rights) (fetch : Box.X64.Fetch) (E : Carry.Env) (K : X86KState) (b : Sys.State), (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) ∧ (Now X L Kr disks0 0 part0 b) ∧ (Flat.Reads fetch K.code) ∧ (Ints fetch) ∧ (Carry.Handed E comp (b.disk 0) part0 .save words0 K) ∧
      (Begins fetch E.stop K b) ∧ (Line (Nine' fetch E.stop) 0 b b []) ∧ (Sys.Cut (Nine' fetch E.stop) 0 (Sys.m b.next) b []) ∧ (¬ Kept (b.disk 0) wiped0 part0 .save words0) := by
  obtain ⟨X, L, Kr, fetch, E, K, b, h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := Example.machine_some (cmd := .save) (words := words0) some_state disks0 full0 part0 (by decide) (by decide) (by decide) (by decide) (by decide) made short
  exact ⟨X, L, Kr, fetch, E, K, b, h1, h2, h3, h4, h5, h6, h7, h8, by rw [h0]; exact third⟩
/-- the tree before has no file `A.TXT` -/
theorem no_file0 : tree (Carry.view disk0 part0) [txt "A       TXT"] = none := by decide +kernel
/-- **`joined_ends` can fail**: a program that says 0 and has written nothing is not allowed. (`joined` allows it: the old tree is there.) -/
theorem ends_fails : ¬ Finished disk0 disk0 part0 .save words0 0 := by
  intro h; obtain ⟨old, op, _, w, _, e⟩ := h.done rfl
  have w0 : wanted old .save words0 = .ok (.write [txt "A       TXT"] (txt "x\n")) := rfl
  rw [w0] at w; injection w with w; subst w
  have := congrFun e [txt "A       TXT"]; rw [no_file0] at this
  have a : Op.after (tree (Carry.view disk0 part0)) (.write [txt "A       TXT"] (txt "x\n")) [txt "A       TXT"] = some (.file (txt "x\n")) := by
    show Files.put _ _ _ _ = _; unfold Files.put; exact if_pos rfl
  rw [a] at this; cases this
/-- nor one that says it was refused, 1 to 6, and has changed something on the partition -/
theorem refused_fails : ¬ Finished disk0 wiped0 part0 .save words0 3 := by
  intro h; have e := congrArg tree (h.none (by decide) (by decide)); have := congrFun e []; rw [root0, root_gone] at this; cases this
section
variable [P : Sand.Progs] [F : Sand.Firm] {fetch : Box.X64.Fetch} {stop : UInt64} {S : Sand.Disks → Asm.Cpu → Sand.Disks → Asm.Cpu → Prop}
/-- **`machine_files` can fail**: if the disk had been told `bad0`, its conclusion is false, for each number of records and at each place of the machine code: `Cuts` has no way around it -/
theorem cuts_fail (n : Nat) (d : Sand.Disks) (l : List Code.Ins) (c : Asm.Cpu) : ¬ Cuts (fun L => ∀ (x : Nat → List UInt8), Stop disk0 L x → Kept disk0 x part0 .save words0) 0 (Ended' fetch stop S) n bad0 d l c := by
  intro h; cases n with
  | zero => exact third (h _ stop0)
  | succ n => exact third (h.1 _ stop0)
/-- the same if `bad0` is the order of the record that comes next, and nothing was told before -/
theorem cuts_fail_next (n : Nat) (d : Sand.Disks) (l : List Code.Ins) (c : Asm.Cpu) (next : Coming 0 c bad0) : ¬ Cuts (fun L => ∀ (x : Nat → List UInt8), Stop disk0 L x → Kept disk0 x part0 .save words0) 0 (Ended' fetch stop S) (n + 1) [] d l c := by
  rintro ⟨_, w, w1, w2, _⟩; rw [coming_one w1 next, List.nil_append] at w2; exact third (w2 _ stop0)
/-- **`enter_machine` can fail** in the same way, if the process has not come to its end at once: the place `d' l' c'` of the machine is none that its conclusion allows, if the disk is another one than at Enter, or if the record that comes next is `bad0` -/
theorem enter_fails {s : Sys.State} {e : Nat} {comp : Proven.Top.Alloc.CompiledA} {d' : Sand.Disks} {l' : List Code.Ins} {c' : Asm.Cpu} (told : s.disk e = disk0) (e0 : e = 0)
    (bad : (d' ≠ s.disk) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (Coming e c' bad0) ∧ (∀ (u : Sys.State), Fits u d' c' → Sys.phase u ≠ 3) ∧ (∀ (z : Sys.State) (E : Carry.Env) (K : X86KState), Fits z d' c' → Carry.Handed E comp (s.disk e) part0 .save words0 K → ¬ EndsAtOnce fetch E.stop K z) ∧ (¬ Sand.Over (Sand.behind Sand.Code.loop) c'))) :
    ¬ Entered fetch s e comp part0 .save words0 d' l' c' := by
  subst e0
  rintro (⟨o, dd⟩ | ⟨_, dd, _, _, _, u, _, _, _, _, _, f, p, _⟩ | ⟨_, dd, z, E, K, f, _, hd, _, r⟩)
  · rcases bad with b | ⟨rfl, _, _, _, no⟩
    · exact b dd
    · exact no o
  · rcases bad with b | ⟨_, _, no, _⟩
    · exact b dd
    · exact no u f p
  · rcases bad with b | ⟨_, next, _, no, _⟩
    · exact b dd
    · rcases r with r | r
      · exact no z E K f hd r.1
      · have := r 1; rw [told] at this; rename_i lp _ _ _; exact cuts_fail_next 0 _ _ _ next (by simpa using this)
/-- the head of the loop is not a place where the machine has stopped -/
theorem loop_goes (c : Asm.Cpu) : ¬ Sand.Over (Sand.behind Sand.Code.loop) c := fun h => absurd h.1 (by decide +kernel)
end
end Joined
