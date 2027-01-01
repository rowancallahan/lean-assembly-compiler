-- SPDX-License-Identifier: GPL-2.0-only
import Placed86
import Example86
import Others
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
theorem ends_fails (L : List Order) : ¬ Finished disk0 disk0 L part0 .save words0 0 := by
  intro h; obtain ⟨old, op, _, w, _, e⟩ := h.done rfl
  have w0 : wanted old .save words0 = .ok (.write [txt "A       TXT"] (txt "x\n")) := rfl
  rw [w0] at w; injection w with w; subst w
  have := congrFun e [txt "A       TXT"]; rw [no_file0] at this
  have a : Op.after (tree (Carry.view disk0 part0)) (.write [txt "A       TXT"] (txt "x\n")) [txt "A       TXT"] = some (.file (txt "x\n")) := by
    show Files.put _ _ _ _ = _; unfold Files.put; exact if_pos rfl
  rw [a] at this; cases this
/-- nor one that says it was refused, 1 to 6, and has changed something on the partition -/
theorem refused_fails (L : List Order) : ¬ Finished disk0 wiped0 L part0 .save words0 3 := by
  intro h; have e := congrArg tree (h.none (by decide) (by decide)); have := congrFun e []; rw [root0, root_gone] at this; cases this
/-! ## Bad libraries
`Right` (spec/Files.lean) is the promise of the library, with the library as a parameter; `Files.right` proves it for `change`. Three that break it, each made from `change` with one fault. All else they do rightly -/
section
/-- the operation `save a.txt x` on the small partition -/
def op0 : Op := .write [txt "A       TXT"] (txt "x\n")
def zero512 : List UInt8 := List.replicate 512 0
/-- it writes a block behind the partition first -/
def outsideFirst : Files.Library := fun n D op => (Files.change n D op).map fun os => .write n zero512 :: os
/-- it does all rightly, and writes this block at the end -/
def outsideLast : Files.Library := fun n D op => (Files.change n D op).map fun os => os ++ [.write n zero512, .flush]
/-- it says it is done before the last flush -/
def unflushed : Files.Library := fun n D op => (Files.change n D op).map List.dropLast
/-- what `change` orders for it: 5 orders, and the last but one is a write -/
theorem orders0 : ∃ (os : List Order), (Files.change 8 (Carry.view disk0 part0) op0 = .ok os) ∧ (∀ (t : List Order), os.dropLast ≠ t ++ [.flush]) := by
  have h : (match Files.change 8 (Carry.view disk0 part0) op0 with | .ok os => (match os.dropLast.getLast? with | some (.write _ _) => true | _ => false) | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i os e; refine ⟨os, e, fun t q => ?_⟩; rw [q, List.getLast?_append] at h; simp at h
  · cases h
variable {most wide : Nat}
theorem full0' (i : Nat) : (Carry.view disk0 part0 i).length = 512 := full0 _
/-- a library that first writes the block behind the partition is none that the proof takes -/
theorem outsideFirst_fails : ¬ Files.Right most wide outsideFirst := fun R => by
  obtain ⟨os, e, _⟩ := orders0
  exact absurd (R.inside 8 _ op0 _ 8 zero512 full0' (by unfold outsideFirst; rw [e]; rfl) (List.mem_cons_self ..)).2.1 (by decide)
/-- nor one that does it at the end -/
theorem outsideLast_fails : ¬ Files.Right most wide outsideLast := fun R => by
  obtain ⟨os, e, _⟩ := orders0
  exact absurd (R.inside 8 _ op0 _ 8 zero512 full0' (by unfold outsideLast; rw [e]; rfl) (by simp)).2.1 (by decide)
/-- nor one that says it is done before the last flush -/
theorem unflushed_fails : ¬ Files.Right most wide unflushed := fun R => by
  obtain ⟨os, e, l⟩ := orders0
  obtain ⟨t, q⟩ := R.settled 8 _ op0 os.dropLast full0' (by unfold unflushed; rw [e]; rfl); exact l t q
end
/-! ## Bad programs
`typed86` and `saved` speak of the process alone, from a state `s` on; its code is in `s`. So the program is the parameter: `Keeps86` and `Saves` are what they say, for any start. They are false for each program, whatever its code is, that does the forbidden thing after `m` steps, `m = 0` or any other number, if all requests until then were answered with 0 -/
section
open Carry (Env Ask Asks After Goes Final Early Meant cpuOf)
/-- what `typed86` says of the start `s` -/
def Keeps86 (E : Env) (n : Nat) (cmd : Cmd) (words : List _root_.Text) (s : X86KState) : Prop := ∀ (k : Nat), Goes E (Early (Meant E n cmd words)) (Final E n cmd words) s [] false k
/-- the program that is built keeps it -/
theorem built_keeps {E : Env} {n : Nat} {cmd : Cmd} {words : List _root_.Text} {comp : Proven.Top.Alloc.CompiledA} (hD : Files.Full E.disk) (range : n < 2 ^ 32) {s : X86KState} (room : Carry.Room s) (loaded : Carry.Loaded E comp s.code) (pc : UInt64.ofBitVec s.core.pc.toBitVec = 0x80000000) (first : CodeAt s 0x80000000 (Carry.head cmd.start.toNat)) (given : Carry.Fresh E n words (cpuOf s)) : Keeps86 E n cmd words s :=
  Carry.typed86 hD range room loaded pc first given
/-- `m` steps of the program from `s` to `t`; `o`, `o'`: the orders until then. Each request is answered with 0 -/
inductive Trace (E : Env) : Nat → X86KState → List Order → X86KState → List Order → Prop
  | none {s o} : Trace E 0 s o s o
  | step {m s s' t o o'} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → x86K.step s = some s' → Trace E m s' o t o' → Trace E (m + 1) s o t o'
  | ask {m s s' t o o' a} : UInt64.ofBitVec s.core.pc.toBitVec ≠ E.stop → UInt64.ofBitVec s.core.pc.toBitVec = E.gate → CodeAt s E.gate [0xCD, 0x80] → Asks E (cpuOf s) a → After E o s a s' → (cpuOf s').reg 0 = 0 → Trace E m s' (o ++ a.orders) t o' → Trace E (m + 1) s o t o'
theorem asks_one {E : Env} {c : Asm.Cpu} {a a' : Ask} (fits : E.first + E.count ≤ 2 ^ 64) (h : Asks E c a) (h' : Asks E c a') : a = a' := by
  have blk : ∀ {b b' : Nat}, b < E.count → b' < E.count → c.reg 7 = UInt64.ofNat (E.first + b) → c.reg 7 = UInt64.ofNat (E.first + b') → b = b' := fun {b b'} l l' e e' => by
    have := congrArg UInt64.toNat (e.symm.trans e'); simp only [UInt64.toNat_ofNat'] at this; omega
  have sat : ∀ {a a' : Nat}, Carry.can a 512 → Carry.can a' 512 → c.reg 6 = UInt64.ofNat a → c.reg 6 = UInt64.ofNat a' → a = a' := fun {a a'} l l' e e' => by
    have := congrArg UInt64.toNat (e.symm.trans e'); unfold Carry.can at l l'; simp only [UInt64.toNat_ofNat'] at this; omega
  cases h with
  | read e1 e2 e3 e4 e5 => cases h' with
    | read f1 f2 f3 f4 f5 => rw [blk e2 f2 e3 f3]
    | write f1 => rw [e1] at f1; cases f1
    | flush f1 => rw [e1] at f1; cases f1
  | write e1 e2 e3 e4 e5 => cases h' with
    | read f1 => rw [e1] at f1; cases f1
    | write f1 f2 f3 f4 f5 => rw [blk e2 f2 e3 f3, sat e5 f5 e4 f4]
    | flush f1 => rw [e1] at f1; cases f1
  | flush e1 => cases h' with
    | read f1 => rw [e1] at f1; cases f1
    | write f1 => rw [e1] at f1; cases f1
    | flush _ => rfl
/-- where no code is, Kraken makes no step -/
theorem no_step_here {K : X86KState} (h : K.code (UInt64.ofBitVec K.core.pc.toBitVec) = none) : x86KStep K = none := by
  have f : x86Fetch K.code (UInt64.ofBitVec K.core.pc.toBitVec) = [] := by
    unfold x86Fetch
    rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from rfl, List.map_cons, List.takeWhile_cons, show UInt64.ofBitVec K.core.pc.toBitVec + (0 : Nat).toUInt64 = UInt64.ofBitVec K.core.pc.toBitVec from UInt64.add_zero _, h]; rfl
  unfold x86KStep; dsimp only; rw [f]; rfl
variable {E : Env} {n m : Nat} {cmd : Cmd} {words : List _root_.Text} {s t : X86KState} {o : List Order}
/-- the statement follows the program for any number of steps -/
theorem follows {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} (end' : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (fits : E.first + E.count ≤ 2 ^ 64) {o0 : List Order} (T : Trace E m s o0 t o) :
    ∀ (k : Nat), m < k → Goes E Good Q s o0 false k → ∃ (k' : Nat), (k ≤ k' + m) ∧ (Goes E Good Q t o false k') := by
  induction T with
  | none => exact fun k _ g => ⟨k, Nat.le_refl _, g⟩
  | step pc e _ ih =>
    intro k lk g; obtain ⟨k1, l1, g1⟩ := g.steps end' pc (by omega) e
    obtain ⟨k2, l2, g2⟩ := ih k1 (by omega) g1; exact ⟨k2, by omega, g2⟩
  | ask pc gate int a R r0 _ ih =>
    intro k lk g; obtain ⟨_, a', A', _, G⟩ := g.asks end' pc (by omega) gate int
    have e := asks_one fits a A'; subst e
    have g1 := G _ R; rw [if_pos r0, show decide ((cpuOf _).reg 0 ≠ 0) = false from decide_eq_false (fun x => x r0)] at g1
    obtain ⟨k2, l2, g2⟩ := ih k (by omega) g1; exact ⟨k2, by omega, g2⟩
theorem no_end {s : X86KState} {o : List Order} {f : Bool} (h : Final E n cmd words s o f) : UInt64.ofBitVec s.core.pc.toBitVec = E.stop := h.ended
/-- **1. A program that asks after `m` steps for what is no request for a block of the partition**: another block, another number -/
theorem foreign_asks_fail (fits : E.first + E.count ≤ 2 ^ 64) (T : Trace E m s [] t o) (pc : UInt64.ofBitVec t.core.pc.toBitVec ≠ E.stop) (gate : UInt64.ofBitVec t.core.pc.toBitVec = E.gate) (int : CodeAt t E.gate [0xCD, 0x80]) (bad : ∀ (a : Ask), ¬ Asks E (cpuOf t) a) : ¬ Keeps86 E n cmd words s := fun K => by
  obtain ⟨k, l, g⟩ := follows (fun _ _ _ h => no_end h) fits T (m + 1) (by omega) (K _)
  obtain ⟨_, a, A, _⟩ := g.asks (fun _ _ _ h => no_end h) pc (by omega) gate int; exact bad a A
/-- such a request: a write to a block that is not in the partition -/
theorem foreign_write {c : Asm.Cpu} (two : c.reg 0 = 2) (out : (c.reg 7).toNat < E.first ∨ E.first + E.count ≤ (c.reg 7).toNat) (fits : E.first + E.count ≤ 2 ^ 64) (a : Ask) : ¬ Asks E c a := fun h => by
  cases h with
  | read e1 => rw [two] at e1; cases e1
  | write e1 e2 e3 => rw [e3, UInt64.toNat_ofNat'] at out; omega
  | flush e1 => rw [two] at e1; cases e1
/-- **2. A program that asks after `m` steps for an order that is not the next one of `change`** -/
theorem wrong_order_fails (fits : E.first + E.count ≤ 2 ^ 64) (T : Trace E m s [] t o) (pc : UInt64.ofBitVec t.core.pc.toBitVec ≠ E.stop) (gate : UInt64.ofBitVec t.core.pc.toBitVec = E.gate) (int : CodeAt t E.gate [0xCD, 0x80]) {a : Ask} (A : Asks E (cpuOf t) a) (bad : ¬ Early (Meant E n cmd words) (o ++ a.orders)) : ¬ Keeps86 E n cmd words s := fun K => by
  obtain ⟨k, l, g⟩ := follows (fun _ _ _ h => no_end h) fits T (m + 1) (by omega) (K _)
  obtain ⟨_, a', A', G, _⟩ := g.asks (fun _ _ _ h => no_end h) pc (by omega) gate int
  rw [← asks_one fits A A'] at G; exact bad G
/-- **3. A program that comes after `m` steps to its end and says 0, and its last order was no flush** -/
theorem early_end_fails (fits : E.first + E.count ≤ 2 ^ 64) (full : Files.Full E.disk) (T : Trace E m s [] t o) (stop : UInt64.ofBitVec t.core.pc.toBitVec = E.stop) (off : E.stop ≠ E.gate) (none' : t.code E.stop = none) (r8 : rg t.core.data 8 = 0) (open' : ∀ (u : List Order), o ≠ u ++ [.flush]) : ¬ Keeps86 E n cmd words s := fun K => by
  obtain ⟨k, l, g⟩ := follows (fun _ _ _ h => no_end h) fits T (m + 1) (by omega) (K _)
  rcases goes_stuck g (by omega) (no_step_here (by rw [stop]; exact none')) with q | ⟨_, h, _⟩
  · obtain ⟨⟨os, rfl, old, op, _, _, ch⟩, _⟩ := q.done r8
    obtain ⟨u, rfl⟩ := Files.settled n _ op os full ch; exact open' (.flush :: u) rfl
  · exact off (stop.symm.trans h)
/-- what `saved` says of the start `s`, for the disk `d` and the partition `p` -/
def Saves (E : Env) (d : Nat → List UInt8) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (s : X86KState) : Prop :=
  ∀ (w : Sandbox.World) (m : Nat) (os : List Order) (d' : Nat → List UInt8), w.procs = [⟨[p], [p], false, false, false⟩] → w.disk = d → Carry.Asked E m w s os → Stop d os d' → Kept d d' p cmd words
/-- the program that is built meets what `saved` says -/
theorem built_saves {E : Env} {comp : Proven.Top.Alloc.CompiledA} {d : Nat → List UInt8} {p : Sandbox.Space} (full : ∀ (b : Nat), (d b).length = 512) (fits : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (handed : Carry.Handed E comp d p cmd words s) : Saves E d p cmd words s :=
  fun _ _ _ _ rights disk asked cut => Carry.saved full fits range handed rights disk asked cut
/-- **4. A program that asks for another content of a foreign block, first or later** (`u`: the orders before it) -/
theorem foreign_saves_fail {d : Nat → List UInt8} {p : Sandbox.Space} {w : Sandbox.World} {u v : List Order} {b : Nat} {x : List UInt8} (rights : w.procs = [⟨[p], [p], false, false, false⟩]) (disk : w.disk = d) (asked : Carry.Asked E m w s (u ++ .write b x :: v)) (out : ¬ p.has b) (other : x ≠ d b) : ¬ Saves E d p cmd words s := fun S => by
  have st := Files.done_stop (u ++ [.write b x]) v d
  rw [List.append_assoc] at st
  have k := (S w m _ _ rights disk asked st).2 b out
  rw [Files.done_append] at k; exact other (by simpa [done, Files.set] using k)
end
section
variable [P : Sand.Progs] [F : Sand.Firm] {fetch : Box.X64.Fetch} {stop : UInt64} {M End : Behind}
/-- **`machine_files` can fail**: if the disk had been told `bad0`, its conclusion is false, for each number of records and at each place of the machine code: `Cuts` has no way around it -/
theorem cuts_fail (n : Nat) (d : Sand.Disks) (l : List Code.Ins) (c : Asm.Cpu) : ¬ Cuts (Harmless disk0 part0 .save words0) 0 M End n bad0 d l c := by
  intro h; cases n with
  | zero => exact third (h.2 _ stop0)
  | succ n => exact third (h.1.2 _ stop0)
/-- the same if `bad0` is the order of the record that comes next, and nothing was told before -/
theorem cuts_fail_next (n : Nat) (d : Sand.Disks) (l : List Code.Ins) (c : Asm.Cpu) (next : Coming 0 c bad0) : ¬ Cuts (Harmless disk0 part0 .save words0) 0 M End (n + 1) [] d l c := by
  rintro ⟨_, w, w1, w2, _⟩; rw [coming_one w1 next, List.nil_append] at w2; exact third (w2.2 _ stop0)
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
/-! ## Bad machines
`CutsBy` says of a machine that does its records as `Step` says what `machine_files` says of the base. Here are machines for which it is false: whatever run they make, `s 0`, `s 1`, .., disks and processor before each record. The forbidden thing happens in record `k`: the first one (`k = 0`), or any later one after a time without a mistake. So the statement asks something of each record, and not only of the first look -/
/-- a machine whose records lead from `s i` to `s (i + 1)` -/
def OnRun (s : Nat → Sand.Disks × Asm.Cpu) : StepOf := fun i _ T _ _ _ => T (s (i + 1)).1 (Sand.behind Sand.Code.loop) (s (i + 1)).2
variable {s : Nat → Sand.Disks × Asm.Cpu} {I : List Order → Prop} {e k : Nat} {d0 : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text}
theorem one_record {n i : Nat} {L : List Order} (h : CutsBy (OnRun s) I e M End (n + 1) i L (s i).1 (Sand.behind Sand.Code.loop) (s i).2) :
    ∃ (w : List Order), (Coming e (s i).2 w) ∧ (I (L ++ w)) ∧ (Did e (s i).1 (s (i + 1)).1 (s (i + 1)).2 w) ∧ (M (L ++ w) (s i).1 (s i).2 (s (i + 1)).1 (s (i + 1)).2) ∧
      ((End (L ++ w) (s i).1 (s i).2 (s (i + 1)).1 (s (i + 1)).2) ∨ (CutsBy (OnRun s) I e M End n (i + 1) (L ++ w) (s (i + 1)).1 (Sand.behind Sand.Code.loop) (s (i + 1)).2)) := by
  obtain ⟨_, w, c, g, t⟩ := h
  rcases t with ⟨o, _⟩ | ⟨_, _, d, m, x⟩
  · exact absurd o (loop_goes _)
  · exact ⟨w, c, g, d, m, x⟩
/-- the command has not come to its end before record `k` -/
def Goes' (End : Behind) (s : Nat → Sand.Disks × Asm.Cpu) (k : Nat) : Prop := ∀ (i : Nat), i < k → ∀ (L : List Order), ¬ End L (s i).1 (s i).2 (s (i + 1)).1 (s (i + 1)).2
/-- and then the statement reaches record `k`, with all orders until then -/
theorem to_record (k : Nat) : ∀ (n : Nat), Goes' End s k → CutsBy (OnRun s) I e M End (n + k) 0 [] (s 0).1 (Sand.behind Sand.Code.loop) (s 0).2 →
    ∃ (L : List Order), (∀ (w : Nat → List Order), (∀ (i : Nat), i < k → Coming e (s i).2 (w i)) → L = (List.range k).flatMap w) ∧ (CutsBy (OnRun s) I e M End n k L (s k).1 (Sand.behind Sand.Code.loop) (s k).2) := by
  induction k with
  | zero => exact fun n _ h => ⟨[], fun _ _ => rfl, h⟩
  | succ k ih =>
    intro n g h
    obtain ⟨L, a, h⟩ := ih (n + 1) (fun i hi => g i (by omega)) (by rw [show n + 1 + k = n + (k + 1) by omega]; exact h)
    obtain ⟨w, c, _, _, _, x⟩ := one_record h
    refine ⟨L ++ w, fun v hv => ?_, x.resolve_left (g k (by omega) _)⟩
    rw [List.range_succ, List.flatMap_append, ← a v fun i hi => hv i (by omega)]; simp [coming_one c (hv k (by omega))]
/-- **1. A machine that changes a block outside of the partition in record `k`**, whatever its orders say -/
theorem foreign_fails {b : Nat} (out : ¬ p.has b) (g : Goes' End s k) (bad : (s (k + 1)).1 e b ≠ (s k).1 e b) (n : Nat) : ¬ CutsBy (OnRun s) (Harmless d0 p cmd words) e M End (n + 1 + k) 0 [] (s 0).1 (Sand.behind Sand.Code.loop) (s 0).2 := fun h => by
  obtain ⟨L, _, h⟩ := to_record k (n + 1) g h; obtain ⟨w, _, i, d, _⟩ := one_record h
  rcases d b with d | ⟨x, m, _⟩
  · exact bad d
  · exact out (i.1 b x (List.mem_append_right _ m))
/-- **2. A machine that is told in record `k` to do what must not be**: a block outside, or a write after which a cut leaves neither the old tree nor the new one. `w i`: the orders in record `i` -/
theorem order_fails {w : Nat → List Order} (c : ∀ (i : Nat), i ≤ k → Coming e (s i).2 (w i)) (g : Goes' End s k) (bad : ¬ Harmless d0 p cmd words ((List.range (k + 1)).flatMap w)) (n : Nat) :
    ¬ CutsBy (OnRun s) (Harmless d0 p cmd words) e M End (n + 1 + k) 0 [] (s 0).1 (Sand.behind Sand.Code.loop) (s 0).2 := fun h => by
  obtain ⟨L, a, h⟩ := to_record k (n + 1) g h; obtain ⟨v, cv, i, _⟩ := one_record h
  rw [a w fun i hi => c i (by omega), coming_one cv (c k (Nat.le_refl _))] at i
  exact bad (by rw [List.range_succ, List.flatMap_append]; simpa using i)
/-- **3. A machine that says it is done (register 8 is 0) before the last flush**: in record `k` the process comes to its end as `y`, and the last order until then was none -/
theorem early_fails {w : Nat → List Order} (c : ∀ (i : Nat), i ≤ k → Coming e (s i).2 (w i)) (g : Goes' End s k) {x x' : List UInt8} {c0 : Nat → Box.X64.Choice} {m : Nat} {z q y : Box.X64.Sys} (own : ∃ (r : List UInt8) (a : Nat), (Sand.At r a (s k).2) ∧ (Base.nat4 r 12 = 9) ∧ (Base.nat4 r 0 = Sys.PRC 0))
    (X : Box.X64.Crossed 0 fetch c0 m z q ⟨Sand.view (s k).2.mem, (s k).1, x⟩ ⟨Sand.view (s (k + 1)).2.mem, (s (k + 1)).1, x'⟩) (R : Reaches (Sys.real (Sand.view (s k).2.mem) + Sys.TAB 0) fetch c0 stop y m z) (C : Comes (Sys.real (Sand.view (s k).2.mem) + Sys.TAB 0) fetch c0 stop m z) (r8 : rg y.cpu 8 = 0)
    (open' : ∀ (t : List Order), (List.range (k + 1)).flatMap w ≠ t ++ [.flush]) (n : Nat) :
    ¬ CutsBy (OnRun s) I e (Must fetch stop (Settled fetch stop e d0 p cmd words)) End (n + 1 + k) 0 [] (s 0).1 (Sand.behind Sand.Code.loop) (s 0).2 := fun h => by
  obtain ⟨L, a, h⟩ := to_record k (n + 1) g h; obtain ⟨v, cv, _, _, S, _⟩ := one_record h
  rw [a w fun i hi => c i (by omega), coming_one cv (c k (Nat.le_refl _))] at S
  obtain ⟨t, e⟩ := (S ⟨own, x, x', c0, m, z, q, X, C⟩ x x' c0 m z q y X R).flushed r8
  exact open' t (by rw [List.range_succ, List.flatMap_append]; simpa using e)
end
/-- **what `machine_files` says, with the machine as a parameter**: for each start as it assumes it, `CutsBy Step`. `Step e`: how the machine does a record; for the base it is `base` -/
def Claim [P : Sand.Progs] [F : Sand.Firm] (fetch : Box.X64.Fetch) (Step : Nat → StepOf) : Prop :=
  ∀ (X : Sys.Mem → Prop) (L0 Kr : Sandbox.Rights) (D : Nat → Nat → List UInt8) (e : Nat) (b : Sys.State) (p : Sandbox.Space) (comp : Proven.Top.Alloc.CompiledA) (E : Carry.Env) (cmd : Cmd) (words : List _root_.Text) (K : X86KState) (c : Asm.Cpu),
    e < 4294967296 → p.first + p.count ≤ 2 ^ 64 → p.count < 2 ^ 32 → (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) → Now X L0 Kr D e p b → Flat.Reads fetch K.code → Ints fetch → Carry.Handed E comp (b.disk e) p cmd words K → Begins fetch E.stop K b → K.code E.stop = none → Fits b b.disk c →
      ∀ (n : Nat), CutsBy (Step e) (Harmless (b.disk e) p cmd words) e (Must fetch E.stop (Settled fetch E.stop e (b.disk e) p cmd words)) (Ended' fetch E.stop) n 0 [] b.disk (Sand.behind Sand.Code.loop) c
/-- the base keeps it -/
theorem base_keeps [P : Sand.Progs] [F : Sand.Firm] {fetch : Box.X64.Fetch} (means : Box.X64.Means F fetch) : Claim fetch base :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ he small range hX now reads ints handed begins none' fits n => machine_files means he small range hX now reads ints handed begins none' fits n
/-- **and a machine that changes one foreign block does not**, whether in its first record or in record `k`: there is a start that meets all assumptions (`whole_some`), and no run from there with such a record is allowed -/
theorem foreign_breaks [P : Sand.Progs] [F : Sand.Firm] (few : F.disks ≤ 600) (some_state : X86KState) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (fetch : Box.X64.Fetch) (stop : UInt64) (b : Sys.State) (c : Asm.Cpu), (b.disk = disks0) ∧ (Fits b b.disk c) ∧ (Running b) ∧ (∀ (s : Nat → Sand.Disks × Asm.Cpu) (k q : Nat), s 0 = (b.disk, c) → Goes' (Ended' fetch stop) s k → ¬ part0.has q → (s (k + 1)).1 0 q ≠ (s k).1 0 q → ¬ Claim fetch (fun _ => OnRun s)) := by
  obtain ⟨X, L, Kr, fetch, E, K, b, h0, h1, h2, h3, h4, h5, h6, hn, _, h8⟩ := Example.whole_some (cmd := .save) (words := words0) some_state disks0 full0 part0 (by decide) (by decide) (by decide) (by decide) (by decide) made short
  obtain ⟨c, f⟩ := h8 few
  refine ⟨fetch, E.stop, b, c, h0, f, h2.phase, fun s k q s0 g out bad C => ?_⟩
  have h := C X L Kr disks0 0 b part0 comp E .save words0 K c (by decide) (by decide) (by decide) h1 h2 h3 h4 h5 h6 hn f (0 + 1 + k)
  rw [show b.disk = (s 0).1 by rw [s0], show c = (s 0).2 by rw [s0]] at h
  exact foreign_fails out g bad 0 h
end Joined
