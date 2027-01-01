-- SPDX-License-Identifier: GPL-2.0-only
import Ride
import March
import Asking
/-! # way.S and `sys` in one machine
`ride` speaks of real memory, `sys` of its own 288 MiB (`Sys.Mem`). Here they are put together: what was assumed of record 9 (`Boxed`, proofs/March.lean) follows from `ride`. -/
set_option autoImplicit false
namespace Level
open Proven.Top X86K JT
variable {X : Type _}
/-- the address of the two numbers that `lgdt` and `lidt` read: a place in BOSS, before way.S -/
def Pointers (B x : Nat) : Prop := (B ≤ x) ∧ (x + 26 ≤ B + 0x4000)
/-- **what around.S hands over to way.S** for process `j`, at `s`, where it jumps to `once`. `R`: where the memory of `sys` lies, `B`: BOSS, `phys`: how many bits a real address has on this processor. The registers `f`, `regs` are those that the program goes on with. Not said: those of x87, SSE and AVX (tested: `keep`, `left`, `clean`) -/
structure Handed (phys R B j x : Nat) (m : Sys.Mem) (s : State MachineData) (f : Frame) (regs : Nat → UInt64) : Prop where
  apart : R + 0x12000000 ≤ B ∨ B + 0x200000 ≤ R
  bits' : (phys ≤ 52) ∧ (R + 0x12000000 ≤ 2 ^ phys) ∧ (B + 0x200000 ≤ 2 ^ phys)
  /-- real memory is that of `sys`; in BOSS lie the segments, the task state, the gates, our code and the two numbers -/
  memory : ∀ (i : Nat), i < 0x12000000 → s.mem (R + i) = m i
  boss : ∀ (i : Nat), 0x8000 ≤ i → i < 0xA000 → s.mem (B + i) = m (Sys.BOS + i)
  code : ∀ (o : Nat) (l : List UInt8), wayLines o = some l → ∀ (i : Nat) (h : i < l.length), s.mem (B + 0x4000 + o + i) = l[i]
  at' : Pointers B x
  gdt : (word s.mem x % 65536 = 55) ∧ (word s.mem (x + 2) = B + 0x8000)
  idt : (word s.mem (x + 16) % 65536 = 4095) ∧ (word s.mem (x + 16 + 2) = B + 0x9000)
  /-- the firmware's page tables are on, and lead our addresses to themselves -/
  firmware : Firmware phys (early (Sys.pl R B j) (Sys.ways B) x) s
  /-- the registers that `once` reads -/
  rip : s.at'.rip = B + 0x4000 + 0x108F
  rdi : (rg s.others 7).toNat = R + Sys.TAB j
  rsi : (rg s.others 6).toNat = B + 0x8000
  rbx : (rg s.others 3).toNat = x
  r13 : (rg s.others 13).toNat = B + 0x21000 - 176
  r14 : (rg s.others 14).toNat ∈ cr4s
  rsp : (B + 0x21000 - 176 ≤ s.at'.rsp) ∧ (s.at'.rsp ≤ B + 0x21000 - 40) ∧ ((B + 0x21000 - 40 - s.at'.rsp) % 8 = 0)
  /-- the program lies on our stack: in ring 3, with harmless flags -/
  stopped : Stopped (B + 0x21000) s.mem f regs 0 none
  /-- and it is that of the context: its registers, its stack; its flags, but only those that ring 3 may have; it goes on where it was -/
  context : (∀ (i : Nat), i < 16 → i ≠ 4 → (regs i).toNat = Sys.kept m j i) ∧ (f.rsp = Sys.kept m j 4) ∧ (f.flags = (Sys.kept m j 17 &&& 0x254DD5) ||| 0x202) ∧ (canonical (Sys.kept m j 16) = true → f.rip = Sys.kept m j 16)
  ring3 : (f.cs = 0x23) ∧ (f.ss = 0x1B) ∧ (plain f = true) ∧ (loaded f.flags = f.flags) ∧ (Wide f)
/-- **what around.S makes of it afterwards**: it changes nothing but the context of the process, and takes the marks of the processor out of our segments again. Those in the page tables of the process the base takes out, right after (`Back`, proofs/Disks.lean, leaves them open): `m9` is without them -/
structure Taken (R B j : Nat) (m m9 : Sys.Mem) (e : State MachineData) : Prop where
  memory : ∀ (i : Nat), i < 0x12000000 → (i < Sys.PRC j ∨ Sys.PRC j + 1024 ≤ i) → (i < Sys.TAB j ∨ Sys.TAB j + 16384 ≤ i) → m9 i = e.mem (R + i)
  tables : ∀ (i : Nat), Sys.TAB j ≤ i → i < Sys.TAB j + 16384 → m9 i = m i
  boss : ∀ (i : Nat), 0x12000000 ≤ i → m9 i = m i
  /-- the context is what `save` has put on the stack: the registers, where the program stands, which trap, which code, and from which ring -/
  context : ∀ (f : Frame) (regs : Nat → UInt64) (n : Nat) (code : Option Nat), Stopped (B + 0x21000) e.mem f regs n code → (∀ (i : Nat), i < 16 → i ≠ 4 → Sys.kept m9 j i = (regs i).toNat) ∧ (Sys.kept m9 j 4 = f.rsp) ∧
    (Sys.kept m9 j 16 = f.rip) ∧ (Sys.kept m9 j 17 = f.flags) ∧ (Sys.kept m9 j 18 = n) ∧ (Sys.kept m9 j 19 = code.getD 0) ∧ (Sys.kept m9 j 21 = f.cs)
/-- **one record 9 for process `j`**: around.S hands over, way.S and the program `P` run, around.S takes back. This is the relation `ring` of the whole machine -/
def Rides (P : X → State MachineData → State MachineData) (phys : Nat) (a b : Nat) (m m9 : Sys.Mem) : Prop :=
  ∃ (j x : Nat) (s e : State MachineData) (f : Frame) (regs : Nat → UInt64), (j < 4) ∧ (a = Sys.PRC j) ∧ (b = Sys.TAB j) ∧
    (Handed phys (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j x m s f regs) ∧ (Star P (Sys.n8 m (Sys.CEL + 56) + 0x4000) s e) ∧ (e.ring = 0) ∧ (e.at'.rip = Sys.n8 m (Sys.CEL + 56) + 0x4000 + 0x1017) ∧ (Taken (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j m m9 e)
section
variable {phys R B j x : Nat} {m : Sys.Mem} {s : State MachineData} {f : Frame} {regs : Nat → UInt64}
theorem Handed.fits (H : Handed phys R B j x m s f regs) (hj : j < 4) (sm : (Sys.pl R B j).Small) (g : (Sys.pl R B j).Good) : Fits phys (Sys.pl R B j) (Sys.ways B) := by
  obtain ⟨h1, h2, h3⟩ := H.bits'; have ap := H.apart; have al := g.aligned.2.1; have lo := g.low.2.1; simp only [Nat.reduceMul, Sys.pl] at al lo
  refine ⟨⟨sm, ?_⟩, g, ?_, ?_, ?_⟩
  · unfold Gat.Ways.Small Sys.ways; dsimp only; omega
  · unfold Sys.pl Sys.MEM Sys.TAB; dsimp only; omega
  · unfold Sys.pl Sys.ways; dsimp only; omega
  · unfold Sys.pl Sys.ways Sys.TAB; dsimp only; omega
theorem Handed.placed (H : Handed phys R B j x m s f regs) (hj : j < 4) (g : (Sys.pl R B j).Good) : Placed (Sys.pl R B j) (Sys.ways B) x := by
  have ap := H.apart; have lo := g.low.2.1; have at' := H.at'; unfold Pointers at at'; simp only [Sys.pl] at lo
  refine ⟨?_, fun q h1 h2 => ?_, ?_, ?_⟩
  · unfold Sys.pl Sys.ways Sys.TAB; dsimp only; omega
  · unfold Sys.ways at h1 h2 ⊢; dsimp only at h1 h2 ⊢; omega
  · unfold Sys.ways; dsimp only; omega
  · unfold Sys.pl Sys.ways Sys.TAB; dsimp only; omega
theorem Handed.laid (H : Handed phys R B j x m s f regs) (hj : j < 4) (tb : ∀ (k : Nat), k < 16384 → m (Sys.TAB j + k) = (Sys.tb R B j).getD k 0) (gt : Sys.EG B m) : Laid (Sys.pl R B j) (Sys.ways B) x s.mem := by
  refine ⟨fun o l h i hi => H.code o l h i hi, fun k hk => ?_, ?_, H.gdt, H.idt⟩
  · show s.mem (R + Sys.TAB j + k) = _; rw [Nat.add_assoc, H.memory _ (by unfold Sys.TAB; omega), tb k hk, Sys.tb_eq]
  · unfold Sys.EG Sys.ways at gt; obtain ⟨g1, g2, g3⟩ := gt; unfold Sys.ways
    have q : ∀ (d k : Nat), 0x8000 ≤ d + k → d + k < 0xA000 → s.mem (B + d + k) = m (Sys.BOS + (B + d + k - B)) := fun d k h1 h2 => by
      rw [Nat.add_assoc, H.boss _ h1 h2, Nat.add_sub_cancel_left]
    exact ⟨fun k hk => (q 0x8000 k (by omega) (by omega)).trans (g1 k hk), fun k hk => (q 0x8100 k (by omega) (by omega)).trans (g2 k hk), fun k hk => (q 0x9000 k (by omega) (by omega)).trans (g3 k hk)⟩
/-- as in code/Ring3.lean: page tables of 16 KiB came out, so the places are good ones -/
theorem places_good {R B j : Nat} (hj : j < 4) (hR : R + 0x12000000 < 2 ^ 64) (hB : B < 2 ^ 64) (l : (Sys.tb R B j).length = 16384) : ((Sys.pl R B j).Small) ∧ ((Sys.pl R B j).Good) := by
  have s : (Sys.pl R B j).Small := by simp only [Sys.pl, Box.Places.Small, Sys.MEM, Sys.TAB]; omega
  rw [Sys.tb_eq] at l; exact ⟨s, (Box.box_checked _ s).1.1 l⟩
variable {P : X → State MachineData → State MachineData}
/-- **record 9 changes nothing but the context and the memory of its process**: no longer assumed of around.S, way.S and the processor as a whole. What is left: that around.S hands over and takes back as `Rides` says; that each instruction of ring 3 keeps to `Own`; that the numbers in its registers have 64 bits -/
theorem boxed_ride (own : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {F : Sand.Firm} (ring : ∀ (a b : Nat) (m m9 : Sys.Mem), F.ring a b m m9 → Rides P phys a b m m9) : Sand.Boxed F := by
  intro j n hj m m9 q d y
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, fun j' hj' e Rt i h1 h2 => ?_⟩)))))))))))
  obtain ⟨j1, x, s, e9, f, regs, hj1, _, e1, H, run, r0, ip, T⟩ := ring _ _ _ _ q
  obtain rfl : j = j1 := by unfold Sys.TAB at e1; omega
  obtain rfl : j = j' := by unfold Sys.TAB at e; omega
  show m9 i = m i
  by_cases big : i < 0x12000000
  case neg => exact T.boss i (by omega)
  by_cases tab : Sys.TAB j ≤ i ∧ i < Sys.TAB j + 16384
  · exact T.tables i tab.1 tab.2
  obtain ⟨r1, r2, r3, _, gt⟩ := Rt
  obtain ⟨sm, g⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
  have ap := H.apart
  obtain ⟨v, z, n', rip, code, _, _, _, _, _, same, _, _, B⟩ := ride (H.fits hj sm g) (H.placed hj g) H.firmware (H.laid hj r3 gt) H.rip H.rdi H.rsi H.rbx H.r13 H.r14 H.rsp H.stopped H.ring3.1 H.ring3.2.1 H.ring3.2.2.1 H.ring3.2.2.2.1 H.ring3.2.2.2.2 own wide run r0 ip
  rw [T.memory i big (by omega) (by omega), B.same _ ?_ ?_, same _ ?_ ?_, H.memory i big]
  · unfold Sys.pl; dsimp only; omega
  · unfold Sys.ways; dsimp only; omega
  · unfold Writable Sys.pl; dsimp only; omega
  · unfold Sys.ways; dsimp only; omega
/-- **it has come back from ring 3**, by a trap that does not stop the machine: not 2, 8 or 18. So `sys` never sees a fault of our own code -/
theorem rides_why (own : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {a b : Nat} {m m9 : Sys.Mem} (h : Rides P phys a b m m9) {j : Nat} (hj : j < 4) (ea : a = Sys.PRC j) (Rt : Sys.Right m j) :
    (Sys.kept m9 j 21 % 4 = 3) ∧ (Sys.kept m9 j 18 < 256) ∧ (stops (Sys.kept m9 j 18) = false) := by
  obtain ⟨j1, x, s, e9, f, regs, hj1, e0, _, H, run, r0, ip, T⟩ := h
  obtain rfl : j = j1 := by rw [ea] at e0; unfold Sys.PRC at e0; omega
  obtain ⟨r1, r2, r3, _, gt⟩ := Rt
  obtain ⟨sm, g⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
  obtain ⟨v, z, n', rip, code, _, v3, _, _, _, _, _, _, B⟩ := ride (H.fits hj sm g) (H.placed hj g) H.firmware (H.laid hj r3 gt) H.rip H.rdi H.rsi H.rbx H.r13 H.r14 H.rsp H.stopped H.ring3.1 H.ring3.2.1 H.ring3.2.2.1 H.ring3.2.2.2.1 H.ring3.2.2.2.2 own wide run r0 ip
  obtain ⟨_, _, _, _, c5, _, c7⟩ := T.context _ _ _ _ B.stopped
  have z3 : ∀ {v z : State MachineData}, Three P v z → v.ring = 3 → z.ring = 3 := fun h h3 => by
    induction h with
    | here => exact h3
    | on x _ ih => exact own.ring x _ ih
  rw [c7, c5]; exact ⟨z3 B.three v3, B.number.1, B.number.2⟩
end
end Level
