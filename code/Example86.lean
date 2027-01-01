-- SPDX-License-Identifier: GPL-2.0-only
import Machine86
/-! # `joined` speaks of something: a machine that meets all its assumptions together
The memory of `sys` is written down here, word by word: its cells, the limits, the table of rights and the context of process 0, the page tables and gates that nano's programs give, and the process, loaded and started. -/
namespace Example
open Proven.Top X86K Joined
open Files (Cmd)
def R : Nat := 0x100000000
def B : Nat := 0x10000000
/-- byte `i` of the numbers `w`, 8 bytes each -/
def byteOf (w : Nat → Nat) (i : Nat) : UInt8 := (w (i / 8) / 256 ^ (i % 8)).toUInt8
def cells (k : Nat) : Nat := if k = 4 then 8 else if k = 7 then B else if k = 8 then R else 0
/-- one space to read, the same one to write -/
def rights (p : Sandbox.Space) (k : Nat) : Nat := if k = 0 ∨ k = 1 then 1 else if k = 2 ∨ k = 18 then p.first else if k = 3 ∨ k = 19 then p.count else 0
def context (K : X86KState) (k : Nat) : Nat := if k < 16 then (rg K.core.data k).toNat else if k = 16 then K.core.pc.toBitVec.toNat else if k = 18 then 32 else if k = 21 then 0x1B else 0      -- the clock has interrupted it, in ring 3
def gates (i : Nat) : UInt8 := let l := Gat.m (Sys.ways B).write
  if i < 0x100 then l.getD i 0 else if i < 0x1000 then l.getD (56 + (i - 0x100)) 0 else l.getD (160 + (i - 0x1000)) 0
noncomputable def process (K : X86KState) (i : Nat) : UInt8 :=
  if i < 0x200000 then ((K.code (UInt64.ofNat (0x80000000 + i))).or K.core.data.dmem[BitVec.ofNat 64 (0x80000000 + i)]?).getD 0 else if i < 0x400000 then (K.core.data.dmem[BitVec.ofNat 64 (0x81000000 + (i - 0x200000))]?).getD 0 else if i < 0x1400000 then (K.core.data.dmem[BitVec.ofNat 64 (0x82000000 + (i - 0x400000))]?).getD 0 else (K.core.data.dmem[BitVec.ofNat 64 (0x88000000 + (i - 0x1400000))]?).getD 0
noncomputable def mem (p : Sandbox.Space) (K : X86KState) : Sys.Mem := fun i =>
  if 0x1200000 ≤ i ∧ i < 0x1200200 then byteOf cells (i - 0x1200000)
  else if 0x1330340 ≤ i ∧ i < 0x1330400 then byteOf (context K) (i - 0x1330340)
  else if 0x1330400 ≤ i ∧ i < 0x1330510 then byteOf (rights p) (i - 0x1330400)
  else if 0x1338110 ≤ i ∧ i < 0x1338220 then byteOf (rights p) (i - 0x1338110)
  else if 0x1340000 ≤ i ∧ i < 0x1350000 then (Sys.tb R B ((i - 0x1340000) / 16384)).getD ((i - 0x1340000) % 16384) 0
  else if 0x2000000 ≤ i ∧ i < 0x6000000 then process K (i - 0x2000000)
  else if 0x20008000 ≤ i ∧ i < 0x2000A000 then gates (i - 0x20008000)
  else 0
/-- numbers in it -/
theorem n8_words {m : Sys.Mem} {a : Nat} {w : Nat → Nat} {k : Nat} (h : ∀ i, i < 8 → m (a + 8 * k + i) = byteOf w (8 * k + i)) (l : w k < 18446744073709551616) : Sys.n8 m (a + 8 * k) = w k :=
  Sys.n8_poke (fun i hi => by rw [h i hi]; unfold byteOf; rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]) l
section
variable {p : Sandbox.Space} {K : X86KState}
theorem cells_lt (k : Nat) : cells k < 18446744073709551616 := by
  unfold cells R B; repeat' split
  all_goals decide
theorem context_lt (k : Nat) : context K k < 18446744073709551616 := by
  unfold context; repeat' split
  · exact UInt64.toNat_lt _
  · exact BitVec.isLt _
  all_goals decide
theorem rights_lt (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) (k : Nat) : rights p k < 18446744073709551616 := by
  unfold rights; repeat' split
  · decide
  · exact f
  · exact c
  · decide
theorem cell (k : Nat) (hk : k < 64) : Sys.n8 (mem p K) (Sys.CEL + 8 * k) = cells k :=
  n8_words (fun i hi => by unfold mem; rw [if_pos (by unfold Sys.CEL; omega)]; exact congrArg (byteOf cells) (by unfold Sys.CEL; omega)) (cells_lt k)
theorem ctx (k : Nat) (hk : k < 24) : Sys.n8 (mem p K) (Sys.PRC 0 + 832 + 8 * k) = context K k :=
  n8_words (fun i hi => by unfold mem; rw [if_neg (by unfold Sys.PRC; omega), if_pos (by unfold Sys.PRC; omega)]; exact congrArg (byteOf (context K)) (by unfold Sys.PRC; omega)) (context_lt k)
theorem low (i : Nat) (h : (0x1330000 ≤ i ∧ i < 0x1330340) ∨ (0x1330510 ≤ i ∧ i < 0x1338110)) : mem p K i = 0 := by
  unfold mem; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem n8_none {m : Sys.Mem} {a : Nat} (h : ∀ i, i < 8 → m (a + i) = 0) : Sys.n8 m a = 0 :=
  Sys.n8_poke (v := 0) (fun i hi => by rw [h i hi]; simp) (by decide)
theorem table_at {m : Sys.Mem} {a : Nat} (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) (h : ∀ i, i < 272 → m (a + i) = byteOf (rights p) i) : Sys.table m a = ⟨[p], [p], false, false, false⟩ ∧ Sys.Few m a := by
  have w : ∀ k, k < 34 → Sys.n8 m (a + 8 * k) = rights p k := fun k hk => n8_words (fun i hi => by rw [Nat.add_assoc]; exact h _ (by omega)) (rights_lt f c k)
  have w0 : Sys.n8 m a = 1 := w 0 (by decide)
  have w1 : Sys.n8 m (a + 8) = 1 := w 1 (by decide)
  have w2 : Sys.n8 m (a + 16) = p.first := w 2 (by decide)
  have w3 : Sys.n8 m (a + 16 + 8) = p.count := w 3 (by decide)
  have w18 : Sys.n8 m (a + 144) = p.first := w 18 (by decide)
  have w19 : Sys.n8 m (a + 144 + 8) = p.count := w 19 (by decide)
  constructor
  · unfold Sys.table; rw [w0, w1]; unfold Sys.sp Sys.sp; rw [w2, w3, w18, w19]
  · unfold Sys.Few; rw [w0, w1]; decide
theorem row0 (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) : Sys.table (mem p K) (Sys.ROW 0) = ⟨[p], [p], false, false, false⟩ ∧ Sys.Few (mem p K) (Sys.ROW 0) :=
  table_at f c fun i hi => by unfold mem; rw [if_neg (by unfold Sys.ROW Sys.PRC; omega), if_neg (by unfold Sys.ROW Sys.PRC; omega), if_pos (by unfold Sys.ROW Sys.PRC; omega)]; exact congrArg (byteOf (rights p)) (by unfold Sys.ROW Sys.PRC; omega)
/-- no `keys:` and no `share:` -/
theorem word0 : Sys.n8 (mem p K) (Sys.WORD 0) = 0 := n8_none fun i hi => low _ (by unfold Sys.WORD Sys.PRC; omega)
theorem limit (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) : Sys.table (mem p K) Sys.LIM = ⟨[p], [p], false, false, false⟩ ∧ Sys.Few (mem p K) Sys.LIM :=
  table_at f c fun i hi => by unfold mem; rw [if_neg (by unfold Sys.LIM; omega), if_neg (by unfold Sys.LIM; omega), if_neg (by unfold Sys.LIM; omega), if_pos (by unfold Sys.LIM; omega)]; exact congrArg (byteOf (rights p)) (by unfold Sys.LIM; omega)
theorem row_none (j : Nat) (h0 : 0 < j) (h4 : j < 4) : Sys.table (mem p K) (Sys.ROW j) = ⟨[], [], false, false, false⟩ ∧ Sys.Few (mem p K) (Sys.ROW j) := by
  have z : ∀ k, k ≤ 8 → Sys.n8 (mem p K) (Sys.ROW j + k) = 0 := fun k hk => n8_none fun i hi => low _ (by unfold Sys.ROW Sys.PRC; omega)
  have z0 : Sys.n8 (mem p K) (Sys.ROW j) = 0 := z 0 (by decide)
  unfold Sys.table Sys.Few; rw [z0, z 8 (by decide)]; exact ⟨rfl, by decide⟩
/-- nano's two programs say yes to these places -/
theorem good (j : Nat) (hj : j < 4) : (Sys.pl R B j).Small ∧ (Sys.pl R B j).Good := by
  refine ⟨by unfold Box.Places.Small Sys.pl Sys.MEM Sys.TAB R B; dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Sys.pl Sys.MEM Sys.TAB R B <;> dsimp only <;> (try unfold Box.Apart) <;> omega
theorem right (j : Nat) (hj : j < 4) : Sys.Right (mem p K) j := by
  have r : Sys.real (mem p K) = R := cell 8 (by decide)
  have b : Sys.n8 (mem p K) (Sys.CEL + 56) = B := cell 7 (by decide)
  obtain ⟨s, g⟩ := good j hj
  unfold Sys.Right Sys.Gated; rw [r, b]
  refine ⟨by decide, by rw [Sys.tb_eq]; exact (Box.box_checked _ s).1.2 g, fun k hk => ?_, by decide, ?_⟩
  · unfold mem; rw [if_neg (by unfold Sys.TAB; omega), if_neg (by unfold Sys.TAB; omega), if_neg (by unfold Sys.TAB; omega), if_neg (by unfold Sys.TAB; omega), if_pos (by unfold Sys.TAB; omega)]
    unfold Sys.TAB; rw [show (0x1340000 + 16384 * j + k - 0x1340000) / 16384 = j by omega, show (0x1340000 + 16384 * j + k - 0x1340000) % 16384 = k by omega]
  · have at' : ∀ i, 0x8000 ≤ i → i < 0xA000 → mem p K (Sys.BOS + i) = gates (i - 0x8000) := fun i h1 h2 => by
      unfold mem Sys.BOS; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact congrArg gates (by omega)
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;> dsimp only [Sys.ways]
    · rw [show B + 0x8000 + k - B = 0x8000 + k by omega, at' _ (by omega) (by omega), Nat.add_sub_cancel_left]; unfold gates; dsimp only; rw [if_pos (by omega)]; rfl
    · rw [show B + 0x8100 + k - B = 0x8100 + k by omega, at' _ (by omega) (by omega)]; unfold gates; dsimp only; rw [if_neg (by omega), if_pos (by omega)]; exact congrArg (fun i => (Gat.m (Sys.ways B).write).getD i 0) (by omega)
    · rw [show B + 0x9000 + k - B = 0x9000 + k by omega, at' _ (by omega) (by omega)]; unfold gates; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; exact congrArg (fun i => (Gat.m (Sys.ways B).write).getD i 0) (by omega)
/-- the input that `sys` has got: its cells, and the context of process 0 with its rights -/
noncomputable def next (m : Sys.Mem) : List UInt8 := (List.range 1024).map fun i => if i < 512 then m (Sys.CEL + i) else m (Sys.PRC 0 + 832 + (i - 512))
theorem look_next (m : Sys.Mem) (i : Nat) (h : i < 1024) : Sys.look (next m) i = if i < 512 then m (Sys.CEL + i) else m (Sys.PRC 0 + 832 + (i - 512)) := by
  unfold Sys.look next; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
/-- a machine with this memory -/
noncomputable def state (p : Sandbox.Space) (K : X86KState) (D : Nat → Nat → List UInt8) : Sys.State := ⟨mem p K, D, next (mem p K)⟩
/-- what `sys` knows: page tables, gates and what the base has said are as they were -/
def known (m0 : Sys.Mem) : Sys.Mem → Prop := fun m => ∀ (i : Nat), Sys.Extra i → m i = m0 i
theorem now (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) {D : Nat → Nat → List UInt8} (full : ∀ (b : Nat), (D 0 b).length = 512) : Now (known (mem p K)) ⟨[p], [p], false, false, false⟩ ⟨[p], [p], false, false, false⟩ D 0 p (state p K D) := by
  have c4 : Sys.n8 (mem p K) (Sys.CEL + 32) = 8 := cell 4 (by decide)
  have c14 : Sys.n8 (mem p K) (Sys.CEL + 112) = 0 := cell 14 (by decide)
  have self : (⟨[p], [p], false, false, false⟩ : Sandbox.Rights).within ⟨[p], [p], false, false, false⟩ := by constructor <;> intro s hs <;> exact ⟨s, hs, Nat.le_refl _, Nat.le_refl _⟩
  have none' : (⟨[], [], false, false, false⟩ : Sandbox.Rights).within ⟨[p], [p], false, false, false⟩ := by constructor <;> intro s hs <;> cases hs
  have sh : Sys.shows 8 0 = (Sys.PRC 0 + 832, 472) := rfl
  refine ⟨⟨⟨⟨limit f c, fun j hj => ?_, by show Sys.n8 (mem p K) _ ≤ _; rw [c14]; decide, by show Sys.n8 (mem p K) (Sys.CEL + 8 * 1) ≤ _; rw [cell 1 (by decide)]; decide, cell 9 (by decide), fun _ _ => rfl, fun m m' h e i x => (h i (.inl x)).trans (e i x), fun _ _ _ => rfl⟩, fun i hi => ?_, fun i hi => ?_, fun h => ?_⟩, .inr ⟨?_, 0, by decide, c14, fun j hj _ => ?_⟩⟩, c14, .inl c4, fun h => ?_, fun h => ?_, full, by show Sys.rightsIn (mem p K) _ _ = _; unfold Sys.rightsIn; rw [(row0 f c).1, word0]; rfl⟩
  · by_cases z : j = 0
    · subst z; exact ⟨(row0 f c).2, by show (Sys.table (mem p K) _).within _; rw [(row0 f c).1]; exact self⟩
    · obtain ⟨a, b⟩ := row_none (p := p) (K := K) j (by omega) hj; exact ⟨b, by show (Sys.table (mem p K) _).within _; rw [a]; exact none'⟩
  · show Sys.look (next _) i = _; rw [look_next _ _ (by omega), if_pos hi]; rfl
  · have hi : i < (Sys.shows (Sys.n8 (mem p K) (Sys.CEL + 32)) (Sys.n8 (mem p K) (Sys.CEL + 112))).2 := hi
    show Sys.look (next _) _ = mem p K ((Sys.shows (Sys.n8 (mem p K) (Sys.CEL + 32)) (Sys.n8 (mem p K) (Sys.CEL + 112))).1 + i)
    rw [c4, c14, sh] at hi ⊢; have hi : i < 472 := hi
    rw [look_next _ _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · have h : Sys.starting (Sys.n8 (mem p K) (Sys.CEL + 32)) := h; rw [c4] at h; exact absurd h (by unfold Sys.starting; omega)
  · show Sys.running (Sys.n8 (mem p K) _); rw [c4]; exact .inl rfl
  · obtain rfl : j = 0 := Nat.le_zero.1 hj; exact ⟨(row0 f c).2, by show (Sys.table (mem p K) _).within _; rw [(row0 f c).1]; exact self⟩
  · exact absurd (c4.symm.trans h) (by decide)
  · exact absurd (c4.symm.trans h) (by decide)
/-- the bytes of the process, seen through `lay` -/
theorem data_at {x : Nat} (h : Data x) (c : K.code (UInt64.ofNat x) = none) : mem p K (Sys.lay 0 x) = (K.core.data.dmem[BitVec.ofNat 64 x]?).getD 0 := by
  unfold mem Sys.lay Sys.MEM
  rcases h with h | h | h | h
  · rw [if_neg (show ¬ x < 0x81000000 by omega), if_neg (show ¬ x < 0x82000000 by omega), if_pos (show x < 0x83000000 by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold process; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact congrArg (fun i => (K.core.data.dmem[BitVec.ofNat 64 i]?).getD 0) (by omega)
  · rw [if_neg (show ¬ x < 0x81000000 by omega), if_neg (show ¬ x < 0x82000000 by omega), if_neg (show ¬ x < 0x83000000 by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold process; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact congrArg (fun i => (K.core.data.dmem[BitVec.ofNat 64 i]?).getD 0) (by omega)
  · rw [if_pos (show x < 0x81000000 by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold process; rw [if_pos (by omega), show 0x80000000 + (0x2000000 + 0x4000000 * 0 + (x - 0x80000000) - 0x2000000) = x by omega, c]; rfl
  · rw [if_neg (show ¬ x < 0x81000000 by omega), if_pos (show x < 0x82000000 by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold process; rw [if_neg (by omega), if_pos (by omega)]
    exact congrArg (fun i => (K.core.data.dmem[BitVec.ofNat 64 i]?).getD 0) (by omega)
theorem code_at {x : Nat} (h : 0x80000000 ≤ x ∧ x < 0x80200000) {b : UInt8} (c : K.code (UInt64.ofNat x) = some b) : mem p K (Sys.lay 0 x) = b := by
  unfold mem Sys.lay Sys.MEM
  rw [if_pos (show x < 0x81000000 by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  unfold process; rw [if_pos (by omega), show 0x80000000 + (0x2000000 + 0x4000000 * 0 + (x - 0x80000000) - 0x2000000) = x by omega, c]; rfl
/-- no wide register has a value, and no flag is set -/
def plain (K : X86KState) : X86KState := { K with core := { K.core with data := { regs := K.core.data.regs, dmem := K.core.data.dmem } } }
theorem at_plain {n : Nat} (t : Carry.Tight K n) (hn : n ≤ 0x100000) : At (plain K) (mem p (plain K)) False := by
  have t : Carry.Tight (plain K) n := t
  have w : ∀ i, i < 16 → Box.X64.wide (mem p (plain K)) (Sys.PRC 0) i = 0#512 := fun i hi => by
    have z : ∀ k, k + 8 ≤ 832 → Sys.n8 (mem p (plain K)) (Sys.PRC 0 + k) = 0 := fun k hk => n8_none fun j hj => low _ (by unfold Sys.PRC; omega)
    unfold Box.X64.wide; simp only [Nat.add_assoc]; rw [z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega)]
  have f : ∀ i, Box.X64.flag (mem p (plain K)) (Sys.PRC 0) i = false := fun i => by
    unfold Box.X64.flag; rw [show Sys.n8 (mem p (plain K)) (Sys.PRC 0 + 968) = 0 from ctx (p := p) (K := plain K) 17 (by decide)]; exact Nat.zero_testBit i
  have g : ∀ k, k < 16 → Box.X64.reg (mem p (plain K)) (Sys.PRC 0) k = rg K.core.data k := fun k hk => by
    unfold Box.X64.reg; rw [ctx k (by omega)]; unfold context; rw [if_pos hk]; exact UInt64.ofNat_toNat
  refine ⟨?_, ?_, fun x b e => ?_, fun a b e => ?_⟩
  · unfold Box.X64.cpuOf
    simp only [f, g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), g 14 (by decide), g 15 (by decide),
      w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide), w 8 (by decide), w 9 (by decide), w 10 (by decide), w 11 (by decide), w 12 (by decide), w 13 (by decide), w 14 (by decide), w 15 (by decide)]
    rfl
  · rw [if_neg (fun z => z)]; unfold Box.X64.pcOf; rw [show Sys.n8 (mem p (plain K)) (Sys.PRC 0 + 960) = _ from ctx (p := p) (K := plain K) 16 (by decide)]
    show Int64.ofNat K.core.pc.toBitVec.toNat = K.core.pc; exact Int64.toBitVec_inj.1 (by simp)
  · have a := areas (t.1 x (by rw [e]; rfl)); refine ⟨a, ?_⟩; rw [data_at a (t.2.2 _ x.isLt (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, e]; rfl)), BitVec.ofNat_toNat, BitVec.setWidth_eq, e]; rfl
  · have q := t.2.1 a (by rw [e]; rfl); have q : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80200000 := by omega
    exact ⟨q, code_at q (by rw [UInt64.ofNat_toNat]; exact e)⟩
end
/-- the processor with the registers of the context, and the memory of `sys` at its real address -/
noncomputable def boxed (m : Sys.Mem) : Box.X64.Sys := ⟨Box.X64.cpuOf m (Sys.PRC 0), Box.X64.pcOf m (Sys.PRC 0), fun q => m (q - Sys.real m)⟩
theorem boxed_real (m : Sys.Mem) (i : Nat) : m i = (boxed m).real (Sys.real m + i) := (congrArg m (Nat.add_sub_cancel_left (Sys.real m) i)).symm
/-- the round that begins in the example: the clock has interrupted the process -/
theorem next_short (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) {D : Nat → Nat → List UInt8} (full : ∀ (b : Nat), (D 0 b).length = 512) : (Sys.m (state p K D).next).length ≤ 2097152 := by
  have N := now (K := K) f c full
  have k18 : Sys.rg (state p K D).next 18 = 32 := UInt64.toNat_inj.1 ((Sys.rg_kept N.runs.1 (.inl (cell 4 (by decide))) N.first 18 (by decide)).trans (ctx 18 (by decide)))
  have k21 : Sys.rg (state p K D).next 21 = 0x1B := UInt64.toNat_inj.1 ((Sys.rg_kept N.runs.1 (.inl (cell 4 (by decide))) N.first 21 (by decide)).trans (ctx 21 (by decide)))
  have g15 : Sys.g (state p K D).next 15 = 0 := UInt64.toNat_inj.1 ((Sys.cell N.runs.1 15 (by decide)).trans (cell 15 (by decide)))
  have g4 : (Sys.g (state p K D).next 4).toNat = (8 : UInt64).toNat := (Sys.cell N.runs.1 4 (by decide)).trans (cell 4 (by decide))
  rw [Sys.m_8 g4]; unfold Sys.left; dsimp only; rw [k18, k21, g15]
  rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by rw [show ((0 : UInt64) != 0) = false from rfl, Bool.false_and]; decide), if_pos (by decide +kernel), if_pos (by decide +kernel)]
  simp [Sys.nxt, Sys.run, Sys.cp, Sys.ce, Sys.pk, Sys.rcd, Sys.w4, put]
/-- **There is a machine that meets all that `joined` assumes, all of it together**: for each disk with blocks of 512 bytes, each partition and each typed line, if nano's compiler takes the text of `change` and what it gives is not longer than 1 MiB. It is the moment at which the process is to make its first instruction; no round has been made yet, and the power goes at once.
That there are rounds from here on, with records that keep to `Obeys` and `Nine'`, is not said; `sys` does them in QEMU. -/
theorem machine_some (some_state : X86KState) (D : Nat → Nat → List UInt8) (full : ∀ (b : Nat), (D 0 b).length = 512) (p : Sandbox.Space) (fits : p.first + p.count ≤ 2 ^ 64) (first : p.first < 2 ^ 64) (range : p.count < 2 ^ 32)
    {cmd : Cmd} {words : List _root_.Text} {comp : Proven.Top.Alloc.CompiledA} (small : (Carry.spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (X : Sys.Mem → Prop) (L Kr : Sandbox.Rights) (fetch : Box.X64.Fetch) (E : Carry.Env) (K : X86KState) (b : Sys.State), (b.disk = D) ∧ (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) ∧ Now X L Kr D 0 p b ∧
      Flat.Reads fetch K.code ∧ Ints fetch ∧ Carry.Handed E comp (b.disk 0) p cmd words K ∧ Begins fetch E.stop K b ∧ Line (Nine' fetch E.stop) 0 b b [] ∧ Sys.Cut (Nine' fetch E.stop) 0 (Sys.m b.next) b [] ∧ Files.Stop (b.disk 0) ([] ++ []) (b.disk 0) ∧ (Sys.m b.next).length ≤ 2097152 ∧ K.code E.stop = none := by
  obtain ⟨E, K, H, z, t⟩ := Carry.handed_some (cmd := cmd) some_state (D 0) p range small ends made short
  obtain ⟨fetch, h1, h2⟩ := fetch_some K.code
  have a : At (plain K) (mem p (plain K)) False := at_plain t short
  have r := right (p := p) (K := plain K) 0 (by decide)
  have hz := at_held (q := boxed (mem p (plain K))) a rfl rfl (fun i _ => boxed_real _ i) r.2.2.1
  have na : ¬ Asking (state p (plain K) D) := fun h => by
    have : Sys.n8 (mem p (plain K)) (Sys.PRC 0 + 832 + 8 * 18) = 32 := ctx 18 (by decide)
    exact absurd (this.symm.trans h) (by decide)
  have st : E.stop = UInt64.ofNat Rounds.STOP := H.given.stop
  have p0 : UInt64.ofBitVec K.core.pc.toBitVec = 0x80000000 := H.pc
  have off : at_ (boxed (mem p (plain K))) ≠ UInt64.ofNat Rounds.STOP := fun e => by
    have k : UInt64.ofBitVec K.core.pc.toBitVec = UInt64.ofNat Rounds.STOP := (congrArg (fun a : Int64 => UInt64.ofBitVec a.toBitVec) hz.pc).trans e
    rw [p0] at k; exact absurd k (by decide +kernel)
  have bg : Begins fetch E.stop (plain K) (state p (plain K) D) :=
    ⟨fun _ _ α _ => (NondetSupportingType.from_hash 0 : α), 0, boxed (mem p (plain K)), boxed (mem p (plain K)), (fun (e : at_ _ = E.stop) => off (e.trans st)), hz, ⟨0, rfl⟩, rfl, (if_neg na).symm, fun i _ => boxed_real (mem p (plain K)) (Sys.MEM 0 + i), fun h => absurd h na⟩
  have hd : Carry.Handed E comp (D 0) p cmd words (plain K) := ⟨⟨H.room.base, H.room.own, H.room.work, H.room.bare⟩, H.loaded, H.pc, H.begins, H.given, H.first, H.disk⟩
  have ns := next_short (K := plain K) (D := D) first (by omega) full
  exact ⟨known (mem p (plain K)), ⟨[p], [p], false, false, false⟩, ⟨[p], [p], false, false, false⟩, fetch, E, plain K, state p (plain K) D, rfl, fun m h j hj => Sys.right_last hj h (right j hj), now first (by omega) full, h1, h2, hd, bg, .start, .inl ⟨[], Sys.m _, _, List.nil_append _, .nil _⟩, .now _ _, ns, z⟩
/-! ## The base around it -/
/-- the numbers of the base at V, and of the disks at DEV, which is V + 0x20000 -/
def own [F : Sand.Firm] (z k : Nat) : Nat :=
  if 16384 ≤ k then (if (k - 16384) % 8 = 0 then F.this ((k - 16384) / 8) else if (k - 16384) % 8 = 1 then F.id ((k - 16384) / 8) else if (k - 16384) % 8 = 2 then F.read ((k - 16384) / 8) else if (k - 16384) % 8 = 3 then F.write ((k - 16384) / 8) else if (k - 16384) % 8 = 5 then F.about ((k - 16384) / 8) else (0 : UInt64)).toNat else
  if k = 0 then Sand.Code.REC else if k = 27 then Sand.Code.REC + z else
  (if k = 2 then F.add else if k = 4 then F.gate else if k = 6 then F.copy else if k = 7 then F.stroke else if k = 9 then F.keys else if k = 10 then F.say else if k = 11 then F.text else if k = 14 then F.boss else if k = 15 then F.colour else if k = 17 then UInt64.ofNat F.disks else if k = 524 then F.wait else if k = 543 then F.stall else if k = 531 then F.handle else (0 : UInt64)).toNat
/-- **the memory of the base around any memory `m` of `sys`**, with the records `r` -/
def around [P : Sand.Progs] [F : Sand.Firm] (m : Sys.Mem) (r : List UInt8) : Nat → UInt8 := fun a =>
  if Sand.Code.W ≤ a then m (a - Sand.Code.W) else if Sand.Code.V ≤ a then byteOf (own r.length) (a - Sand.Code.V) else if Sand.Code.REC ≤ a then r.getD (a - Sand.Code.REC) 0 else if Sand.Code.TABLE ≤ a then byteOf (fun k => (P.at' k).toNat) (a - Sand.Code.TABLE) else 0
theorem places' : Sand.Code.TABLE + 48 ≤ Sand.Code.REC ∧ Sand.Code.REC + 2097152 ≤ Sand.Code.V ∧ Sand.Code.V + 0x20000 + 38400 ≤ Sand.Code.W ∧ Sand.Code.DEV = Sand.Code.V + 0x20000 ∧ Sand.Code.V < 2 ^ 32 := by decide +kernel
attribute [local irreducible] Sand.Code.V Sand.Code.W Sand.Code.REC Sand.Code.TABLE Sand.Code.DEV
theorem ld8_words {f : Nat → Nat} {m : Nat → UInt8} {a k : Nat} {x : UInt64} (h : ∀ i, i < 8 → m (a + i) = byteOf f (8 * k + i)) (e : f k = x.toNat) : Asm.ld8 m a = x := by
  have q : Sys.n8 m a = f k := Sys.n8_poke (fun i hi => by rw [h i hi]; unfold byteOf; rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]) (by rw [e]; exact x.toNat_lt)
  have l : ∀ (b : Nat), Base.slice m b 8 = [m b, m (b + 1), m (b + 2), m (b + 3), m (b + 4), m (b + 5), m (b + 6), m (b + 7)] := fun b => rfl
  refine UInt64.toNat_inj.1 (Eq.trans ?_ (q.trans e))
  have b0 := (m a).toNat_lt; have b1 := (m (a + 1)).toNat_lt; have b2 := (m (a + 2)).toNat_lt; have b3 := (m (a + 3)).toNat_lt; have b4 := (m (a + 4)).toNat_lt; have b5 := (m (a + 5)).toNat_lt; have b6 := (m (a + 6)).toNat_lt; have b7 := (m (a + 7)).toNat_lt
  unfold Asm.ld8; rw [l, UInt64.toNat_ofNat']; unfold Sys.n8 Base.nat8 Base.nat4; simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reducePow]; omega
section
variable [P : Sand.Progs] [F : Sand.Firm] {m : Sys.Mem} {r : List UInt8}
theorem around_own (short : r.length ≤ 2097152) (k : Nat) (x : UInt64) (a : Nat) (ha : a = Sand.Code.V + 8 * k) (hk : k < 21184) (e : own r.length k = x.toNat) : Asm.ld8 (around m r) a = x := by
  refine ld8_words (f := own r.length) (k := k) (fun i hi => ?_) e
  clear e; obtain ⟨p1, p2, p3, p4, p5⟩ := places'; subst ha
  have q1 : ¬ Sand.Code.W ≤ Sand.Code.V + 8 * k + i := by omega
  have q2 : Sand.Code.V ≤ Sand.Code.V + 8 * k + i := by rw [Nat.add_assoc]; exact Nat.le_add_right _ _
  have q3 : Sand.Code.V + 8 * k + i - Sand.Code.V = 8 * k + i := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  simp only [around, if_neg q1, if_pos q2, q3]
theorem around_rec (i : Nat) (hi : i < 2097152) : around m r (Sand.Code.REC + i) = r.getD i 0 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := places'
  have q1 : ¬ Sand.Code.W ≤ Sand.Code.REC + i := by omega
  have q2 : ¬ Sand.Code.V ≤ Sand.Code.REC + i := by omega
  have q3 : Sand.Code.REC ≤ Sand.Code.REC + i := Nat.le_add_right _ _
  have q4 : Sand.Code.REC + i - Sand.Code.REC = i := Nat.add_sub_cancel_left _ _
  simp only [around, if_neg q1, if_neg q2, if_pos q3, q4]
theorem around_tab (k : Nat) (hk : k < 6) : Asm.ld8 (around m r) (Sand.Code.TABLE + 8 * k) = P.at' k := by
  refine ld8_words (f := fun k => (P.at' k).toNat) (k := k) (fun i hi => ?_) rfl
  obtain ⟨p1, p2, p3, p4, p5⟩ := places'
  have q1 : ¬ Sand.Code.W ≤ Sand.Code.TABLE + 8 * k + i := by omega
  have q2 : ¬ Sand.Code.V ≤ Sand.Code.TABLE + 8 * k + i := by omega
  have q3 : ¬ Sand.Code.REC ≤ Sand.Code.TABLE + 8 * k + i := by omega
  have q4 : Sand.Code.TABLE ≤ Sand.Code.TABLE + 8 * k + i := by rw [Nat.add_assoc]; exact Nat.le_add_right _ _
  have q5 : Sand.Code.TABLE + 8 * k + i - Sand.Code.TABLE = 8 * k + i := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  simp only [around, if_neg q1, if_neg q2, if_neg q3, if_pos q4, q5]
theorem own_disk (z i j : Nat) (hj : j < 6) : own (F := F) z (16384 + (8 * i + j)) = (if j = 0 then F.this i else if j = 1 then F.id i else if j = 2 then F.read i else if j = 3 then F.write i else if j = 5 then F.about i else (0 : UInt64)).toNat := by
  have q1 : 16384 ≤ 16384 + (8 * i + j) := by omega
  have q2 : (16384 + (8 * i + j) - 16384) % 8 = j := by omega
  have q3 : (16384 + (8 * i + j) - 16384) / 8 = i := by omega
  simp only [own, if_pos q1, q2, q3]
end
theorem addr {V D i j a : Nat} (p : D = V + 0x20000) (h : a = D + 64 * i + 8 * j) : a = V + 8 * (16384 + (8 * i + j)) := by omega
theorem below64 {R V z : Nat} (p2 : R + 2097152 ≤ V) (p5 : V < 2 ^ 32) (s : z ≤ 2097152) : R < 2 ^ 64 ∧ R + z < 2 ^ 64 := by omega
theorem index_lt {i j : Nat} (hi : i < 600) (hj : j < 6) : 16384 + (8 * i + j) < 21184 := by omega
section
variable [P : Sand.Progs] [F : Sand.Firm] {m : Sys.Mem} {r : List UInt8}
theorem word_at (short : r.length ≤ 2097152) (k n : Nat) (x : UInt64) (hn : n = 8 * k) (h : k < 21184) (e : own r.length k = x.toNat) : Asm.ld8 (around m r) (Sand.Code.V + n) = x := around_own short k x _ (by rw [hn]) h e
theorem word_disk (short : r.length ≤ 2097152) (i j a : Nat) (x : UInt64) (ha : a = Sand.Code.DEV + 64 * i + 8 * j) (hi : i < 600) (hj : j < 6) (e : (if j = 0 then F.this i else if j = 1 then F.id i else if j = 2 then F.read i else if j = 3 then F.write i else if j = 5 then F.about i else (0 : UInt64)) = x) : Asm.ld8 (around m r) a = x :=
  around_own short (16384 + (8 * i + j)) x _ (addr places'.2.2.2.1 ha) (index_lt hi hj) (by rw [own_disk _ i j hj, e])
theorem around_recs (short : r.length ≤ 2097152) : Base.slice (around m r) Sand.Code.REC r.length = r := by
  refine List.ext_getElem (by simp [Base.slice]) fun i h1 h2 => ?_
  simp only [Base.slice, List.getElem_map, List.getElem_range]
  rw [around_rec i (Nat.lt_of_lt_of_le h2 short), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
theorem around_view : m = Sand.view (around m r) := by
  funext i; unfold Sand.view; simp only [around, if_pos (Nat.le_add_right Sand.Code.W i), Nat.add_sub_cancel_left]
theorem num (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
theorem around_ptr (short : r.length ≤ 2097152) : (Asm.ld8 (around m r) Sand.Code.V = UInt64.ofNat Sand.Code.REC) ∧ (Asm.ld8 (around m r) (Sand.Code.V + 216) = UInt64.ofNat (Sand.Code.REC + r.length)) := by
  obtain ⟨b1, b2⟩ := below64 places'.2.1 places'.2.2.2.2 short
  have h0 := word_at (m := m) short 0 0 (UInt64.ofNat Sand.Code.REC) rfl (by decide) (by rw [num _ b1]; simp only [own, if_true, if_neg (show ¬ 16384 ≤ 0 by decide)])
  have h27 := word_at (m := m) short 27 216 (UInt64.ofNat (Sand.Code.REC + r.length)) rfl (by decide) (by rw [num _ b2]; simp only [own, if_true, if_neg (show ¬ 16384 ≤ 27 by decide), if_neg (show ¬ 27 = 0 by decide)])
  rw [Nat.add_zero] at h0; exact ⟨h0, h27⟩
theorem around_home (few : F.disks ≤ 600) (short : r.length ≤ 2097152) : Sand.Home (around m r) := by
  have o := fun k n x h => word_at (m := m) short k n x h
  exact ⟨o 2 _ _ rfl (by decide) rfl, o 4 _ _ rfl (by decide) rfl, o 6 _ _ rfl (by decide) rfl, o 531 _ _ rfl (by decide) rfl, o 14 _ _ rfl (by decide) rfl, o 9 _ _ rfl (by decide) rfl, o 7 _ _ rfl (by decide) rfl, o 524 _ _ rfl (by decide) rfl, o 543 _ _ rfl (by decide) rfl, o 11 _ _ rfl (by decide) rfl,
    o 10 _ _ rfl (by decide) rfl, o 15 _ _ rfl (by decide) rfl, o 17 _ _ rfl (by decide) rfl, few, fun i hi => have h := Nat.lt_of_lt_of_le hi few
    ⟨word_disk short i 0 _ _ (Nat.add_zero _).symm h (by decide) rfl, word_disk short i 1 _ _ rfl h (by decide) rfl, word_disk short i 2 _ _ rfl h (by decide) rfl, word_disk short i 3 _ _ rfl h (by decide) rfl, word_disk short i 5 _ _ rfl h (by decide) rfl⟩⟩
/-- for every state of `sys` with a round of at most 2 MiB there is a base at the head of its loop -/
theorem fits_some (few : F.disks ≤ 600) (b : Sys.State) (short : (Sys.m b.next).length ≤ 2097152) : ∃ (c : Asm.Cpu), Fits b b.disk c :=
  ⟨⟨fun _ => 0, none, around b.mem (Sys.m b.next)⟩, ⟨around_view, rfl, ⟨(around_ptr short).1, (around_ptr short).2, Nat.le_refl _, Nat.add_le_add_left short _, around_recs short, around_tab⟩, around_home few short⟩⟩
end
/-- for each way in which the processor takes its instructions there is a firmware, with any number of disks, all whole, with an around.S that does what `Means` says -/
theorem means_some (fetch : Box.X64.Fetch) (n : Nat) : ∃ (F : Sand.Firm), Box.X64.Means F fetch ∧ F.disks = n ∧ (∀ (i : Nat), F.whole i) := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by decide, fun a _ m m9 => ∃ (j : Nat), (a = Sys.PRC j) ∧ ∃ (c : Nat → Box.X64.Choice) (n : Nat) (p q : Box.X64.Sys), ∀ (D : Nat → Nat → List UInt8) (x : List UInt8), Box.X64.Crossed j fetch c n p q ⟨m, D, x⟩ ⟨m9, D, x⟩, n, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun j _ m m9 h => ?_, rfl, fun _ => by show ((0 : UInt64) <<< 8) >>> 56 = 0; decide +kernel⟩
  obtain ⟨i, e, h⟩ := h; obtain rfl := ctx_one e; exact h
/-- **There is a machine that meets all that `machine_files` assumes, all of it together**, for each disk with blocks of 512 bytes, each partition and typed line, and each firmware with at most 600 disks (`F`) and programs of nano (`P`), where only `Means` is asked of `F` (`means_some`): the clock has interrupted the process before its first instruction, `sys` has not run yet since then, and the base stands at the head of its loop. If nano's compiler takes the text of `change` and what it gives is not longer than 1 MiB -/
theorem whole_some (some_state : X86KState) (D : Nat → Nat → List UInt8) (full : ∀ (b : Nat), (D 0 b).length = 512) (p : Sandbox.Space) (small' : p.first + p.count ≤ 2 ^ 64) (first : p.first < 2 ^ 64) (range : p.count < 2 ^ 32)
    {cmd : Cmd} {words : List _root_.Text} {comp : Proven.Top.Alloc.CompiledA} (small : (Carry.spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (X : Sys.Mem → Prop) (L Kr : Sandbox.Rights) (fetch : Box.X64.Fetch) (E : Carry.Env) (K : X86KState) (b : Sys.State), (b.disk = D) ∧ (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) ∧ Now X L Kr D 0 p b ∧
      Flat.Reads fetch K.code ∧ Ints fetch ∧ Carry.Handed E comp (b.disk 0) p cmd words K ∧ Begins fetch E.stop K b ∧ (K.code E.stop = none) ∧ (∃ (F : Sand.Firm), Box.X64.Means F fetch ∧ F.disks ≤ 600) ∧ (∀ [P : Sand.Progs] [F : Sand.Firm], F.disks ≤ 600 → ∃ (c : Asm.Cpu), Fits b b.disk c) := by
  obtain ⟨X, L, Kr, fetch, E, K, b, h0, h1, h2, h3, h4, h5, h6, h7⟩ := machine_some some_state D full p small' first range small ends made short
  exact ⟨X, L, Kr, fetch, E, K, b, h0, h1, h2, h3, h4, h5, h6, h7.2.2.2.2, (means_some fetch 0).imp fun _ h => ⟨h.1, by have := h.2.1; omega⟩, fun few => fits_some few b (h7.2.2.2.1)⟩
end Example
