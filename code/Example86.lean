-- SPDX-License-Identifier: GPL-2.0-only
import Joined86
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
def context (K : X86KState) (k : Nat) : Nat := if k < 16 then (rg K.core.data k).toNat else if k = 16 then K.core.pc.toBitVec.toNat else 0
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
  · decide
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
theorem table_at {m : Sys.Mem} {a : Nat} (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) (h : ∀ i, i < 272 → m (a + i) = byteOf (rights p) i) : Sys.table m a = ⟨[p], [p]⟩ ∧ Sys.Few m a := by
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
theorem row0 (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) : Sys.table (mem p K) (Sys.ROW 0) = ⟨[p], [p]⟩ ∧ Sys.Few (mem p K) (Sys.ROW 0) :=
  table_at f c fun i hi => by unfold mem; rw [if_neg (by unfold Sys.ROW Sys.PRC; omega), if_neg (by unfold Sys.ROW Sys.PRC; omega), if_pos (by unfold Sys.ROW Sys.PRC; omega)]; exact congrArg (byteOf (rights p)) (by unfold Sys.ROW Sys.PRC; omega)
theorem limit (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) : Sys.table (mem p K) Sys.LIM = ⟨[p], [p]⟩ ∧ Sys.Few (mem p K) Sys.LIM :=
  table_at f c fun i hi => by unfold mem; rw [if_neg (by unfold Sys.LIM; omega), if_neg (by unfold Sys.LIM; omega), if_neg (by unfold Sys.LIM; omega), if_pos (by unfold Sys.LIM; omega)]; exact congrArg (byteOf (rights p)) (by unfold Sys.LIM; omega)
theorem row_none (j : Nat) (h0 : 0 < j) (h4 : j < 4) : Sys.table (mem p K) (Sys.ROW j) = ⟨[], []⟩ ∧ Sys.Few (mem p K) (Sys.ROW j) := by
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
theorem now (f : p.first < 18446744073709551616) (c : p.count < 18446744073709551616) {D : Nat → Nat → List UInt8} (full : ∀ (b : Nat), (D 0 b).length = 512) : Now (known (mem p K)) ⟨[p], [p]⟩ ⟨[p], [p]⟩ D 0 p (state p K D) := by
  have c4 : Sys.n8 (mem p K) (Sys.CEL + 32) = 8 := cell 4 (by decide)
  have c14 : Sys.n8 (mem p K) (Sys.CEL + 112) = 0 := cell 14 (by decide)
  have self : (⟨[p], [p]⟩ : Sandbox.Rights).within ⟨[p], [p]⟩ := by constructor <;> intro s hs <;> exact ⟨s, hs, Nat.le_refl _, Nat.le_refl _⟩
  have none' : (⟨[], []⟩ : Sandbox.Rights).within ⟨[p], [p]⟩ := by constructor <;> intro s hs <;> cases hs
  have sh : Sys.shows 8 0 = (Sys.PRC 0 + 832, 464) := rfl
  refine ⟨⟨⟨⟨limit f c, fun j hj => ?_, by show Sys.n8 (mem p K) _ ≤ _; rw [c14]; decide, by show Sys.n8 (mem p K) (Sys.CEL + 8 * 1) ≤ _; rw [cell 1 (by decide)]; decide, cell 9 (by decide), fun _ _ => rfl, fun m m' h e i x => (h i x).trans (e i x), fun _ _ _ => rfl⟩, fun i hi => ?_, fun i hi => ?_, fun h => ?_⟩, .inr ⟨?_, 0, by decide, c14, fun j hj _ => ?_⟩⟩, c14, .inl c4, fun h => ?_, fun h => ?_, full, (row0 f c).1⟩
  · by_cases z : j = 0
    · subst z; exact ⟨(row0 f c).2, by show (Sys.table (mem p K) _).within _; rw [(row0 f c).1]; exact self⟩
    · obtain ⟨a, b⟩ := row_none (p := p) (K := K) j (by omega) hj; exact ⟨b, by show (Sys.table (mem p K) _).within _; rw [a]; exact none'⟩
  · show Sys.look (next _) i = _; rw [look_next _ _ (by omega), if_pos hi]; rfl
  · have hi : i < (Sys.shows (Sys.n8 (mem p K) (Sys.CEL + 32)) (Sys.n8 (mem p K) (Sys.CEL + 112))).2 := hi
    show Sys.look (next _) _ = mem p K ((Sys.shows (Sys.n8 (mem p K) (Sys.CEL + 32)) (Sys.n8 (mem p K) (Sys.CEL + 112))).1 + i)
    rw [c4, c14, sh] at hi ⊢; have hi : i < 464 := hi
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
/-- **There is a machine that meets all that `joined` assumes, all of it together**: for each disk with blocks of 512 bytes, each partition and each typed line, if nano's compiler takes the text of `change` and what it gives is not longer than 1 MiB. It is the moment at which the process is to make its first instruction; no round has been made yet, and the power goes at once.
That there are rounds from here on, with records that keep to `Obeys` and `Nine`, is not said; `sys` does them in QEMU. -/
theorem machine_some (some_state : X86KState) (D : Nat → Nat → List UInt8) (full : ∀ (b : Nat), (D 0 b).length = 512) (p : Sandbox.Space) (fits : p.first + p.count ≤ 2 ^ 64) (first : p.first < 2 ^ 64) (range : p.count < 2 ^ 32)
    {old : List UInt8} {cmd : Cmd} {words : List _root_.Text} {comp : Proven.Top.Alloc.CompiledA} (room : old.length ≤ 2097152) (small : (Carry.spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) :
    ∃ (X : Sys.Mem → Prop) (L Kr : Sandbox.Rights) (fetch : Box.X64.Fetch) (E : Carry.Env) (K : X86KState) (b : Sys.State), (b.disk = D) ∧ (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) ∧ Now X L Kr D 0 p b ∧
      Flat.Reads fetch K.code ∧ Ints fetch ∧ Carry.Handed E comp (b.disk 0) p old cmd words K ∧ Begins fetch K b ∧ Line (Nine fetch) 0 b b [] ∧ Sys.Cut (Nine fetch) 0 (Sys.m b.next) b [] ∧ Files.Stop (b.disk 0) ([] ++ []) (b.disk 0) := by
  obtain ⟨E, K, H, t⟩ := Carry.handed_some some_state (D 0) p range room small ends made short
  obtain ⟨fetch, h1, h2⟩ := fetch_some K.code
  have a : At (plain K) (mem p (plain K)) False := at_plain t short
  have r := right (p := p) (K := plain K) 0 (by decide)
  have hz := at_held (q := boxed (mem p (plain K))) a rfl rfl (fun i _ => boxed_real _ i) r.2.2.1
  have na : ¬ Asking (state p (plain K) D) := fun h => by
    have : Sys.n8 (mem p (plain K)) (Sys.PRC 0 + 832 + 8 * 18) = 0 := ctx 18 (by decide)
    exact absurd (this.symm.trans h) (by decide)
  have bg : Begins fetch (plain K) (state p (plain K) D) :=
    ⟨fun _ _ α _ => (NondetSupportingType.from_hash 0 : α), 0, boxed (mem p (plain K)), boxed (mem p (plain K)), hz, rfl, rfl, (if_neg na).symm, fun i _ => boxed_real (mem p (plain K)) (Sys.MEM 0 + i), fun h => absurd h na⟩
  have hd : Carry.Handed E comp (D 0) p old cmd words (plain K) := ⟨⟨H.room.base, H.room.own, H.room.work, H.room.bare⟩, H.loaded, H.starts, H.given, H.first, H.disk⟩
  exact ⟨known (mem p (plain K)), ⟨[p], [p]⟩, ⟨[p], [p]⟩, fetch, E, plain K, state p (plain K) D, rfl, fun m h j hj => Sys.right_last hj h (right j hj), now first (by omega) full, h1, h2, hd, bg, .start, .inl ⟨[], _, _, rfl, .nil _⟩, .now _ _⟩
end Example
