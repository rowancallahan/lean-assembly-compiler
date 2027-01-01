-- SPDX-License-Identifier: GPL-2.0-only
import Guarded
import BoxTables
import BoxGates
import ProgramWords
import ProgramFat
/-! # Round after round: the tables of rights stay as they must be, and no block outside of the limits is written
`Obey` says what one record does to the memory and to the disks. **It is an assumption**: about base.lean, around.S, the firmware, the compiled programs, and about the processor (kind 9: a process whose page tables are the right ones changes its own memory and its context, nothing else; code/Ring3.lean has this from nano's `box_safe`). It says as little as possible: what a program or a process gives can be anything, only `boxtables`, `boxgates`, `words` and `fat` (programs 4, 5, 2 and 3) give what their Lean text says.
What follows from it for the disks: `never` and `limits_hold` (Onward.lean). -/
namespace Sys
open Sandbox (Space Rights)
abbrev Mem := Nat → UInt8
/-- the memory of `sys` and of the processes (from W on in base.lean), and from `BOS` on (behind it) the segments, the task state and the gates in BOSS, bytes 0x8000 to 0x9FFF there (the marks "busy" and "accessed" that the processor needs in them are made on the way into ring 3 and taken out on the way back, around.S); the disks: disk, block, its bytes (whole disks: a partition, which the firmware offers as one more disk, is none here, and `sys` asks nothing of it: `dev` in sys.lean); the input of the next round -/
structure State where
  mem : Mem
  disk : Nat → Nat → List UInt8
  next : List UInt8
def slice (m : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => m (a + i)
def CEL : Nat := 0x1200000
def BLK : Nat := 0x1320000
def BOS : Nat := 0x20000000
def PRC (j : Nat) : Nat := 0x1330000 + 2048 * j
def TAB (j : Nat) : Nat := 0x1340000 + 16384 * j
def MEM (j : Nat) : Nat := 0x2000000 + 0x4000000 * j
/-- the memory is as before outside of the `n` bytes from `a` on -/
def Only (s t : State) (a n : Nat) : Prop := ∀ (i : Nat), (i < a ∨ a + n ≤ i) → t.mem i = s.mem i
/-- a number of 8 bytes -/
def n8 (m : Mem) (a : Nat) : Nat := (m a).toNat + 256 * (m (a + 1)).toNat + 65536 * (m (a + 2)).toNat + 16777216 * (m (a + 3)).toNat + 4294967296 * ((m (a + 4)).toNat + 256 * (m (a + 5)).toNat + 65536 * (m (a + 6)).toNat + 16777216 * (m (a + 7)).toNat)
/-- process j as nano's `boxtables` wants it: `R` is the real address of the memory of `sys`, `B` that of BOSS -/
def pl (R B j : Nat) : Box.Places := ⟨R + TAB j, B, R + MEM j, R + MEM j + 0x200000, R + MEM j + 0x400000, R + MEM j + 0x1400000, 22⟩
/-- its page tables -/
@[irreducible] def tb (R B j : Nat) : List UInt8 := Box.m (pl R B j).write
theorem tb_eq (R B j : Nat) : tb R B j = Box.m (pl R B j).write := by unfold tb; rfl
/-- the real address of the memory of `sys`, from cell 8 -/
def real (m : Mem) : Nat := n8 m (CEL + 64)
/-- where the parts of BOSS lie, if it begins at `B` -/
def ways (B : Nat) : Gat.Ways := ⟨B + 0x8000, B + 0x9000, B + 0x8100, B + 0x21000, B + 0x4000⟩
/-- what `boxgates` has written lies there -/
def EG (B : Nat) (m : Mem) : Prop := Gat.Loaded (ways B) (fun a => m (BOS + (a - B)))
def Gated (m : Mem) : Prop := (n8 m (CEL + 56) + 0x200000 < 18446744073709551616) ∧ (EG (n8 m (CEL + 56)) m)
/-- `boxtables` said yes to the places of process j, and its page tables lie where they must, for the memory that the cells 7 and 8 name; and the gates are there -/
def Right (m : Mem) (j : Nat) : Prop := (real m + 0x12000000 < 18446744073709551616) ∧ ((tb (real m) (n8 m (CEL + 56)) j).length = 16384) ∧ (∀ (k : Nat), k < 16384 → m (TAB j + k) = (tb (real m) (n8 m (CEL + 56)) j).getD k 0) ∧ (Gated m)
/-- what record a b c of kind k may do; kinds that are not here stop the machine. 11 writes 8 bytes at a time, so for another length nothing is said. 4 and 15 on a disk in the old IDE mode: the firmware's driver may report no error for a read that failed (SANDBOX.md), and then the bytes are not those of the disk: such disks are left out here -/
def Obey (k a b c : Nat) (s t : State) : Prop :=
  (k = 1 ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t b c ∧ (∀ (i : Nat), i < c → t.mem (b + i) = s.mem (a + i))) ∨
  (k = 2 ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t a 8 ∧ (∀ (i : Nat), i < 8 → t.mem (a + i) = ((b + 4294967296 * c) / 256 ^ i).toUInt8)) ∨
  (k = 3 ∧ a = 0 ∧ t.disk = s.disk ∧ t.mem = s.mem ∧ t.next = slice s.mem 0 b) ∨
  (k = 3 ∧ a ≠ 0 ∧ t.disk = s.disk ∧ t.next = s.next ∧ (∃ (out : List UInt8), (out.length ≤ 16777216) ∧ (a = 4 → out = Box.m (slice s.mem 0 b)) ∧ (a = 5 → out = Gat.m (slice s.mem 0 b)) ∧ (a = 2 → out = Words.m (slice s.mem 0 b)) ∧ (a = 3 → out = Fat.m (slice s.mem 0 b)) ∧ (∀ (i : Nat), i < out.length → t.mem (0x200000 + i) = out.getD i 0) ∧ (∀ (i : Nat), i < 8 → t.mem (CEL + 8 + i) = (out.length / 256 ^ i).toUInt8) ∧ (∀ (i : Nat), out.length ≤ i → i < 0x1000000 → t.mem (0x200000 + i) = s.mem (0x200000 + i))) ∧ (∀ (i : Nat), (i < 0x200000 ∨ 0x1200000 ≤ i) → (i < CEL + 8 ∨ CEL + 16 ≤ i) → t.mem i = s.mem i)) ∨
  (k = 4 ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t BLK 512 ∧ (∀ (i : Nat), i < 512 → t.mem (BLK + i) = (s.disk a (b + 4294967296 * c)).getD i 0)) ∨
  ((k = 5 ∨ k = 12) ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t (CEL + 16) 8) ∨
  (k = 6 ∧ Only s t (CEL + 24) 8 ∧ t.next = s.next ∧ (∀ (d e : Nat), (d ≠ a ∨ e ≠ b + 4294967296 * c) → t.disk d e = s.disk d e)) ∨
  ((k = 8 ∨ k = 10 ∨ k = 16) ∧ t = s) ∨
  (k = 13 ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t (BOS + b) c ∧ (∀ (i : Nat), i < c → t.mem (BOS + b + i) = s.mem (a + i))) ∨
  (k = 14 ∧ t.disk = s.disk ∧ t.next = s.next ∧ Only s t (CEL + 24) 8) ∨
  (k = 15 ∧ t.disk = s.disk ∧ t.next = s.next ∧ (∀ (i : Nat), (i < BLK ∨ BLK + 512 ≤ i) → (i < CEL + 24 ∨ CEL + 32 ≤ i) → t.mem i = s.mem i) ∧
    (((n8 t.mem (CEL + 24) = 0) ∧ (∀ (i : Nat), i < 512 → t.mem (BLK + i) = (s.disk a (b + 4294967296 * c)).getD i 0)) ∨ ((n8 t.mem (CEL + 24) = 2 ^ 64 - 5) ∧ (∀ (i : Nat), i < 512 → t.mem (BLK + i) = 0)))) ∨
  (k = 9 ∧ t.disk = s.disk ∧ t.next = s.next ∧ (∀ (j : Nat), j < 4 → b = TAB j → Right s.mem j → ∀ (i : Nat), (i < a ∨ a + 1024 ≤ i) → (i < MEM j ∨ MEM j + 0x4000000 ≤ i) → t.mem i = s.mem i)) ∨
  (k = 11 ∧ t.disk = s.disk ∧ t.next = s.next ∧ (c % 8 = 0 → (Only s t a c) ∧ (∀ (i : Nat), i < c → t.mem (a + i) = 0)))
/-- the records of an output, one after the other -/
inductive Exec : List UInt8 → State → State → Prop where
  | nil (s) : Exec [] s s
  | snoc {o c s t u} : Exec o s t → c.length = 16 → Obey (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → Exec (o ++ c) s u
/-- one round of `sys` -/
def Round (s t : State) : Prop := Exec (m s.next) s t
/-! ## What we want of a memory -/
def sp : Nat → Mem → Nat → List Space
  | 0, _, _ => []
  | k + 1, m, a => ⟨n8 m a, n8 m (a + 8)⟩ :: sp k m (a + 16)
/-- the table of rights at `a` -/
def table (m : Mem) (a : Nat) : Rights := ⟨sp (n8 m a) m (a + 16), sp (n8 m (a + 8)) m (a + 144), false, false, false⟩
/-- a table has the spaces only; the other rights stand elsewhere (`rightsOf`) -/
def flat (k : Rights) : Rights := ⟨k.read, k.write, false, false, false⟩
/-- the other rights as one number: 1 for `keys:`, 2 for `share:`. `screen:` is not there yet -/
def wordOf (k : Rights) : Nat := (if k.keys = true then 1 else 0) + (if k.share = true then 2 else 0)
def Few (m : Mem) (a : Nat) : Prop := (n8 m a ≤ 8) ∧ (n8 m (a + 8) ≤ 8)
def LIM : Nat := 0x1338110
def NEW : Nat := 0x1338000
def ROW (j : Nat) : Nat := PRC j + 1024
/-- where the word of the other rights of process `j` lies: behind its table of 272 bytes, in front of what it asks for in a START -/
def WORD (j : Nat) : Nat := PRC j + 1296
/-- rights in memory: the spaces in the table at `a`, the others in the word at `w`: 1 for `keys:`, 2 for `share:`. There is no number for `screen:` yet, so nobody has it -/
def rightsIn (m : Mem) (a w : Nat) : Rights := ⟨(table m a).read, (table m a).write, decide (n8 m w % 2 = 1), false, decide (n8 m w / 2 % 2 = 1)⟩
/-- **the rights of process `j`**: its table, at PRC j + 1024, and its word, right behind it at PRC j + 1296. What it asks for in a START is noted from PRC j + 1304 on and touches neither -/
def rightsOf (m : Mem) (j : Nat) : Rights := rightsIn m (ROW j) (WORD j)
/-- the page tables, the cells 7, 8, 23, 26 and 27, what the base says about the disks, and what lies in BOSS -/
def Extra (i : Nat) : Prop := (0x1340000 ≤ i ∧ i < 0x1350000) ∨ (0x1200030 ≤ i ∧ i < 0x1200048) ∨ (0x12000B8 ≤ i ∧ i < 0x12000C0) ∨ (0x12000D0 ≤ i ∧ i < 0x12000E0) ∨ (0x1300000 ≤ i ∧ i < 0x1308000) ∨ (0x20008000 ≤ i ∧ i < 0x2000A000)
/-- and the limits, byte by byte: once they are in force, they stay, too -/
def Lasting (i : Nat) : Prop := (Extra i) ∨ (LIM ≤ i ∧ i < LIM + 272)
/-- `E`: what is known about these; `L`: the limits; `D`: the disks at the start; `d`: our disk -/
structure Inv (E : Mem → Prop) (L : Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s : State) : Prop where
  limit : (table s.mem LIM = L) ∧ (Few s.mem LIM)
  rows : ∀ (j : Nat), j < 4 → (Few s.mem (ROW j)) ∧ ((table s.mem (ROW j)).within L)
  who : n8 s.mem (CEL + 112) ≤ 3
  long : n8 s.mem (CEL + 8) ≤ 16777216
  ours : n8 s.mem (CEL + 72) = d
  more : E s.mem
  last : ∀ (m m' : Mem), (∀ (i : Nat), Lasting i → m' i = m i) → E m → E m'
  disk : ∀ (e b : Nat), (e ≠ d % 4294967296 ∨ ¬ Sandbox.may L.write b) → s.disk e b = D e b
def look (x : List UInt8) : Mem := fun i => x.getD i 0
/-- what the input shows behind the cells, by phase `f` and process `i`: from where, how much -/
def shows (f i : Nat) : Nat × Nat := if f = 8 ∨ f = 12 then (PRC i + 832, 472) else if f = 10 then (PRC i + 832, 784) else if f = 17 then (NEW, 544) else if f = 18 then (BLK, 560) else if f = 14 then (BLK, 512) else (0, 0)
def starting (f : Nat) : Prop := f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 13 ∨ f = 14 ∨ f = 15 ∨ f = 16 ∨ f = 18
/-- `Z` holds as long as the start goes on -/
structure Good (E : Mem → Prop) (Z : Prop) (L : Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s : State) : Prop where
  inv : Inv E L D d s
  cells : ∀ (i : Nat), i < 512 → look s.next i = s.mem (CEL + i)
  shown : ∀ (i : Nat), i < (shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112))).2 → look s.next (512 + i) = s.mem ((shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112))).1 + i)
  early : starting (n8 s.mem (CEL + 32)) → Z
/-! ## Numbers in the memory -/
theorem n8_congr {m m' : Mem} {a a' : Nat} (h : ∀ i, i < 8 → m (a + i) = m' (a' + i)) : n8 m a = n8 m' a' := by
  unfold n8; have h0 := h 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0; rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
theorem sp_congr (k : Nat) : ∀ {m m' : Mem} {a a' : Nat}, (∀ i, i < 16 * k → m (a + i) = m' (a' + i)) → sp k m a = sp k m' a' := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro m m' a a' h; unfold sp
    rw [n8_congr (a := a) (a' := a') fun i hi => h i (by omega), n8_congr (a := a + 8) (a' := a' + 8) fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (8 + i) (by omega),
      ih (a := a + 16) (a' := a' + 16) fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (16 + i) (by omega)]
theorem table_congr {m m' : Mem} {a a' : Nat} (h : ∀ i, i < 272 → m (a + i) = m' (a' + i)) (f : Few m a) : (table m a = table m' a') ∧ (Few m' a') := by
  have e0 : n8 m a = n8 m' a' := n8_congr fun i hi => h i (by omega)
  have e8 : n8 m (a + 8) = n8 m' (a' + 8) := n8_congr fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (8 + i) (by omega)
  obtain ⟨f1, f2⟩ := f; refine ⟨?_, by unfold Few; rw [← e0, ← e8]; exact ⟨f1, f2⟩⟩
  unfold table; rw [← e0, ← e8, sp_congr _ (a := a + 16) (a' := a' + 16) fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (16 + i) (by omega), sp_congr _ (a := a + 144) (a' := a' + 144) fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (144 + i) (by omega)]
theorem l8_look (x : List UInt8) (p : UInt64) (h : p.toNat + 8 < 18446744073709551616) : (l8 x p).toNat = n8 (look x) p.toNat := by
  have q : ∀ (k : UInt64), k.toNat < 8 → (p + k).toNat = p.toNat + k.toNat := by intro k hk; rw [UInt64.toNat_add]; omega
  have b : ∀ i, (x.getD i 0).toNat < 256 := fun i => UInt8.toNat_lt _
  have e : p + 4 + 1 = p + 5 ∧ p + 4 + 2 = p + 6 ∧ p + 4 + 3 = p + 7 := ⟨by rw [UInt64.add_assoc]; rfl, by rw [UInt64.add_assoc]; rfl, by rw [UInt64.add_assoc]; rfl⟩
  unfold l8 l4 rd; rw [e.1, e.2.1, e.2.2, q 1 (by decide), q 2 (by decide), q 3 (by decide), q 4 (by decide), q 5 (by decide), q 6 (by decide), q 7 (by decide)]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; unfold n8 look
  have b0 := b p.toNat; have b1 := b (p.toNat + 1); have b2 := b (p.toNat + 2); have b3 := b (p.toNat + 3); have b4 := b (p.toNat + 4); have b5 := b (p.toNat + 5); have b6 := b (p.toNat + 6); have b7 := b (p.toNat + 7); omega
theorem spaces_look (k : Nat) : ∀ (x : List UInt8) (p : UInt64), p.toNat + 16 * k < 18446744073709551000 → spaces k x p = sp k (look x) p.toNat := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro x p h; unfold spaces sp
    have e8 : (p + 8).toNat = p.toNat + 8 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have e16 : (p + 16).toNat = p.toNat + 16 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [l8_look x p (by omega), l8_look x (p + 8) (by omega), ih x (p + 16) (by omega), e8, e16]
theorem byte (v i : Nat) (h : i < 8) : (((v % 4294967296 + 4294967296 * (v / 4294967296 % 4294967296)) / 256 ^ i).toUInt8) = (v % 18446744073709551616 / 256 ^ i).toUInt8 := by
  congr 2; omega
theorem n8_poke {m : Mem} {a v : Nat} (h : ∀ i, i < 8 → m (a + i) = (v / 256 ^ i).toUInt8) (hv : v < 18446744073709551616) : n8 m a = v := by
  unfold n8; have h0 := h 0 (by omega); rw [Nat.add_zero] at h0; rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow, Nat.div_one]; omega
theorem n8_eq {m m' : Mem} {a a' : Nat} (h : n8 m a = n8 m' a') (i : Nat) (hi : i < 8) : m (a + i) = m' (a' + i) := by
  have b : ∀ (m : Mem) (i : Nat), (m i).toNat < 256 := fun m i => (m i).toNat_lt
  have b0 := b m a; have b1 := b m (a + 1); have b2 := b m (a + 2); have b3 := b m (a + 3); have b4 := b m (a + 4); have b5 := b m (a + 5); have b6 := b m (a + 6); have b7 := b m (a + 7)
  have c0 := b m' a'; have c1 := b m' (a' + 1); have c2 := b m' (a' + 2); have c3 := b m' (a' + 3); have c4 := b m' (a' + 4); have c5 := b m' (a' + 5); have c6 := b m' (a' + 6); have c7 := b m' (a' + 7)
  unfold n8 at h; apply UInt8.toNat_inj.1
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | rw [Nat.add_zero, Nat.add_zero] | skip) <;> omega
theorem n8_lt (m : Mem) (a : Nat) : n8 m a < 18446744073709551616 := by
  have b : ∀ i, (m i).toNat < 256 := fun i => UInt8.toNat_lt _
  unfold n8; have b0 := b a; have b1 := b (a + 1); have b2 := b (a + 2); have b3 := b (a + 3); have b4 := b (a + 4); have b5 := b (a + 5); have b6 := b (a + 6); have b7 := b (a + 7); omega
/-! ## Records -/
theorem field_enc (k a b c : UInt64) : (field (enc (k, a, b, c)) 0 3 = k.toNat % 4294967296) ∧ (field (enc (k, a, b, c)) 0 0 = a.toNat % 4294967296) ∧ (field (enc (k, a, b, c)) 0 1 = b.toNat % 4294967296) ∧ (field (enc (k, a, b, c)) 0 2 = c.toNat % 4294967296) := by
  have h := field_at [(k, a, b, c)] 0 (by simp); simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_cons_zero] at h; exact ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩
/-- after the records `o` the state is as `Q` says -/
def After (o : List UInt8) (s : State) (Q : State → Prop) : Prop := ∀ (t : State), Exec o s t → Q t
theorem exec_snoc {o : List UInt8} {r : Rec} {s u : State} (h : Exec (o ++ enc r) s u) : ∃ t, (Exec o s t) ∧ (Obey (field (enc r) 0 3) (field (enc r) 0 0) (field (enc r) 0 1) (field (enc r) 0 2) t u) := by
  generalize e : o ++ enc r = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h3 => obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2; exact ⟨_, h1, h3⟩
theorem after_rcd {x o : List UInt8} {k a b c : UInt64} {s : State} {Q R : State → Prop} (h : After o s Q) (g : ∀ t u, Q t → Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) t u → R u) : After (rcd x k a b c o) s R := by
  intro u hu; rw [rcd_eq] at hu; obtain ⟨t, h1, h2⟩ := exec_snoc hu; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1, e2, e3, e4] at h2; exact g t u (h t h1) h2
theorem after_nil {s : State} {Q : State → Prop} (h : Q s) : After [] s Q := by
  intro t ht; generalize e : ([] : List UInt8) = w at ht; cases ht with
  | nil => exact h
  | snoc _ h2 _ => have := congrArg List.length e; rw [List.length_append, h2] at this; simp at this
end Sys
