-- SPDX-License-Identifier: GPL-2.0-only
import Met86
/-! # A start as in `Loaded`
`kraken_never` speaks of a machine that is `Loaded`. If there were none, it would say nothing. Here is one: a small firmware (`small`) with one whole disk and a partition on it, and a state of Kraken at the first instruction of the base, with its bytes, tables and memory (`loaded_met`). The firmware is one that `gate_met` and `gate_writes` speak of (`small_fair`, `small_named`). From this start there are runs of every length, up to a stop (`it_runs`). Not shown: that one of them comes to the prompt.
What stays open, as for the trusted screen (code/Meets.lean): that nano's compiler, as a function in Lean, gives six programs of at most 1 MiB for these texts, and that they mean what our functions say (`made`, `sem`). -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins START places)
/-! ## The firmware -/
/-- its memory, 8 bytes at each of these addresses, zeros elsewhere: its tables as UEFI wants them; 0x31000 and so on are its functions -/
def cells : List (UInt64 × UInt64) := [
  (0x10000 + 40, 0x41000), (0x10000 + 96, 0x32000), (0x10000 + 152, 0x33000), (0x10000 + 184, 0x42000), (0x10000 + 248, 0x43000), (0x10000 + 256, 0x34000), (0x10000 + 312, 0x35000), (0x10000 + 360, 0x44000),
  (0x20000 + 48, 0x21000), (0x20000 + 64, 0x22000), (0x21000 + 8, 0x37000), (0x21000 + 16, 0x21100), (0x22000 + 8, 0x38000), (0x22000 + 40, 0x45000), (0x22000 + 48, 0x46000), (0x23000, 0x23100), (0x23000 + 8, 0x23200),
  (0x27000 + 8, 0x28000), (0x27000 + 24, 0x39000), (0x27000 + 32, 0x3A000), (0x28000, 1099511627777), (0x28000 + 8, 2199023255552), (0x28000 + 24, 131071),
  (0x27100 + 8, 0x28100), (0x27100 + 24, 0x39000), (0x27100 + 32, 0x3A000), (0x28100, 282574488338433), (0x28100 + 8, 2199023255552), (0x28100 + 24, 4095)]
/-- disk 0 is a whole one, disk 1 a partition. A process that runs does nothing -/
@[reducible] def small : Boots where
  add := 0x100000000
  gate := 0x30000
  boot := 0x10000
  system := 0x20000
  copy := 0x31000
  list := 0x23000
  room := 0x10000000
  byte := fun p => (((cells.lookup (p &&& 0xFFFFFFFFFFFFFFF8)).getD 0) >>> ((p &&& 7) <<< 3)).toUInt8
  devs := 2
  block := fun i => if i = 0 then 0x27000 else 0x27100
  end' := by decide +kernel
  below := by decide
  ring := fun _ _ m m9 => m9 = m
theorem small_whole : (Boots.firm (B := small)).whole 0 := by show _ = _; decide +kernel
theorem small_part : ¬ (Boots.firm (B := small)).whole 1 := by show ¬ (_ = _); decide +kernel
theorem small_block (P : Nat → UInt64 → Prop) (h0 : P 0 0x27000) (h1 : ∀ (i : Nat), i ≠ 0 → P i 0x27100) (i : Nat) : P i (small.block i) := by
  by_cases e : i = 0
  · subst e; exact h0
  · show P i (if i = 0 then 0x27000 else 0x27100); rw [if_neg e]; exact h1 i e
theorem small_fair : Fair small := by
  refine ⟨fun i => ?_, fun i => ?_, by decide +kernel, by decide +kernel, fun a b ha hb e => ?_⟩
  · exact small_block (fun _ b => (0x31000 : UInt64) ≠ small.w8 (b + 24)) (by decide +kernel) (fun _ _ => by decide +kernel) i
  · exact small_block (fun _ b => (0x31000 : UInt64) ≠ small.w8 (b + 32)) (by decide +kernel) (fun _ _ => by decide +kernel) i
  · have bo : small.boss = 0x10000000 := by decide +kernel
    rw [bo] at e; have e := congrArg UInt64.toNat e; rw [show LIMIT = 2684354560 from rfl] at ha
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at e
    simp only [show (small.add).toNat = 4294967296 from rfl, UInt64.reduceToNat] at e; omega
theorem small_named : Named small 0 := by
  refine ⟨fun j => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact small_block (fun _ b => small.w8 (small.block 0 + 32) ≠ small.w8 (b + 24)) (by decide +kernel) (fun _ _ => by decide +kernel) j
theorem small_boxed : Boxed (Boots.firm (B := small)) := by
  intro j n _ m m9 h d x; have h : m9 = m := h; subst h
  show Sys.Obey _ _ _ _ _ _; unfold Sys.Obey; repeat (first | exact .inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩ | apply Or.inr)
/-! ## The bytes -/
def bytesOf (l : List (Nat × Ins)) : List UInt8 := l.flatMap fun x => x.2.bytes lab x.1
/-- each instruction lies at its place -/
theorem lies : ∀ (l : List Ins) (p : Nat), ∀ x ∈ places p l, (p ≤ x.1) ∧ (∀ (i : Nat) (h : i < (x.2.bytes lab x.1).length), (bytesOf (places p l))[x.1 - p + i]? = some (x.2.bytes lab x.1)[i]) := by
  intro l; induction l with
  | nil => intro p x h; cases h
  | cons j l ih =>
    intro p x h; have e : bytesOf (places p (j :: l)) = j.bytes lab p ++ bytesOf (places (p + (j.bytes (fun _ => 0) p).length) l) := rfl
    have n : (j.bytes (fun _ => 0) p).length = (j.bytes lab p).length := len_same (F := Boots.firm (B := small)) _ _ _ _
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨Nat.le_refl _, fun i hi => ?_⟩; dsimp only at hi ⊢
      rw [e, Nat.sub_self, Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    · obtain ⟨a, b⟩ := ih _ x h; rw [n] at a
      refine ⟨by omega, fun i hi => ?_⟩
      rw [e, List.getElem?_append_right (by omega), ← b i hi, n]; congr 1; omega
theorem small_code : (bytesOf all).length ≤ 0x4000 := by decide +kernel
theorem n_START : START = 2147483648 := rfl
theorem n_TABLE : Code.TABLE = 2147500032 := rfl
theorem n_BLOCKS : Code.BLOCKS = 2147500288 := rfl
theorem n_PROGRAMS : Code.PROGRAMS = 2147549184 := rfl
theorem n_REC : Code.REC = 2155872256 := rfl
theorem n_LIMIT : LIMIT = 2684354560 := rfl
theorem n_WORK : WORK = 2164260864 := rfl
theorem n_TOP : Code.TOP = 2382364672 := rfl
macro "ns" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [n_START, n_TABLE, n_BLOCKS, n_PROGRAMS, n_REC, n_LIMIT, n_WORK, n_TOP] $[$l]?)
section
variable (comp : Nat → CompiledA)
/-- the program `k` lies `k` MiB behind the first one. (sandbox/base.lean packs them closer; the table says where they are) -/
def spot (k : Nat) : Nat := Code.PROGRAMS + 0x100000 * k
@[reducible] noncomputable def six : Progs := let q := Classical.choice progs_there; ⟨fun k => UInt64.ofNat (spot k), q.sem, q.sys, q.tables, q.gates, q.words, q.fat⟩
def codeOf (x : UInt64) : Option UInt8 :=
  if x.toNat < START then none else if x.toNat < Code.PROGRAMS then (bytesOf all)[x.toNat - START]? else
  if (x.toNat - Code.PROGRAMS) / 0x100000 < 6 then (comp ((x.toNat - Code.PROGRAMS) / 0x100000)).code[(x.toNat - Code.PROGRAMS) % 0x100000]? else none
theorem codeOf_low {x : UInt64} (h : x.toNat < START) : codeOf comp x = none := by unfold codeOf; rw [if_pos h]
/-- the tables of the image, and behind them anything, here 0xA5 -/
def tables0 : Mem := fun a => if Code.BLOCKS ≤ a ∧ a < Code.BLOCKS + 16 then BLOCK_GUID.getD (a - Code.BLOCKS) 0 else
  if Code.TABLE ≤ a ∧ a < Code.TABLE + 48 then (Base.word (UInt64.ofNat (spot ((a - Code.TABLE) / 8)))).getD ((a - Code.TABLE) % 8) 0 else 0xA5
def piece (m : Mem) (a n : Nat) : DataMem := ((List.range n).map fun i => m (a + i)).At (BitVec.ofNat 64 a)
theorem piece_get (m : Mem) (a n y : Nat) (h : a + n < 2 ^ 64) (hy : y < 2 ^ 64) : (piece m a n)[BitVec.ofNat 64 y]? = if a ≤ y ∧ y < a + n then some (m y) else none := by
  unfold piece; rw [get?_At _ _ _ (by simp; omega)]
  have e : (BitVec.ofNat 64 y - BitVec.ofNat 64 a).toNat = if a ≤ y then y - a else 2 ^ 64 + y - a := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [e, List.getElem?_map]; by_cases q : a ≤ y
  · rw [if_pos q]; by_cases q2 : y < a + n
    · rw [if_pos ⟨q, q2⟩, List.getElem?_range (by omega)]; simp only [Option.map_some]; rw [show a + (y - a) = y by omega]
    · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [if_neg q, if_neg (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
/-- the start: five numbers in their registers, and in the others whatever `s0` has -/
def startOf (s0 : X86KState) : X86KState := { s0 with
  code := codeOf comp
  core := { s0.core with pc := ⟨⟨(UInt64.ofNat START).toBitVec⟩⟩, data := { s0.core.data with regs := ((((s0.core.data.regs.set64 .r12 small.add.toBitVec).set64 .rsi small.boot.toBitVec).set64 .r14 small.gate.toBitVec).set64 .r13 small.system.toBitVec).set64 .rdi small.copy.toBitVec, dmem := (piece tables0 Code.TABLE 0xC000 ∪ piece tables0 Code.REC 0x1F800000) ∪ piece tables0 0x10000000 0x200000 } } }
local instance : Boots := small
noncomputable local instance : Progs := six
open Classical in
/-- where the memory of the base is: its tables, its window, and BOSS -/
theorem start_mem (s0 : X86KState) (y : Nat) (hy : y < 2 ^ 64) : (startOf comp s0).core.data.dmem[BitVec.ofNat 64 y]? = if Own (F := Boots.firm (B := small)) y then some (tables0 y) else none := by
  show (piece _ _ _ ∪ piece _ _ _ ∪ piece _ _ _)[BitVec.ofNat 64 y]? = _
  rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union, piece_get _ _ _ _ (by decide) hy, piece_get _ _ _ _ (by decide) hy, piece_get _ _ _ _ (by decide) hy]
  have bo : (Boots.firm (B := small)).boss.toNat = 0x10000000 := by decide +kernel
  have ow : Own (F := Boots.firm (B := small)) y ↔ (0x10000000 ≤ y ∧ y < 0x10000000 + 0x200000) ∨ (Code.REC ≤ y ∧ y < Code.REC + 0x1F800000) ∨ (Code.TABLE ≤ y ∧ y < Code.TABLE + 0xC000) := by
    unfold Own; rw [bo]; unfold canRead; ns; omega
  by_cases q3 : 0x10000000 ≤ y ∧ y < 0x10000000 + 0x200000
  · rw [if_pos q3, if_pos (ow.2 (.inl q3))]; rfl
  · rw [if_neg q3]; by_cases q2 : Code.REC ≤ y ∧ y < Code.REC + 0x1F800000
    · rw [if_pos q2, if_pos (ow.2 (.inr (.inl q2)))]; rfl
    · rw [if_neg q2]; by_cases q1 : Code.TABLE ≤ y ∧ y < Code.TABLE + 0xC000
      · rw [if_pos q1, if_pos (ow.2 (.inr (.inr q1)))]; rfl
      · rw [if_neg q1, if_neg fun o => (ow.1 o).elim q3 fun o => o.elim q2 q1]; rfl
/-- in the tables the model reads what lies there -/
theorem start_table (s0 : X86KState) (y : Nat) (lo : Code.TABLE ≤ y) (hi : y < Code.PROGRAMS) : memOf (F := Boots.firm (B := small)) (startOf comp s0) y = tables0 y := by
  have m : Mine y := by unfold Mine; ns at lo hi ⊢; omega
  have h : y < 2 ^ 64 := by ns at hi; omega
  unfold memOf; rw [if_pos m, start_mem comp s0 y h, if_pos (.inl (.inl ⟨lo, by omega⟩))]; rfl
theorem table_there (s0 : X86KState) (k : Nat) (hk : k < 6) : Asm.ld8 (memOf (F := Boots.firm (B := small)) (startOf comp s0)) (Code.TABLE + 8 * k) = UInt64.ofNat (spot k) := by
  have e : ∀ (a : Nat), Code.TABLE + 8 * k ≤ a → a < Code.TABLE + 8 * k + 8 → memOf (F := Boots.firm (B := small)) (startOf comp s0) a = Base.write (fun _ => 0) (Code.TABLE + 8 * k) (Base.word (UInt64.ofNat (spot k))) a := fun a h1 h2 => by
    have h1' := h1; have h2' := h2; ns at h1' h2'
    rw [start_table comp s0 a (by omega) (by ns; omega)]; unfold tables0 Base.write
    rw [if_neg (by ns; omega), if_pos (by ns; omega), if_pos (by rw [Base.word_len]; exact ⟨h1, h2⟩)]
    rw [show (a - Code.TABLE) / 8 = k by omega, show (a - Code.TABLE) % 8 = a - (Code.TABLE + 8 * k) by omega]
  rw [ld_congr e]; exact ld_same _ _ _
/-- **a machine that is `Loaded`**, whatever its other registers hold -/
theorem loaded_met {src : Nat → List UInt8} (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) :
    Loaded (P := six) (B := small) src comp (startOf comp s0) := by
  have at' : ∀ (k : Nat), k < 6 → ∀ (i : Nat), i < 0x100000 → (UInt64.ofNat (spot k) + i.toUInt64).toNat = spot k + i := fun k hk i hi => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [Nat.toUInt64, UInt64.toNat_ofNat', spot]; ns; omega
  have sp : ∀ (k : Nat), k < 6 → (UInt64.ofNat (spot k)).toNat = spot k := fun k hk => by rw [UInt64.toNat_ofNat']; unfold spot; ns; omega
  have bo : (Boots.boss (B := small)) = 0x10000000 := by decide +kernel
  refine ⟨⟨fun x hx i hi => ?_, fun a ha => ?_⟩, rfl, ⟨made, sem, fun k hk => ?_, fun k hk => ?_, fun k hk i hi => ?_⟩, ⟨codeOf_low comp (show (0x30000 : UInt64).toNat < START by decide), ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => table_there comp s0 k hk, small_boxed⟩
  · obtain ⟨a, b⟩ := lies prog START x hx; have w := b i hi
    have lt := (List.getElem?_eq_some_iff.1 w).1; have sc : (bytesOf (places START prog)).length ≤ 0x4000 := small_code
    generalize hb : bytesOf (places START prog) = bytes at w lt sc; rw [n_START] at a w lt
    have en : (UInt64.ofNat x.1 + i.toUInt64).toNat = x.1 + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
    show codeOf comp _ = _; unfold codeOf; rw [en, if_neg (by rw [n_START]; omega), if_pos (by rw [n_PROGRAMS]; omega), ← w, show bytesOf all = bytes from hb, n_START, show x.1 + i - 2147483648 = x.1 - 2147483648 + i by omega]
  · rw [start_mem comp s0 a ha]; split <;> simp [*]
  · show Code.PROGRAMS ≤ (UInt64.ofNat (spot k)).toNat ∧ (UInt64.ofNat (spot k)).toNat % 4 = 0
    rw [sp k hk]; unfold spot; ns; omega
  · show (UInt64.ofNat (spot k)).toNat + _ ≤ _; rw [sp k hk]; have := fit k hk; unfold spot; ns; omega
  · have f := fit k hk; show codeOf comp (UInt64.ofNat (spot k) + i.toUInt64) = _; unfold codeOf; rw [at' k hk i (by omega)]
    have d : (spot k + i - Code.PROGRAMS) / 0x100000 = k := by unfold spot; omega
    have m : (spot k + i - Code.PROGRAMS) % 0x100000 = i := by unfold spot; omega
    rw [if_neg (by unfold spot; ns; omega), if_neg (by unfold spot; omega), if_pos (by rw [d]; exact hk), d, m]; exact List.getElem?_eq_getElem hi
  · show codeOf comp small.boss = none; rw [show small.boss = 0x10000000 from bo]; exact codeOf_low comp (by decide)
  · show codeOf comp (small.boss + 16) = none; rw [show small.boss = 0x10000000 from bo]; exact codeOf_low comp (by decide)
  · show (0x30000 : UInt64) ≠ small.boss; rw [show small.boss = 0x10000000 from bo]; decide
  · show (0x30000 : UInt64) ≠ small.boss + 16; rw [show small.boss = 0x10000000 from bo]; decide
  · refine List.ext_getElem (by rw [Base.slice_len]; rfl) fun i h1 h2 => ?_
    rw [Base.slice_len] at h1
    have w : (Base.slice (memOf (F := Boots.firm (B := small)) (startOf comp s0)) Code.BLOCKS 16).getD i 0 = memOf (F := Boots.firm (B := small)) (startOf comp s0) (Code.BLOCKS + i) := by unfold Base.slice; simp [List.getD_eq_getElem?_getD, h1]
    rw [start_table comp s0 _ (by ns; omega) (by ns; omega)] at w
    unfold tables0 at w; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (by rw [Base.slice_len]; exact h1)] at w
    exact w
/-- **so `kraken_never` speaks of something**: its promise holds for each run from this start, for all disks -/
theorem small_never {src : Nat → List UInt8} (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000)
    (d : Disks) (n : Nat) (p : Nat → Real) (e0 : p 0 = ⟨startOf comp s0, d⟩) (hp : Path n p) : Until n p (fun r => (Alive (S := allowed d) True r) ∧ (Kept d r.disks)) (fun r => (Stopped r) ∧ (Kept d r.disks)) := kraken_never (loaded_met comp s0 made sem fit) d n p e0 hp
/-- a step keeps the base's bytes, and the memory that is there -/
theorem next_room {r r' : Real} (e : Next r r') (R : Room r.cpu) : Room r'.cpu := by
  cases e with
  | @instr s s' _ e =>
    obtain ⟨_, _, _, c, _, d⟩ := (Part.Of.step (rest := fun _ => none) (S := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ => by simp⟩ e)
    exact ⟨fun x hx i hi => by rw [c]; exact R.base x hx i hi, fun y hy => by rw [d]; exact R.own y hy⟩
  | gate _ G => exact G.comes.room R
  | enter _ E => exact E.comes.room R
  | begun _ E => exact E.comes.room R
/-- the same run up to `n`, and then `r` -/
def longer (n : Nat) (p : Nat → Real) (r : Real) (k : Nat) : Real := if k ≤ n then p k else r
theorem Path.longer {n : Nat} {p : Nat → Real} {r : Real} (h : Path n p) (e : Next (p n) r) : Path (n + 1) (longer n p r) := fun k hk => by
  unfold Bytes.longer; rw [if_pos (by omega)]; by_cases q : k < n
  · rw [if_pos (by omega)]; exact h k q
  · obtain rfl : k = n := by omega
    rw [if_neg (by omega)]; exact e
/-- **and it runs**: for each number `n` there is a run of `n` steps from this start, or a shorter one that ends where the machine has stopped (`Stopped`) -/
theorem it_runs {src : Nat → List UInt8} (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000)
    (d : Disks) (n : Nat) : ∃ (m : Nat) (p : Nat → Real), (m ≤ n) ∧ (p 0 = ⟨startOf comp s0, d⟩) ∧ (Path m p) ∧ ((m = n) ∨ (Stopped (p m))) := by
  suffices h : ∃ (m : Nat) (p : Nat → Real), (m ≤ n) ∧ (p 0 = ⟨startOf comp s0, d⟩) ∧ (Path m p) ∧ (Room (p m).cpu) ∧ (∀ (k : Nat), k < m → ¬ Stopped (p k)) ∧ ((m = n) ∨ (Stopped (p m))) by
    obtain ⟨m, p, a, b, c, _, _, e⟩ := h; exact ⟨m, p, a, b, c, e⟩
  induction n with
  | zero => exact ⟨0, fun _ => ⟨startOf comp s0, d⟩, Nat.le_refl _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), (loaded_met comp s0 made sem fit).room, fun _ h => absurd h (Nat.not_lt_zero _), .inl rfl⟩
  | succ n ih =>
    obtain ⟨m, p, le, p0, hp, R, nb, e⟩ := ih
    by_cases q : m = n ∧ ¬ Stopped (p m)
    · obtain ⟨rfl, no⟩ := q
      have al : Alive (S := allowed d) True (p m) := by
        rcases small_never comp s0 made sem fit d m p p0 hp with h | ⟨k, hk, st, before⟩
        · exact (h m (Nat.le_refl _)).1
        · by_cases x : k = m
          · subst x; exact absurd st.1 no
          · exact absurd st.1 (nb k (by omega))
      have step : ∃ r, Next (p m) r := by
        generalize p m = r at al R; obtain ⟨s, e⟩ := r
        rcases al with ⟨s', x⟩ | ⟨x, _⟩ | ⟨x, _⟩ | x
        · exact ⟨_, .instr x⟩
        · obtain ⟨r', G⟩ := gate_met small_fair R; exact ⟨r', .gate x G⟩
        · obtain ⟨s', _, E⟩ := ring_met R (fun _ _ _ => rfl); exact ⟨_, .enter x E⟩
        · obtain ⟨s', E, _⟩ := ring_met R (fun _ _ _ => rfl); exact ⟨_, .begun x E⟩
      obtain ⟨r, x⟩ := step
      have e1 : longer m p r (m + 1) = r := by unfold Bytes.longer; rw [if_neg (by omega)]
      refine ⟨m + 1, longer m p r, Nat.le_refl _, by unfold Bytes.longer; rw [if_pos (Nat.zero_le _)]; exact p0, hp.longer x, by rw [e1]; exact next_room x R, fun k hk => ?_, .inl rfl⟩
      unfold Bytes.longer; rw [if_pos (by omega)]
      by_cases y : k = m
      · rw [y]; exact no
      · exact nb k (by omega)
    · refine ⟨m, p, by omega, p0, hp, R, nb, .inr ?_⟩
      rcases e with e | e
      · exact Classical.byContradiction fun z => q ⟨e, z⟩
      · exact e
end
end Sand.Bytes
