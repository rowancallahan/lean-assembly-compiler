-- SPDX-License-Identifier: GPL-2.0-only
import Pieces
import Whole
/-! # The loop of the base: what it keeps, and how it reads a record -/
namespace Asm
open Code Base
/-- **a firmware with which the start gets through**: it is `able`; 1 to 4000 disks, or parts of one; at most 65536 lines, each of at most 65536 bytes -/
def Firm.Able (F : Firm) : Prop := F.able ∧ (0 < F.devs ∧ F.devs ≤ 4000) ∧ F.high ≤ 65536 ∧ 4 * F.step ≤ 65536
/-- places that the loop never writes -/
def Steady (i : Nat) : Prop := i < Code.W ∨ (V + 16 ≤ i ∧ i < V + 96) ∨ (V + 112 ≤ i ∧ i < V + 144) ∨ V + 4096 ≤ i
/-- what the start has put there -/
structure Home (F : Firm) (P : Progs) (m : Mem) : Prop where
  voice : Voice F m
  copy : ld8 m (V + 48) = F.copy
  keys : ld8 m (V + 56) = F.w8 (F.input + 8)
  event : ld8 m (V + 64) = F.w8 (F.input + 16)
  board : ld8 m (V + 72) = F.input
  screen : ld8 m (V + 112) = F.screen
  wide : ld8 m (V + 120) = UInt64.ofNat (4 * F.step)
  high : ld8 m (V + 128) = UInt64.ofNat F.high
  devs : ld8 m (V + 136) = UInt64.ofNat F.devs
  waits : ld8 m (V + 4192) = F.fn 96
  dev : ∀ i < F.devs, ld8 m (DEV + 32 * i) = F.block i ∧ (ld8 m (DEV + 32 * i + 8)).toNat = F.w4 (F.media i) ∧ ld8 m (DEV + 32 * i + 16) = F.reads i
  table : ∀ k < MANY, ld8 m (TABLE + 8 * k) = P.at' k
  few : F.devs ≤ 4000 ∧ F.step ≤ 16384 ∧ F.high ≤ 65536
theorem Home.move {F P m m'} (h : Home F P m) (e : ∀ i, Steady i → m' i = m i) : Home F P m' := by
  have g : ∀ a x, ld8 m a = x → a + 8 ≤ Code.W ∨ (V + 16 ≤ a ∧ a + 8 ≤ V + 96) ∨ (V + 112 ≤ a ∧ a + 8 ≤ V + 144) ∨ V + 4096 ≤ a → ld8 m' a = x := fun a x h q => by
    rw [← h]; exact ld_congr fun i i1 i2 => e i (by unfold Steady; clear h; omega)
  have d : ∀ i j, V + 4096 ≤ DEV + 32 * i + j := fun i j => by nums; omega
  exact ⟨⟨g _ _ h.voice.add (by decide), g _ _ h.voice.gate (by decide), g _ _ h.voice.say (by decide), g _ _ h.voice.me (by decide)⟩, g _ _ h.copy (by decide), g _ _ h.keys (by decide), g _ _ h.event (by decide), g _ _ h.board (by decide),
    g _ _ h.screen (by decide), g _ _ h.wide (by decide), g _ _ h.high (by decide), g _ _ h.devs (by decide), g _ _ h.waits (by decide),
    fun i hi => ⟨g _ _ (h.dev i hi).1 (.inr (.inr (.inr (d i 0)))), by rw [g _ _ rfl (.inr (.inr (.inr (d i 8))))]; exact (h.dev i hi).2.1, g _ _ (h.dev i hi).2.2 (.inr (.inr (.inr (d i 16))))⟩, fun k hk => g _ _ (h.table k hk) (.inl (by nums; omega)), h.few⟩
/-- the machine at the head of the loop does what the model does in state `s`, with the records `r` still to come -/
structure At (F : Firm) (P : Progs) (s : State) (r : List UInt8) (p : Nat) (c : Cpu) : Prop where
  home : Home F P c.mem
  mem : ∀ i < Base.size, c.mem (Code.W + i) = s.mem i
  ptr : ld8 c.mem V = UInt64.ofNat p
  stop : ld8 c.mem (V + 216) = UInt64.ofNat (p + r.length)
  lo : REC ≤ p
  hi : p + r.length ≤ REC + 2097152
  recs : slice c.mem p r.length = r
def readCode : List Ins := List.flatten [vars, [.ld 3 11 0, .lea 9 3 16, .ld 0 11 216, .cmp 0 9, .jcc below stop, .ld 8 3 0, .mov 1 8], Code.low 8, [.shr 1 32, .ld 2 3 8, .mov 9 2], Code.low 2, [.shr 9 32, .lea 3 3 16, .st 11 0 3]]
def pickCode : List Ins := [.cmpi 9 1, .jcc equal copy, .cmpi 9 2, .jcc equal poke, .cmpi 9 3, .jcc equal Code.run, .cmpi 9 4, .jcc equal load, .cmpi 9 5, .jcc equal key]
def drawCode : List Ins := ((behind loop).drop readCode.length).drop pickCode.length
theorem at_loop : behind loop = readCode ++ (pickCode ++ drawCode) := by decide +kernel
/-- the loop behind its first instruction: so that a turn is known to take time -/
def turnCode : List Ins := readCode.tail ++ (pickCode ++ drawCode)
theorem loop_first : behind loop = .num 11 V :: turnCode := by decide +kernel
theorem to_nat {a : UInt64} {n : Nat} (h : a = UInt64.ofNat n) (hn : n < 2 ^ 63) : a.toNat = n := by subst h; simp; omega
theorem add_nat {a : UInt64} {n : Nat} (h : a.toNat = n) (k : UInt64) (hn : n + k.toNat < 2 ^ 64) : (a + k).toNat = n + k.toNat := by rw [UInt64.toNat_add, h]; exact Nat.mod_eq_of_lt hn
theorem ofNat_nat (a : UInt64) (n : Nat) (h : a.toNat = n) : a = UInt64.ofNat n := by subst h; simp
theorem write_lo (m : Mem) (a : Nat) (l : List UInt8) (i : Nat) (h : i < a) : write m a l i = m i := write_off _ _ _ _ (by omega)
/-- the halves of 8 bytes of the memory -/
theorem ld_half (m : Mem) (a : Nat) (l : List UInt8) (h : slice m a 8 = l) : ((ld8 m a <<< 32) >>> 32).toNat = nat4 l 0 ∧ (ld8 m a >>> 32).toNat = nat4 l 4 := by
  subst h; have h1 := nat4_lt (slice m a 8) 0; have h2 := nat4_lt (slice m a 8) 4
  have e : (ld8 m a).toNat = nat4 (slice m a 8) 0 + 4294967296 * nat4 (slice m a 8) 4 := by unfold ld8 nat8; simp; omega
  rw [low_nat, high_nat, e]; omega
/-- a record is read: its four numbers, and the next one is next -/
structure Got (F : Firm) (P : Progs) (s : State) (r : List UInt8) (p : Nat) (c : Cpu) : Prop where
  at' : At F P s (r.drop 16) (p + 16) c
  here : slice c.mem p 16 = r.take 16
  a : (c.reg 8).toNat = nat4 (r.take 16) 0
  b : (c.reg 1).toNat = nat4 (r.take 16) 4
  n : (c.reg 2).toNat = nat4 (r.take 16) 8
  k : (c.reg 9).toNat = nat4 (r.take 16) 12
  next : c.reg 3 = UInt64.ofNat (p + 16)
  own : c.reg 11 = UInt64.ofNat V
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
theorem decode {s r p c sc t} (h : At F P s r p c) (hs : r.length < 16 → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (hk : ∀ c, 16 ≤ r.length → Got F P s r p c → (c.reg 9 = 1 → Leads F P Good Q ⟨behind copy, c, sc, t⟩) ∧ (c.reg 9 = 2 → Leads F P Good Q ⟨behind poke, c, sc, t⟩) ∧ (c.reg 9 = 3 → Leads F P Good Q ⟨behind Code.run, c, sc, t⟩) ∧
      (c.reg 9 = 4 → Leads F P Good Q ⟨behind load, c, sc, t⟩) ∧ (c.reg 9 = 5 → Leads F P Good Q ⟨behind key, c, sc, t⟩) ∧ (c.reg 9 ≠ 1 → c.reg 9 ≠ 2 → c.reg 9 ≠ 3 → c.reg 9 ≠ 4 → c.reg 9 ≠ 5 → Leads F P Good Q ⟨drawCode, c, sc, t⟩)) : Leads F P Good Q ⟨turnCode, c.set 11 (UInt64.ofNat V), sc, t⟩ := by
  obtain ⟨H, M, p1, p2, lo, hi, R⟩ := h
  unfold turnCode; apply does; unfold readCode; nums at p1 p2 lo hi
  have q1 := to_nat p1 (by omega); have q2 := to_nat p2 (by omega)
  generalize hx : ld8 c.mem 2200961024 = x at *; generalize hy : ld8 c.mem 2200961240 = y at *
  have a8 := add_nat q1 8 (by simp; omega); have a16 := add_nat q1 16 (by simp; omega); simp only [UInt64.reduceToNat] at a8 a16
  simp only [List.flatten_cons, vars, List.cons_append, List.nil_append, List.tail_cons]
  walk [hx, hy, q1, a8]
  refine ⟨fun le => ⟨by decide +kernel, hs (by have := UInt64.lt_iff_toNat_lt.1 le; omega) _ H.voice⟩, fun le => ⟨fun _ => ⟨fun _ => ?_, by omega⟩, by omega⟩⟩
  have ln : 16 ≤ r.length := by have := UInt64.le_iff_toNat_le.1 le; omega
  have r16 : slice c.mem p 16 = r.take 16 := by rw [← slice_take _ _ _ _ ln, R]
  have e1 : slice c.mem p 8 = (r.take 16).take 8 := by rw [← r16, slice_take _ _ _ _ (by omega)]
  have e2 : slice c.mem (p + 8) 8 = (r.take 16).drop 8 := by rw [← r16, slice_drop _ _ _ _ (by omega)]
  have h1 := ld_half _ _ _ e1; have h2 := ld_half _ _ _ e2
  have n4 : ∀ (l : List UInt8) i, i + 4 ≤ 8 → nat4 (l.take 8) i = nat4 l i := fun l i h => by unfold nat4; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  have n8 : ∀ (l : List UInt8) i, nat4 (l.drop 8) i = nat4 l (8 + i) := fun l i => by unfold nat4; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  rw [n4 _ _ (by omega), n4 _ _ (by omega)] at h1; rw [n8, n8] at h2
  have wl := word_len (x + 16)
  have keep : ∀ i, 2200961032 ≤ i ∨ i < 2200961024 → write c.mem 2200961024 (word (x + 16)) i = c.mem i := fun i h => write_off _ _ _ _ (by omega)
  have G : ∀ c', c'.mem = write c.mem 2200961024 (word (x + 16)) → c'.reg 8 = ld8 c.mem p <<< 32 >>> 32 → c'.reg 1 = ld8 c.mem p >>> 32 → c'.reg 2 = ld8 c.mem (p + 8) <<< 32 >>> 32 → c'.reg 9 = ld8 c.mem (p + 8) >>> 32 → c'.reg 3 = x + 16 → c'.reg 11 = 2200961024 → Got F P s r p c' := by
    intro c' m a b n k g o
    refine ⟨⟨H.move fun i hi => ?_, fun i hi => ?_, ?_, ?_, by nums; omega, by rw [List.length_drop]; nums; omega, ?_⟩, ?_, by rw [a]; exact h1.1, by rw [b]; exact h1.2, by rw [n]; exact h2.1, by rw [k]; exact h2.2, by rw [g]; exact ofNat_nat _ _ a16, by rw [o]; decide⟩
    · rw [m]; unfold Steady at hi; nums at hi; exact keep _ (by omega)
    · rw [m, keep _ (by simp only [Base.size] at hi; nums; omega)]; exact M i hi
    · rw [m]; exact (ld_same _ _ _).trans (ofNat_nat _ _ a16)
    · nums; rw [m, ld_other' _ _ _ _ (by omega), hy, p2, List.length_drop]; congr 1; omega
    · rw [m, slice_other _ _ _ _ _ (by rw [List.length_drop]; omega), List.length_drop, ← slice_drop _ _ _ _ ln, R]
    · rw [m, slice_other _ _ _ _ _ (by omega)]; exact r16
  generalize hc : (Cpu.mk _ _ _) = c'
  have G' := G c' (by rw [← hc]) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl)
  clear hc G
  have G2 : ∀ z, Got F P s r p { c' with cmp := z } := fun z => ⟨⟨G'.at'.home, G'.at'.mem, G'.at'.ptr, G'.at'.stop, G'.at'.lo, G'.at'.hi, G'.at'.recs⟩, G'.here, G'.a, G'.b, G'.n, G'.k, G'.next, G'.own⟩
  have K := fun z => hk _ ln (G2 z)
  apply does; unfold pickCode; walk []
  refine ⟨fun e => ⟨by decide +kernel, (K _).1 e⟩, fun n1 => ⟨fun e => ⟨by decide +kernel, (K _).2.1 e⟩, fun n2 => ⟨fun e => ⟨by decide +kernel, (K _).2.2.1 e⟩, fun n3 => ⟨fun e => ⟨by decide +kernel, (K _).2.2.2.1 e⟩, fun n4 => ⟨fun e => ⟨by decide +kernel, (K _).2.2.2.2.1 e⟩, fun n5 => (K _).2.2.2.2.2 n1 n2 n3 n4 n5⟩⟩⟩⟩⟩
end Asm
