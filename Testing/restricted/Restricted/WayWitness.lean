/- One concrete start state for the way down: `MStart` can be met, so `down_ok` is not empty. -/
import Restricted.WayTrip
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)

/-- `vs` written from `a` on, byte by byte. -/
def load (m : Bytes) (a : Nat) : List (BitVec 8) → Bytes
  | [] => m
  | v :: vs => load (m.insert a v) (a + 1) vs

theorem load_below (vs : List (BitVec 8)) (m : Bytes) (a k : Nat) (h : k < a) :
    (load m a vs)[k]? = m[k]? := by
  induction vs generalizing m a with
  | nil => rfl
  | cons v vs ih =>
    rw [load, ih _ _ (by omega), Std.ExtHashMap.getElem?_insert]
    simp [show a ≠ k by omega]

theorem load_above (vs : List (BitVec 8)) (m : Bytes) (a k : Nat) (h : a + vs.length ≤ k) :
    (load m a vs)[k]? = m[k]? := by
  induction vs generalizing m a with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [load, ih _ _ (by omega), Std.ExtHashMap.getElem?_insert]
    simp [show a ≠ k by omega]

theorem load_get (vs : List (BitVec 8)) (m : Bytes) (a i : Nat) (h : i < vs.length) :
    (load m a vs)[a + i]? = some vs[i] := by
  induction vs generalizing m a i with
  | nil => cases h
  | cons v vs ih =>
    cases i with
    | zero =>
      rw [load, load_below _ _ _ _ (by omega)]
      simp [Std.ExtHashMap.getElem?_insert]
    | succ i =>
      have := ih (m.insert a v) (a + 1) i (by simpa using h)
      rw [load, show a + (i + 1) = a + 1 + i by omega, this]
      rfl

/-- The bytes of words, lowest first. -/
def bytes4 : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => w.extractLsb' 0 8 :: w.extractLsb' 8 8 :: w.extractLsb' 16 8 ::
      w.extractLsb' 24 8 :: bytes4 ws

theorem bytes4_length (ws : List (BitVec 32)) : (bytes4 ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bytes4, ih]; omega

theorem bytes4_get (ws : List (BitVec 32)) (k i : Nat) (hk : k < ws.length) (hi : i < 4) :
    (bytes4 ws)[4 * k + i]? = some (ws[k].extractLsb' (8 * i) 8) := by
  induction ws generalizing k with
  | nil => cases hk
  | cons w ws ih =>
    cases k with
    | zero =>
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    | succ k =>
      rw [show 4 * (k + 1) + i = (4 * k + i) + 1 + 1 + 1 + 1 by omega]
      simp only [bytes4, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih k (by simpa using hk)

/-- Memory: 400 zero bytes of `P` at `0x80001000` with `pc0 = 0x80002000` in them, and the code at
`0x80000000`. -/
def startMem : Bytes :=
  load (put8 (load ∅ 0x80001000 (List.replicate 400 0#8)) 0x80001000 0x80002000#64)
    0x80000000 (bytes4 boxCode)

theorem start_code : CodeAt startMem 0x80000000 := fun k hk i hi => by
  have len := bytes4_length boxCode
  have lt : 4 * k + i < (bytes4 boxCode).length := by omega
  have g := load_get (bytes4 boxCode)
    (put8 (load ∅ 0x80001000 (List.replicate 400 0#8)) 0x80001000 0x80002000#64) 0x80000000
    (4 * k + i) lt
  have e := bytes4_get boxCode k i hk hi
  rw [List.getElem?_eq_getElem lt] at e
  unfold startMem
  rw [show 0x80000000 + 4 * k + i = 0x80000000 + (4 * k + i) by omega, g, e]

/-- Above the code, memory is what `P` was given. -/
theorem start_high (k : Nat) (h : 0x80001000 ≤ k) : startMem[k]? =
    (put8 (load ∅ 0x80001000 (List.replicate 400 0#8)) 0x80001000 0x80002000#64)[k]? := by
  have len := bytes4_length boxCode
  have := length_box
  unfold startMem
  exact load_above _ _ _ _ (by omega)

theorem start_pc0 : Word startMem 0x80001000 0x80002000#64 := fun i hi => by
  rw [start_high _ (by omega)]
  exact Word.same _ _ _ i hi

theorem start_zero (j : Nat) (h1 : 1 ≤ j) (h2 : j < 32) :
    Word startMem (0x80001000 + 8 * j) 0#64 := fun i hi => by
  rw [start_high _ (by omega), get_put8, if_neg (by omega),
    show 0x80001000 + 8 * j + i = 0x80001000 + (8 * j + i) by omega,
    load_get _ _ _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  simp

def startM : BitVec 64 := 0x0000000A00000000#64

/-- The registers of the start state. -/
def startRegs : Proven.Regs :=
  (∅ : Proven.Regs)
    |>.insert .cur_privilege .Machine |>.insert .hart_state (.HART_ACTIVE ())
    |>.insert .misa 0x800000000014112F#64 |>.insert .mstatus startM
    |>.insert .mcountinhibit 0#32 |>.insert .minstretcfg 0#64 |>.insert .minstret 0#64
    |>.insert .mideleg 0#64 |>.insert .mip 0#64 |>.insert .mie 0#64 |>.insert .sig_meip 0#1
    |>.insert .sig_seip 0#1 |>.insert .elp 0#1 |>.insert .mseccfg 0#64
    |>.insert .htif_tohost_base none |>.insert .pma_regions [ram]
    |>.insert .x1 0#64 |>.insert .x2 0#64 |>.insert .x3 0#64 |>.insert .x4 0#64
    |>.insert .x5 0#64 |>.insert .x6 0#64 |>.insert .x7 0#64 |>.insert .x8 0#64
    |>.insert .x9 0#64 |>.insert .x10 0x80001000#64 |>.insert .x11 0x80002000#64
    |>.insert .x12 0x80003000#64 |>.insert .x13 1000#64 |>.insert .x14 0#64
    |>.insert .x15 0#64 |>.insert .x16 0#64 |>.insert .x17 0#64 |>.insert .x18 0#64
    |>.insert .x19 0#64 |>.insert .x20 0#64 |>.insert .x21 0#64 |>.insert .x22 0#64
    |>.insert .x23 0#64 |>.insert .x24 0#64 |>.insert .x25 0#64 |>.insert .x26 0#64
    |>.insert .x27 0#64 |>.insert .x28 0#64 |>.insert .x29 0#64 |>.insert .x30 0#64
    |>.insert .x31 0#64
    |>.insert .mscratch 0#64 |>.insert .mtvec 0#64 |>.insert .medeleg 0#64
    |>.insert .satp 0#64 |>.insert .senvcfg 0#64 |>.insert .mepc 0#64 |>.insert .mcause 0#64
    |>.insert .mtval 0#64 |>.insert .mtime 0#64 |>.insert .mtimecmp 0#64
    |>.insert .pmpcfg_n (Vector.replicate 64 0#8) |>.insert .pmpaddr_n (Vector.replicate 64 0#64)
    |>.insert .menvcfg 0#64 |>.insert .tlb (Vector.replicate _ none) |>.insert .mcounteren 0#32
    |>.insert .nextPC 0#64 |>.insert .PC 0x80000000#64

def startState : St := { (default : St) with regs := startRegs, mem := startMem }

def startA : A :=
  { m := startM, pc := 0x80000000#64, x := xval startRegs, mem := startMem, mscratch := 0#64,
    mtvec := 0#64, medeleg := 0#64, mideleg := 0#64, satp := 0#64, senvcfg := 0#64,
    mepc := 0#64, mcause := 0#64, mtval := 0#64, mtime := 0#64, mtimecmp := 0#64,
    cfg := Vector.replicate 64 0#8, pa := Vector.replicate 64 0#64,
    tlb := Vector.replicate _ none, mip := 0#64, mie := 0#64, minstret := 0#64, mcounteren := 0#32, rest := fun r => startRegs.get? r }

macro "reg_is" : tactic => `(tactic| (
  show startRegs.get? _ = _
  unfold startRegs
  simp [Std.ExtDHashMap.get?_insert]))

theorem start_rep : Rep startState startA := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ⟨0#64, ?_⟩, ⟨0#64, ?_⟩,
    ⟨0#64, ?_⟩, ⟨0#64, ?_⟩, ⟨0#1, ?_⟩, ⟨0#1, ?_⟩, ?_, ?_, ?_, ?_, ?xs⟩, fun _ => rfl, rfl, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0#64, ?_⟩, fun _ _ => rfl⟩, ?_⟩
  case xs =>
    intro r hr
    show startRegs.contains r = true
    have all : ∀ q ∈ Proven.xregs, startRegs.contains q = true := by
      intro q hq
      unfold startRegs
      simp only [Proven.xregs, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [Std.ExtDHashMap.contains_insert]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide
    exact all r hr
  all_goals first
    | (reg_is <;> rfl)
    | refine ⟨0x800000000014112F#64, ?_, by unfold MisaOk; decide⟩
      reg_is <;> rfl

theorem x_start (j : Fin 32) : startA.x j =
    if j = 10 then 0x80001000#64 else if j = 11 then 0x80002000#64 else
    if j = 12 then 0x80003000#64 else if j = 13 then 1000#64 else 0#64 := by
  show xval startRegs j = _
  unfold startRegs
  enum_cases j <;> simp [xval, Std.ExtDHashMap.get?_insert]

/-- `MStart` can be met: `P` at `0x80001000`, the box `[0x80002000, 0x80003000)`. -/
theorem start_witness : MStart startState startA 0x80000000 0x80001000#64 0x80002000#64
    0x80003000#64 0x80002000#64 (fun _ => 0#64) where
  rep := start_rep
  base := ⟨by decide, by decide, by rw [length_box]; decide⟩
  code := start_code
  pc := rfl
  area := ⟨by decide, by decide, by decide, Or.inl (by decide),
    Or.inr (by rw [length_box]; decide)⟩
  a0 := by rw [x_start]; rfl
  a1 := by rw [x_start]; rfl
  a2 := by rw [x_start]; rfl
  lo4 := by decide
  hi4 := by decide
  lt := by decide
  hi32 := by decide
  codeOut := Or.inl (by rw [length_box]; decide)
  off := fun i hi => by
    show (Vector.replicate 64 0#8)[i]! = 0#8
    rw [getElem!_pos _ i hi]; simp
  mpp := by decide
  word := start_pc0
  pc02 := by decide
  words := fun i h1 h2 => by
    have e : (0x80001000#64 + BitVec.ofNat 64 (8 * i.val)).toNat = 0x80001000 + 8 * i.val := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := i.isLt
      rw [BitVec.toNat_ofNat]
      omega
    rw [e]; exact start_zero i.val h1 h2
  v0 := rfl
  away := ⟨Or.inr (by decide), Or.inr (by decide), fun b h => by
    rw [start_rep.1.mach.htif] at h; cases h⟩

/-- So the way down is taken by a real state: 78 steps into the box. -/
theorem down_witness [SilentCancel] :
    ∃ t, Steps 78 startState t ∧ BoxStart 0x80002000 0x80003000 t ∧
      t.regs.get? .PC = some 0x80002000#64 := by
  obtain ⟨t, _, run, box, pc, _⟩ := down_ok start_witness
  exact ⟨t, run, box, pc⟩

end Restricted
