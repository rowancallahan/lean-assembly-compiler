-- SPDX-License-Identifier: GPL-2.0-only
import Flat
import X86K.KInstM
/-! # Our own code: bytes in memory, and what each form of instruction does
The bytes are read from memory and given their meaning by nano's decoder (`x86Decode`), to which `push` and `pop` are added here: `decode`. For each form that our code uses there is one theorem: Kraken makes the step on the flat memory, and this is what comes out. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch resolve kraken Way.read Way.write Way.exec)
open Proven.Top X86K JT
/-! ## Reading an instruction -/
/-- nano's decoder and a few more forms (volume 2B, PUSH and POP): 50 to 57 `push`, 58 to 5F `pop`, with 41 before it for r8 to r15; 68 and four bytes: `push` of a number, with its sign. And `lea`, `mov` with memory at a register plus a number of 32 bits, without the byte SIB (volume 2A, 2.1.5, table 2-2: Mod 10, R/M not 100); nano's has only the form with it -/
def decode (pc : Int64) : List UInt8 → Option X86Dec
  | 0x68 :: a :: b :: c :: d :: _ => some (dW (.push (.imm (.int64 (x86Imm32 a b c d)))) 5)
  | x :: l => if 0x50 ≤ x ∧ x < 0x58 then some (dW (.push (.reg (x86R64 (x.toNat - 0x50)))) 1) else if 0x58 ≤ x ∧ x < 0x60 then some (dW (.pop (.reg (x86R64 (x.toNat - 0x58)))) 1) else
      match x, l with
      | 0x41, y :: _ => if 0x50 ≤ y ∧ y < 0x58 then some (dW (.push (.reg (x86R64 (y.toNat - 0x48)))) 2) else if 0x58 ≤ y ∧ y < 0x60 then some (dW (.pop (.reg (x86R64 (y.toNat - 0x50)))) 2) else x86Decode pc (x :: l)
      | _, op :: m :: a :: b :: c :: d :: _ => if x &&& 0xFA = 0x48 ∧ m &&& 0xC0 = 0x80 ∧ m &&& 7 ≠ 4 then
          let r := x86R64 (((x >>> 2) &&& 1).toNat * 8 + ((m >>> 3) &&& 7).toNat); let at' := x86Mem ((x &&& 1).toNat * 8 + (m &&& 7).toNat) (x86Imm32 a b c d)
          if op = 0x8D then some (dW (.lea r at') 7) else if op = 0x8B then some (dW (.mov (.reg r) (.mem at')) 7) else if op = 0x89 then some (dW (.mov (.mem at') (.reg r)) 7) else x86Decode pc (x :: l)
        else x86Decode pc (x :: l)
      | _, _ => x86Decode pc (x :: l)
  | [] => none
/-- our code: where it begins, and at which distance from there which bytes are one instruction. (`lines` says only where an instruction ends; what it means is said by the bytes that lie in memory) -/
structure Code where
  (base : Nat) (lines : Nat → Option (List UInt8))
/-- the instruction at `pc`, if the memory has these bytes there -/
noncomputable def Code.fetch (C : Code) : Fetch := fun d pc => match C.lines ((pc.toBitVec - BitVec.ofNat 64 C.base).toNat) with
  | none => none
  | some l => open Classical in if ∀ (i : Nat) (h : i < l.length), d[pc.toBitVec + BitVec.ofNat 64 i]? = some l[i] then (decode pc l).map fun r => (⟨fun _ => some r.target⟩, r.instr, Int64.ofNat r.length) else none
theorem fetch_steady (C : Code) : Steady C.fetch := fun d e pc r sub h => by
  unfold Code.fetch at *; split at h
  · cases h
  · rename_i l q; split at h
    · rename_i g; rw [if_pos fun i hi => sub _ _ (g i hi)]; exact h
    · cases h
/-! ## The flat memory: numbers of 8 bytes -/
def put8 (m : Mem) (a : Nat) (x : UInt64) : Mem := fun q => if a ≤ q ∧ q < a + 8 then cbyte x (q - a) else m q
/-- the 8 bytes from `a` on lie in the window -/
def Has (W : Nat → Bool) (a : Nat) : Prop := (a + 8 ≤ 2 ^ 64) ∧ (∀ (j : Nat), j < 8 → W (a + j) = true)
def read8 (m : Mem) (a : Nat) : UInt64 := UInt64.ofNat (word m a)
theorem word_eq (m : Mem) (a : Nat) : word m a = (m a).toNat + 256 * ((m (a + 1)).toNat + 256 * ((m (a + 2)).toNat + 256 * ((m (a + 3)).toNat + 256 * ((m (a + 4)).toNat + 256 * ((m (a + 5)).toNat + 256 * ((m (a + 6)).toNat + 256 * (m (a + 7)).toNat)))))) := by
  unfold word; simp [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
theorem word_small (m : Mem) (a : Nat) : word m a < 2 ^ 64 := by
  rw [word_eq]; have h := fun i => (m i).toNat_lt; have := h a; have := h (a + 1); have := h (a + 2); have := h (a + 3); have := h (a + 4); have := h (a + 5); have := h (a + 6); have := h (a + 7); omega
theorem read8_nat (m : Mem) (a : Nat) : (read8 m a).toNat = word m a := by unfold read8; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (word_small m a)
theorem cbyte_nat (x : UInt64) (k : Nat) (h : k < 8) : (cbyte x k).toNat = x.toNat / 256 ^ k % 256 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
theorem cbyte_read (m : Mem) (a k : Nat) (h : k < 8) : cbyte (read8 m a) k = m (a + k) := by
  apply UInt8.toNat_inj.1; rw [cbyte_nat _ _ h, read8_nat, word_eq]
  have b := fun i => (m i).toNat_lt; have := b a; have := b (a + 1); have := b (a + 2); have := b (a + 3); have := b (a + 4); have := b (a + 5); have := b (a + 6); have := b (a + 7)
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.add_zero] <;> omega
theorem read_put (m : Mem) (a : Nat) (x : UInt64) : read8 (put8 m a x) a = x := by
  apply UInt64.toNat_inj.1; rw [read8_nat, word_eq]; unfold put8
  have c := fun k (h : k < 8) => cbyte_nat x k h; have l := x.toNat_lt
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  rw [c 0 (by decide), c 1 (by decide), c 2 (by decide), c 3 (by decide), c 4 (by decide), c 5 (by decide), c 6 (by decide), c 7 (by decide)]; simp only [Nat.reducePow]; omega
theorem read_far (m : Mem) (a b : Nat) (x : UInt64) (h : b + 8 ≤ a ∨ a + 8 ≤ b) : read8 (put8 m a x) b = read8 m b := by
  unfold read8; congr 1; rw [word_eq, word_eq]; unfold put8
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem plus_nat {a : BitVec 64} (h : a.toNat + 8 ≤ 2 ^ 64) {k : Nat} (hk : k < 8) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem window_load {W : Nat → Bool} {m : Mem} {a : BitVec 64} (h : Has W a.toNat) : Mem.loadInt (window W m) a 8 = some ((read8 m a.toNat).toNat : Int) :=
  load8 _ _ _ fun k hk => by rw [window_at, plus_nat h.1 hk]; unfold bytesOf; rw [if_pos (h.2 k hk), cbyte_read _ _ _ hk]
theorem window_store {W : Nat → Bool} {m : Mem} {a : BitVec 64} (h : Has W a.toNat) (x : UInt64) : Mem.storeInt (window W m) a 8 x.toBitVec.toInt = window W (put8 m a.toNat x) := mem_ext fun y => by
  rw [store8_get, window_at, window_at]; unfold bytesOf put8; have hy := y.isLt; have ha := h.1
  by_cases c : a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 8
  · have e : (y - a).toNat = y.toNat - a.toNat := by rw [BitVec.toNat_sub]; omega
    have := h.2 (y.toNat - a.toNat) (by omega); rw [show a.toNat + (y.toNat - a.toNat) = y.toNat by omega] at this
    rw [e, if_pos (by omega), if_pos this, if_pos c]
  · have e : ¬ (y - a).toNat < 8 := by rw [BitVec.toNat_sub]; omega
    rw [if_neg e, if_neg c]
/-! ## What an instruction asks for -/
section
variable {W : Nat → Bool} {c : Choice}
theorem ask8_read {a : BitVec 64} {f : Unit → Effects} {k : Nat} (h : Has W a.toNat) : resolve (fun _ a => W a = true) c (require_access require_read_access a 8 f) k = resolve (fun _ a => W a = true) c (f ()) k := by
  unfold require_access; dsimp only; split
  case isFalse q => exact absurd h.1 q
  rw [resolve, if_pos]
  intro x h1 h2; have h1 : a.toNat ≤ x := h1; have h2 : x < a.toNat + 8 := h2; have := h.2 (x - a.toNat) (by omega); rwa [show a.toNat + (x - a.toNat) = x by omega] at this
theorem ask8_write {a : BitVec 64} {f : Unit → Effects} {k : Nat} (h : Has W a.toNat) : resolve (fun _ a => W a = true) c (require_access require_write_access a 8 f) k = resolve (fun _ a => W a = true) c (f ()) k := by
  unfold require_access; dsimp only; split
  case isFalse q => exact absurd h.1 q
  rw [resolve, if_pos]
  intro x h1 h2; have h1 : a.toNat ≤ x := h1; have h2 : x < a.toNat + 8 := h2; have := h.2 (x - a.toNat) (by omega); rwa [show a.toNat + (x - a.toNat) = x by omega] at this
/-- the next instruction is `l`, at the distance `o` in our code `C`, whose bytes lie in `m` -/
structure Next (W : Nat → Bool) (C : Code) (m : Mem) (o : Nat) (l : List UInt8) : Prop where
  line : C.lines o = some l
  room : C.base + o + l.length < 2 ^ 63
  there : ∀ (i : Nat) (h : i < l.length), (W (C.base + o + i) = true) ∧ (m (C.base + o + i) = l[i])
/-- registers and next instruction: Kraken's state on the flat memory `m` -/
noncomputable def At (W : Nat → Bool) (C : Code) (d : MachineData) (o : Nat) (m : Mem) : (MachineData × Int64) × DataMem := (({ d with dmem := ∅ }, Int64.ofNat (C.base + o)), window W m)
/-- one step, down to Kraken's meaning of the instruction -/
theorem step_is {C : Code} {d : MachineData} {o : Nat} {m : Mem} {l : List UInt8} {r : X86Dec} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some r) (hr : r.length = l.length) :
    flat W C.fetch (c, false) (At W C d o m) = (resolve (fun _ a => W a = true) c (letI : Labels := ⟨fun _ => some r.target⟩; match r.instr with
      | .regular a _ op => Operation.interp (address_size := .mk a) op ⟨Int64.ofNat (C.base + o), Int64.ofNat (C.base + o) + Int64.ofNat l.length⟩ { d with dmem := window W m } (fun t => .done ⟨t, Int64.ofNat (C.base + o) + Int64.ofNat l.length⟩) (fun a t => .done ⟨t, a⟩)
      | .avx a _ op => AvxOperation.interp (address_size := .mk a) op ⟨Int64.ofNat (C.base + o), Int64.ofNat (C.base + o) + Int64.ofNat l.length⟩ { d with dmem := window W m } (fun t => .done ⟨t, Int64.ofNat (C.base + o) + Int64.ofNat l.length⟩)) 0).map fun t => (({ t.data with dmem := ∅ }, t.pc), t.data.dmem) := by
  have ro := N.room
  have pc : (Int64.ofNat (C.base + o)).toBitVec = BitVec.ofNat 64 (C.base + o) := Int64.toBitVec_ofNat'
  have f : C.fetch (window W m) (Int64.ofNat (C.base + o)) = some (⟨fun _ => some r.target⟩, r.instr, Int64.ofNat l.length) := by
    unfold Code.fetch; rw [pc, show (BitVec.ofNat 64 (C.base + o) - BitVec.ofNat 64 C.base).toNat = o by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega, N.line]; dsimp only
    rw [if_pos, e, ← hr]; rfl
    intro i hi; rw [← BitVec.ofNat_add, window_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold bytesOf; rw [if_pos (N.there i hi).1, (N.there i hi).2]
  unfold flat kraken At; dsimp only; rw [f]; dsimp only; rw [if_neg (by decide)]
  unfold Instr.interp; rw [resolve]; refine (congrArg _ (if_pos ?_)).trans ?_; rotate_left; rfl
  intro j hj; dsimp only at hj ⊢
  have len : (Int64.ofNat (C.base + o) + Int64.ofNat l.length - Int64.ofNat (C.base + o)).toBitVec.toNat = l.length := by
    rw [Int64.toBitVec_sub, Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat', BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [len] at hj; rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show C.base + o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; exact (N.there j hj).1
/-! ## The forms -/
/-- what comes out of a step: registers `f` (by Intel's numbers; the wide ones as before), memory `m'`, the next instruction at the distance `o'` -/
def Gives (W : Nat → Bool) (C : Code) (c : Choice) (d : MachineData) (o : Nat) (m : Mem) (f : Nat → UInt64) (o' : Nat) (m' : Mem) : Prop :=
  ∃ (d' : MachineData), (flat W C.fetch (c, false) (At W C d o m) = some (At W C d' o' m')) ∧ (∀ (k : Nat), k < 16 → rg d' k = f k) ∧ (d'.zmms = d.zmms)
/-- registers with one of them changed -/
def set (f : Nat → UInt64) (a : Nat) (x : UInt64) (k : Nat) : UInt64 := if k = a then x else f k
theorem addr_is (d : MachineData) (b : Nat) (x : Int64) : BitVec.ofInt 64 ((d.regs.get64 (x86Reg b)).signed + x.toInt) = (rg d b + x.toUInt64).toBitVec := by
  apply BitVec.eq_of_toInt_eq; simp [rg, BitVec.toInt_add, BitVec.signed, BitVec.toInt_ofInt]
theorem pc_is (C : Code) (o n : Nat) : Int64.ofNat (C.base + o) + Int64.ofNat n = Int64.ofNat (C.base + (o + n)) := by rw [← Int64.ofNat_add, Nat.add_assoc]
variable {C : Code} {d : MachineData} {o : Nat} {m : Mem} {l : List UInt8}
theorem ofInt_nat (x : UInt64) : BitVec.ofInt 64 (x.toNat : Int) = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; have := x.toNat_lt; simp only [UInt64.toNat_toBitVec]; omega
theorem get_is (d : MachineData) (a : Nat) : d.regs.get (x86R64 a) = (rg d a).toBitVec := by simp [Reg64s.get, x86R64, Reg.base, Reg.offset, BitVec.drop, BitVec.take, rg]
theorem res_load {s : MachineData} (e : s.dmem = window W m) {a : BitVec 64} (h : Has W a.toNat) {ret : BitVec 64 → MachineData → Effects} {k : Nat} : resolve (fun _ a => W a = true) c (s.load a .W64 ret) k = resolve (fun _ a => W a = true) c (ret (read8 m a.toNat).toBitVec s) k := by
  unfold MachineData.load; refine (ask8_read h).trans ?_
  rw [show Mem.loadInt s.dmem a Width.W64.bytes = _ from (congrArg (fun m => Mem.loadInt m a 8) e).trans (window_load h)]; dsimp only
  exact congrArg (fun z => resolve (fun _ a => W a = true) c (ret z s) k) (ofInt_nat _)
theorem res_store {s : MachineData} (e : s.dmem = window W m) {a : BitVec 64} (h : Has W a.toNat) {x : UInt64} {ret : MachineData → Effects} {k : Nat} : resolve (fun _ a => W a = true) c (MachineData.store s a (w := .W64) x.toBitVec ret) k = resolve (fun _ a => W a = true) c (ret { s with dmem := window W (put8 m a.toNat x) }) k := by
  unfold MachineData.store; refine (ask8_write h).trans ?_
  rw [show Mem.loadInt s.dmem a Width.W64.bytes = _ from (congrArg (fun m => Mem.loadInt m a 8) e).trans (window_load h)]; dsimp only
  rw [← window_store h x, ← e]
theorem mem_addr {L : Labels} (d : MachineData) (b : Nat) (x : Int64) (p : Std.Rco Int64) : ((AddrExpr.interp (address_size := .mk .W64) (x86Mem b x) d.regs p).zeroExtend 64 : BitVec 64) = (rg d b + x.toUInt64).toBitVec := by
  rw [← addr_is]; simp [x86Mem, AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.take]
theorem rg_set (d : MachineData) (a k : Nat) (ha : a < 16) (hk : k < 16) (x : BitVec 64) : rg { d with regs := d.regs.set (x86R64 a) x } k = set (rg d) a (UInt64.ofBitVec x) k := by
  unfold set; exact rgs d.regs a k ha hk x
/-- `mov a, [b + x]` -/
theorem f_load {a b : Nat} {x : Int64} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.mov (.reg (x86R64 a)) (.mem (x86Mem b x))) l.length)) (ha : a < 16) (h : Has W (rg d b + x.toUInt64).toNat) :
    Gives W C c d o m (set (rg d) a (read8 m (rg d b + x.toUInt64).toNat)) (o + l.length) m := by
  refine ⟨{ d with regs := d.regs.set (x86R64 a) (read8 m (rg d b + x.toUInt64).toNat).toBitVec }, ?_, fun k hk => rg_set d a k ha hk _, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [mem_addr { d with dmem := window W m }, show rg { d with dmem := window W m } b = rg d b from rfl]; refine (congrArg _ (res_load (m := m) (s := { d with dmem := window W m }) rfl h)).trans ?_; rw [pc_is]; rfl
/-- `mov [b + x], a` -/
theorem f_store {a b : Nat} {x : Int64} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.mov (.mem (x86Mem b x)) (.reg (x86R64 a))) l.length)) (h : Has W (rg d b + x.toUInt64).toNat) :
    Gives W C c d o m (rg d) (o + l.length) (put8 m (rg d b + x.toUInt64).toNat (rg d a)) := by
  refine ⟨d, ?_, fun k hk => rfl, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  rw [show Reg64s.get _ (x86R64 a) = _ from get_is d a]
  rw [mem_addr { d with dmem := window W m }, show rg { d with dmem := window W m } b = rg d b from rfl]
  refine (congrArg _ (res_store (m := m) (s := { d with dmem := window W m }) (x := rg d a) rfl h)).trans ?_; rw [pc_is]; rfl
/-- `lea a, [b + x]` -/
theorem f_lea {a b : Nat} {x : Int64} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.lea (x86R64 a) (x86Mem b x)) l.length)) (ha : a < 16) :
    Gives W C c d o m (set (rg d) a (rg d b + x.toUInt64)) (o + l.length) m := by
  refine ⟨{ d with regs := d.regs.set (x86R64 a) (rg d b + x.toUInt64).toBitVec }, ?_, fun k hk => rg_set d a k ha hk _, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp]
  have q : ∀ (L : Labels) (p : Std.Rco Int64), ((AddrExpr.interp (address_size := .mk .W64) (x86Mem b x) d.regs p).zeroExtend Width.W64.bits : BitVec 64) = (rg d b + x.toUInt64).toBitVec := fun L p => mem_addr d b x p
  rw [q, pc_is]; rfl
/-- `mov a, x` -/
theorem f_num {a : Nat} {x : Int64} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.mov (.reg (x86R64 a)) (.imm (.int64 x))) l.length)) (ha : a < 16) : Gives W C c d o m (set (rg d) a x.toUInt64) (o + l.length) m := by
  refine ⟨{ d with regs := d.regs.set (x86R64 a) x.toBitVec }, ?_, fun k hk => rg_set d a k ha hk _, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, ConstExpr.interp!]
  rw [show (x.toBitVec.truncate Width.W64.bits : BitVec 64) = x.toBitVec from BitVec.setWidth_eq _, pc_is]; rfl
/-- `or a, b` -/
theorem f_or {a b : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.or (.reg (x86R64 a)) (.reg (x86R64 b))) l.length)) (ha : a < 16) : Gives W C c d o m (set (rg d) a (rg d a ||| rg d b)) (o + l.length) m := by
  refine ⟨?d, ?h1, ?h2, ?h3⟩
  case h1 =>
    rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg]
    rw [get_is d a, get_is d b]
    simp only [resolve]; rw [pc_is]; rfl
  · exact fun k hk => rg_set d a k ha hk ((rg d a).toBitVec ||| (rg d b).toBitVec)
  · rfl
/-- `cmp a, b` -/
theorem f_cmp {a b : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.cmp (.reg (x86R64 a)) (.reg (x86R64 b))) l.length)) :
    ∃ (d' : MachineData), (flat W C.fetch (c, false) (At W C d o m) = some (At W C d' (o + l.length) m)) ∧ (∀ (k : Nat), k < 16 → rg d' k = rg d k) ∧ (d'.zmms = d.zmms) ∧ (d'.status.zf = (rg d a == rg d b)) := by
  refine ⟨?d, ?h1, ?h2⟩
  case h1 =>
    rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, RegOrMem.interp]
    rw [get_is d a, get_is d b]; simp only [resolve]; rw [pc_is]; rfl
  exact ⟨fun k hk => rfl, rfl, sub_beq (rg d a) (rg d b)⟩
/-- `jne`: `t` is where it goes if the last `cmp` has found two different numbers; `je` the other way round -/
theorem f_jne {o' : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some ⟨.regular .W64 .W64 (.jcc .nz "t"), l.length, Int64.ofNat (C.base + o')⟩) : Gives W C c d o m (rg d) (if d.status.zf then o + l.length else o') m := by
  refine ⟨d, ?_, fun k hk => rfl, rfl⟩
  rw [step_is N e rfl]; dsimp only [Operation.interp, CondCode.interp, Labels.label!]
  rcases Bool.eq_false_or_eq_true d.status.zf with q | q <;> simp only [q, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, resolve, pc_is] <;> rfl
theorem f_je {o' : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some ⟨.regular .W64 .W64 (.jcc .z "t"), l.length, Int64.ofNat (C.base + o')⟩) : Gives W C c d o m (rg d) (if d.status.zf then o' else o + l.length) m := by
  refine ⟨d, ?_, fun k hk => rfl, rfl⟩
  rw [step_is N e rfl]; dsimp only [Operation.interp, CondCode.interp, Labels.label!]
  rcases Bool.eq_false_or_eq_true d.status.zf with q | q <;> simp only [q, Bool.false_eq_true, ite_true, ite_false, resolve, pc_is] <;> rfl
/-- `push a` -/
theorem f_push {a : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.push (.reg (x86R64 a))) l.length)) (h : Has W (rg d 4 - 8).toNat) :
    Gives W C c d o m (set (rg d) 4 (rg d 4 - 8)) (o + l.length) (put8 m (rg d 4 - 8).toNat (rg d a)) := by
  refine ⟨{ d with regs := d.regs.set (x86R64 4) (rg d 4 - 8).toBitVec }, ?_, fun k hk => rg_set d 4 k (by decide) hk _, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [show Reg64s.get _ (x86R64 a) = _ from get_is d a]
  refine (congrArg _ (res_store (m := m) (s := { d with regs := _, dmem := window W m }) (a := (rg d 4 - 8).toBitVec) (x := rg d a) rfl h)).trans ?_; rw [pc_is]; rfl
/-- `push x` -/
theorem f_pushi {x : Int64} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.push (.imm (.int64 x))) l.length)) (h : Has W (rg d 4 - 8).toNat) :
    Gives W C c d o m (set (rg d) 4 (rg d 4 - 8)) (o + l.length) (put8 m (rg d 4 - 8).toNat x.toUInt64) := by
  refine ⟨{ d with regs := d.regs.set (x86R64 4) (rg d 4 - 8).toBitVec }, ?_, fun k hk => rg_set d 4 k (by decide) hk _, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, Operand.interp, ConstExpr.interp!]
  rw [show (x.toBitVec.truncate Width.W64.bits : BitVec 64) = x.toUInt64.toBitVec from BitVec.setWidth_eq _]
  refine (congrArg _ (res_store (m := m) (s := { d with regs := _, dmem := window W m }) (a := (rg d 4 - 8).toBitVec) (x := x.toUInt64) rfl h)).trans ?_; rw [pc_is]; rfl
/-- `pop a` -/
theorem f_pop {a : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.pop (.reg (x86R64 a))) l.length)) (ha : a < 16) (h : Has W (rg d 4).toNat) :
    Gives W C c d o m (set (set (rg d) 4 (rg d 4 + 8)) a (read8 m (rg d 4).toNat)) (o + l.length) m := by
  refine ⟨{ d with regs := (d.regs.set (x86R64 4) (rg d 4 + 8).toBitVec).set (x86R64 a) (read8 m (rg d 4).toNat).toBitVec }, ?_, fun k hk => ?_, rfl⟩
  · rw [step_is N e rfl]; dsimp only [dW, Operation.interp]
    refine (congrArg _ (res_load (m := m) (s := { d with regs := _, dmem := window W m }) (a := (rg d 4).toBitVec) rfl h)).trans ?_; rw [pc_is]; rfl
  · refine (rg_set { d with regs := d.regs.set (x86R64 4) (rg d 4 + 8).toBitVec } a k ha hk _).trans ?_; unfold set; split; rfl; exact rg_set d 4 k (by decide) hk _
/-- `jmp` by `x` bytes from the end of this instruction -/
theorem f_jmp {x : Int64} {o' : Nat} (N : Next W C m o l) (e : decode (Int64.ofNat (C.base + o)) l = some (dW (.jmp (.rel (.int64 x))) l.length)) (t : Int64.ofNat (C.base + (o + l.length)) + x = Int64.ofNat (C.base + o')) : Gives W C c d o m (rg d) o' m := by
  refine ⟨d, ?_, fun k hk => rfl, rfl⟩
  rw [step_is N e rfl]; dsimp only [dW, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!]
  rw [pc_is, t]; rfl
end
end Level
