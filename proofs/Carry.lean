-- SPDX-License-Identifier: GPL-2.0-only
import RoundsCode
import Moves
import NanoParts
/-! # The machine on which files/process/rounds.lean runs, in short
From proofs/Machine.lean at 933a89a72, only what is needed: `exec` and `Leads`, for another program, another memory, and with other steps to the outside. Registers, `write`, `ld8` and the flags are those of there.
Two things are one step here: a run of the nano program, and a request to the system, `int 0x80`. What the system may answer is `Reply`, in the words of `serve` in spec/Sandbox.lean: `ok` or the data; and any other answer means that it is not done. -/
namespace Carry
open Code Base Asm Files
@[irreducible] def prog : List Ins := Rounds.code
@[irreducible] def behind (n : Nat) : List Ins := after n prog
/-- the address of label `n` -/
@[irreducible] def place (n : Nat) : UInt64 := UInt64.ofNat (((labels (places Rounds.AT prog)).lookup n).getD 0)
@[irreducible] def isPlace (n : Nat) : Prop := ((labels (places Rounds.AT prog)).lookup n).isSome
instance (n) : Decidable (isPlace n) := by unfold isPlace; infer_instance
/-- the memory of the process that it reads and writes: 16 MiB. The work memory of the nano program is another piece -/
def can (a n : Nat) : Prop := 0x82000000 ≤ a ∧ a + n ≤ 0x83000000
instance (a n) : Decidable (can a n) := inferInstanceAs (Decidable (_ ∧ _))
/-- what it reads: this, and what `sys` gives it read only: its rights (272 bytes) and the typed words -/
def sees (a n : Nat) : Prop := can a n ∨ (0x801FF100 ≤ a ∧ a + n ≤ 0x801FF210) ∨ (0x81000000 ≤ a ∧ a + n ≤ 0x81200000)
instance (a n) : Decidable (sees a n) := inferInstanceAs (Decidable (_ ∨ _))
theorem can.sees {a n : Nat} (h : can a n) : sees a n := .inl h
def exec : List Ins → Cpu → Out
  | [], c => .through c
  | i :: l, c => match i with
    | .add d s => exec l (c.set d (c.reg d + c.reg s))
    | .or d s => exec l (c.set d (c.reg d ||| c.reg s))
    | .and d s => exec l (c.set d (c.reg d &&& c.reg s))
    | .sub d s => exec l (c.set d (c.reg d - c.reg s))
    | .mov d s => exec l (c.set d (c.reg s))
    | .mul d s => exec l (c.set d (c.reg d * c.reg s))
    | .shl d n => exec l (c.set d (c.reg d <<< UInt64.ofNat n))
    | .shr d n => exec l (c.set d (c.reg d >>> UInt64.ofNat n))
    | .num d n => exec l (c.set d (UInt64.ofNat n))
    | .adr d n => exec l (c.set d (place n))
    | .lea d b n => exec l (c.set d (c.reg b + off n))
    | .cmp d s => exec l { c with cmp := some (c.reg d, c.reg s) }
    | .cmpi d n => exec l { c with cmp := some (c.reg d, off n) }
    | .ld d b n => if sees (c.addr b n) 8 then exec l (c.set d (ld8 c.mem (c.addr b n))) else .bad
    | .ldb d b n => if sees (c.addr b n) 1 then exec l (c.set d (c.mem (c.addr b n)).toUInt64) else .bad
    | .st b n s => if can (c.addr b n) 8 then exec l (c.put (c.addr b n) (word (c.reg s))) else .bad
    | .stb b n s => if can (c.addr b n) 1 then exec l (c.put (c.addr b n) [(c.reg s).toUInt8]) else .bad
    | .jcc k n => match c.cmp with | some (a, b) => if holds k a b then .goes n c else exec l c | none => .bad
    | .jmp n => .goes n c
    | .jr r => .far r l c
    | .lab _ => exec l c
    | .even => .bad
/-! ## The outside -/
/-- the nano program; three addresses: where `int 0x80` is, the nano program, the end; the workspace: its first block and how many; what was in its blocks before; the typed words, a 0 behind each -/
structure Env where
  prog : List UInt8 → Option (List UInt8)
  (gate nano stop : UInt64)
  (first count : Nat)
  disk : Files.Disk
  said : List UInt8
/-- a request, in the words of spec/Sandbox.lean; the blocks are counted from the beginning of the workspace -/
inductive Ask | read (b : Nat) | write (b : Nat) (x : List UInt8) | flush
/-- what the registers say when the system is called: rax the request, rdi the block of the disk, rsi the place of its bytes. Another request must not be made, and no block outside of the workspace -/
inductive Asks (E : Env) (c : Cpu) : Ask → Prop
  | read {b a} : c.reg 0 = 1 → b < E.count → c.reg 7 = UInt64.ofNat (E.first + b) → c.reg 6 = UInt64.ofNat a → can a 512 → Asks E c (.read b)
  | write {b a} : c.reg 0 = 2 → b < E.count → c.reg 7 = UInt64.ofNat (E.first + b) → c.reg 6 = UInt64.ofNat a → can a 512 → Asks E c (.write b (slice c.mem a 512))
  | flush : c.reg 0 = 5 → Asks E c .flush
/-- the orders that are done if the system says 0 -/
def Ask.orders : Ask → List Order | .read _ => [] | .write b x => [.write b x] | .flush => [.flush]
/-- **what is wanted of the system.** Only rax changes, and for a read the 512 bytes. If rax is 0 after a read, they are those of the block as it is now, after the orders `log`. If it is not 0, nothing is said of them -/
structure Reply (E : Env) (log : List Order) (c : Cpu) (a : Ask) (c' : Cpu) : Prop where
  regs : ∀ i, i ≠ 0 → c'.reg i = c.reg i
  read : ∀ b, a = .read b → But c.mem c'.mem (c.reg 6).toNat 512 ∧ (c'.reg 0 = 0 → slice c'.mem (c.reg 6).toNat 512 = done E.disk log b)
  other : (∀ b, a ≠ .read b) → c'.mem = c.mem
/-! ## A run -/
/-- where the nano program comes back to: in a round, and with what is wanted -/
def Backs (n : Nat) : Prop := n = Rounds.back ∨ n = 41
/-- the code to come, registers and memory; the orders that were given and answered with 0; was there another answer; how many runs of the nano program are looked at -/
structure World where
  code : List Ins
  cpu : Cpu
  log : List Order
  failed : Bool
  runs : Nat
/-- **From `w` on, whatever the system answers, the machine comes to a state in `Q`, or to the last run of the nano program that is looked at; it never does what it must not**: no request after an answer that is not 0, and a write or a flush only if `Good` holds of all orders with this one. (That it ends is not said: that needs that the nano program comes to its last round.) -/
inductive Leads (E : Env) (Good : List Order → Prop) (Q : World → Prop) : World → Prop
  | here {w} : Q w → Leads E Good Q w
  | through {l rest c c' o f k} : exec l c = .through c' → Leads E Good Q ⟨rest, c', o, f, k⟩ → Leads E Good Q ⟨l ++ rest, c, o, f, k⟩
  | goes {l rest c c' o f k n} : exec l c = .goes n c' → isPlace n → Leads E Good Q ⟨behind n, c', o, f, k⟩ → Leads E Good Q ⟨l ++ rest, c, o, f, k⟩
  | far {l l' rest c c' o f k r} : exec l c = .far r l' c' → Leads E Good Q ⟨.jr r :: (l' ++ rest), c', o, f, k⟩ → Leads E Good Q ⟨l ++ rest, c, o, f, k⟩
  | back {l c o f k r n} : c.reg r = place n → isPlace n → Leads E Good Q ⟨behind n, c, o, f, k⟩ → Leads E Good Q ⟨.jr r :: l, c, o, f, k⟩
  | ask {l c o k r n a} : c.reg r = E.gate → c.reg 15 = place n → isPlace n → Asks E c a → Good (o ++ a.orders) →
      (∀ c', Reply E o c a c' → Leads E Good Q ⟨behind n, c', if c'.reg 0 = 0 then o ++ a.orders else o, c'.reg 0 ≠ 0, k⟩) → Leads E Good Q ⟨.jr r :: l, c, o, false, k⟩
  | last {l c o f r} : c.reg r = E.nano → Leads E Good Q ⟨.jr r :: l, c, o, f, 0⟩
  | run {l c o f k r n b} : Backs b → c.reg r = E.nano → n ≤ 1048576 → c.reg 7 = UInt64.ofNat Rounds.INPUT → c.reg 6 = UInt64.ofNat n → c.reg 2 = UInt64.ofNat Rounds.WORK → c.reg 4 = UInt64.ofNat Rounds.TOP → c.reg 8 = UInt64.ofNat Rounds.OUTPUT → c.reg 15 = place b →
      (∀ c', Gave (E.prog (slice c.mem Rounds.INPUT n)) Rounds.OUTPUT c.mem c' → Leads E Good Q ⟨behind b, c', o, f, k⟩) → Leads E Good Q ⟨.jr r :: l, c, o, f, k + 1⟩
/-! ## Walking through it, as in proofs/Pieces.lean -/
variable {E : Env} {Good : List Order → Prop} {Q : World → Prop}
def Does (E : Env) (Good : List Order → Prop) (Q : World → Prop) (rest : List Ins) (o : List Order) (f : Bool) (k : Nat) : Out → Prop
  | .goes n c => isPlace n ∧ Leads E Good Q ⟨behind n, c, o, f, k⟩
  | .far r l c => Leads E Good Q ⟨.jr r :: (l ++ rest), c, o, f, k⟩
  | .through c => Leads E Good Q ⟨rest, c, o, f, k⟩
  | .bad => False
theorem does {l rest c o f k} (h : Does E Good Q rest o f k (exec l c)) : Leads E Good Q ⟨l ++ rest, c, o, f, k⟩ := by
  cases e : exec l c with
  | goes n c' => rw [e] at h; exact .goes e h.1 h.2
  | far r l' c' => rw [e] at h; exact .far e h
  | through c' => rw [e] at h; exact .through e h
  | bad => rw [e] at h; exact h.elim
theorem does_if {p : Prop} [Decidable p] {rest o f k a b} : Does E Good Q rest o f k (if p then a else b) ↔ (p → Does E Good Q rest o f k a) ∧ (¬p → Does E Good Q rest o f k b) := by split <;> simp [*]
theorem does_goes {rest o f k n c} : Does E Good Q rest o f k (.goes n c) ↔ isPlace n ∧ Leads E Good Q ⟨behind n, c, o, f, k⟩ := .rfl
theorem does_far {rest o f k r l c} : Does E Good Q rest o f k (.far r l c) ↔ Leads E Good Q ⟨.jr r :: (l ++ rest), c, o, f, k⟩ := .rfl
theorem does_through {rest o f k c} : Does E Good Q rest o f k (.through c) ↔ Leads E Good Q ⟨rest, c, o, f, k⟩ := .rfl
theorem does_bad {rest o f k} : Does E Good Q rest o f k .bad ↔ False := .rfl
/-- the constants as numbers -/
macro "numb" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Rounds.OUTPUT, Rounds.INPUT, Rounds.FULL, Rounds.ONE, Rounds.NEW, Rounds.NAMES, Rounds.V, Rounds.WORK, Rounds.TOP, Rounds.minus1, Nat.reduceAdd, Nat.reduceSub] $(loc)?)
macro "steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [Code.low, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil]
  try numb
  simp only [exec, Cpu.set, Cpu.put, Cpu.addr, Nat.reduceEqDiff, reduceIte]
  simp [off, sees, can, below, atLeast, equal, unequal, holds2, holds3, holds4, holds5, does_if, does_goes, does_far, does_through, does_bad, ld_same, ld_other', $ts,*]))
/-! ## `copy`: r1 bytes from r6 to r7, then on at r15 -/
def copyCode : List Ins := [.cmpi 1 0, .jcc equal 32, .ldb 0 6 0, .stb 7 0 0, .lea 6 6 1, .lea 7 7 1, .lea 1 1 Rounds.minus1, .jmp Rounds.copy]
theorem at_copy : behind Rounds.copy = copyCode ++ (behind Rounds.copy).drop copyCode.length := by decide +kernel
theorem at_32 : behind 32 = [.jr 15] ++ (behind 32).drop 1 := by decide +kernel
/-- registers 0, 1, 6 and 7 may differ -/
def Like (c c' : Cpu) : Prop := ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → c'.reg i = c.reg i
theorem copy_both {n x y L c o f k} (h15 : c.reg 15 = place L) (hL : isPlace L) (hx : (c.reg 6).toNat = x) (hy : (c.reg 7).toNat = y) (hn : (c.reg 1).toNat = n) (r : can x n) (w : can y n) (d : y ≤ x ∨ x + n ≤ y ∨ y + n ≤ x)
    (go : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → (c'.reg 7).toNat = y + n → (c'.reg 6).toNat = x + n → Leads E Good Q ⟨behind L, c', o, f, k⟩) : Leads E Good Q ⟨behind Rounds.copy, c, o, f, k⟩ := by
  induction n generalizing x y c with
  | zero =>
    have e : c.reg 1 = 0 := UInt64.toNat_inj.1 hn
    rw [at_copy]; apply does; unfold copyCode; steps [e]
    refine ⟨by decide +kernel, ?_⟩; rw [at_32]; apply does; steps []
    exact .back h15 hL (go _ (fun _ _ _ _ _ => rfl) (by show c.mem = _; simp [slice, write_nil]) (by simpa using hy) (by simpa using hx))
  | succ n ih =>
    have e : c.reg 1 ≠ 0 := fun e => by rw [e] at hn; simp at hn
    rw [at_copy]; apply does; unfold copyCode; unfold can at r w
    have r1 : 2181038080 ≤ x := by omega
    have r2 : x ≤ 2197815295 := by omega
    have w1 : 2181038080 ≤ y := by omega
    have w2 : y ≤ 2197815295 := by omega
    steps [e, hx, hy, r1, r2, w1, w2]
    refine ⟨by decide +kernel, ?_⟩
    refine ih (x := x + 1) (y := y + 1) (by exact h15) (add_nat hx 1 (by simp; omega)) (add_nat hy 1 (by simp; omega)) ?_ (by unfold can; omega) (by unfold can; omega) (by omega) ?_
    · show (c.reg 1 + 18446744073709551615).toNat = n; rw [UInt64.toNat_add, hn]; simp only [UInt64.reduceToNat]; omega
    · intro c' l m z z'; refine go c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_ (by omega) (by omega)
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega), Nat.add_comm n 1, slice_append, slice_one, ← write_append]; rfl
/-- the same from the typed words, which nobody can write -/
theorem copy_in {n x y L c o f k} (h15 : c.reg 15 = place L) (hL : isPlace L) (hx : (c.reg 6).toNat = x) (hy : (c.reg 7).toNat = y) (hn : (c.reg 1).toNat = n) (r : 0x81000000 ≤ x ∧ x + n ≤ 0x81200000) (w : can y n)
    (go : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → (c'.reg 7).toNat = y + n → Leads E Good Q ⟨behind L, c', o, f, k⟩) : Leads E Good Q ⟨behind Rounds.copy, c, o, f, k⟩ := by
  induction n generalizing x y c with
  | zero =>
    have e : c.reg 1 = 0 := UInt64.toNat_inj.1 hn
    rw [at_copy]; apply does; unfold copyCode; steps [e]
    refine ⟨by decide +kernel, ?_⟩; rw [at_32]; apply does; steps []
    exact .back h15 hL (go _ (fun _ _ _ _ _ => rfl) (by show c.mem = _; simp [slice, write_nil]) (by simpa using hy))
  | succ n ih =>
    have e : c.reg 1 ≠ 0 := fun e => by rw [e] at hn; simp at hn
    rw [at_copy]; apply does; unfold copyCode; unfold can at w
    have r1 : 2164260864 ≤ x := by omega
    have r2 : x ≤ 2166358015 := by omega
    have w1 : 2181038080 ≤ y := by omega
    have w2 : y ≤ 2197815295 := by omega
    steps [e, hx, hy, r1, r2, w1, w2]
    refine ⟨by decide +kernel, ?_⟩
    refine ih (x := x + 1) (y := y + 1) (by exact h15) (add_nat hx 1 (by simp; omega)) (add_nat hy 1 (by simp; omega)) ?_ (by omega) (by unfold can; omega) ?_
    · show (c.reg 1 + 18446744073709551615).toNat = n; rw [UInt64.toNat_add, hn]; simp only [UInt64.reduceToNat]; omega
    · intro c' l m z; refine go c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_ (by omega)
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega), Nat.add_comm n 1, slice_append, slice_one, ← write_append]; rfl
theorem copy_ok {n x y L c o f k} (h15 : c.reg 15 = place L) (hL : isPlace L) (hx : (c.reg 6).toNat = x) (hy : (c.reg 7).toNat = y) (hn : (c.reg 1).toNat = n) (r : can x n) (w : can y n) (d : y ≤ x ∨ x + n ≤ y ∨ y + n ≤ x)
    (go : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → (c'.reg 7).toNat = y + n → Leads E Good Q ⟨behind L, c', o, f, k⟩) : Leads E Good Q ⟨behind Rounds.copy, c, o, f, k⟩ :=
  copy_both h15 hL hx hy hn r w d fun c' l m z _ => go c' l m z
end Carry
