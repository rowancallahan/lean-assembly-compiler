-- SPDX-License-Identifier: GPL-2.0-only
import Level
/-! # What is to be proved about the step into ring 3 and back
First the statements, each as a definition. Proved here are only the first two, `up_ours` and `lands_ours`. The others wait, and so do two things that each of them needs: tables that meet `Good`, and tables with a mistake for which it is false. See README.md. -/
set_option autoImplicit false
namespace Level
variable {U : Type}
/-! ## Our tables -/
/-- where our things lie: the 256 pieces of 16 bytes at which the gates point, and the end of the stack for the way up -/
structure Ours where
  (stubs stack : Nat)
/-- **the tables as our code has made them**, seen through the page tables that are loaded: all of it is there for ring 0; gate `n` leads to piece `n`, only 128 is open to ring 3; the code segment 8 is one of ring 0; the task state has our stack. (nano's `boxgates` makes such tables; its theorems `gates`, `seg_word` and `task_state` say it of the bytes) -/
structure Good (o : Ours) (s : State U) : Prop where
  gates : ∀ (n : Nat), n < 256 → gate s n = ⟨o.stubs + 16 * n, 8, 0, 14, if n = 128 then 3 else 0, true⟩
  gatesThere : ∀ (n : Nat), n < 256 → s.there (s.rights.idt + 16 * n) 16 = true
  gatesAll : s.rights.idtLast = 4095
  code : line s 8 = 0x00AF9B000000FFFF
  codeThere : s.there (s.rights.gdt + 8) 8 = true
  lines : 15 ≤ s.rights.gdtLast
  task : (s.rights.tssLast = 103) ∧ (s.there (s.rights.tss + 4) 8 = true) ∧ (s.read (s.rights.tss + 4) = o.stack)
  stack : (o.stack % 16 = 0) ∧ (48 ≤ o.stack) ∧ (s.there (o.stack - 48) 48 = true)
  stubs : o.stubs + 4096 ≤ 2 ^ 47
/-! ## The statements -/
/-- **1. Ring 3 stays ring 3 until a trap, and a trap lands only at our addresses**, in ring 0, with interrupts off, on our stack; and no step changes a register of `Rights` -/
def ClaimUp (o : Ours) (P : Nat → State U → State U) : Prop := ∀ (s t : State U), Good o s → s.ring = 3 → Step P s t →
  (t.rights = s.rights) ∧ ((t.ring = 3) ∨ ((t.at'.cs = 8) ∧ (∃ n, (n < 256) ∧ (t.at'.rip = o.stubs + 16 * n)) ∧ (bit 9 t.at'.flags = false) ∧ (t.at'.rsp = o.stack - 40 ∨ t.at'.rsp = o.stack - 48)))
/-- **2. The way up is always open**: whatever the reason, the processor finds its way to our code; and `int n` does so with 128 only: with any other number it is the fault 13, which finds its way, too -/
def ClaimLands (o : Ours) (s : State U) : Prop := ∀ (n rip : Nat), n < 256 → (∀ (code : Option Nat), ∃ t, trap s .other n rip code = .goes t) ∧ (if n = 128 then ∃ t, trap s .asked n rip none = .goes t else trap s .asked n rip none = .fault 13 (8 * n + 2))
/-- **3. No byte outside of its pages changes**: only what the page tables let ring 3 write, and 48 bytes of our stack -/
def ClaimWrites (o : Ours) (P : Nat → State U → State U) : Prop := ∀ (s t : State U), Good o s → s.ring = 3 → Step P s t → ∀ (q : Nat),
  (¬ ∃ a p, (translate s.mem s.rights.cr3 a = some p) ∧ (p.place = q) ∧ (((p.user = true) ∧ (p.write = true)) ∨ (o.stack - 48 ≤ a ∧ a < o.stack))) → t.mem q = s.mem q
/-- two machines that ring 3 cannot tell apart: the same registers and page tables, and the same bytes where it may read -/
def Alike (s t : State U) : Prop := (t.at' = s.at') ∧ (t.others = s.others) ∧ (t.rights = s.rights) ∧ (∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a) ∧
  (∀ (a : Nat) (p : Page), translate s.mem s.rights.cr3 a = some p → p.user = true → t.mem p.place = s.mem p.place)
/-- **4. It can read nothing outside of them**: from two such machines, the same instruction with the same `x` from outside leads to two such machines -/
def ClaimBlind (o : Ours) (P : Nat → State U → State U) : Prop := ∀ (x : Nat) (s t : State U), Good o s → Good o t → s.ring = 3 → Alike s t → Alike (P x s) (P x t)
/-- **5. There and back**: after `iretq` with the frame `f` the program is at `f`, with all else as it was; and a trap puts the five numbers where `iretq` would find them: so `iretq` right after a trap leads back to where the program was, but for `rip`, which is the one that the trap was given -/
def ClaimBack (U : Type) (o : Ours) : Prop := ∀ (s t u : State U) (n rip : Nat), Good o s → s.ring = 3 → plain { s.at' with rip := rip } = true → loaded s.at'.flags = s.at'.flags →
  s.at'.cs = 0x23 → s.at'.ss = 0x1B → line s 0x23 = 0x00AFFB000000FFFF → line s 0x1B = 0x00CFF3000000FFFF → named s 0x23 = true → s.there (s.rights.gdt + 0x18) 16 = true →
  n < 256 → trap s .other n rip none = .goes t → iretq t = .goes u → (u.at' = { s.at' with rip := rip }) ∧ (u.others = s.others) ∧ (u.rights = s.rights)
/-! ## Proved: the first two -/
theorem code_line : (isCode 0x00AF9B000000FFFF = true) ∧ (conforming 0x00AF9B000000FFFF = false) ∧ (present 0x00AF9B000000FFFF = true) ∧ (long 0x00AF9B000000FFFF = true) ∧ (marked 0x00AF9B000000FFFF = true) ∧ (ringOf 0x00AF9B000000FFFF = 0) := by decide
theorem write_rights (s : State U) (a : Nat) (l : List UInt8) : (s.write a l).rights = s.rights := rfl
/-- what a trap does with our tables -/
theorem trap_good {o : Ours} {s : State U} (G : Good o s) (r : s.ring = 3) (why : Cause) (n rip : Nat) (code : Option Nat) (hn : n < 256) (open' : why = .asked → n = 128) :
    ∃ m, trap s why n rip code = .goes { s with mem := m, at' := ⟨o.stubs + 16 * n, 8, entered s.at'.flags, o.stack - 8 * (5 + code.toList.length), 0⟩ } := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := code_line
  obtain ⟨t1, t2, t3⟩ := G.task; obtain ⟨k1, k2, k3⟩ := G.stack; have st := G.stubs
  have ga : ¬ (why = .asked ∧ (if n = 128 then 3 else 0) < 3) := fun ⟨a, b⟩ => by rw [ite_eq_left (open' a)] at b; omega
  have nm : named s 8 = true := by have := G.lines; unfold named; simp only [show bit 2 8 = false from by decide]; simp; omega
  have can : canonical (o.stubs + 16 * n) = true := by unfold canonical; simp; omega
  have top : o.stack / 16 * 16 = o.stack := by omega
  refine ⟨(s.write (o.stack - 8 * ([s.at'.ss, s.at'.rsp, s.at'.flags, s.at'.cs, rip] ++ code.toList).length) (([s.at'.ss, s.at'.rsp, s.at'.flags, s.at'.cs, rip] ++ code.toList).reverse.flatMap bytes)).mem, ?_⟩
  unfold trap; simp only [G.gates n hn, G.gatesAll, G.gatesThere n hn, G.code, G.codeThere, nm, c1, c2, c3, c4, c5, c6, r, t1, t2, t3, k3, can, top]
  rw [ite_eq_right (by omega)]; simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, false_and, and_false, or_false, false_or, ite_eq_right ga, G.codeThere]
  simp [State.write]; simp [t2, t3, top, k3, Nat.not_lt.2 k2]; omega
theorem lands_ours {o : Ours} {s : State U} (G : Good o s) (r : s.ring = 3) : ClaimLands o s := fun n rip hn => by
  refine ⟨fun code => ?_, ?_⟩
  · obtain ⟨m, h⟩ := trap_good G r .other n rip code hn (fun e => by cases e); exact ⟨_, h⟩
  · split
    · rename_i e; obtain ⟨m, h⟩ := trap_good G r .asked n rip none hn (fun _ => e); exact ⟨_, h⟩
    · rename_i e; unfold trap; simp only [G.gates n hn, G.gatesAll, G.gatesThere n hn, r, ite_eq_right e]; rw [ite_eq_right (by omega)]; simp
theorem entered_off (f : Nat) : bit 9 (entered f) = false := by
  have h : (f &&& 0x3CBCFF).testBit 9 = false := by rw [Nat.testBit_and, show Nat.testBit 0x3CBCFF 9 = false by decide, Bool.and_false]
  unfold entered bit; rw [Nat.testBit_eq_decide_div_mod_eq] at h; exact h
theorem up_ours (o : Ours) {P : Nat → State U → State U} (k : Own P) : ClaimUp o P := fun s t G r st => by
  have goes : ∀ {why : Cause} {n rip : Nat} {code : Option Nat}, (code.toList.length ≤ 1) → n < 256 → (why = .asked → n = 128) → trap s why n rip code = .goes t → (t.rights = s.rights) ∧ ((t.ring = 3) ∨ ((t.at'.cs = 8) ∧ (∃ n, (n < 256) ∧ (t.at'.rip = o.stubs + 16 * n)) ∧ (bit 9 t.at'.flags = false) ∧ (t.at'.rsp = o.stack - 40 ∨ t.at'.rsp = o.stack - 48))) := fun {why n rip code} l hn a h => by
    obtain ⟨m, e⟩ := trap_good G r why n rip code hn a; rw [e] at h; cases h
    exact ⟨rfl, .inr ⟨rfl, ⟨n, hn, rfl⟩, entered_off _, by dsimp only; omega⟩⟩
  cases st with
  | own x _ => exact ⟨k.rights x s r, .inl (k.ring x s r)⟩
  | asked n _ hn h =>
    by_cases e : n = 128
    · exact goes (by simp) hn (fun _ => e) h
    · have := ((lands_ours G r) n (s.at'.rip + 2) hn).2; rw [ite_eq_right e] at this; rw [this] at h; cases h
  | other n code _ hn h => exact goes (by cases code <;> simp) hn (fun e => by cases e) h
end Level
