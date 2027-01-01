-- SPDX-License-Identifier: GPL-2.0-only
import SandCalls
import Stops
/-! # The sandbox's base on Kraken's model of x86-64 -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
variable [P : Progs]
section
variable [F : Firm]
/-- the window that `memOf` shows of BOSS -/
theorem mem_same {s s' : X86KState} (h : ∀ (a : BitVec 64), s'.core.data.dmem[a]? = s.core.data.dmem[a]?) : memOf s' = memOf s := by funext a; unfold memOf; simp only [h]
/-- **a call of a program of nano**: it comes back to the label `back`, and what it has done is `Ran` -/
theorem called {s : X86KState} {src : Nat → List UInt8} {comp : Nat → CompiledA} {c : Cpu} {k n o : Nat} (h : Room s) (hP : Programs P src comp s.code) (hk : k < 6) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (pc : UInt64.ofBitVec s.core.pc.toBitVec = P.at' k) (C : Called c n o) :
    ∃ s', (Runs x86K s s') ∧ (s'.code = s.code) ∧ (Is s' (behind Code.back) (cpuOf s')) ∧ (Ran k n o c (cpuOf s')) := by
  obtain ⟨sc, lm⟩ := started h hP hk r m pc C
  have cp := C.place; simp only [num_W, num_REC] at cp
  have oo : (UInt64.ofNat o).toNat = o := un _ (by omega)
  have lo := hP.low k hk; have hi := hP.high k hk
  generalize hs0 : alone s (P.at' k).toNat (comp k).code.length = s0 at sc lm
  have P0 : Part.Of (fun _ => none) s0 s := by
    subst hs0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a b g => (by change (if _ then _ else _) = _ at g; split at g; exact g; cases g), fun a => by simp [alone]⟩
  have O := C_outcome_release_x86K (src k) (comp k) _ s0 _ ⟨hP.made k hk, sc, lm⟩
  -- what holds after every end: the memory outside the work memory and the output `l` is as before
  have fin : ∀ (s1 : X86KState) (l : List UInt8), l.length ≤ 2097152 → Runs x86K s0 s1 → (x86K.observe s1).programCounter = Sand.place Code.back → readMemory (x86K.observe s1) (UInt64.ofNat o) l.length = some l →
      (∀ a, Outside a (UInt64.ofNat o, l.length) → Outside a (UInt64.ofNat WORK, Code.TOP - WORK) → (x86K.observe s1).memory a = (x86K.observe s0).memory a) →
      ∃ s', (Runs x86K s s') ∧ (s'.code = s.code) ∧ (Is s' (behind Code.back) (cpuOf s')) ∧ (∀ (i : Nat), (i < WORK ∨ Code.W ≤ i) → (cpuOf s').mem i = Base.write c.mem o l i) ∧ (∀ k < 16, (cpuOf s').reg k = (x86K.observe s1).register k) := by
    intro s1 l len e1 e2 e3 e4
    obtain ⟨s', g1, g2, g3, g4, g5⟩ := P0.runs e1
    have dm1 : ∀ a : BitVec 64, s'.core.data.dmem[a]? = s1.core.data.dmem[a]? := fun a => by rw [g2.data a]; simp
    have d0 : ∀ a : BitVec 64, s0.core.data.dmem[a]? = s.core.data.dmem[a]? := fun a => by subst hs0; rfl
    have R' : Room s' := ⟨fun x hx i q => by rw [g4]; exact h.base x hx i q, fun a q => by rw [dm1, g5, d0]; exact h.own a q⟩
    -- a byte that the program has not written
    have old : ∀ (a : Nat), a < 2684354560 → (a < o ∨ o + l.length ≤ a) → (a < WORK ∨ Code.W ≤ a) → s1.core.data.dmem[BitVec.ofNat 64 a]? = s.core.data.dmem[BitVec.ofNat 64 a]? := fun a hl out w => by
      by_cases ow : Own a
      · have cn : s1.code (UInt64.ofNat a) = none := by rw [g3]; subst hs0; exact (shows h ⟨lo.1, hi⟩ ow).2.1
        have ob : (x86K.observe s1).memory (UInt64.ofNat a) = s1.core.data.dmem[BitVec.ofNat 64 a]? := by show (match s1.code _ with | some b => some b | none => _) = _; rw [cn]; rfl
        have an := un a (by omega)
        rw [← ob, e4 _ (by unfold Outside; rw [an]; dsimp only; rw [oo]; omega) (by unfold Outside; rw [an, un WORK (by decide)]; simp only [num_WORK, num_TOP, num_W] at *; omega)]
        subst hs0; rw [(shows h ⟨lo.1, hi⟩ ow).1]
      · have n1 : s1.core.data.dmem[BitVec.ofNat 64 a]? = none := by rw [← Option.not_isSome_iff_eq_none, g5, d0, h.own a (by omega)]; exact ow
        have n0 : s.core.data.dmem[BitVec.ofNat 64 a]? = none := by rw [← Option.not_isSome_iff_eq_none, h.own a (by omega)]; exact ow
        rw [n1, n0]
    have low := F.low
    refine ⟨s', g1, g4, land R' (by decide +kernel) (by rw [g2.pc]; exact e2), fun a w => ?_, fun k hk => ?_⟩
    · show memOf s' a = _; rw [← m]; unfold memOf Base.write
      by_cases hl : Mine a
      · simp only [hl, if_true]; simp only [Mine, num_LIMIT] at hl; rw [dm1]
        by_cases q : (o ≤ a) ∧ (a < o + l.length)
        · rw [if_pos q]; have ow : Own a := C.own a (.inr (.inl (by omega)))
          have cn : s1.code (UInt64.ofNat a) = none := by rw [g3]; subst hs0; exact (shows h ⟨lo.1, hi⟩ ow).2.1
          have ob : (x86K.observe s1).memory (UInt64.ofNat a) = s1.core.data.dmem[BitVec.ofNat 64 a]? := by show (match s1.code _ with | some b => some b | none => _) = _; rw [cn]; rfl
          have := cb l o _ e3 (a - o) (by omega); rw [show o + (a - o) = a by omega, ob] at this; rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a - o < l.length by omega)]
        · rw [if_neg q, old a hl.2 (by omega) w]
      · simp only [hl, if_false]; simp only [Mine, num_START, num_LIMIT] at hl; rw [if_neg (show ¬ (o ≤ a ∧ a < o + l.length) by omega)]
        have bo : Sys.BOS = 536870912 := rfl
        exact ite_congr rfl (fun g => by nums at g; rw [bo] at g; rw [dm1, old _ (by nums; omega) (by nums; omega) (by nums; simp only [num_WORK]; omega)]) fun _ => rfl
    · show rg s'.core.data k = (if k < 16 then _ else _); rw [if_pos hk]; unfold rg; rw [g2.regs]
  -- it gave up: then rdi is not 0, and nothing has changed but its work memory
  have none' : ∀ (s1 : X86KState) (st : UInt64), StopsWith x86K st s0 (callOf n o) s1 → (st = 0xFFFFFFFFFFFFFFFF ∨ st = 0xFFFFFFFFFFFFFFFE) → ∃ s', (Runs x86K s s') ∧ (s'.code = s.code) ∧ (Is s' (behind Code.back) (cpuOf s')) ∧ (Ran k n o c (cpuOf s')) := by
    intro s1 st ⟨e1, e2, e3, e4, e5, _⟩ hst
    obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 [] (by simp) e1 e2 rfl (fun a _ w => e5 a w)
    refine ⟨s', a1, a2, a3, fun _ i w => (a4 i w).trans (by rw [write_nil]), fun z => ?_⟩
    rw [a5 7 (by decide)] at z; change (x86K.observe s1).register 7 = _ at e3; rw [e3] at z; rcases hst with rfl | rfl <;> exact absurd z (by decide)
  have small : ¬ 2 ^ 20 < (Base.slice c.mem Code.W n).length := by have := C.small; simp [Base.slice]; omega
  by_cases room : Code.TOP - WORK < memoryNeeded (comp k) (Base.slice c.mem Code.W n)
  · obtain ⟨s1, e⟩ := O.1 room; exact none' s1 _ e (.inl rfl)
  · obtain ⟨p, hp⟩ := parsed (hP.made k hk)
    obtain ⟨O1, O2⟩ := O.2 (Nat.le_of_not_lt room) p hp
    rcases hs : Sem κC p (Base.slice c.mem Code.W n) with e | l
    · cases e with
      | cap => obtain ⟨s1, e⟩ := O1 hs; exact none' s1 _ e (.inr rfl)
      | stuck => exact absurd hs (sem_not_stuck hp κC _)
    · obtain ⟨len, O3⟩ := O2 l hs
      obtain ⟨s1, e1, e2, e3, e4, e5, e6, _⟩ := O3 len
      obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 l len e1 e2 e4 e6
      have hl : l = P.sem k (Base.slice c.mem Code.W n) := hP.sem k hk _ l (by rw [semOf, if_neg (fun q => q.elim small room), hp]; simp only [hs])
      subst hl; exact ⟨s', a1, a2, a3, fun z i w => (a4 i w).trans (by
        have r7 : (cpuOf s').reg 7 = if P.sem k (Base.slice c.mem Code.W n) = [] then 1 else 0 := (a5 7 (by decide)).trans e3
        by_cases y : P.sem k (Base.slice c.mem Code.W n) = []
        · rw [y, write_nil]
        · rw [if_neg y] at r7; exact absurd r7 z), fun _ => ⟨fun _ => by have : (callOf n o).outputLength = 2097152 := rfl; omega, (a5 6 (by decide)).trans (e5.trans (by simp)), a4⟩⟩
end
/-! ## The whole machine: the processor with its memory, the disks, and behind two addresses the firmware and ring.S -/
section
variable [B : Boots]
structure Real where
  cpu : X86KState
  disks : Disks
def pcOf (s : X86KState) : UInt64 := UInt64.ofBitVec s.core.pc.toBitVec
/-- a call comes back to the address in register 15; the code stays, and the memory that is there stays there -/
structure Comes (s s' : X86KState) : Prop where
  back : pcOf s' = rg s.core.data 15
  code : s'.code = s.code
  there : ∀ (x : BitVec 64), (s'.core.data.dmem[x]?).isSome = (s.core.data.dmem[x]?).isSome
/-- **the gate to the firmware is assumed, not proved**: what comes of a call is what `Reply` (proofs/Disks.lean) says, and for the calls of the start `Gives` (proofs/Began.lean); those change no disk -/
structure Gate (r r' : Real) : Prop where
  comes : Comes r.cpu r'.cpu
  reply : Reply r.disks (cpuOf r.cpu) r'.disks (cpuOf r'.cpu)
  gives : Gives (cpuOf r.cpu) (cpuOf r'.cpu)
  still : Wants (cpuOf r.cpu) → r'.disks = r.disks
/-- the question to `enter` of ring.S: the context in the window, the page tables at their real address -/
def Question (a b : Nat) (c : Cpu) : Prop := (c.reg 1 = UInt64.ofNat (Code.W + a)) ∧ (c.reg 2 = UInt64.ofNat (Code.W + b) + B.add) ∧ (a + 1024 ≤ Code.OWN) ∧ (b + 16384 ≤ Code.OWN)
/-- **so are the two entries of ring.S**: at BOSS `enter`, which lets a process run (`Back`), at BOSS + 16 `begin`, which leaves our memory alone. **How to read the memory:** the real one, but without the five bits that the processor sets in BOSS by itself (`busy`, and four times `accessed`: `State` in proofs/Rounds.lean); with them `Boxed` would be false at the first program. -/
structure Enter (s s' : X86KState) : Prop where
  comes : Comes s s'
  done : ∀ (a b : Nat), Question a b (cpuOf s) → ∃ (m9 : Sys.Mem), Back a b (cpuOf s) (cpuOf s') m9
structure Begun (s s' : X86KState) : Prop where
  comes : Comes s s'
  mem : memOf s' = memOf s
/-- one step: an instruction, or a call -/
inductive Next : Real → Real → Prop
  | instr {s s' : X86KState} {d : Disks} : x86K.step s = some s' → Next ⟨s, d⟩ ⟨s', d⟩
  | gate {r r' : Real} : pcOf r.cpu = B.gate → Gate r r' → Next r r'
  | enter {s s' : X86KState} {d : Disks} : pcOf s = B.boss → Enter s s' → Next ⟨s, d⟩ ⟨s', d⟩
  | begun {s s' : X86KState} {d : Disks} : pcOf s = B.boss + 16 → Begun s s' → Next ⟨s, d⟩ ⟨s', d⟩
/-- **a run**: `p 0`, `p 1`, .. `p n`, each one step after the one before -/
def Path (n : Nat) (p : Nat → Real) : Prop := ∀ (k : Nat), k < n → Next (p k) (p (k + 1))
/-- in each state of the run `A` holds; or it comes to a state of this same run in which `E` holds, and `A` in all before it -/
def Until (n : Nat) (p : Nat → Real) (A E : Real → Prop) : Prop := (∀ (k : Nat), k ≤ n → A (p k)) ∨ (∃ (m : Nat), (m ≤ n) ∧ (E (p m)) ∧ (∀ (k : Nat), k < m → A (p k)))
/-- **it does nothing that it must not**: Kraken has a next step (it has none for an access to memory that is not there, a fault, or bytes that are no instruction), or it is at one of the three addresses, with a question that the assumptions speak of. `W`: the questions of the start may come, too -/
def Alive [S : Scope] (W : Prop) (r : Real) : Prop := (∃ s', x86K.step r.cpu = some s') ∨ ((pcOf r.cpu = B.gate) ∧ ((Asks S.may S.put (cpuOf r.cpu)) ∨ (W ∧ Wants (cpuOf r.cpu)))) ∨ ((pcOf r.cpu = B.boss) ∧ (∃ (a b : Nat), Question a b (cpuOf r.cpu))) ∨ (pcOf r.cpu = B.boss + 16)
/-- from here the machine comes to `Q`, whatever the firmware and the processes do -/
inductive Goes [S : Scope] (W : Prop) (Q : Real → Prop) : Real → Prop
  | here {r : Real} : Q r → Goes W Q r
  | instr {s s' : X86KState} {d : Disks} : x86K.step s = some s' → Goes W Q ⟨s', d⟩ → Goes W Q ⟨s, d⟩
  | gate {r : Real} : pcOf r.cpu = B.gate → ((Asks S.may S.put (cpuOf r.cpu)) ∨ (W ∧ Wants (cpuOf r.cpu))) → (∀ (r' : Real), Gate r r' → Goes W Q r') → Goes W Q r
  | enter {s : X86KState} {d : Disks} : pcOf s = B.boss → (∃ (a b : Nat), Question a b (cpuOf s)) → (∀ (s' : X86KState), Enter s s' → Goes W Q ⟨s', d⟩) → Goes W Q ⟨s, d⟩
  | begun {s : X86KState} {d : Disks} : pcOf s = B.boss + 16 → (∀ (s' : X86KState), Begun s s' → Goes W Q ⟨s', d⟩) → Goes W Q ⟨s, d⟩
variable [S : Scope] {W : Prop}
theorem Goes.runs {Q : Real → Prop} {s s' : x86K.State} {d : Disks} (e : Runs x86K s s') (g : Goes W Q ⟨s', d⟩) : Goes W Q ⟨s, d⟩ := by
  induction e with
  | stop => exact g
  | step e _ ih => exact .instr e (ih g)
/-! ### What the short processor does, Kraken does -/
theorem runs_code {s s' : x86K.State} (e : Runs x86K s s') : s'.code = s.code := by
  obtain ⟨_, _, _, h, _⟩ := (Part.Of.runs (rest := fun _ => none) (S := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ => by simp⟩ e); exact h
theorem moved {s s' : X86KState} (R : Room s) (e : s'.code = s.code) (e2 : s'.core.data = s.core.data) : Room s' := ⟨fun x hx i hi => by rw [e]; exact R.base x hx i hi, by rw [e2]; exact R.own⟩
theorem Comes.room {s s' : X86KState} (h : Comes s s') (R : Room s) : Room s' := ⟨fun x hx i hi => by rw [h.code]; exact R.base x hx i hi, fun x hx => by rw [h.there]; exact R.own x hx⟩
/-- what the registers and the memory say, `cpuOf` says -/
structure Like (c d : Cpu) : Prop where
  reg : ∀ (k : Nat), k < 16 → c.reg k = d.reg k
  mem : c.mem = d.mem
theorem carry_leads {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} (hP : Programs P src comp C) {Q : Real → Prop} {U : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (L : Leads U l c) :
    ∀ (s : X86KState) (d : Disks), Is s l c → s.code = C → (∀ (s' : X86KState) (l' : List Ins) (c' : Cpu), U l' c' → Is s' l' c' → s'.code = C → Goes W Q ⟨s', d⟩) → Goes W Q ⟨s, d⟩ := by
  induction L with
  | now q => exact fun s d h e k => k s _ _ q h e
  | through e _ ih =>
    intro s d h hc k; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this
    exact .runs e1 (ih s' d e2 ((runs_code e1).trans hc) k)
  | goes e pl _ ih =>
    intro s d h hc k; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this pl
    exact .runs e1 (ih s' d e2 ((runs_code e1).trans hc) k)
  | back e pl _ ih =>
    intro s d h hc k; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    have I := land R pl (e4.trans e)
    exact .instr e1 (ih s' d ⟨R, I.code, fun k hk => by rw [e3]; exact h.regs k hk, by unfold memOf; rw [e3]; exact h.mem, by unfold Flags; rw [e3]; exact h.flags⟩ (e2.trans hc) k)
  | @run r l c k n o hk hn e e7 e6 e2' e4' e8 ho e15 _ ih =>
    intro s d h hc kk; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    obtain ⟨s2, g1, g2, g3, g4⟩ := called R (by rw [e2, hc]; exact hP) hk (c := c) (fun k hk => by rw [e3]; exact h.regs k hk) (by unfold memOf; rw [e3]; exact h.mem) (e4.trans e) ⟨hn, e7, e6, e2', e4', e8, by split at ho; exact .inr ho; exact .inl ho, e15⟩
    exact .instr e1 (.runs g1 (ih (cpuOf s2) g4 s2 d g3 (g2.trans (e2.trans hc)) kk))
/-- the calls, asked with a state that says the same -/
theorem Like.reply {c c2 c' : Cpu} {d d' : Disks} (e : Like c c2) (h : Reply d c2 d' c') : Reply d c d' c' := by
  have r0 := e.reg 0 (by decide); have r1 := e.reg 1 (by decide); have r2 := e.reg 2 (by decide); have r8 := e.reg 8 (by decide); have r9 := e.reg 9 (by decide); have r10 := e.reg 10 (by decide); have r15 := e.reg 15 (by decide); have m := e.mem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  unfold Flushing at h5; unfold Calls at h1 h2; simp only [← r0, ← r1, ← r2, ← r8, ← r9, ← r10, ← r15, ← m] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
theorem Like.asks {R W : Nat → Nat → Prop} {c c2 : Cpu} (e : Like c c2) (h : Asks R W c) : Asks R W c2 := by
  have r0 := e.reg 0 (by decide); have r1 := e.reg 1 (by decide); have r2 := e.reg 2 (by decide); have r8 := e.reg 8 (by decide); have r9 := e.reg 9 (by decide); have r10 := e.reg 10 (by decide); have r15 := e.reg 15 (by decide); have m := e.mem
  cases h with
  | read i q h1 h2 h3 => unfold Calls at h1; rw [m, r1, r2, r8, r9, r10] at h1; rw [r0] at h2; exact .read i q h1 h2 h3
  | write i q h1 h2 h3 => unfold Calls at h1; rw [m, r1, r2, r8, r9, r10] at h1; rw [r0] at h2; exact .write i q h1 h2 h3
  | handle x h1 h2 h3 => rw [r0] at h1; rw [r8] at h2; exact .handle x h1 h2 h3
  | copy x n h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r8] at h3; exact .copy x n h1 h2 h3 h4
  | give a b n h1 h2 h3 h4 h5 h6 h7 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; exact .give a b n h1 h2 h3 h4 h5 h6 h7
  | wait h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; exact .wait h1 h2 h3 h4
  | stroke h1 h2 h3 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; exact .stroke h1 h2 h3
  | say h1 h2 => rw [r0] at h1; rw [r1] at h2; exact .say h1 h2
  | colour h1 h2 => rw [r0] at h1; rw [r1] at h2; exact .colour h1 h2
  | flush n l h1 h2 h3 => rw [r15] at h2; rw [m] at h3; exact .flush n l h1 h2 h3
  | forward n h1 h2 => rw [r0] at h2; exact .forward n h1 h2
theorem Like.gives {c c2 c' : Cpu} (e : Like c c2) (h : Gives c2 c') : Gives c c' := by
  have r0 := e.reg 0 (by decide); have r1 := e.reg 1 (by decide); have r2 := e.reg 2 (by decide); have r8 := e.reg 8 (by decide); have r9 := e.reg 9 (by decide); have r10 := e.reg 10 (by decide); have r15 := e.reg 15 (by decide); have m := e.mem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  unfold Flushing at h1; simp only [← r0, ← r1, ← r2, ← r8, ← r9, ← r10, ← r15, ← m] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
theorem Like.wants {c c2 : Cpu} (e : Like c c2) (h : Wants c) : Wants c2 := by
  have r0 := e.reg 0 (by decide); have r1 := e.reg 1 (by decide); have r2 := e.reg 2 (by decide); have r8 := e.reg 8 (by decide); have r9 := e.reg 9 (by decide); have r10 := e.reg 10 (by decide); have m := e.mem
  cases h with
  | look a n h1 h2 h3 h4 h5 => rw [r0] at h1; rw [r1] at h2; rw [r8] at h3; rw [r2] at h4; exact .look a n h1 h2 h3 h4 h5
  | peek x n h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r8] at h3; exact .peek x n h1 h2 h3 h4
  | dog h1 h2 h3 h4 h5 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; rw [r9] at h5; exact .dog h1 h2 h3 h4 h5
  | clear h1 h2 => rw [r0] at h1; rw [r1] at h2; exact .clear h1 h2
  | room h1 h2 h3 h4 h5 h6 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; rw [r9] at h5; rw [m] at h6; exact .room h1 h2 h3 h4 h5 h6
  | zero h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; exact .zero h1 h2 h3 h4
  | put h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; exact .put h1 h2 h3 h4
  | note h1 => rw [r0] at h1; exact .note h1
  | stall h1 h2 => rw [r0] at h1; rw [r1] at h2; exact .stall h1 h2
  | devs h1 h2 h3 h4 h5 h6 h7 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [m] at h4; rw [r8] at h5; rw [r9] at h6; rw [r10] at h7; exact .devs h1 h2 h3 h4 h5 h6 h7
  | open' i h1 h2 h3 h4 h5 h6 => rw [r0] at h2; rw [r1] at h3; rw [r2] at h4; rw [m] at h5; rw [r8] at h6; exact .open' i h1 h2 h3 h4 h5 h6
  | ask x h1 h2 h3 => rw [r0] at h1; rw [r8] at h2; exact .ask x h1 h2 h3
theorem Is.like {s : X86KState} {l : List Ins} {c : Cpu} (h : Is s l c) : Like c (cpuOf s) := ⟨fun k hk => (h.regs k hk).symm, h.mem.symm⟩
/-- the jump to one of the three addresses -/
theorem to_far {s : X86KState} {l : List Ins} {c : Cpu} {r n : Nat} {C : UInt64 → Option UInt8} (h : Is s (.jr r :: l) c) (hc : s.code = C) (e15 : c.reg 15 = place n) (pl : isPlace n) :
    ∃ s', (x86K.step s = some s') ∧ (pcOf s' = c.reg r) ∧ (Like c (cpuOf s')) ∧ (∀ (s2 : X86KState), Comes s' s2 → (Is s2 (behind n) (cpuOf s2)) ∧ (s2.code = C)) := by
  obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
  have R : Room s' := moved h.room e2 e3
  have L : Like c (cpuOf s') := ⟨fun k hk => by show _ = rg s'.core.data k; rw [e3]; exact (h.regs k hk).symm, by show _ = memOf s'; unfold memOf; rw [e3]; exact h.mem.symm⟩
  exact ⟨s', e1, e4, L, fun s2 K => ⟨land (K.room R) pl (K.back.trans ((L.reg 15 (by decide)).symm.trans e15)), K.code.trans (e2.trans hc)⟩⟩
/-- 8 bytes to BOSS, behind the window that is seen of it: nothing changes for us -/
theorem far_st {s : X86KState} {b n r : Nat} {l : List Ins} {c : Cpu} (h : Is s (.st b n r :: l) c) (lo : B.boss.toNat + 0xA000 ≤ c.addr b n) (hi : c.addr b n + 8 ≤ B.boss.toNat + 0x21000) :
    ∃ s', (x86K.step s = some s') ∧ (s'.code = s.code) ∧ (Is s' l { c with cmp := none }) := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch
  simp only [fine, decide_eq_true_eq] at ok; have low := B.boss_low
  have own : ∀ (k : Nat), k < 8 → Own (c.addr b n + k) := fun k hk => .inr (.inr ⟨by show B.boss.toNat ≤ _; omega, by show _ < B.boss.toNat + _; omega⟩)
  have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; rfl
  obtain ⟨s', e, e1, e2, e3, e4⟩ := i_store s r b n.toUInt64 ok.1 ok.2.1 (fun k hk => by
    rw [e0, addr_nat (a := c.addr b n) rfl]; exact (h.room.own _ (by omega)).2 (own k hk)) hf
  have m : ∀ (x : Nat), x < 2 ^ 64 → ¬ (c.addr b n ≤ x ∧ x < c.addr b n + 8) → s'.core.data.dmem[BitVec.ofNat 64 x]? = s.core.data.dmem[BitVec.ofNat 64 x]? := fun x hx o => by
    have ins := inside x hx (c.reg b + off n) 8 rfl (by show c.addr b n + 8 < _; omega)
    rw [e4, store8_get, e0]; split
    · rename_i g; rw [ins] at g; exact absurd g o
    · rfl
  have some' : ∀ (x : Nat), x < 2 ^ 64 → (c.addr b n ≤ x ∧ x < c.addr b n + 8) → (s'.core.data.dmem[BitVec.ofNat 64 x]?).isSome := fun x hx o => by
    have ins := inside x hx (c.reg b + off n) 8 rfl (by show c.addr b n + 8 < _; omega)
    rw [e4, store8_get, e0, if_pos (by rw [ins]; exact o)]; rfl
  refine ⟨s', e, e1, ⟨⟨fun x hx i hi => by rw [e1]; exact h.room.base x hx i hi, fun x hx => ?_⟩, ⟨_, _, q, by rw [e2, hp]; exact (Int64.ofNat_add ..).symm⟩, fun k hk => ?_, ?_, fun a b h => by cases h⟩⟩
  · by_cases o : c.addr b n ≤ x ∧ x < c.addr b n + 8
    · exact ⟨fun _ => by have := own (x - c.addr b n) (by omega); rwa [show c.addr b n + (x - c.addr b n) = x by omega] at this, fun _ => some' x hx o⟩
    · rw [m x hx o]; exact h.room.own x hx
  · have : rg s'.core.data k = rg s.core.data k := by unfold rg; rw [e3]
    rw [this, h.regs k hk]
  · show _ = c.mem; rw [← h.mem]; funext x; unfold memOf
    by_cases hx : Mine x
    · simp only [hx, if_true]; simp only [Mine, num_START, num_LIMIT] at hx; rw [m x (by omega) (by omega)]
    · simp only [hx, if_false]
      have bo : Sys.BOS = 536870912 := rfl
      exact ite_congr rfl (fun g => by nums at g; rw [bo] at g; rw [m _ (by nums; show B.boss.toNat + _ < _; omega) (by nums; rw [bo]; show ¬ (_ ≤ B.boss.toNat + _ ∧ B.boss.toNat + _ < _); omega)]) fun _ => rfl
theorem Like.back {c c2 c' : Cpu} {a b : Nat} {m9 : Sys.Mem} (e : Like c c2) (h : Back a b c2 c' m9) : Back a b c c' m9 := by
  obtain ⟨h1, h2, h3, h4⟩ := h; rw [← e.mem] at h1 h2; exact ⟨h1, h2, h3, h4⟩
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {Q : Real → Prop}
theorem carry_flows (hP : Programs P src comp C) {T : Disks → List Ins → Cpu → Prop} {d : Disks} {l : List Ins} {c : Cpu} (h : Flows T d l c) :
    ∀ (s : X86KState), Is s l c → s.code = C → (∀ (s' : X86KState) (d' : Disks) (l' : List Ins) (c' : Cpu), T d' l' c' → Is s' l' c' → s'.code = C → Goes W Q ⟨s', d'⟩) → Goes W Q ⟨s, d⟩ := by
  induction h with
  | now q => exact fun s h e k => k s _ _ _ q h e
  | code L _ ih => exact fun s h e k => carry_leads hP L s _ h e fun s' l' c' u I e' => ih l' c' u s' I e' k
  | call g14 g15 pl a _ ih =>
    intro s h e k; obtain ⟨s', e1, e2, L, g⟩ := to_far h e g15 pl
    exact .instr e1 (.gate (e2.trans g14) (.inl (L.asks a)) fun r' G => by obtain ⟨I, e'⟩ := g r'.cpu G.comes; exact ih r'.disks _ (L.reply G.reply) r'.cpu I e' k)
  | far lo hi _ ih => intro s h e k; obtain ⟨s', e1, e2, I⟩ := far_st h lo hi; exact .instr e1 (ih s' I (e2.trans e) k)
  | ring a b g14 g15 pl g1 g2 ha hb _ ih =>
    intro s h e k; obtain ⟨s', e1, e2, L, g⟩ := to_far h e g15 pl
    have q : Question a b (cpuOf s') := ⟨(L.reg 1 (by decide)).symm.trans g1, (L.reg 2 (by decide)).symm.trans g2, ha, hb⟩
    exact .instr e1 (.enter (e2.trans g14) ⟨a, b, q⟩ fun s2 E => by obtain ⟨I, e'⟩ := g s2 E.comes; obtain ⟨m9, w⟩ := E.done a b q; exact ih _ m9 (L.back w) s2 I e' k)
theorem carry_begins (start : W) (hP : Programs P src comp C) {T : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (h : Begins T l c) :
    ∀ (s : X86KState) (d : Disks), Is s l c → s.code = C → (∀ (s' : X86KState) (l' : List Ins) (c' : Cpu), T l' c' → Is s' l' c' → s'.code = C → Goes W Q ⟨s', d⟩) → Goes W Q ⟨s, d⟩ := by
  induction h with
  | now q => exact fun s d h e k => k s _ _ q h e
  | code L _ ih => exact fun s d h e k => carry_leads hP L s _ h e fun s' l' c' u I e' => ih l' c' u s' d I e' k
  | call g14 g15 pl a _ ih =>
    intro s d h e k; obtain ⟨s', e1, e2, L, g⟩ := to_far h e g15 pl
    refine .instr e1 (.gate (e2.trans g14) (.inr ⟨start, L.wants a⟩) fun r' G => ?_)
    obtain ⟨I, e'⟩ := g r'.cpu G.comes; have w := ih _ (L.gives G.gives) r'.cpu d I e' k
    have st : r'.disks = d := G.still (L.wants a)
    rw [← st] at w; exact w
  | clock g14 g15 pl _ ih =>
    intro s d h e k; obtain ⟨s', e1, e2, L, g⟩ := to_far h e g15 pl
    exact .instr e1 (.begun (e2.trans g14) fun s2 E => by obtain ⟨I, e'⟩ := g s2 E.comes; exact ih _ (E.mem.trans L.mem.symm) s2 d I e' k)
/-! ### Every run -/
/-- where no code is, Kraken stops -/
theorem no_step {s : X86KState} (h : s.code (pcOf s) = none) : x86K.step s = none := by
  show x86KStep s = none
  have : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [] := by unfold x86Fetch; unfold pcOf at h; rw [show List.range 16 = 0 :: List.range' 1 15 from rfl, List.map_cons, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero, h]; rfl
  unfold x86KStep; dsimp only; rw [this]; rfl
/-- none of our code lies at the three addresses, and the gate is not one of ring.S -/
structure Away (C : UInt64 → Option UInt8) : Prop where
  gate : C B.gate = none
  boss : C B.boss = none
  sixteen : C (B.boss + 16) = none
  one : B.gate ≠ B.boss
  two : B.gate ≠ B.boss + 16
theorem Away.three (_ : Away C) : B.boss ≠ B.boss + 16 := fun e => by
  have := B.boss_low; have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp only [UInt64.reduceToNat] at this; omega
/-- a block has changed only if it may be written -/
def Touched [S : Scope] (d d' : Disks) : Prop := ∀ (e q : Nat), (d' e q = d e q) ∨ (S.put e q)
omit S in
theorem Touched.trans [S : Scope] {d d1 d2 : Disks} (h : Touched d d1) (h' : Touched d1 d2) : Touched d d2 := fun e q => (h' e q).elim (fun x => (h e q).imp x.trans id) .inr
theorem gate_touched {r r' : Real} (a : (Asks S.may S.put (cpuOf r.cpu)) ∨ (W ∧ Wants (cpuOf r.cpu))) (G : Gate r r') : Touched r.disks r'.disks := by
  have same : r'.disks = r.disks → Touched r.disks r'.disks := fun h e q => .inl (by rw [h])
  have R := G.reply; rcases a with a | a
  · cases a with
    | read i q h1 h2 _ => exact same (R.read i q h1 h2).1
    | write i q h1 h2 h3 =>
      intro e b; by_cases h : e = i ∧ b = q.toNat
      · rw [h.1, h.2]; exact .inr h3
      · exact .inl ((R.write i q h1 h2).2.1 e b (by omega))
    | handle x h1 h2 h3 => exact same (R.handle x h1 h2 h3).1
    | copy x n h1 h2 h3 h4 => exact same (R.copy x n h1 h2 h3 h4).1
    | give a b n h1 h2 h3 h4 h5 h6 h7 => exact same (R.give a b n h1 h2 h3 h4 h5 h6 h7).1
    | wait h1 _ _ h4 => exact same (R.wait h1 h4).1
    | stroke h1 h2 h3 => exact same (R.stroke h1 h2 h3).1
    | say h1 h2 => exact same (R.say h1 h2).1
    | colour h1 h2 => exact same (R.colour h1 h2).1
    | flush n l h1 h2 h3 => exact same (R.flush n l h1 h2 h3).1
    | forward n h1 h2 => exact same (R.forward n h1 h2).1
  · exact same (G.still a.2)
theorem next_code {r r' : Real} (h : Next r r') : r'.cpu.code = r.cpu.code := by
  cases h with
  | instr e => exact runs_code (runs_one e)
  | gate _ G => exact G.comes.code
  | enter _ E => exact E.comes.code
  | begun _ E => exact E.comes.code
theorem Goes.next (aw : Away C) {r : Real} (g : Goes W Q r) (hc : r.cpu.code = C) : (Q r) ∨ ((Alive W r) ∧ (∀ (r' : Real), Next r r' → (Goes W Q r') ∧ (Touched r.disks r'.disks))) := by
  have refl : ∀ (d : Disks), Touched d d := fun d e q => .inl rfl
  have stuck : ∀ {s s' : X86KState} {a : UInt64}, s.code = C → C a = none → pcOf s = a → x86K.step s = some s' → False := fun hc ha hp e => by
    have := no_step (by rw [hp, hc]; exact ha); rw [this] at e; cases e
  cases g with
  | here q => exact .inl q
  | instr e g =>
    refine .inr ⟨.inl ⟨_, e⟩, fun r' N => ?_⟩; cases N with
    | instr e' => cases e.symm.trans e'; exact ⟨g, refl _⟩
    | gate p _ => exact (stuck hc aw.gate p e).elim
    | enter p _ => exact (stuck hc aw.boss p e).elim
    | begun p _ => exact (stuck hc aw.sixteen p e).elim
  | gate p a g =>
    refine .inr ⟨.inr (.inl ⟨p, a⟩), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.gate p e).elim
    | gate _ G => exact ⟨g _ G, gate_touched a G⟩
    | enter p' _ => exact absurd (p.symm.trans p') aw.one
    | begun p' _ => exact absurd (p.symm.trans p') aw.two
  | enter p a g =>
    refine .inr ⟨.inr (.inr (.inl ⟨p, a⟩)), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.boss p e).elim
    | gate p' _ => exact absurd (p'.symm.trans p) aw.one
    | enter _ E => exact ⟨g _ E, refl _⟩
    | begun p' _ => exact absurd (p.symm.trans p') aw.three
  | begun p g =>
    refine .inr ⟨.inr (.inr (.inr p)), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.sixteen p e).elim
    | gate p' _ => exact absurd (p'.symm.trans p) aw.two
    | enter p' _ => exact absurd (p'.symm.trans p) aw.three
    | begun _ E => exact ⟨g _ E, refl _⟩
/-- a state of the run in which `A` is false, and no end before it or in it: then `Until` is false. (See proofs/CanFail.lean) -/
theorem Until.fails {n k : Nat} {p : Nat → Real} {A E : Real → Prop} (h : k ≤ n) (a : ¬ A (p k)) (e : ∀ (j : Nat), j ≤ k → ¬ E (p j)) : ¬ Until n p A E := by
  rintro (g | ⟨m, _, h2, h3⟩)
  · exact a (g k h)
  · rcases Nat.lt_or_ge k m with lt | ge
    · exact a (h3 k lt)
    · exact e m ge h2
theorem Until.join {n k : Nat} {p : Nat → Real} {A E : Real → Prop} (h : k ≤ n) (a : ∀ (j : Nat), j < k → A (p j)) (g : Until (n - k) (fun j => p (k + j)) A E) : Until n p A E := by
  rcases g with g | ⟨m, h1, h2, h3⟩
  · refine .inl fun j hj => ?_; rcases Nat.lt_or_ge j k with lt | ge
    · exact a j lt
    · have : A (p (k + (j - k))) := g (j - k) (by omega); rwa [show k + (j - k) = j by omega] at this
  · refine .inr ⟨k + m, by omega, h2, fun j hj => ?_⟩; rcases Nat.lt_or_ge j k with lt | ge
    · exact a j lt
    · have : A (p (k + (j - k))) := h3 (j - k) (by omega); rwa [show k + (j - k) = j by omega] at this
theorem Until.mono {n : Nat} {p : Nat → Real} {A A' E E' : Real → Prop} (g : Until n p A E) (a : ∀ (r : Real), A r → A' r) (e : ∀ (r : Real), E r → E' r) : Until n p A' E' :=
  g.imp (fun g k h => a _ (g k h)) fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, e _ h2, fun k h => a _ (h3 k h)⟩
/-- each step of the run is on the way to `Q`, or `Q` is reached -/
theorem Goes.path (aw : Away C) (n : Nat) : ∀ (p : Nat → Real), Goes W Q (p 0) → (p 0).cpu.code = C → Path n p →
    Until n p (fun r => (Alive W r) ∧ (Touched (p 0).disks r.disks)) (fun r => (Q r) ∧ (r.cpu.code = C) ∧ (Touched (p 0).disks r.disks)) := by
  have refl : ∀ (d : Disks), Touched d d := fun d e q => .inl rfl
  induction n with
  | zero =>
    intro p g hc _; rcases g.next aw hc with q | ⟨a, _⟩
    · exact .inr ⟨0, Nat.le_refl _, ⟨q, hc, refl _⟩, fun j h => by omega⟩
    · exact .inl fun k h => by rw [show k = 0 by omega]; exact ⟨a, refl _⟩
  | succ n ih =>
    intro p g hc h; rcases g.next aw hc with q | ⟨a, g'⟩
    · exact .inr ⟨0, Nat.zero_le _, ⟨q, hc, refl _⟩, fun j h => by omega⟩
    · have N := h 0 (by omega); obtain ⟨g1, t⟩ := g' _ N
      have w := ih (fun k => p (1 + k)) g1 ((next_code N).trans hc) fun k hk => by have := h (1 + k) (by omega); rwa [show 1 + k + 1 = 1 + (k + 1) by omega] at this
      exact Until.join (n := n + 1) (k := 1) (by omega) (fun j hj => by rw [show j = 0 by omega]; exact ⟨a, refl _⟩) (by rw [Nat.add_sub_cancel]; exact w.mono (fun r x => ⟨x.1, t.trans x.2⟩) fun r x => ⟨x.1, x.2.1, t.trans x.2.2⟩)
omit S in
/-- **the loop**: `J` holds at its head. From there each record goes to its end (`E`), or to the head again, where `J` holds once more, and not without a step; what is on the way has `A` -/
theorem laps (aw : Away C) {A E : Real → Prop} {J : Real → Cpu → Prop}
    (h : ∀ (r : Real) (c : Cpu), J r c → Is r.cpu (behind Code.loop) c → r.cpu.code = C → ∃ (S : Scope) (Q : Real → Prop), (Goes (S := S) W Q r) ∧ (∀ (r' : Real), Alive (S := S) W r' → Touched (S := S) r.disks r'.disks → A r') ∧
      (∀ (r' : Real), Q r' → Touched (S := S) r.disks r'.disks → (E r') ∨ ((r' ≠ r) ∧ (∃ (c' : Cpu), (J r' c') ∧ (Is r'.cpu (behind Code.loop) c'))))) (n : Nat) :
    ∀ (p : Nat → Real) (c : Cpu), J (p 0) c → Is (p 0).cpu (behind Code.loop) c → (p 0).cpu.code = C → Path n p → Until n p A E := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p c j I hc hp; obtain ⟨S, Q, g, a, e⟩ := h _ _ j I hc
    rcases g.path (S := S) aw n p hc hp with w | ⟨k, h1, ⟨q, hc', t⟩, h3⟩
    · exact .inl fun k hk => a _ (w k hk).1 (w k hk).2
    · have b : ∀ (j : Nat), j < k → A (p j) := fun j hj => a _ (h3 j hj).1 (h3 j hj).2
      rcases e _ q t with e | ⟨ne, c', j', I'⟩
      · exact .inr ⟨k, h1, e, b⟩
      · have k0 : 0 < k := by rcases Nat.eq_zero_or_pos k with z | z; exact absurd (by rw [z]) ne; exact z
        exact Until.join h1 b (ih (n - k) (by omega) (fun j => p (k + j)) c' j' I' hc' fun j hj => hp (k + j) (by omega))
end
/-! ## From the first instruction on -/
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8}
/-- the base has decided to stop: it stands at the piece that writes STOP on the screen, or at the one that writes a word about the disk behind it (label `dead`). What comes then: `stopped_still` -/
def Stopped (r : Real) : Prop := ∃ (l : List Ins) (c : Cpu), (Over l c) ∧ (Is r.cpu l c)
/-- the command is over: the base is at the head of its loop, and the prompt is back -/
def Ended (s : Sys.State) (r : Real) : Prop := ∃ (c : Cpu), (Is r.cpu (behind Code.loop) c) ∧ (Prompt s r.disks c)
/-- **the end `Ended` does not hold where a run begins**, if the round there has begun already, or if it does not wait for a key with an empty line -/
theorem not_ended {s t : Sys.State} {r : Real} {d : Disks} {c : Cpu} {o w : List UInt8} {a : Nat} (H : Head s d c t o w a) (I : Is r.cpu (behind Code.loop) c) (n : (o ≠ []) ∨ ¬ Sys.Waits t) : ¬ Ended s r := fun ⟨_, I', h⟩ => H.no_prompt (I'.mem.symm.trans I.mem) n h
/-! ### After the decision to stop -/
/-- it stands at the last jump, which leads to itself -/
def Rests (r : Real) : Prop := ∃ (c : Cpu), Is r.cpu (behind 223) c
theorem jumps_on {s : X86KState} {c : Cpu} (h : Is s (behind 223) c) : ∃ s', (x86K.step s = some s') ∧ (Is s' (behind 223) c) := by
  have st := stays c []; have h' := h; rw [List.append_nil] at st; rw [at_223] at h' st
  rcases one h' (fun r e => by cases e) with ⟨c', e, _⟩ | e | ⟨n, e, k⟩
  · have := e []; cases this
  · have := e []; cases this
  · have e := e []; have e : Out.goes n c = .goes 223 c := e.symm.trans st; cases e; exact k (by decide +kernel)
theorem rests_on (aw : Away C) {r r' : Real} (h : Rests r) (hc : r.cpu.code = C) (N : Next r r') : (Rests r') ∧ (r'.disks = r.disks) := by
  obtain ⟨c, h⟩ := h; obtain ⟨s', e, h'⟩ := jumps_on h
  have stuck : ∀ {a : UInt64}, C a = none → pcOf r.cpu = a → False := fun ha hp => by
    have := no_step (by rw [hp, hc]; exact ha); rw [this] at e; cases e
  cases N with
  | instr e' => cases e.symm.trans e'; exact ⟨⟨c, h'⟩, rfl⟩
  | gate p _ => exact (stuck aw.gate p).elim
  | enter p _ => exact (stuck aw.boss p).elim
  | begun p _ => exact (stuck aw.sixteen p).elim
theorem codes {n : Nat} {p : Nat → Real} (hc : (p 0).cpu.code = C) (hp : Path n p) (k : Nat) (hk : k ≤ n) : (p k).cpu.code = C := by
  induction k with
  | zero => exact hc
  | succ k ih => exact (next_code (hp k (by omega))).trans (ih (by omega))
/-- no block may be asked for, and none written -/
@[reducible] def nothing : Scope := ⟨fun _ _ => False, fun _ _ => False⟩
theorem Alive.wider {S S' : Scope} {W W' : Prop} {r : Real} (h : Alive (S := S) W r) (a : ∀ (e q : Nat), S.may e q → S'.may e q) (b : ∀ (e q : Nat), S.put e q → S'.put e q) (w : W → W') : Alive (S := S') W' r := by
  rcases h with x | ⟨p, x⟩ | x | x
  · exact .inl x
  · refine .inr (.inl ⟨p, x.imp (fun x => ?_) fun x => ⟨w x.1, x.2⟩⟩)
    cases x with
    | read i q h1 h2 h3 => exact .read i q h1 h2 (a _ _ h3)
    | write i q h1 h2 h3 => exact .write i q h1 h2 (b _ _ h3)
    | handle x h1 h2 h3 => exact .handle x h1 h2 h3
    | copy x n h1 h2 h3 h4 => exact .copy x n h1 h2 h3 h4
    | give a b n h1 h2 h3 h4 h5 h6 h7 => exact .give a b n h1 h2 h3 h4 h5 h6 h7
    | wait h1 h2 h3 h4 => exact .wait h1 h2 h3 h4
    | stroke h1 h2 h3 => exact .stroke h1 h2 h3
    | say h1 h2 => exact .say h1 h2
    | colour h1 h2 => exact .colour h1 h2
    | flush n l h1 h2 h3 => exact .flush n l h1 h2 h3
    | forward n h1 h2 => exact .forward n h1 h2
  · exact .inr (.inr (.inl x))
  · exact .inr (.inr (.inr x))
/-- **once the base has decided to stop, no disk is touched any more**: in each of the next `n` states, for any `n`, the machine asks for no block and tells no disk to write (`nothing`), does nothing that it must not, and all disks are as they were. It never goes on -/
theorem stopped_still (hP : Programs P src comp C) (aw : Away C) (n : Nat) (p : Nat → Real) (h : Stopped (p 0)) (hc : (p 0).cpu.code = C) (hp : Path n p) (k : Nat) (hk : k ≤ n) : (Alive (S := nothing) False (p k)) ∧ ((p k).disks = (p 0).disks) := by
  obtain ⟨l, c, o, I⟩ := h
  have same : ∀ {d d' : Disks}, Touched (S := nothing) d d' → d' = d := fun t => by funext e q; exact (t e q).elim id False.elim
  have g : Goes (S := nothing) False Rests (p 0) := carry_flows (S := nothing) hP (stops_there (S := nothing) (d := (p 0).disks) o) (p 0).cpu I hc fun s' d' l' c' u I' _ => Goes.here (S := nothing) (show Rests _ from ⟨c', by rw [← u.1]; exact I'⟩)
  rcases g.path (S := nothing) aw n p hc hp with w | ⟨m, h1, ⟨q, _, t⟩, before⟩
  · exact ⟨(w k hk).1, same (w k hk).2⟩
  · rcases Nat.lt_or_ge k m with lt | ge
    · exact ⟨(before k lt).1, same (before k lt).2⟩
    · have r : ∀ (j : Nat), m + j ≤ n → (Rests (p (m + j))) ∧ ((p (m + j)).disks = (p m).disks) := fun j => by
        induction j with
        | zero => exact fun _ => ⟨q, rfl⟩
        | succ j ih =>
          intro hj; obtain ⟨a, b⟩ := ih (by omega); obtain ⟨a', b'⟩ := rests_on aw a (codes hc hp _ (by omega)) (hp (m + j) (by omega)); exact ⟨a', b'.trans b⟩
      obtain ⟨⟨c', r1⟩, r2⟩ := r (k - m) (by omega); rw [show m + (k - m) = k by omega] at r1 r2
      obtain ⟨s', e, _⟩ := jumps_on r1; exact ⟨.inl ⟨s', e⟩, r2.trans (same t)⟩
theorem kept_touched {d0 d d' : Disks} (h : Kept d0 d) (t : Touched (S := allowed d0) d d') : Kept d0 d' := fun e q => (t e q).elim (fun x => (h e q).imp x.trans id) .inr
theorem Between.mem {s : Sys.State} {d : Disks} {c c' : Cpu} (h : Between s d c) (e : c'.mem = c.mem) : Between s d c' := by
  obtain ⟨t, o, r, p, H⟩ := h
  exact ⟨t, o, r, p, H.rounds, H.whole, H.even, by rw [e]; exact H.done, H.at'.move fun a _ => congrFun e a, H.home.keep fun a _ => congrFun e a, H.place⟩
/-- the loop, for any number of steps -/
theorem loop_ok (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {s0 : Sys.State} (b : Sys.Start s0) (n : Nat) (p : Nat → Real) (c : Cpu) (w : Between s0 (p 0).disks c) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) :
    Until n p (fun r => (Alive (S := allowed s0.disk) True r) ∧ (Kept s0.disk r.disks)) (fun r => (Stopped r) ∧ (Kept s0.disk r.disks)) := by
  refine laps (W := True) aw (J := fun r c => Between s0 r.disks c) (fun r c ⟨t, o, w, a, H⟩ I hc => ?_) n p c w I hc hp
  have k : Kept s0.disk r.disks := Between.kept b ⟨t, o, w, a, H⟩
  have g : Goes (S := allowed s0.disk) True (fun r1 => ∃ (l' : List Ins) (c' : Cpu), (Steps s0 t w.length r.disks r1.disks l' c') ∧ (Is r1.cpu l' c')) r := by
    refine carry_flows (S := allowed s0.disk) hP (step_allowed b box H) r.cpu I hc ?_; intro s' d' l' c' u I' _; exact Goes.here (S := _) ⟨l', c', u, I'⟩
  refine ⟨allowed s0.disk, _, g, fun r' a t => ⟨a, kept_touched k t⟩, ?_⟩
  rintro r' ⟨l', c', u | ⟨rfl, u⟩, I'⟩ t
  · exact .inl ⟨⟨l', c', u.1, I'⟩, kept_touched k t⟩
  · exact .inr ⟨fun e => by subst e; exact moves b H u (I'.mem.symm.trans I.mem), c', u.between, I'⟩
theorem loop_typed (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {s0 t0 : Sys.State} (b : Sys.Start s0) (g0 : Sys.Rounds s0 t0) (f : Sys.phase t0 = 17) (n : Nat) (p : Nat → Real) (c : Cpu) (H : Turn s0 t0 (p 0).disks c) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) :
    Until n p (fun r => Within s0.disk (Sys.typed t0.next) t0.disk r.disks) (fun r => ((Stopped r) ∨ (Ended s0 r)) ∧ (Within s0.disk (Sys.typed t0.next) t0.disk r.disks)) := by
  refine laps (W := True) aw (J := fun r c => ∃ (t : Sys.State) (o w : List UInt8) (a : Nat), (Sys.Through t0 t) ∧ (Sys.phase t ≠ 3) ∧ (Head s0 r.disks c t o w a)) (fun r c ⟨t, o, w, a, u, f3, H⟩ I hc => ?_) n p c ⟨t0, [], _, _, .none, by omega, H⟩ I hc hp
  have g : Goes (S := orders t) True (fun r1 => ∃ (l' : List Ins) (c' : Cpu), (Steps s0 t w.length r.disks r1.disks l' c') ∧ (Is r1.cpu l' c')) r := by
    refine carry_flows (S := orders t) hP (step_orders b box H) r.cpu I hc ?_; intro s' d' l' c' u I' _; exact Goes.here (S := _) ⟨l', c', u, I'⟩
  refine ⟨orders t, _, g, fun r' _ t' => (H.amid t').typed b g0 f u, ?_⟩
  rintro r' ⟨l', c', x | ⟨rfl, x⟩, I'⟩ _
  · exact .inl ⟨.inl ⟨l', c', x.1, I'⟩, by rw [x.2]; exact within_part b g0 f u H⟩
  · have ne : r' ≠ r := fun e => by subst e; exact moves b H x (I'.mem.symm.trans I.mem)
    obtain ⟨t', o', w', p', H', y⟩ := x
    rcases y with ⟨rfl, _⟩ | ⟨_, R, rfl, rfl, rfl⟩
    · exact .inr ⟨ne, c', ⟨_, _, _, _, u, f3, H'⟩, I'⟩
    · rcases Classical.em (Sys.phase t' = 3) with q | q
      · exact .inl ⟨.inr ⟨c', I', t', H', Sys.round_waits b H.rounds (.inl f3) R q⟩, within_part b g0 f (.more u f3 R) H'⟩
      · exact .inr ⟨ne, c', ⟨_, _, _, _, .more u f3 R, q, H'⟩, I'⟩
/-- **what is assumed of the start**: the bytes of the base lie at START, those of nano's programs where the table says, its memory is there; register 12 leads from an address here to the real one, 6, 13, 14 and 7 have the tables of the firmware, the gate and CopyMem; and `Boxed`: a process keeps to its box. **How to read the memory:** the real one, but without the five bits that the processor sets in BOSS by itself (`busy`, and four times `accessed`: `State` in proofs/Rounds.lean); with them `Boxed` would be false at the first program. -/
structure Loaded (src : Nat → List UInt8) (comp : Nat → CompiledA) (s : X86KState) : Prop where
  room : Room s
  first : pcOf s = UInt64.ofNat _root_.Code.START
  programs : Programs P src comp s.code
  away : Away s.code
  add : rg s.core.data 12 = B.add
  boot : rg s.core.data 6 = B.boot
  gate : rg s.core.data 14 = B.gate
  system : rg s.core.data 13 = B.system
  copy : rg s.core.data 7 = B.copy
  name : Base.slice (memOf s) Code.BLOCKS 16 = BLOCK_GUID
  table : ∀ (k : Nat), k < 6 → ld8 (memOf s) (Code.TABLE + 8 * k) = P.at' k
  box : Boxed (Boots.firm)
/-- up to the decision to stop; `kraken_never` says it for what comes after it, too -/
theorem never_until {s : X86KState} (A : Loaded src comp s) (d : Disks) (n : Nat) (p : Nat → Real) (e0 : p 0 = ⟨s, d⟩) (hp : Path n p) : Until n p (fun r => (Alive (S := allowed d) True r) ∧ (Kept d r.disks)) (fun r => (Stopped r) ∧ (Kept d r.disks)) := by
  letI S : Scope := allowed d
  have I : Is s prog (cpuOf s) := ⟨A.room, ⟨[], _root_.Code.START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 A.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have L : Begins (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (∃ (s0 : Sys.State), (Sys.Start s0) ∧ (s0.disk = d) ∧ (Between s0 d c')))) prog (cpuOf s) := by
    refine .code' (began A.add A.boot A.gate A.system A.copy A.name A.table) fun l c' u => ?_
    rcases u with u | ⟨rfl, u⟩
    · exact .now (.inl u)
    · exact .code (first_step (d := d) u) fun l c2 v => .now (v.imp id fun v => ⟨v.1, _, ready_start u d, rfl, v.2.2⟩)
  have g : Goes (S := S) True (fun r1 => (r1.disks = d) ∧ (∃ (l' : List Ins) (c' : Cpu), ((Over l' c') ∨ ((l' = behind Code.loop) ∧ (∃ (s0 : Sys.State), (Sys.Start s0) ∧ (s0.disk = d) ∧ (Between s0 d c')))) ∧ (Is r1.cpu l' c'))) (p 0) := by
    rw [e0]; exact carry_begins (S := S) trivial A.programs L s d I rfl fun s' l' c' u I' _ => .here ⟨rfl, l', c', u, I'⟩
  have k0 : Kept d (p 0).disks := by rw [e0]; exact fun _ _ => .inl rfl
  have hc : (p 0).cpu.code = s.code := by rw [e0]
  rcases g.path A.away n p hc hp with w | ⟨m, h1, ⟨⟨e, l', c', u, I'⟩, h4, t⟩, h3⟩
  · exact .inl fun k hk => ⟨(w k hk).1, kept_touched k0 (w k hk).2⟩
  · have bf : ∀ (k : Nat), k < m → (Alive True (p k)) ∧ (Kept d (p k).disks) := fun k hk => ⟨(h3 k hk).1, kept_touched k0 (h3 k hk).2⟩
    rcases u with u | ⟨rfl, s0, b, e0, w⟩
    · exact .inr ⟨m, h1, ⟨⟨l', c', u, I'⟩, kept_touched k0 t⟩, bf⟩
    · subst e0; exact Until.join h1 bf (loop_ok A.programs A.away A.box b (n - m) (fun j => p (m + j)) c' (by show Between _ (p m).disks _; rw [e]; exact w) I' h4 fun j hj => hp (m + j) (by omega))
/-- **The sandbox's base, byte for byte, on Kraken's x86-64.** `p`: any run of `n` steps from its first instruction on, whatever the firmware answers and whatever the processes do. In each of its states: each block of each disk is as it was at the start, or that disk itself allows to write it (`Sys.Allowed`: its first block says `SANDBOX DISK`, its table of limits allows the block, the block lies behind partition 1); and the machine has done nothing that it must not (`Alive`). **How to read the memory:** the real one, but without the five bits that the processor sets in BOSS by itself (`busy`, and four times `accessed`: `State` in proofs/Rounds.lean); with them `Boxed` would be false at the first program. -/
theorem kraken_never {s : X86KState} (A : Loaded src comp s) (d : Disks) (n : Nat) (p : Nat → Real) (e0 : p 0 = ⟨s, d⟩) (hp : Path n p) (k : Nat) (hk : k ≤ n) : (Alive (S := allowed d) True (p k)) ∧ (Kept d (p k).disks) := by
  rcases never_until A d n p e0 hp with w | ⟨m, h1, ⟨st, kept⟩, before⟩
  · exact w k hk
  · rcases Nat.lt_or_ge k m with lt | ge
    · exact before k lt
    · have c := codes (C := s.code) (by rw [e0]) hp m h1
      have w := stopped_still A.programs A.away (n - m) (fun j => p (m + j)) st c (fun j hj => hp (m + j) (by omega)) (k - m) (by omega)
      simp only [show m + (k - m) = k by omega, Nat.add_zero] at w
      exact ⟨w.1.wider (fun _ _ => False.elim) (fun _ _ => False.elim) (fun _ => trivial), by rw [w.2]; exact kept⟩
/-- **The typed rights, on Kraken, in each state of the run.** (Where it begins the prompt is not back: `not_ended`, for this is state 17.) `p 0` is at the head of the loop, and the round begins in which the typed rights are given (`t`, state 17 of `sys`; `Sys.typed t.next` are these rights). In each of the next `n` states only blocks have changed since that these rights allow to write, on a disk with our mark; or this held up to a state of this run in which the prompt was back, and there -/
theorem kraken_typed (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {s0 t : Sys.State} (b : Sys.Start s0) {n : Nat} {p : Nat → Real} {c : Cpu} (H : Turn s0 t (p 0).disks c) (f : Sys.phase t = 17) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) :
    Until n p (fun r => Within s0.disk (Sys.typed t.next) (p 0).disks r.disks) (fun r => (Ended s0 r) ∧ (Within s0.disk (Sys.typed t.next) (p 0).disks r.disks)) := by
  have e : (p 0).disks = t.disk := quiet b H (by omega)
  rw [e]; rcases loop_typed hP aw box b H.rounds f n p c H I hc hp with w | ⟨m, h1, ⟨st | st, kept⟩, before⟩
  · exact .inl w
  · refine .inl fun k hk => ?_; rcases Nat.lt_or_ge k m with lt | ge
    · exact before k lt
    · have w := (stopped_still hP aw (n - m) (fun j => p (m + j)) st (codes hc hp m h1) (fun j hj => hp (m + j) (by omega)) (k - m) (by omega)).2
      simp only [show m + (k - m) = k by omega, Nat.add_zero] at w; rw [w]; exact kept
  · exact .inr ⟨m, h1, ⟨st, kept⟩, before⟩
end
end
end Sand.Bytes
