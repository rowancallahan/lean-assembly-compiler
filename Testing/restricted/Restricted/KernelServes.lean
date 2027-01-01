/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- SERVES: whenever the program comes back, the system does what it was asked, or says why not.
The statement (`Serves`, `Right`) is in Headline.lean; here is the proof. -/
import Restricted.KernelTwo
import Restricted.KernelWitness
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 100000

namespace Restricted.Kernel
open Box

/-- the kernel's function of a world is right -/
theorem perform_right (v : Driver) (good : v.Good) (u : Setup) (t : Nat) (call : Bool) (c : Call)
    (a : World (List UInt64)) (going : a.stopped = false) :
    Right v u t call c a
      (if call then perform answers v t a (decideCall u c) else { a with stopped := true }) := by
  have below : ∀ {x y : UInt64}, x < y → ¬ y ≤ x := fun h => UInt64.not_le.2 h
  have no : call = false → call = true → False := fun h k => by rw [h] at k; cases k
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n
    have d : decideCall u c = .stop := by simp [decideCall, n]
    simp only [h, if_true, d, perform]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n lt m i
    have d : decideCall u c = .read c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    cases r : v.read t a.disk c.a0 with
    | none => refine ⟨?_, ?_, ⟨going, rfl⟩, ?_⟩ <;> first | trivial | rfl
    | some x =>
      have e := good.read_true _ _ _ _ r
      subst e
      refine ⟨?_, ?_, ⟨going, rfl⟩, ?_⟩ <;> first | trivial | rfl
  · intro h n lt m i
    have d : decideCall u c = .write c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    refine ⟨by trivial, by trivial, fun k hk => good.write_only _ _ _ _ _ hk, ?_⟩
    split
    · exact ⟨⟨going, rfl⟩, good.write_done _ _ _ _ ‹_›⟩
    · exact ⟨going, rfl⟩
  · intro h lt w
    have d : decideCall u c = .answer (errno 13) := by
      rcases w with ⟨n, x⟩ | ⟨n, x⟩ <;> simp [decideCall, block, n, below lt, allowed_no _ _ x]
    simp only [h, if_true, d, perform]
    refine ⟨⟨going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h n one le i
    have d : decideCall u c = .print (c.a1 - u.start) c.a2 := by
      have : ¬ 512 < c.a2 := UInt64.not_lt.2 le
      simp [decideCall, n, one, this, inside_of _ _ _ i]
    simp only [h, if_true, d, perform]
    refine ⟨⟨going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl
  · intro h ne nb np
    have err : ∃ e, 0 < e ∧ e < 4096 ∧ decideCall u c = .answer (errno e) := by
      have inside_not : ∀ x y, ¬ Box.Inside u x y → inside u x y = false := fun x y h => by
        unfold Box.inside; exact if_neg h
      unfold decideCall
      rw [if_neg ne]
      split
      · rename_i n64
        split
        · exact ⟨9, by decide, by decide, rfl⟩
        rename_i one
        split
        · exact ⟨22, by decide, by decide, rfl⟩
        rename_i le
        have i : ¬ Box.Inside u c.a1 c.a2 := fun i =>
          np ⟨n64, Classical.not_not.1 one, UInt64.not_lt.1 le, i⟩
        rw [inside_not _ _ i, if_pos rfl]
        exact ⟨14, by decide, by decide, rfl⟩
      have blk : ∀ rights (act : UInt64 → UInt64 → Act),
          (c.number = 0x10000 ∨ c.number = 0x10001) →
          (¬ may rights c.a0 → (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨
            (c.number = 0x10001 ∧ ¬ may u.write c.a0)) →
          ∃ e, 0 < e ∧ e < 4096 ∧ block u c rights act = .answer (errno e) := by
        intro rights act which refuse
        unfold block
        split
        · exact ⟨22, by decide, by decide, rfl⟩
        rename_i on
        have lt : c.a0 < u.blocks := UInt64.not_le.1 on
        split
        · exact ⟨13, by decide, by decide, rfl⟩
        rename_i al
        have m : may rights c.a0 := allowed_may _ _ (by simpa using al)
        have i : ¬ Box.Inside u c.a1 512 := fun i => nb ⟨which, lt, .inl i⟩
        rw [inside_not _ _ i, if_pos rfl]
        exact ⟨14, by decide, by decide, rfl⟩
      split
      · rename_i n
        exact blk _ _ (.inl n) (fun x => .inl ⟨n, x⟩)
      split
      · rename_i n
        exact blk _ _ (.inr n) (fun x => .inr ⟨n, x⟩)
      exact ⟨38, by decide, by decide, rfl⟩
    obtain ⟨e, lo, hi, d⟩ := err
    simp only [h, if_true, d, perform]
    refine ⟨⟨e, lo, hi, going, rfl⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- `Serves`, from a start on any processor with C, M, S, U -/
theorem serves_weak [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∀ (v : Driver), v.Good → ∀ (u : Setup) program x y, Fits image u → NanoDoes image →
    BootFor MisaOk image u program x → Reach image v u.blocks x y → atM y.s 0x8000006c →
    ∀ q : List UInt64, q.length = 50 → Holds y.s image.P.toNat (words q) →
    ∀ w : List UInt8, w.length = winSize → Holds y.s window w →
    First image v u.blocks (fun z => ∃ b,
      Shows image (if reg y.s 10 = 8 then image.stop else image.killed) y.round b z ∧
      Right v u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
        ⟨q, w, y.disk, y.out, false⟩ b) y := by
  intro v good u program x y fit nano start reach back q hq regs w wl win
  refine (one_round v good u program x y fit nano start reach back answers rfl rfl q hq regs w wl
    win).mono (fun z h => ?_)
  obtain ⟨q', w', ended, l1, h1, l2, h2, phase, n, e⟩ := h
  refine ⟨⟨q', w', z.disk, z.out, ended⟩, ⟨l1, h1, l2, h2, rfl, rfl, phase, n⟩, ?_⟩
  rw [← e]
  have r := perform_right v good u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
    ⟨q, w, y.disk, y.out, false⟩ rfl
  simp only [decide_eq_true_eq] at r
  exact r

theorem serves [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] : Serves image :=
  ⟨fun v good u program x y fit nano start => serves_weak v good u program x y fit nano start.ok⟩

/- Planted: three systems that `Right` refuses. The setting: one block, all rights, 512 bytes of
memory holding ones, a disk of zeros that does as asked. -/

def pu : Setup := ⟨[⟨0, 1⟩], [⟨0, 1⟩], 1, 0, 512⟩
def pa : World (List UInt64) :=
  ⟨List.replicate 50 0, List.replicate 512 1, fun _ => Vector.replicate 512 0, [], false⟩
def writeCall : Call := ⟨0x10001, 0, 0, 0⟩

theorem writeCall_met : writeCall.number = 0x10001 ∧ writeCall.a0 < pu.blocks ∧
    may pu.write writeCall.a0 ∧ Box.Inside pu writeCall.a1 512 := by
  refine ⟨rfl, by decide, ⟨⟨0, 1⟩, by simp [pu], by decide, by decide⟩, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

/-- a system that refuses everything -/
theorem refuse_all_refused : ¬ Right idealDriver pu 0 true writeCall pa
    { pa with regs := answerP pa.regs (errno 13) } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  have := congrArg (fun l => l.getD 10 0) e.1.2
  simp [pa, answerP, errno] at this
  exact absurd this (by decide)

/-- a system that ends every run -/
theorem end_all_refused : ¬ Right idealDriver pu 0 true writeCall pa { pa with stopped := true } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  cases e.1.1

/-- a system that answers 0 without writing -/
theorem no_write_refused : ¬ Right idealDriver pu 0 true writeCall pa
    { pa with regs := answerP pa.regs 0 } := by
  intro h
  obtain ⟨n, lt, m, i⟩ := writeCall_met
  have e := (h.write rfl n lt m i).2.2.2
  rw [if_pos (show (idealDriver.write 0 pa.disk writeCall.a0 _).2 = true from rfl)] at e
  have := congrArg (fun b : Block => b[0]) e.2
  simp [pa, writeCall, pu, blockAt] at this

end Restricted.Kernel
