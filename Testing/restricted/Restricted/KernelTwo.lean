/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE KERNEL'S HALF OF ONE ROUND, FOR TWO MACHINES. Two machines where the program has just given
the processor back, that agree on all it may see, agree again after the kernel's round. The blocks
it may not read, and all the system's own memory, may differ. -/
import Restricted.KernelSafe
import Restricted.KernelOneRound
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- all that a program with the rights `u` can see. Of the 50 saved words the first 32 are its own
(the counter and `x1`..`x31`); 32..47 are the kernel's registers, 48 and 49 the trap's. -/
structure SameSeen (u : Setup) (a b : World (List UInt64)) : Prop where
  regs : a.regs.take 32 = b.regs.take 32
  memory : a.memory = b.memory
  out : a.out = b.out
  stopped : a.stopped = b.stopped
  disk : ∀ n, may u.read n → a.disk n = b.disk n

theorem answer_alike {p q : List UInt64} (h : p.take 32 = q.take 32) (v : UInt64) :
    (answerP p v).take 32 = (answerP q v).take 32 := by
  have z : p.getD 0 0 = q.getD 0 0 := by
    have := congrArg (fun l => l.getD 0 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using this
  unfold answerP
  rw [z, List.take_set, List.take_set, List.take_set, List.take_set, h]

theorem call_alike {p q : List UInt64} (h : p.take 32 = q.take 32) : callIn p = callIn q := by
  have g : ∀ k < 32, p.getD k 0 = q.getD k 0 := fun k hk => by
    have := congrArg (fun l => l.getD k 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hk] using this
  unfold callIn
  rw [g 17 (by decide), g 10 (by decide), g 11 (by decide), g 12 (by decide)]

/-- one request, carried out or refused: the two stay alike -/
theorem perform_alike (v : Driver) (good : v.Good) (u : Setup) (c : Call) (t : Nat)
    (ad : Adapter (List UInt64) Unit) (ans : ad.answer = answerP) (a b : World (List UInt64))
    (same : SameSeen u a b) :
    SameSeen u (perform ad v t a (decideCall u c)) (perform ad v t b (decideCall u c)) := by
  obtain ⟨regs, memory, out, stopped, disk⟩ := same
  have rights := only_allowed u c
  cases act : decideCall u c with
  | answer x =>
    refine ⟨?_, memory, out, stopped, disk⟩
    simp only [perform, ans]
    exact answer_alike regs _
  | print o n =>
    refine ⟨?_, memory, by simp [perform, memory, out], stopped, disk⟩
    simp only [perform, ans]
    exact answer_alike regs _
  | stop => exact ⟨regs, memory, out, rfl, disk⟩
  | read blk o =>
    have e : a.disk blk = b.disk blk := disk blk (rights.2 blk o act)
    simp only [perform]
    cases ra : v.read t a.disk blk with
    | none =>
      rw [good.read_fails_alike t a.disk b.disk blk ra]
      refine ⟨?_, memory, out, stopped, disk⟩
      simp only [ans]
      exact answer_alike regs _
    | some x =>
      cases rb : v.read t b.disk blk with
      | none => rw [good.read_fails_alike t b.disk a.disk blk rb] at ra; cases ra
      | some y =>
        have xy : x = y := by rw [good.read_true _ _ _ _ ra, good.read_true _ _ _ _ rb, e]
        refine ⟨?_, by simp [memory, xy], out, stopped, disk⟩
        simp only [ans]
        exact answer_alike regs _
  | write blk o =>
    have ok := good.write_fails_alike t a.disk b.disk blk (blockAt b.memory o)
    simp only [perform, memory]
    refine ⟨?_, rfl, out, stopped, fun n r => ?_⟩
    · simp only [ans, ok]
      exact answer_alike regs _
    show (v.write t a.disk blk _).1 n = (v.write t b.disk blk _).1 n
    by_cases h : n = blk
    · subst h; exact good.write_alike t a.disk b.disk n _ (disk n r)
    · rw [good.write_only t a.disk blk _ n h, good.write_only t b.disk blk _ n h]
      exact disk n r

/-- the machine holds the world `R`, after round `n`: at the top of the loop, or at `halt` where the
run ends -/
def Shows (halt : BitVec 64) (n : Nat) (R : World (List UInt64)) (z : Mc) : Prop :=
  R.regs.length = 50 ∧ Holds z.s image.P.toNat (words R.regs) ∧ R.memory.length = winSize ∧
    Holds z.s window R.memory ∧ z.disk = R.disk ∧ z.out = R.out ∧
    (R.stopped = false ∧ atM z.s image.run ∨
      R.stopped = true ∧ atM z.s halt) ∧ z.round = n

theorem First.mono {v blocks} {P Q : Mc → Prop} {y : Mc} (h : First v blocks P y)
    (k : ∀ z, P z → Q z) : First v blocks Q y := by
  induction h with
  | here x a p => exact .here x a (k x p)
  | step x a n _ ih => exact .step x a n ih

/-- ONE ROUND, TWO MACHINES. Same driver, same rights, same registers of the program (the first 32
of the saved words `q`, `q'`) and window `w`,
same cause (`a0`), same output so far, same count of rounds, disks alike where readable. Then every
run of each ends in a world, and the two worlds are alike; they have the same count of rounds, and a
run that ends, ends at the same place in both (`stop` or `killed`). -/
theorem round_alike [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (fit : Fits image u) (nano : NanoDoes image)
    (program program' : List UInt8) (x y x' y' : Mc)
    (b : Boot image u program x) (b' : Boot image u program' x')
    (r : Reach image v u.blocks x y) (r' : Reach image v u.blocks x' y')
    (at_ : atM y.s afterDown) (at' : atM y'.s afterDown)
    (q q' : List UInt64) (hq : q.length = 50) (hq' : q'.length = 50) (own : q.take 32 = q'.take 32)
    (regs : Holds y.s image.P.toNat (words q)) (regs' : Holds y'.s image.P.toNat (words q'))
    (w : List UInt8) (wl : w.length = winSize)
    (win : Holds y.s window w) (win' : Holds y'.s window w)
    (cause : reg y.s 10 = reg y'.s 10) (out : y.out = y'.out) (round : y.round = y'.round)
    (disk : ∀ n, may u.read n → y.disk n = y'.disk n) :
    ∃ R R', SameSeen u R R' ∧
      First v u.blocks (Shows (if reg y.s 10 = 8 then image.stop else image.killed) y.round R) y ∧
      First v u.blocks
        (Shows (if reg y.s 10 = 8 then image.stop else image.killed) y.round R') y' := by
  let world : List UInt64 → Mc → World (List UInt64) := fun q m =>
    if reg m.s 10 = 8
      then perform answers v (m.round - 1) ⟨q, w, m.disk, m.out, false⟩ (decideCall u (callIn q))
      else ⟨q, w, m.disk, m.out, true⟩
  have half : ∀ (q : List UInt64), q.length = 50 → ∀ (program : List UInt8) (x y : Mc),
      Boot image u program x → Reach image v u.blocks x y → atM y.s afterDown →
      Holds y.s image.P.toNat (words q) → Holds y.s window w → First v u.blocks
        (Shows (if reg y.s 10 = 8 then image.stop else image.killed) y.round (world q y)) y := by
    intro q hq program x y b r at_ regs win
    refine (one_round v good u program x y fit nano b r at_ answers rfl rfl q hq regs w wl
      win).mono (fun z h => ?_)
    obtain ⟨q', w', ended, l1, h1, l2, h2, phase, n, e⟩ := h
    have e' : world q y = ⟨q', w', z.disk, z.out, ended⟩ := e
    rw [e']
    exact ⟨l1, h1, l2, h2, rfl, rfl, phase, n⟩
  have second := half q' hq' _ _ _ b' r' at' regs' win'
  rw [← cause, ← round] at second
  refine ⟨world q y, world q' y', ?_, half q hq _ _ _ b r at_ regs win, second⟩
  have same : SameSeen u ⟨q, w, y.disk, y.out, false⟩ ⟨q', w, y'.disk, y'.out, false⟩ :=
    ⟨own, rfl, out, rfl, disk⟩
  show SameSeen u (ite _ _ _) (ite _ _ _)
  rw [cause, round, call_alike own]
  split
  · exact perform_alike v good u _ _ answers rfl _ _ same
  · exact ⟨own, rfl, out, rfl, disk⟩

/- Planted: a kernel whose refusal depends on the block that may not be read. -/

/-- no rights at all -/
def noRights : Setup := ⟨[], [], 2, 0, 0⟩

def leaky (a : World (List UInt64)) : World (List UInt64) :=
  { a with regs := answerP a.regs (if (a.disk 1)[0] = 0 then errno 13 else errno 5) }

theorem leaky_refused : ¬ ∀ a b, SameSeen noRights a b → SameSeen noRights (leaky a) (leaky b) := by
  intro h
  let a : World (List UInt64) :=
    ⟨List.replicate 50 0, [], fun _ => Vector.replicate 512 0, [], false⟩
  let b : World (List UInt64) := { a with disk := fun _ => Vector.replicate 512 1 }
  have same : SameSeen noRights a b :=
    ⟨rfl, rfl, rfl, rfl, fun n ⟨_, m, _⟩ => by simp [noRights] at m⟩
  have e := congrArg (fun l => l.getD 10 0) (h a b same).regs
  simp [a, b, leaky, answerP, errno] at e

end Restricted.Kernel
