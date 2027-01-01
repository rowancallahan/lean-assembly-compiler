/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Two statements about a call of `decide`: `NanoRuns`, what `NanoDoes.lean` proves about a run
before `NanoDoes` is read off; `NanoDoesClocked`, `NanoDoes` with a moving clock (`Clocked.lean`). -/
import Clock.Tick
import Link.Machine
import Restricted.Kernel

namespace Restricted.Kernel
open LeanRV64D LeanRV64D.Functions Sail Box

/-- `NanoDoes` with more said at each state on the way: nothing is lost (`Keeps`), and the step is
also a step from states with other clocks (`Moves`) -/
def NanoRuns (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    0x80000000 ≤ (reg s 1).toNat → (reg s 1).toNat + 4 ≤ I.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
    pc s = some I.decide → reg s 10 = I.inbuf → (reg s 11).toNat = (encode u p).length →
    reg s 12 = I.work → reg s 13 = I.outbuf → reg s 2 = I.workTop → (reg s 1).toNat % 4 = 0 →
    Holds s I.inbuf.toNat (encode u p) →
    ∃ k s', Steps k s s' ∧
      (∀ j t, j ≤ k → Steps j s t → (j = k → t = s') ∧ Link.Keeps s t ∧
        (j < k → (∃ c, pc t = some c ∧ I.decide.toNat ≤ c.toNat ∧ c.toNat < I.decideEnd.toNat) ∧
          t.regs.get? .cur_privilege = some .Machine ∧
          ∃ t', (∀ n w, try_step n w t = .ok false t') ∧ Link.Moves t t' ∧ Steps 1 t t' ∧ Link.Known t)) ∧
      Returns s s' ∧ reg s' 10 = 0 ∧ reg s' 11 = 24 ∧
      Holds s' I.outbuf.toNat (_root_.m (encode u p)) ∧
      SameOutside s s' [(I.outbuf.toNat, I.outbuf.toNat + 64), (I.work.toNat, I.workTop.toNat)]

/-- what `Returns` says, the three clock registers left out -/
structure ReturnsBut (s s' : St) : Prop where
  back : pc s' = some (reg s 1)
  saved : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], reg s' j = reg s j
  csr : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    r ∉ Link.moving → s'.regs.get? r = s.regs.get? r
  there : ∀ r, s.regs.contains r = true → s'.regs.contains r = true
  bytes : ∀ a : Nat, (s.mem[a]?).isSome = true → (s'.mem[a]?).isSome = true

/-- `NanoDoes` with time. `Inv j t`: `t` is a state after `j` steps of the call, with any time steps
between them. It holds of the start, is kept by a time step, gives one next state up to `j = k`, and
at `k` gives the answer. -/
def NanoDoesClocked (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    0x80000000 ≤ (reg s 1).toNat → (reg s 1).toNat + 4 ≤ I.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
    pc s = some I.decide → reg s 10 = I.inbuf → (reg s 11).toNat = (encode u p).length →
    reg s 12 = I.work → reg s 13 = I.outbuf → reg s 2 = I.workTop → (reg s 1).toNat % 4 = 0 →
    Holds s I.inbuf.toNat (encode u p) →
    ∃ (k : Nat) (Inv : Nat → St → Prop), Inv 0 s ∧
      (∀ j t, Inv j t → ∀ x y z, Inv j (ticked t x y z)) ∧
      (∀ j t, j < k → Inv j t →
        (∃ c, pc t = some c ∧ I.decide.toNat ≤ c.toNat ∧ c.toNat < I.decideEnd.toNat) ∧
        Mach t 0x0000000A00000000#64 ∧
        /- the word at the pc has what it needs -/
        (∃ pc w, t.regs.get? .PC = some pc ∧ w ∈ Link.decWords ∧ Code t pc w ∧
          ClockSteps.Ready Link.moving (next t pc) 0x0000000A00000000#64 (Link.decodeW w) Link.moving) ∧
        ∃ t', (∀ n w, try_step n w t = .ok false t') ∧ Inv (j + 1) t') ∧
      (∀ t, Inv k t → ReturnsBut s t ∧ reg t 10 = 0 ∧ reg t 11 = 24 ∧
        Holds t I.outbuf.toNat (_root_.m (encode u p)) ∧
        SameOutside s t [(I.outbuf.toNat, I.outbuf.toNat + 64), (I.work.toNat, I.workTop.toNat)])

end Restricted.Kernel
