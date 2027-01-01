/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `NanoDoes` of Restricted/Kernel.lean, word for word but for ONE premise: at most 2 ranges, not
128. With 3 or more the input reaches into the output buffer. The kernel has 2 (`Fits.count`). -/
import Restricted.Kernel

namespace Restricted.Kernel
open LeanRV64D LeanRV64D.Functions Sail Box

def NanoDoesTwo (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    /- where to return: in RAM, below decide's code -/
    0x80000000 ≤ (reg s 1).toNat → (reg s 1).toNat + 4 ≤ I.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
    pc s = some I.decide → reg s 10 = I.inbuf → (reg s 11).toNat = (encode u p).length →
    reg s 12 = I.work → reg s 13 = I.outbuf → reg s 2 = I.workTop → (reg s 1).toNat % 4 = 0 →
    Holds s I.inbuf.toNat (encode u p) →
    ∃ k s', Steps k s s' ∧
      (∀ j t, j ≤ k → Steps j s t → (j = k → t = s') ∧
        (j < k → (∃ c, pc t = some c ∧ I.decide.toNat ≤ c.toNat ∧ c.toNat < I.decideEnd.toNat) ∧
          t.regs.get? .cur_privilege = some .Machine ∧
          /- there is a next state, and it does not depend on `try_step`'s two arguments -/
          ∃ t', ∀ n w, try_step n w t = .ok false t')) ∧
      Returns s s' ∧ reg s' 10 = 0 ∧ reg s' 11 = 24 ∧
      Holds s' I.outbuf.toNat (_root_.m (encode u p)) ∧
      SameOutside s s' [(I.outbuf.toNat, I.outbuf.toNat + 64), (I.work.toNat, I.workTop.toNat)]

end Restricted.Kernel
