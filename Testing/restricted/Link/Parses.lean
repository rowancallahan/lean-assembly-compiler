/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The certified tree is the reference parse of a text, so nano's facts about parsed programs hold of it. -/
import Link.Ts
import Link.Cert.PC
import Nano.SelfHost.Bridge.GenP

set_option maxRecDepth 1000000

namespace Link
theorem parses : ParSpec.ParsesProgram ts BoxCert.PC.all := by
  unfold ParSpec.ParsesProgram; with_unfolding_all rfl

theorem gen_p : NanoMain.GenP BoxCert.PC.all := NanoMain.genp parses
end Link
