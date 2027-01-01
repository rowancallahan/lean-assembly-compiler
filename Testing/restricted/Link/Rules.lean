/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- nano's certificate rules know `==` and `<`. Its tree for `<=` also uses comparison 4 (`>`). -/
import Nano.SelfHost.Cert.Tac

namespace Cert
open NanoMain ParSpec
variable {cx : Ctx} {env : List W}

theorem DenT.iteGt {α : Type} [Enc α] {a b t e : Nd} {x y : UInt64} {T E : α} {inst : Decidable (y < x)}
    (ha : DenT cx a env x) (hb : DenT cx b env y)
    (ht : DenT cx t env T) (he : DenT cx e env E) :
    DenT cx (.ite 4 a b t e) env (@ite α (y < x) inst T E) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [DenT, Ref, ev, NanoMain.val, ha, hb, enc, bind, Except.bind]
  by_cases c : y < x
  · simp only [c, ite_true]; exact ht
  · simp only [c, ite_false]; exact he

/-- `den`, and comparison 4 -/
syntax "bden" ("[" term "]")? : tactic
macro_rules
  | `(tactic| bden) => `(tactic| repeat' (first | den_step | refine DenT.iteGt ?_ ?_ ?_ ?_))
  | `(tactic| bden [$h]) => `(tactic| repeat' (first | den_cont $h | den_step | refine DenT.iteGt ?_ ?_ ?_ ?_))

end Cert
