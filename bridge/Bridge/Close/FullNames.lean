/- Bridge.Close.FullNames (EXPR-1): `reserved` covers CLOSE-B's builtins and the two `deqHeads` names' clash cases. -/
import Bridge.Close.Rename
import Bridge.Gen.ProgAll

namespace Bridge.Close
open ExprSpec

/-- every builtin `Ev` reads is reserved, so no program def has a builtin's name -/
theorem builtins_reserved : builtins.all reserved = true := by decide

theorem builtins_eq : builtins = Bridge.Gen.ProgAll.builtinsL := rfl

theorem instDecidableEqBool_reserved : reserved "instDecidableEqBool" = true := by decide

end Bridge.Close
