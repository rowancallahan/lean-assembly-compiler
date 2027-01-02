/- Bridge.Close.PreludeOk: **the whole check of the prelude**, a Bool, with no proofs: Testing/denotes_real/PreOk437.lean evaluates it. -/
import Bridge.Close.Gen
import Bridge.Close.Prefix
import Bridge.Gen.FL

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.Calls (FL)

/-- the constants of the prelude that a stored value may mention -/
def preCs : List Name := ("Nat.rec" :: FL).map trName
/-- no name of the program's kind (`closeName`) occurs (a number, text or byte literal reads fixed names of Lean only) -/
def avoids : Expr → Bool
  | .const m _ => !closeName m
  | .app f a => avoids f && avoids a
  | .lam t b | .forallE t b => avoids t && avoids b
  | .letE t v b => avoids t && avoids v && avoids b
  | .proj _ _ e => avoids e
  | .lit _ | .bvar _ | .fvar .. | .sort _ => true
/-- a constant's own terms have no name of the program's kind -/
def constAvoids (c : ConstantInfo) : Bool := !closeName c.name && avoids c.toConstantVal.type && match c with
  | .defnInfo _ e _ => avoids e
  | .recInfo cv mI rP _ rules => (List.range rules.length).all fun i => match rules[i]? with
    | some rl => match iotaEqOf cv mI rP i rl with
      | some q => q.binders.all avoids && avoids q.lhs && avoids q.rhs
      | none => true
    | none => true
  | _ => true
/-- the constants that a stored value, a type or a byte list may mention -/
def useCs : List Name := preCs ++ fixedN ++ [nm2 "List" "cons", nm2 "List" "nil", nm2 "UInt8" "ofNat", natZeroName, natSuccName]
/-- **the whole check of the prelude** -/
def preludeOkB (pre : Array Declaration) : Bool :=
  PreOk pre && useCs.all (fun n => ((envOf pre).find? n).isSome) && (constantsOf pre.toList).all constAvoids

end Bridge.Close
