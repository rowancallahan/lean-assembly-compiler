/- Bridge.Gen.FL: the fixed names that the emitter writes (all but the names of defs), alone, so that the check of the prelude needs no proof. -/
namespace Bridge.Gen.Calls
/-- every fixed constant the emitter produces (all but def names) -/
def FL : List String :=
  ["UInt64", "Buf", "List", "UInt8", "Nat", "Prod", "OfNat.ofNat", "instOfNatNat", "UInt64.instOfNat",
   "HAdd.hAdd", "instHAdd", "instAddUInt64", "HSub.hSub", "instHSub", "instSubUInt64", "HMul.hMul", "instHMul",
   "instMulUInt64", "HAnd.hAnd", "instHAndOfAndOp", "instAndOpUInt64", "HOr.hOr", "instHOrOfOrOp", "instOrOpUInt64",
   "HShiftLeft.hShiftLeft", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64", "HShiftRight.hShiftRight",
   "instHShiftRightOfShiftRight", "instShiftRightUInt64", "HXor.hXor", "instHXorOfXorOp", "instXorOpUInt64",
   "HDiv.hDiv", "instHDiv", "instDivUInt64", "HMod.hMod", "instHMod", "instModUInt64", "BEq.beq",
   "Std.PreorderPackage.toBEq", "Std.LinearPreorderPackage.toPreorderPackage", "Std.LinearOrderPackage.toLinearPreorderPackage",
   "instLinearOrderPackageUInt64", "instBEqOfDecidableEq", "instDecidableEqNat",
   "instDecidableEqUInt64", "ite", "Eq", "Bool", "Bool.true", "instDecidableEqBool", "LT.lt", "instLTNat",
   "instLTUInt64", "Nat.decLt", "UInt64.decLt", "Prod.casesOn", "Prod.mk", "len'", "rd", "len", "put", "bsize",
   "bget", "bset", "bpush", "List.nil", "bnew", "Nat.casesOn",
   "instAddNat", "instSubNat", "instMulNat", "Nat.instDiv", "Nat.instMod"]
end Bridge.Gen.Calls
