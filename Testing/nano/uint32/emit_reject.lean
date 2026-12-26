/- emit_reject: the Expr emitter refuses every program that uses UInt32 (signature or body), so no Denotes claim is
made about one yet (Testing/notes/UINT32.md).  usage: cd Main && lake env lean ../Testing/nano/uint32/emit_reject.lean -/
import Nano.Expr.ExprSpec
def emitOk (s : String) : Bool := match ExprSpec.emitXs s.toUTF8.toList with | .ok _ => true | .error _ => false
def mainL : String := "\ndef m (x : List UInt8) : List UInt8 := put [] (rd x 0)\n"
#guard emitOk ("def a (p : UInt64) : UInt64 := p + 1" ++ mainL)
#guard !emitOk ("def a (p : UInt32) : UInt32 := p + 1" ++ mainL)
#guard !emitOk ("def a (p : UInt64) : UInt64 := toU64 (toU32 p)" ++ mainL)
#guard !emitOk ("def a (p : UInt64) : UInt64 := toU64 (toU32 p) + 1" ++ mainL)
#guard !emitOk ("def a (p : UInt64) : UInt64 := toU64 (toU32 p + 1)" ++ mainL)
#guard !emitOk ("def a (p : UInt64) : UInt64 := let c := toU32 p; toU64 (c * c)" ++ mainL)
