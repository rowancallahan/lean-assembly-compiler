/- Nano/Parser/ParRep: how Par1's tables represent ParSpec's context `Cx` (definitions; the lookup lemmas `v7_lookup` / `v8_lookup` are in ParInv).
Shape codes: 1 UInt64, 2 Buf, 3 List UInt8 (value), 4 Nat (fuel), s ≥ 5: row s - 5 of the shape table at `d6 + d8 + 3 (s - 5)` = (left code, right code, width).
Binding i (table d9, 4 words): name token position, slot, shape code, input flag.
Def i (table d7, 8 words): +0 name token position, +1 npw (parameter words), +2 number of NON-input parameters (the CALL argument count), +3 result shape code,
+4 loop flag, +5 start of its parameter-code list (cells `d6 + start + j`), +6 source arity (all parameters incl. the input and, for loops, the fuel). -/
import Nano.Parser.ParInv
namespace ParInv
open C BufL ParSpec

/-- the shape code `c` denotes the spec shape `s` in the shape table of `h` -/
inductive ShapeCode (h : Buf) : UInt64 → Sh → Prop
  | uw : ShapeCode h 1 .uw
  | bf : ShapeCode h 2 .bf
  | ls : ShapeCode h 3 .ls
  | nt : ShapeCode h 4 .nt
  | b8 : ShapeCode h 16384 .b8
  | big : ShapeCode h 16385 .big
  | w32 : ShapeCode h 16386 .w32
  | huge : ShapeCode h 16387 .huge
  | any : ShapeCode h 16388 .any
  | pr {c : UInt64} {l r : UInt64} {a b : Sh} :
      5 ≤ c.toNat → c.toNat < 5 + 8192 → bget h (d6 + d8 + 3 * (c - 5)) = l → bget h (d6 + d8 + 3 * (c - 5) + 1) = r →
      bget h (d6 + d8 + 3 * (c - 5) + 2) = (a.width + b.width).toUInt64 →
      ShapeCode h l a → ShapeCode h r b → ShapeCode h c (.p a b)

theorem ShapeCode.ne0 {h : Buf} {c : UInt64} {s : Sh} (r : ShapeCode h c s) : c ≠ 0 := by
  cases r <;> first | decide | (intro z; subst z; simp at *)

/-- the width word of shape code `c` read from `h` (`v9`: 1 for the base codes, else the row's third cell) -/
def v9w (h : Buf) (c : UInt64) : UInt64 := if c < 5 then 1 else if 16383 < c then 1 else bget h ((d6 + d8) + 3 * (c - 5) + 2)

end ParInv
