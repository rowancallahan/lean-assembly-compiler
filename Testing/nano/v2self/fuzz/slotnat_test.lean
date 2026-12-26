import Nano.Parser.NumSpec
/-! `NumSpec.slotNatP` on C's own source (self_S_input.txt): the slot bound to `(if .. then 1 else 0)` and used only
in `== literal` is Nat (s22 `v`); parameter and `bget` slots are UInt64.  o32 `k` and o38 `k` were Nat slots until
STRICT_GAPS (a def with a let-bound numeral has no shift and no let off the tail walk): their lets now end in the
UInt64 constant `k0`, so they have no Nat slot.
usage: lake env lean Testing/nano/v2self/fuzz/slotnat_test.lean -/
open ParSpec
def src : String := include_str "../self_S_input.txt"
def P : List DefA := ((lexAll (src.length + 1) src.toUTF8.toList).bind refParse).getD []
/-- the Nat slots of def `i` -/
def natSlots (i : Nat) : List Nat := match P[i]? with
  | some df => (List.range (df.nslots + 1)).filter (NumSpec.slotNatP P i)
  | none => []
-- defs 26, 236, 245 are s22, o32, o38 (0-based order of the `def`s in self_S_input.txt)
#guard natSlots 26 == [5]     -- s22: v := if .. then (if .. then 1 else 0) else 1; used in `0 == v`
#guard natSlots 236 == []     -- o32: k (and r) := (if .. then 0 else .. 1 else k0)
#guard natSlots 245 == []     -- o38: k := (if 1048575 < p then 1 else .. k0)
#guard !NumSpec.slotNatP P 26 0   -- s22's parameter q (UInt64, read by `rd x q`)
#guard !NumSpec.slotNatP P 245 8  -- o38's i := bget a 0 (UInt64)
