/- Nano/Parser/NdSerLen: length facts of the IR serialization `Nd.ser` / `serL` (Nano/Parser/ParSpec.lean) that the
numeral check (`NumP`), the ownership walk (`OwnP`) and the width proofs (Nano/Run/NdWidthB.lean) all use. One copy
here; the per-proof copies were removed (Testing/notes/DUP_NANO.md). -/
import Nano.Parser.ParSpec
namespace ParSpec

/-- every node serializes to at least one word (its tag) -/
theorem ser_pos (n : Nd) : 1 ≤ n.ser.length := by cases n <;> simp [Nd.ser]

theorem len_le_serL : ∀ cs : List Nd, cs.length ≤ (serL cs).length
  | [] => by simp
  | c :: cs => by have := ser_pos c; have := len_le_serL cs; simp [serL]; omega

theorem mem_serL_len : ∀ {cs : List Nd} {c : Nd}, c ∈ cs → c.ser.length ≤ (serL cs).length
  | _ :: _, _, .head _ => by simp [serL]
  | _ :: _, _, .tail _ h => by have := mem_serL_len h; simp [serL]; omega

end ParSpec
