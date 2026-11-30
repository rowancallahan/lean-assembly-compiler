/- Bridge.Real.DecodeL: the syntactic inverse of the byte-list encoding `NanoDen.encL` (bytes ↦ the Lean term
`List.cons UInt8 (UInt8.ofNat b₀) (… List.nil UInt8)`): `decodeL (encL b) = some b`, so `encL` is injective.

TODO (semantic step, deferred by the owner): `⟦encL v⟧` determines `v` in every model of the prelude env. A con-leche
`Model` fixes no constructor values (`cval` of `List.cons`, `UInt8.ofNat` are arbitrary members of their types), so
this must come from stored prelude theorems. The prelude's current equations (`rd_cons_z`, `lenN_cons`, `u8_u64`,
`br_*64`, …) relate `UInt8`/`UInt64` values only to each other; none maps them back to `Nat`/`Bool` faithfully, so a
model collapsing `UInt8` to a point looks consistent with them. It needs a stored separating theorem (e.g.
`UInt8.toNat (UInt8.ofNat n) = n % 256`, or a `UInt64` `beq` equation into `Nat.beq`) added to `PreOk`/`preludeX`. -/
import Bridge.Real.NanoDen

namespace Bridge.Real.NanoDen
open ConLeche

/-- read back a byte list from its encoding -/
def decodeL : Expr → Option (List UInt8)
  | .app (.app (.app (.const c ls) T) (.app (.const o os) (.lit (.natVal n)))) l =>
    if n < 256 ∧ c = nm2 "List" "cons" ∧ ls = [.zero] ∧ T = u8C ∧ o = nm2 "UInt8" "ofNat" ∧ os = [] then
      (decodeL l).map (UInt8.ofNat n :: ·)
    else none
  | e => if e = nilC then some [] else none

/-- **`decodeL` inverts `encL`** -/
theorem decodeL_encL : ∀ b : List UInt8, decodeL (encL b) = some b
  | [] => by simp [encL, decodeL, nilC]
  | x :: bs => by
    have hx : x.toNat < 256 := x.toNat_lt
    simp [encL, consC, byteC, Engine.apps, decodeL, hx, decodeL_encL bs, u8C]

/-- **`encL` is injective** -/
theorem encL_inj {b b' : List UInt8} (h : encL b = encL b') : b = b' := by
  have := decodeL_encL b; rw [h, decodeL_encL] at this; exact (Option.some.inj this).symm

end Bridge.Real.NanoDen
