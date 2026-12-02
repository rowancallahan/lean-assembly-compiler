# Lean backend: default `real := Float` makes ARM UDIV/SDIV inexact for operands above 2^53

**Summary.** With the default Lean backend settings, Sail emits `FakeReal.lean` (`abbrev real := Float`), from `src/sail_lean_backend/Sail/FakeReal.lean`. In the ARMv9.4-A model, integer division is specified through reals (as the ASL does), so the generated Lean computes UDIV/SDIV in IEEE double precision. The results disagree with the ASL semantics, which use exact reals, for operands above 2^53.

**Versions.**
- Sail `ef5dca5ac`.
- sail-arm `5416ef6` (arm-v9.4-a).
- Lean 4.34.1.
- `FakeReal.lean` is unchanged at sail2 `8fa3dcdcc`.

**Generated code** (`Armv9/Instrs64`, `execute_aarch64_instrs_integer_arithmetic_div`):
```lean
if IsZero operand2 then pure 0
else pure (RoundTowardsZero (div_real (to_real (← asl_Int operand1 is_unsigned))
                                       (to_real (← asl_Int operand2 is_unsigned))))
```
with `real := Float`, `to_real := Float.ofInt`, `div_real x y := x / y`, `round_down x := x.floor.toInt64.toInt`.

**Reproduction** (the model's definitions, evaluated with `#eval`):

| UDIV operands (64-bit) | generated Lean | ASL (exact reals) |
|---|---|---|
| (2^64−1) / 1 | 9223372036854775807 | 18446744073709551615 |
| (2^53+1) / 1 | 9007199254740992 | 9007199254740993 |
| (2^64−1) / 3 | 6148914691236516864 | 6148914691236517205 |

The first row also shows saturation: `toInt64` clamps at 2^63−1.

**Expected.** The same results as the ASL semantics. The Coq output, for example, keeps exact reals in `div_real`/`to_real`.

**Notes.**
- `-lean-real-numbers` switches to Mathlib's `ℝ`, which would be exact. It is not the default, and #1858 reports problems with that option.
- Any ASL idiom that computes an integer via `Real(...)` is affected in the same way, not only division.
- Possible fixes:
  - make exact reals the default for models that use them;
  - or special-case the integer-division pattern `RoundTowardsZero(Real(a)/Real(b))` to integer division (`Int.tdiv`);
  - or document that the Float default is not exact for integer-valued real computations.
