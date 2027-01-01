/-
witness5_proof2.lean — continues witness5_proof.lean: real-compiler (array/heap-based) PARSER-stage acceptance for
witness5 (Testing/nano/v2self/examples/witness5.lean), using the SAME sparse-trie re-encoding that
Testing/membound/Parse.lean already uses for its four named programs (Testing/membound/Sparse.lean,
SparseParser.lean; `gen_sparse.py`): the real parser `C.y16` (Nano/Parser/Par1.lean) is run over a sparse buffer
`CS.v99`, proved equal to `C.y16` by `CS.v99_abs`/`CS.abs_ofList`, so the kernel never has to build the parser's
201,792-word heap as a dense list.

STATUS (see the subagent's final report for full detail; no `sorry` anywhere in this file):
  * `w5_parses : C.y16 ts5 = ser5` is PROVEN: the REAL parser accepts witness5's tokens `ts5` (from
    witness5_proof.lean) and produces exactly the AST `ser5` that the reference-level parser already proved
    (`refParse_ts5`/`p5Ref_eq_p5` in witness5_proof.lean). Measured (outside this file, `decide +kernel` on
    `CS.abs (CS.v99 (CS.ofList ts5) 1) = ser5`): about 72 s wall time, about 5.5 GB peak memory.
  * The REST of the real pipeline is NOT proven here. `mC x = if C.l10 x == 1 then
    C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []` (Nano/Main/SemDefs.lean) still needs: the layout
    check and lexer `C.l10`/`C.s10` (Nano/Lexer/Lay.lean), the types stage `C.t10` (Nano/Lexer/Typ.lean), the
    number rule `C.u10` (Nano/Parser/NumC.lean), the ownership stage `C.o41` (Nano/Ownership/Drop.lean), and the
    RISC-V code generator `C.g41` (Nano/Codegen/Gen.lean, cheap directly for the other four named programs).
  * Measured directly (this session, not in this file, since both runs fail: no proof to keep): `C.l10` run via
    `decide +kernel` directly on witness5's 914-byte text (no sparse form exists for Nano/Lexer/Lay.lean) is killed
    by the machine's OOM killer after about 74 s, having passed 13.6 GB; it already costs about 7.9 GB / 53 s on a
    646-byte simplified text with the same required features (multiply, match, a loop over the input, Option, and
    a structure with fields). `C.o41` run via `decide +kernel` directly on witness5's own serialized AST `ser5`
    (394 words; no sparse form exists for Nano/Ownership/Drop.lean) is killed by the OOM killer after about 63 s,
    having passed 13.6 GB. Shrinking witness5's text does not by itself fix this: `C.l10`/`C.o41` would need their
    own sparse re-encodings (`gen_sparse.py`-style, one stage each), which is substantial additional work (
    SparseParser.lean alone is about 1,859 lines) not attempted here.
-/
import SparseParser
import witness5_proof

namespace CS

/-- what the parser writes, from a run of the sparse parser (Testing/membound/Parse.lean's `y16_of`, repeated here
since witness5_proof2.lean cannot import Testing/membound/Parse.lean, a `namespace MemBound` file) -/
theorem y16_of {ts out : List UInt64} (h : CS.abs (CS.v99 (CS.ofList ts) 1) = out) : C.y16 ts = out := by
  rw [show C.y16 ts = C.v99 (CS.abs (CS.ofList ts)) 1 by rw [CS.abs_ofList]; rfl, CS.v99_abs]
  exact h

end CS

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **the real parser accepts witness5's tokens**, and produces exactly the AST the reference-level parser proved
(`refParse_ts5`, `p5Ref_eq_p5` in witness5_proof.lean: `ser5 = serialize p5`) -/
theorem w5_parses : C.y16 ts5 = ser5 := CS.y16_of (by decide +kernel)

#print axioms w5_parses
