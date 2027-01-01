<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# The nano witness program: already built, 2027-01-01 (superseded, kept for the record)

This page was started as a plan-with-an-estimate, before building anything, per the coordinator's instruction.
While investigating the named shortcut it checked whether the job had already been done — and found that it had:
`Testing/membound/` (branch `keep_round1_membound`) is this session's own work from the day before, with a
companion theorem (`CompileServes`) already proved, with no hypothesis, for all three real compilers. The
coordinator confirmed this and called off the rest of the plan below. See `WEIRD.md`'s I3/I4 status note and K1
for the citations (`CLAUSE.md`, `compileC_serves`, commit `7b6031dde` wiring `ex1_parses` into `EndRv.lean`).

## What was checked before that was found (kept, since it is still a correct answer to the literal question asked)

The named shortcut, SONNET-RFL's `--text-in-kernel` (`Testing/rflcheck/`), does NOT transfer to `mC`'s acceptance:
it proves `emitXs src = .ok table` in the kernel (~12s for 442 bytes), but `emitXs` (`Nano/Expr/ExprSpec.lean:417`)
is its own reference implementation (`lexN`, `pDefs` — not `Par1`/`C.s10`), so its kernel speed is not evidence
about `mC`'s own (slow, 201,792-word-array) representation. The forward lemma (`mC` accepts ⟹ `emitXs` succeeds)
exists; the reverse does not, and RFL_CHECK adds nothing that would give it. The shortcut that DOES work for
`mC`'s own parser stage is `Testing/membound/SparseParser.lean`'s sparse bridge — which is what the rest of
`Testing/membound/` already used, a day earlier, to build the full witness theorem.
