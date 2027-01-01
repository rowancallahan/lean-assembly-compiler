# WEIRD round six: extended NAT_STEP4 fuzzing

`round6.py CHECK DIR SEED N` (reuses `Testing/nano/nat4/fuzz4.py`'s `CV`/`HELP`/`MAIN`/`PRE`).  `output/` holds one
completed run: `run1.log` (console output), `summary.json` (counts), and the per-batch `.lean`/`.list`/`.ins` files
`check` and `lean` were actually run on.

## What ran

3,500 programs total, split:
- 600 each: `loop_accum` (Nat sum/product threaded across loop iterations, biased to cross 2^64 at a random
  iteration), `discard` (a big Nat computed in a `let _`/tuple-component/match-scrutinee position and then
  discarded), `branch` (an `if`/`match` arm that sometimes computes a big Nat, sometimes doesn't, at a random
  byte-valued threshold), `loopbound` (a loop trip-count itself computed via Nat `+`/`*` biased to overflow),
  `mixed_conv` (Nat/UInt64 round-trips via `fuzz4.py`'s `toN`/`ofN`, biased to the exact 2^64 boundary on both sides,
  plus classic UInt64 boundary constants 2^32, 2^63 for pure conversion-fidelity).
- 300: `hugelit` (a source literal >= 2^64, added to a Nat).
- 200: `option_nat` (coordinator-added axis: Nat as the payload of `Option`, a struct field, or a loop-accumulated
  struct field).

Every program's "should this stop, and exactly when" was computed with Python's arbitrary-precision integers, which
is definitionally identical to Lean's `Nat` for `+ - * / %` (no wraparound, no UB) -- NAT_STATEMENTS.md/NAT_STEP4.md
state the exact same semantics.  Every batch was ALSO run through real `lean` (`~/.elan/bin/lean`, confirmed
`4.35.0-rc3`) via a consolidated `#eval` file per batch (the same technique `fuzz4.job` uses), to catch any mistake
in a hand-written template (precedence, associativity, a typo) against the real elaborator, not just against the
Python model. nano's verdict came from `Testing/nano/nat4/chk.sh`'s `check` binary (built clean, 78/78 jobs, from
this exact commit, ~26s).

## Result: 0 findings in tiers 1-3 (wrong value / wrong accept-refuse / spurious stop)

3,500/3,500 programs: 0 bad. Every accepted program's non-stopping outputs matched real Lean's `#eval`'d value
exactly; every stop/no-stop boundary (loop iteration, byte threshold, or loop-bound value) matched the exact
position our Python model predicted, across ~193,000 individual (program, input) pairs in the five main axes
(600 programs x 25-41 GRID inputs each -- see below). No SPURIOUS STOP was found on this axis (the discarded-value
and untaken-branch axes specifically: in every one of the 600+600 `discard`/`branch` programs, the untaken branch
or the discarded value's *absence of use* never suppressed or delayed the stop, and it never fired when the
underlying sum/product was genuinely below 2^64) -- i.e. nano's strict/eager evaluation of a computed-but-unused Nat
matches real Lean's strict-let/match semantics on this sample.

3 of the 600 `mixed_conv` programs were refused at "lex" -- NOT a nano finding: this was our own generator's random
jitter accidentally pushing the constructed literal `near` to exactly 2^64 or above (e.g. `18446744073709551616 *
(toN u + 1)`), which is the exact same (already-documented, separately tested via the `hugelit` axis) literal-size
limit, not a new bug. Excluded from the "bad" count for that reason, but shown here for transparency.

## GRID, not a full 0..255 sweep

`check`'s CLI runs one shared `.ins` file against an entire `.list` batch, so we use one fixed, shared 41-entry
`GRID` (0..40 dense, plus a sparse scatter up to 255) as the swept input byte, and bias each generator's
threshold/crossing-index to be drawn FROM `GRID` (so the exact crossing point is always among the tested inputs)
rather than sweeping the full byte range, which would have made the real-`lean` cross-check ~6x more expensive for
no extra precision. `edges.py` (already in the repo, exhaustive on 14 fixed values incl. 2^64-1 and 2^64 exactly) is
the complementary "does the operator itself floor/stop exactly right" check; this harness instead pushes the
surrounding-control-flow axes the coordinator asked for.

## The OOM/overflow status-confusion axis (-75 vs -1): NOT dynamically testable at this commit

`NAT_STEP4.md` states the Nat-overflow stop "needs no new code in front of the program: the operation writes -75
into x10 and jumps to word 2, the second word of the exit for too little memory" -- i.e. the real compiled/run
machine code is what would need exercising at varying `work_MB`. This requires an actual compiled nano-compiler
binary (`shim`/`cur.x86`/`nanorun`, as `fuzz4.py`'s `CODE=` mode uses) produced from THIS commit's codegen.

That is not available here:
- `NAT_STEP4.md` itself says (line 2) "the project does not build as a whole" at this commit, and lists
  `Nano/Expr/Correct`, `ShapeP`, `Nano/SelfHost/Bridge/EraseProg.lean`, `Nano/SelfHost/Cert` as broken/not-yet-adapted.
  `Testing/nano/v2self/B2.bin` (the self-hosted compiler image real-binary tests run against) "is not replaced yet"
  per the same file -- it predates the Nat feature.
- We confirmed this independently: `lake build Nano.Main.NativeNano` (the native-codegen entry point, which does
  build Nat-aware codegen per `Gen.g87` below) pulled in `con-leche` and ran for 5+ minutes compiling proof files
  (e.g. `Nano/Expr/Correct.lean`, `Nano/Ownership/OwnPFrame.lean`) without completing; we stopped it rather than
  continue open-endedly, consistent with the time budget and with NAT_STEP4.md's own "does not build" note.
- A separate, parallel session was observed (via `ps`) actively running `lake build Nano.Expr.NatUse` and compiling
  `Nano/Expr/Correct.lean` at `/home/user/wt-nat4` on this same commit while we worked -- i.e. repairing this exact
  build gap looks like it is already someone else's in-flight task; we did not touch that worktree or duplicate
  its work.
- `chk.sh`'s `check` binary (which this harness and `fuzz4.py`/`edges.py` all use) only builds the narrow
  `NumSpec`-rooted reference front end + `Sem`, not the codegen/machine-code path, and has no notion of
  `work_MB`/OOM at all (`Sem`'s `Stop` only has `cap | stuck | big`, where `cap` is an abstract "list is full at a
  fixed size" condition unrelated to the real memory-budget check `memoryNeeded compiled input ≤ call.workLength`).

**Static check in lieu of a dynamic one.** We read the exact code `NAT_STEP4.md` points to:
`Nano/Codegen/Gen.lean:153-163` (`g87`, "+ - * on Nats... A result of 2^64 or more: a0 = -75 and on to word 2, the
exit's rest") and `Gen.lean:189-193` (`g34a`, "the first words: jump to start, the out-of-memory and capacity
stubs"). In every branch of `g87`, the literal `-75` is written into the status register (`g10 10 0 75`,
unconditionally on the overflow path) *before* the final jump (`g13 0 (h + 2) 2`) to the shared word-2 code. That
is: the sharing is of a common exit TAIL (load-status-then-syscall-exit), not of a mutable status value that a later
OOM-specific check could overwrite -- each call site (the OOM stub in `g34a`, the overflow check in `g87`) sets its
own status (`g_912`/`g_9105` for OOM/cap, literal `75` for big) right before jumping in. We found no code path in
`g87` that reaches the shared tail without first setting the correct status. This is a static read, not an executed
test, and is far weaker evidence than actually running `nanorun` at varying `work_MB` against both a genuinely
near-OOM and a genuinely near-overflow input, which we recommend doing once the self-hosted build is repaired
(`Nano/Main/CleanStop.lean`'s `nano_outcome`/`nano_stop_big` are exactly the statements that would need proving,
and per `NAT_STEP4.md` they are not yet proved at this commit either).

## Nat + Option/struct fields (coordinator-added axis): uniformly, and already-documentedly, refused

All 200 `option_nat` programs (`some (a+b) : Option Nat`, a `match` on `Option Nat` doing arithmetic in a branch, a
`Nat` struct field, and a loop accumulating a `Nat` sum in a struct field) were refused by nano at the "desugar"
stage, while real Lean accepted every one. Traced to the cause: `Nano/Lexer/DotSpec.lean`'s `OPT` constant
(line 51) hardcodes the declaration `inductive %o where | none | some (a : UInt64)` -- i.e. nano's `Option`
machinery only ever declares `Option UInt64`, regardless of what payload type the source text actually wrote, and
the field-type grammar `cty` (same file, lines 56-62) only accepts a bare UInt64 word, an enum/struct name, or
`Bool` -- never a `Nat` word (`&`). A plain structure with a `Nat` field (no `Option` involved at all) is refused the
same way. `Testing/notes/OPTION_DESIGN.md`'s own table says plainly: "`Nat` | after NAT_STEP3 3c | until then a Nat
may not enter a field" -- so this is a known, already-flagged, not-yet-done follow-up, not a surprise. Per the
ranking in the task, this is tier 4 (over-restrictive refusal, lowest priority), but it is a CLEAN, total,
deterministic refusal with zero risk of a wrong accept/value (nano simply never accepts a Nat-payloaded `Option`/
field at this commit), confirmed reproducibly with two minimal hand-written cases plus 200 random ones, 200/200
refused, 0/200 accepted.

## A related, separate, also-expected restriction: Nat literals >= 2^64

`hugelit`: 300/300 programs with a source literal >= 2^64 were refused at the "lex" stage (not "desugar" or later);
real Lean accepted all 300 (Lean's own `Nat` literals are unbounded). This matches the task's own framing exactly
("nano's internal Nat representation is a 64-bit machine word") -- nano's lexer represents every numeral token as a
(nat-toNat-of-a-)UInt64-sized value regardless of the literal's eventual type, so it cannot even tokenize a literal
above 2^64-1. Literals up to and including 2^64-1 lex fine. Tier 4, already expected by the feature's own design,
not a bug.
