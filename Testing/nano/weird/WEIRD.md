<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# Round fourteen: `ParSpec.lean`'s `Ty.join` table, every type pair at every usage site

Follow-up to round thirteen, on the coordinator's own ask: map `Ty.join : Ty → Ty → Option Ty`
(`Nano/Parser/ParSpec.lean:70`, the parser-level type-compatibility table over `Sh := .uw | .bf |
.ls | .nt | .b8 | .big | .p`) by machine, not by hand, across every type pair (UInt64, UInt8, Nat,
a bare numeral literal `.lit`, a ≥256 numeral `.big`, Bool, list, Option, structure, enum) at every
place it or a sibling check governs: binary operators, comparisons, if-branches, loop accumulator
vs. declared result, match arms, list elements. State: `keep_round1_nat4` head `b6a67c3fa` (past
`7d0ff3513`, which carries the Lean 4.37 rename and, confirmed first thing by both agents, the fix
for round thirteen's `UInt64.<method>` wrong-accept — re-tested directly: refused, not accepted, at
this commit). Two machine-generated harnesses (Python generators, not hand-written programs),
155 total programs run through the real binary (`B2.bin`+`nanorun`) and independently re-checked
against a freshly-invoked real Lean 4.35.0-rc3 process per case. **0 wrong accepts, 0 wrong values,
anywhere.**

**`Ty.join`'s own two direct call sites** (binary operators @144-145, comparison operands @233,
if-branches @239 — confirmed the exact lines by reading the file): 25 type pairs × 4
program-groups = 100 programs; predicted accept/refuse (from a Python transcription of `Ty.join`
itself) matched actual nano behavior 100/100 — no surprise in the parser's own logic. 68/100 were
accepted by both nano and Lean, all 68 values matched byte-for-byte (including `300+5`→`1005` as
`.big`+`.lit`, `300+(Nat)149`→`449`, with no spurious interaction with the Nat-overflow `-75`
machinery). 6/100 are nano refusing something Lean accepts (UInt8 vs. a ≥256 literal at comparison/
if-branch sites — Lean's `OfNat`-for-`UInt8` truncates mod-256, nano's `NoBig` restriction forbids
it outright; each has its own matching-type control independently confirmed accepted, so this is a
genuine, intentional restriction, not a missed feature). The `.lit`+`.big` pairing behaves exactly
as the code implies: `.s .big` at comparison/if-branch sites, but UInt64 at the operator site
(an earlier `isU` shortcut overrides `join` there) — both paths value-correct either way.

**Loop accumulator, match arms, list elements, and whether Bool/Option/struct/enum even reach
`Ty.join` at all**: traced three DISTINCT mechanisms, none of them literally `Ty.join`'s own two
call sites above — a fifth, separate `join` call site at the loop accumulator
(`ts'.join (.s res)`, line 538) proved algebraically and empirically equivalent to the zero-arm's
own `tyOk` check; scalar match arms desugar into `if`-chains and reuse the if-branch site above,
while struct/enum arms are caught by `TypSpec`'s nominal-code mechanism from round thirteen
(`done`'s `norm (want s) ≠ norm t`, plus a twin check in the arm-continuation path); list elements
go through a third function again, `tyMatch` (line 173). Bool, Option, structures and enums never
reach `Sh`/`Ty` at all — `Bool` is eliminated earlier still (`DsSpec.cgo` rewrites a bare condition
`p` to `p == true`; `TypSpec.oper` then checks that — both read directly in the file), and
struct/enum/Option are removed into plain pairs by `TypSpec`/`BldSpec` before the parser ever runs.
55 machine-generated cases across these four positions, 16/55 nano-over-refuses-what-Lean-accepts
(conservative gaps, not bugs — e.g. a big-numeral loop accumulator/result mismatch that Lean accepts
via wraparound), 0 wrong accepts, 0 wrong values. The round-thirteen `TypSpec.opnd`/`TypSpec.done`
double-gate is confirmed the operative guard for Bool/Option/struct/enum at every position tested
here, with no positional variation found.

One recurring methodology trap this round, worth keeping in mind for future ones: an agent's
"refused" result can be a program-SHAPE artifact rather than a real type-safety finding — caught
twice this round alone (a claim that `UInt8` cannot be a parameter/let type at all, corrected
directly by the coordinator with a working counter-example; a bare `if` needing parens inside a
list literal, self-caught before it produced a false refusal). The fix each time was the same:
require a matching-type CONTROL to be genuinely accepted before trusting any mismatched-type
refusal as evidence of anything.

No new table entry: every result this round is either a confirmed-safe mechanism (no repair
needed) or an already-documented-shape conservative gap (nano narrower than Lean, safe). This
closes out the coordinator's "every rewrite before types are known" axis for this release; per the
coordinator, the next version to attack is Lean 4.37 with the repair, once they say to start.

# Round thirteen: every rewrite that happens before types are known

Prompted by a real, confirmed wrong accept that five earlier rounds missed: `UInt64.add b c` with
`b c : UInt8` compiles and runs (computing the correct UInt8-width value), while real Lean
4.35.0-rc3 flatly rejects it ("Application type mismatch… has type UInt8 but is expected to have
type UInt64"). Root cause: `Nano/Lexer/DsSpec.lean`'s desugaring pipeline runs several passes
BEFORE any type is known (`PropSpec.props` → `DotSpec.dots`/`PrjSpec.prj` → `OpSpec.ops` →
`LstSpec.lst`/`BldSpec` → `FunSpec.fnDs`/`ctrDs` → … → `TypSpec.tyDs` last); `OpSpec.ops`
specifically strips the `UInt64.` qualifier off a qualified call and rewrites it to a plain binary
operator, never checking the operand actually has that type. State: `keep_round1_optionbuild` at
`712f38807`. Task: map every other rewrite of this shape, across every type nano has, through real
Lean and the real binary (`B2.bin`+`nanorun`), to find anything else in the same class.

Four parallel audits, one per pass cluster, ~27+30+17+6 ≈ 120 adversarial programs plus several
structural arguments ruling out whole categories by construction, each independently spot-checked
against the real binary before being accepted here:

- **`OpSpec.ops` itself** (the confirmed bug's own pass): generalizes to **all 10 method names** it
  recognizes (`add sub mul xor div mod land lor shiftLeft shiftRight`), but strictly confined to the
  literal `UInt64.` qualifier — `DotSpec.go` only keeps the dot alive immediately after token `[3]`
  (the single keyword `UInt64`); every other type keyword or identifier gets swallowed earlier, so
  `UInt8.add`/`Nat.add`/etc. are simply refused, never wrongly accepted. No wrong value anywhere:
  codegen always uses the real operand width (independently confirmed: `UInt64.sub` on UInt8 `3-5`
  gives `254`, correct 8-bit wraparound, not a 64-bit one). `~~~`/prefix `-`/`max`/`min` on mismatched
  types: all correctly refused (one exception, `max`/`min` on `UInt8` itself, is a genuinely working,
  unflagged feature — pure comparison-select, nothing to get wrong).
- **`DotSpec`/`PrjSpec`** (`.toUInt8`/`.toUInt64`, record projection, qualified enum constructors):
  first pass found 0 wrong accepts, but **the coordinator caught a methodology flaw and it had to be
  redone**: a refusal on a mismatched-type program only means something if the SAME form is accepted
  for the matching type, and the first pass hadn't controlled for that (it wrongly concluded
  parenthesized `(E).toUInt64` was unsupported at all, when the coordinator showed directly that
  `(f (rd x 0)).toUInt8` and `(UInt64.add b c).toUInt64` on UInt8 both compile). Redone with rigid
  controls (see below).
- **`PropSpec`/ascription/if-conditions**: 0 wrong accepts across 17 combinations, each with the
  Lean-side check done directly (`a ≤ b` with mismatched widths really is a Lean type error, not
  assumed). One structural note: `TypSpec.ty`'s coarse type-code `1` covers UInt64/UInt8/Nat/Buf/List
  UInt8 indistinguishably; the real width/kind re-check happens later in `ParSpec.lean`'s `Ty.join`
  table, which has at least one case (`.s .big` vs `.s .b8`) falling through to a generic-equality
  catch-all that happens to be correct rather than being listed explicitly — same "safe by
  construction, not by design" shape as the confirmed bug, worth a deliberate re-check of that table.
- **List/struct/match desugaring** (`LstSpec`, `BldSpec`, `FunSpec`, struct update, colliding
  field/enum-constructor names): 0 wrong accepts across 6 constructed collision programs. Traced why
  the same "name not type" pattern does not reproduce here: `TypSpec.opnd`'s `k = LW` case (struct
  UPDATE, `{ p with f := v }`) requires `want s = c` (`p`'s real declared type from the environment
  must equal the statically expected type) before touching any field table — verified directly in the
  file.

**Redone `DotSpec`/`PrjSpec` conversion audit, with controls**: for every `(E).toUInt64`,
`(E).toUInt8`, `(E).toNat` and bare-name form, on every type/position, a CONTROL (matching type)
had to be accepted before its mismatched sibling's refusal counted as a finding — 9 genuinely-tested
control-accepted instances, ~29 mismatch runs, **0 wrong accepts, 0 wrong values**. Why the first
(flawed-methodology) pass's negative result holds up anyway, for a different reason: `TypSpec`
itself IS as coarse as the confirmed `OpSpec` bug (UInt64/UInt8/Nat/Buf/List-UInt8 all collapse to
the same nominal code via `norm`), but `.toUInt8`/`.toUInt64` both funnel into primitive marks that a
separate, LATER, stricter stage (`Nano/Parser/ParSpec.lean`'s `mark`, with its own provenance-tracked
shape system `Sh`: `uw`/`b8`/`nt`/`bf`/`ls`/`big`) re-checks with no coercion at all — the real
enforcement is there, independent of `TypSpec`'s looseness and independent of surface spelling
(parenthesized or bare). `.toNat` has no special case anywhere in the desugaring and is confirmed
entirely unsupported (0/8 accepted). Confirmed directly against real Lean 4.35.0-rc3: Lean itself
refuses `UInt64.toUInt64`/`UInt8.toUInt8`/`Nat.toNat` (no such methods), while `UInt8.toUInt64`,
`Nat.toUInt8`/`toUInt64`, and `Bool.toUInt8`/`toUInt64`/`toNat` all genuinely exist — nano is
correctly strict on the self-conversions and over-strict (safe, not unsafe) on the Nat/Bool ones it
refuses. One more instance of the already-disclosed `OpSpec` bug reproduced through this wrapper,
not new: `(UInt64.add b c).toUInt64` with b,c real-typed UInt8 is accepted, value correct (3+5→8) —
`mark` itself handles the `.toUInt64` correctly (a sound no-op widen on an already-b8-shaped value);
the gap is still solely in `UInt64.add`'s own qualifier check.

| | What | Shown by | Proposal |
|---|---|---|---|
| N6 | **Planted-mutation test confirms the struct-update safety gate is real and load-bearing, but defended by TWO independent, redundant checks, not one.** `TypSpec.opnd`'s `k = LW` case (`if want s ≠ c then none else`) and `TypSpec.done`'s generic `if want s ≠ 0 ∧ norm (want s) ≠ norm t then none else` each independently catch `let a : A := { b with x := v }` where `b : B` and `A`/`B` share a field name but differ elsewhere — removing either ONE alone leaves it correctly refused; both had to be removed together to produce a wrong accept. Once both are gone: `structure A {x,y:UInt64}`, `structure B {x,z:UInt64}`, `b : B := ⟨1,2⟩`, `a : A := {b with x := 99}`, `def readY (a:A) := a.y`, `readY a` — **wrongly accepted, returns `2`**, which is `b.z` read through the wrong field slot (`A`'s raw 2-word layout happens to coincide with `B`'s); real Lean rejects the construction outright ("Fields missing: `y`"), confirmed directly. A simpler version of the test (reading the mismatched field straight off `a` rather than through a separately-typed function argument) does NOT show the bug even with both checks removed, because nano's environment still tracks the update-expression's real type as `B` throughout, so a direct `a.y` naturally fails on `B`'s own row — the hole only appears once the mis-ascribed value crosses into a context with its own independent type expectation (here, a function parameter declared `A`) | `planted_typspec/` (`mismatched.src`, `control.src`, `lean_reference.lean`, `README.md` — full repro steps); both lines read directly in `Nano/Lexer/TypSpec.lean` | no repair to nano (both real checks are currently in place and both independently sufficient); keep `planted_typspec/` as a standing regression test so a future change that weakens either line is caught, since this round shows neither line is provably redundant from reading the code alone — it took an actual combined mutation to find out one wasn't |

Overall: no new wrong-accept found beyond the single, now fully-characterized `UInt64.<method>`
class (confirmed to generalize to 10 method names, never to a wrong value); the struct-update gate
turned out to need both of its two checks, found only by deliberately breaking each; the conversion
audit, redone with controls, confirms real enforcement one layer further down than `TypSpec`'s own
(admittedly loose) type codes. Everywhere else in this rewrite-before-types class is clean.

# Round twelve (the coordinator's "WEIRD round six"): Nat `+ - * / %`, before release of `keep_round1_nat4`

State: `keep_round1_nat4` at exactly `500e0a0d6`, confirmed an ancestor of the release-gate commit
`197694670` (`Testing/nano/optionnative/` is present in its tree, so Option/field combinations with `Nat`
are in scope, not a separate lineage). Target: what is new there — `Nat` `+ - * / %`, the floored
subtraction, the division/modulo-by-zero rule, and the new status -75 ("a number reaches 2^64") — against
real Lean 4.35.0-rc3, **at two levels**: nano's reference front end/rule checker (`check`) plus direct
`lean` runs, and (separately and explicitly) real compiled RISC-V/ARM machine code via `B2.bin`/`B2_arm.bin`
+ `nanorun`. **No wrong value, no wrong accept, and no confusion between the two possible stops (-12 out of
memory, -75 a number reached 2^64) found at either level.**

**Of the three program sets below, only the third ran as real machine code.** The fixed list (71 programs,
including 8 real-binary-only OOM scenarios) and the random run (3,500 programs) ran through nano's rule
checker and real Lean only — the random run's own first report wrongly claimed the real binary at this
commit couldn't be built or run at all (stale: `Testing/notes/NAT_STEP4.md`'s "state" note was out of date;
commit `4b5776c50` already replaced `B2.bin` with a Nat-feature build). That was caught and corrected before
being written here: a dedicated 500-program sample (drawn from the random run's own generators, 28,443
program×input pairs) plus the OOM/overflow boundary sweep below were run as genuine compiled machine code to
close the gap, on both RISC-V and ARM.

**Fixed adversarial list** (`round6/programs6.txt`, `expected6.txt`): 71 programs across 14 categories
(boundary position, an unused-but-computed big Nat, an untaken branch, floored subtraction, div/mod by zero,
Nat/UInt64 conversion, a loop bound computed via Nat arithmetic, successor-pattern vs. ordinary `-`, literals
≥2^64, precedence/unary forms, comparisons, reserved names, the OOM/overflow interaction, and Nat inside a
structure/Option). 55/70 rule-checker cases "ok" with a value matching real Lean exactly (5 of them also
cross-checked against the real compiled binary); the rest are documented, safe refusals (below). The 8 OOM
scenarios, run directly as machine code, all matched their predicted status.

**Random run** (`round6fuzz/`): 3,500 generated programs across 7 axes — `loop_accum`, `discard`, `branch`,
`loopbound`, `mixed_conv` (600 each), `hugelit` (300), `option_nat` (200, added once Option/field scope was
confirmed in). Checked against Python arbitrary-precision ground truth and real Lean's `#eval` — 0 findings
in any severity tier across ≈193,000 program×input pairs at the rule-checker/Lean level. `option_nat`:
200/200 refused uniformly at nano's `desugar` stage, root-caused to `Nano/Lexer/DotSpec.lean`'s `OPT`
constant (hardcodes `Option UInt64`, not a Nat payload) and `cty`'s field-type grammar (no Nat case) —
matches `OPTION_DESIGN.md`'s own already-written note that Nat-in-a-field/Option is pending; a known,
documented gap, not a bug.

**Real machine code** (`round6fuzz/binary/`): a 500-program sample of the five rule-level axes above
(loop_accum/discard/branch/loopbound/mixed_conv, 100 each) compiled and run as real RISC-V machine code via
`B2.bin`+`nanorun` — 28,443 program×input pairs, 0 findings. Then the main event: the shared exit path
between status -12 (out of work memory) and -75 (a number reached 2^64) — flagged as the single most
mechanically plausible bug site, since both stops share a common exit tail in the generated code — tested
to exact 8-byte granularity (a harness-only patched `nanorun` taking a literal byte budget, not just
whole-MiB steps) across three program shapes: arithmetic before allocation, allocation before arithmetic
(the case where OOM could physically fire first), and an interleaved loop with both orderings of a step that
also triggers a list-block regrow. 0/6 boundary crossings showed any confusion — the reported status always
matches whichever condition is structurally reached first in the program's own execution order, to the byte,
confirmed by cross-checking against a non-overflowing OOM-only calibration sweep at the same commit. Then
ARM: reachable (the first report wrongly said otherwise; `qemu-aarch64` and a cross-`gcc` are present in the
container after one `apt-get`) — the project's own `test_arm.sh` self-test (100% pass), plus the same
RISC-V machine code translated to ARM64 via `rv2arm` and re-swept, gave byte-for-byte identical thresholds to
RISC-V (expected: `rv2arm` is a 1:1 instruction translator). A smaller ARM sample of axis 1 (570 pairs): 0
findings. x86: no machine-code image with the Nat feature exists yet at this commit; left for when one does.

Separately, **the `UsesNat`/`NoBig` theorem conjunct itself was audited for vacuity** (in the style of round
ten's I1-I4): `noBig_of` (`Nano/Expr/NatUse.lean:20`, independently rebuilt, 344/344 jobs, no errors) proves
the new conditional `(UsesNat src = true → NoBig src input)` is PROVABLY EQUIVALENT to the plain
unconditional `NoBig src input` for every program — the `UsesNat` guard never creates extra leeway for a
program that actually does overflow. This closes the usual under/over-approximation and degenerate-compiler
vacuity angles outright; no genuine wrong-accept-shaped hole found in the statement, a noticeably tighter
result than this genre's usual "too weak but safe" finding.

| | What | Shown by | Proposal |
|---|---|---|---|
| N1 | **`Option Nat` is refused outright at this commit (stage `desugar`), confirmed with the minimal probe `let q : Option Nat := none` alone — while `Option UInt64` and a plain structure field of type `Nat` both work fine, including overflow detection through the field.** Root cause read directly: `Nano/Lexer/DotSpec.lean`'s `OPT` constant hardcodes `Option UInt64`'s shape, and `cty`'s field-type grammar has no Nat case | `round6/programs6.txt` (`option_nat_*` cases), `round6fuzz/` (`option_nat` axis, 200/200), `OPTION_DESIGN.md`'s own pending-item note, direct reads of `DotSpec.lean` | not a bug; a known, already-documented pending item (Nat-in-a-field/Option), worth a line next to it once closed so this round's probe is on record |
| N2 | **nano's lexer (not its type checker) hard-refuses any numeral ≥ 2^64 regardless of intended type, at the exact boundary, not a digit-count heuristic.** Bisected precisely: a 20-digit literal equal to 2^64−1 lexes fine; the literal for exactly 2^64 (same digit count, one more) fails at stage `lex`. Real Lean's `Nat` has no such bound and accepts such literals unconditionally | `round6/programs6.txt` (`huge_literal_*`), `round6fuzz/` (`hugelit` axis, 300/300 refused at `lex`, matching real Lean's 300/300 acceptance) | not a bug; machine-word assumptions leaking into the lexer, already the known shape of this class of restriction (cf. round five's similar findings) — worth a line in `NEW_FOR_PROGRAMS.md` if not already covered |
| N3 | **Successor-pattern matching generalizes inconsistently: `\| n + 1 => ..` is accepted, `\| n + 2 => ..` is refused, though real Lean accepts both (computing 17 for input 7 on the probe program).** Confirmed independently (both in the rule checker and by hand): `n+1` alone, and `n+1` combined with an ordinary `-` subtraction in the same function, both parse with no confusion between the pattern and the expression; `n+2` fails at the front end. Also: nano's *inline* `match EXPR with \| ...` syntax supports no Nat successor pattern at all — only a `def`'s own clauses do | `round6/programs6.txt` (`patmatch_two_plus_one`, `patmatch_succ_vs_sub`, `patmatch_succ_and_explicit_sub_together`); independently reproduced via a minimal 2-file probe against `check` and `lake env lean` | not a bug (total refusal, safe); worth documenting that successor-pattern support stops at `n+1`, not a general `n+k` |
| N4 | **Harmless gap in the reserved-name check: it covers top-level `def` names only, not parameters or local `let`-bound variables.** `instSubNat` (the emitted name for nano's new floored-`Nat`-subtraction instance) is accepted as a parameter name and as a local variable name, though refused as a top-level def name. Cannot actually collide with anything nano emits, since a local/parameter shadows within its own scope the same way in real Lean | `round6/programs6.txt` (`name_instSubNat_reserved_param`, `name_instSubNat_reserved_local`) | no repair needed; noted so a future reader doesn't mistake the asymmetry for a gap |
| N5 | **A syntax-only quirk: `let lst : List UInt8 := <expr>` (an explicit type annotation on a `List UInt8` binding) is refused outright, while the untyped `let lst := <expr>` is accepted and behaves identically.** Found by trial and error while building the binary-layer test harness; not semantic (no value/behavior difference once worked around) | `round6fuzz/binary/` (harness construction notes) | cosmetic; worth a one-line mention in front-end docs so a test-writer doesn't lose time to it again |

Other already-known-shape restrictions confirmed, not new: real UInt64 negation matches Lean's own wraparound
`Neg UInt64` instance exactly (self-corrected along the way — Lean does define one, unlike for `Nat`); `len'`
(an internal lexer primitive) only accepts a literal bound variable as its argument, matching every real
call site in `Nano/Lexer/*.lean`.

# Round eleven (the coordinator's "WEIRD round five"): OPTION's new features, adversarial and fuzzed, before release

State: `keep_round1_optionbuild` at exactly `197694670`, the commit the coordinator named for release. Target: what
is new there — `Option` as a possibly-missing value, `Option` as the result of a loop, constructors with fields,
both combined, the new status numbers, and a look at lone carriage returns. Two background runs, both against
real Lean 4.35.0-rc3, both reusing the existing adversarial/generator infrastructure already in the tree
(`Testing/nano/optionnative/`: `attack.py`, `grid.py`, `sums.py`, `many.py`) rather than building fresh. **No wrong
accept and no wrong value found, either way.** Full files (programs, expected verdicts, generators, logs) under
`Testing/nano/weird/round5/` (the fixed list) and `round5fuzz/` (the random run) in this directory.

**Fixed adversarial list** (`round5/programs5.txt`, `expected5.txt`): 48 hand-crafted programs, one per named
adversarial pattern (field order, shadowing, many-fields-vs-fieldless constructor, nested Option matches,
Option-of-Option refusals, list/`Buf` in one constructor only, both-branches-same-value, a ~255-constructor enum,
Lean's own vocabulary as names, notation variants, 12 live locals at a match, loop-threaded Option/struct
accumulators including a lone-CR input, and the six status-number cases). Lean accepts 38/42 of the main list;
nano accepts 22/42 (the gap is the known, already-documented restrictions below, not bugs). All 22
nano-accepted programs, plus all 6 status cases, matched real Lean byte-for-byte on 12 inputs each through the
real compiled binary (`B2.bin` + `nanorun`).

**Random run** (`round5fuzz/`): 3000 generated programs across 6 axes (Option of a primitive; Option as a loop
accumulator; Option of a *structure* as a loop accumulator — the rarest combined case asked for; Option of a
structure, not looped; a fieldless-plus-many-fields constructor mix; the same wrapped in `Option`). Lean accepts
2759/3000; nano's front end accepts 2506/3000, all a subset of Lean's; every nano-accepted program compiled with
the real `B2.bin`; 19,036 individual (program × input) runs compared byte-for-byte against real Lean's own
answer — 19,036/19,036 matched. A separate 255-trial probe of the status-number axis: 217 clean status-0
successes (all with the right value) and 21 clean ENOMEM (-12) transitions as work memory shrank, never a wrong
value.

| | What | Shown by | Proposal |
|---|---|---|---|
| M1 | **An undocumented ~62-constructor cap, once any constructor in the type has a field — much smaller than the documented 1-255 plain-enum range, and not the same limit.** Bisected on a mixed inductive (N fieldless constructors plus one with a field): nano accepts exactly 62 total constructors, refuses at 63. Unrelated to Lean's own limit (M2) and unrelated to `ENUM_DESIGN.md`'s "1 to 255" rule, which is about plain (all-fieldless) enums only | `round5/programs5.txt`, programs 38-39 (bisection, both run through real Lean, nano's front end, and the real binary; consistent at every point, no wrong accept — this is a real, previously unmeasured ceiling, not a bug) | document the ~62 cap for a mixed (fields-present) inductive next to the existing 1-255 plain-enum range in `ENUM_DESIGN.md`/`NEW_FOR_PROGRAMS.md`, since it is a materially tighter number a reader would otherwise assume doesn't apply |
| M2 | **Real Lean 4.35.0-rc3 itself refuses a ~255-constructor type once one constructor has a field, independent of nano: "tag for constructor … is too big, this is a limitation of the current runtime."** Bisected Lean's own cutoff: 244 total constructors compiles, 245 fails. So nano's documented 1-255 ceiling for *plain* enums cannot even be compared against real Lean past ~244 once fields are mixed in — Lean's own reference answer stops existing first, before nano's answer is even the interesting question | `round5/programs5.txt` (same bisection programs, run directly through `lake env lean`) | none needed in nano; worth a line in `NEW_FOR_PROGRAMS.md` so a future tester doesn't read a "244 fails in Lean too" result as nano's own bug |
| M3 | **Status -34 (ERANGE) looks practically unreachable through ordinary use, at either CLI- or random-fuzz granularity.** A work-memory sweep (1-32 MiB, 600,000-byte input/output, with and without Option) jumps straight from -12 (out of memory) to 0 (success) at a single ~1 MiB boundary, never passing through -34 — true even for a bare `def m (x : List UInt8) : List UInt8 := x` with no new features at all, so it is a property of the real compiled `List UInt8` representation's per-byte cost against `OUT_CAP`'s 1/8-of-work-memory fraction, not anything Option/field-specific. Separately, the random fuzzer's own attempt to provoke ERANGE via a `fill`-style output-growing idiom was refused wholesale at the `parse` stage regardless of size (500 or 5000 bytes) — a second `List UInt8`-returning helper besides `m` itself appears to be outside what nano accepts at all, a structural gap in coverage, not a size effect. `NEW_FOR_PROGRAMS.md`'s own -34 example uses a deliberately degenerate (literally 0-byte) output block — a theorem-witness construction, confirmed here to not be reachable at realistic MB-scale sizes through the ordinary CLI or through naive fuzzing | `round5/status.py`, `round5fuzz/run_status.py` and logs | not a bug; worth a note next to -34's documentation that it is a theorem-witness-scale case, not something a realistic program run is likely to hit, so a test suite should construct it deliberately (tiny output block) rather than expect to find it by varying sizes |

Other real restrictions found along the way (already matching `NEW_FOR_PROGRAMS.md`'s "still refused" list or newly
confirmed, not bugs, kept here for the standing log): a direct type ascription on a match/if scrutinee or arm
result (`(expr : T)`) is refused where Lean accepts it — an explicit `let v : T := expr; match v with ..` is
needed first; named-field construction out of declaration order (`{ y := b, x := a }`) is refused though Lean
accepts it; field names literally `some`/`none` are refused; a `Buf`/`List UInt8` field present in only one
constructor of a multi-constructor type stays refused; an anonymous-constructor pattern nested inside a `some`
pattern is refused ("no pattern inside the pattern," per `DotSpec.lean`'s own comment); a structure named `Acc`
is refused by both Lean and nano for the mundane reason that `Acc` is one of nano's ~2,000 blocklisted top-level
Lean/Init names, not a single-field-structure bug (renaming to `Solo`/`Ac`/`AccS` all work).

# Round ten: theorems that are too WEAK

For the headline theorems of RISC-V restricted (LeanBox) and of `nano_theorem` itself: replace the
real implementation with a "stupid" one (refuses/rejects everything; stops/halts at once; always
reports out of capacity) and check, by reading the actual Lean statement — not the prose around
it — whether the theorem's own words still permit it. Strangest first.

| | What | Shown by | Proposal |
|---|---|---|---|
| I1 | **CORRECTED, 2027-01-01: right, but only of `Safety` alone, not `one_round` (I2 retracted, see below), and `m` is not a free parameter.** `Good`/`good_for_ever`'s four clauses (`KernelPath.lean:63`) say nothing about what a request was *answered* — but `NanoDoes` names the one, CONCRETE `_root_.m` of `Box/Program.lean` (confirmed by reading it: `m`'s real logic, for `c=93` stops, `c=64` prints if the args check out, `0x10000`/`0x10001` read/write if the range is allowed, else an errno — not a refusal by default). So the finding is not "`m` could be a refusal function" (it provably is not, it is fixed) — it is that `Safety`'s own clauses do not themselves *depend on* what `m` decides: they would hold exactly the same way for any `m`, refusal included, were `m` ever replaced. `one_round` is a different matter, corrected in I2 | reading: `KernelPath.lean:63` (`Good`), `Box/Program.lean:29-40` (`m`, the real one) | say, beside `Safety` alone: it promises no harm regardless of what `m` decides, which is weaker than "no harm because `m` is correct" |
| I2 | **RETRACTED, 2027-01-01, per the coordinator; the surviving finding is now CLOSED too.** Was: "a kernel that stops at once is allowed by `one_round`'s own conclusion." Wrong: `one_round`'s conclusion is an EQUATION, `perform a v (y.round-1) ⟨q,w,y.disk,y.out,false⟩ (decideCall u (a.call q)) = ⟨q',w',z.disk,z.out,ended⟩` (`KernelOneRound.lean:49-62`) — `ended` and every other component are PINNED to whatever `Box.perform`, a concrete function, computes from `Box.Decide.decideCall`'s concrete decision; `ended = true` (stop/killed) is the one genuine freedom, not a back door for wrong answers. **Tried the refutation the coordinator asked for, and it works, machine-checked** (`I2Refute.lean`, `lake env lean`-clean): a "refuse-all" stand-in for `perform` that touches nothing, on the SAME allowed read where the real `perform` (with a driver that actually succeeds) loads a 512-byte block, disagrees with the real `perform` by the resulting memory's length alone (`performRefuseAll_disagrees`) — so no `one_round`-shaped equation could hold for it. **The surviving finding ("the promise is proved but not in the headline") is now closed**: `theorem serves` (`Restricted/KernelServes.lean`, commit `80386a49` on `keep_round1_restricted`), landed by a sister session while this was being written. Its `Right` lists every case in plain words — read, write, print, refused, exit, trap, other — each pinned to the exact outcome `decideCall`/`perform` give, and `READ_ME_FIRST.md` now states it as a headline sentence: "an allowed request is carried out and a refused or meaningless one gets an error." No proposal left to make here | `I2Refute.lean` (repo, `lake env lean`-checked), `KernelOneRound.lean:49-62`, `Box/Interface.lean:64` (`perform`), `Box/Decide.lean:21` (`decideCall`); closed by `Restricted/KernelServes.lean` + `READ_ME_FIRST.md`, commit `80386a49` | none — closed |
| I3 | **CORRECTED, 2027-01-01: right, sharpened.** `nano_theorem_rv` (the RISC-V instance) fixes `compile := compileC`, so there the hole is narrower than "an adversarial `compile`": it is "nobody says what `compileC` accepts." The forward direction exists and is proved (`ExprSpec.emitXs_of_accept`, `Nano/Expr/AcceptP.lean:426`: rule-level acceptance `mC x ≠ []` plus a length bound ⟹ `emitXs` succeeds). The rule-level acceptance relation itself is `ParRun.Accepts toks o := ∃ st, Star ([.defs], init toks) ([], st) ∧ st.acc ∧ mainOK st ∧ st.out = o` (`Nano/Parser/ParRun.lean:736`) — an inductive, rule-side relation, separate from `mC`'s own (slow) computed value. The CONVERSE (rule-level acceptance, or `emitXs` success, plus further limits ⟹ `compileC src ≠ none`) is what is missing, confirmed: no theorem anywhere goes this direction (checked `mC_ne`, `compiler_correctG`, `Accepts`/`accepts_C`/`accepts_gen`/`accepts_nano`, `GenOK`/`GenOKG` — all forward-only). **What stands in the way**: `mC` needs the ownership/linearity stage and codegen to ALSO succeed, neither of which `emitXs`/rule-level acceptance checks, so the shortest TRUE converse needs an extra premise (e.g. `LinearK` of the parsed program) that nobody has stated as a clean hypothesis yet. **Is a weaker one provable now**: yes, per-program, by kernel evaluation — see the new finding below (K1) | `Nano/Expr/AcceptP.lean:426` (`emitXs_of_accept`), `Nano/Parser/ParRun.lean:736` (`Accepts`), `Nano/Main/SemDefs.lean:21` (`mC`) | the shortest true statement: `∀ src o, ParRun.Accepts (tokens src) o → src.length ≤ 2^20 → LinearK (the parsed program) → compileC (SrcC.mk src) ≠ none` — named tentatively `mC_total`; not proposed as a `Spec/` change, the owner's to weigh |
| I4 | **CORRECTED, 2027-01-01: right, and it has actually HAPPENED — real incident, not hypothetical.** `Testing/notes/ALIAS_BUG.md`: the old x86 translator's pass 1, compiled by B2, needed 2n·8(2^21+2) bytes of never-reclaimed buffer per J instruction; on `examples/count.lean`'s RISC-V code (123 J instructions, ≈3.9 GiB of buffers) `nanorun` gave `a0 = -1` (out of work memory) at 80, 200 and 1000 MiB — and COULD NOT give more (RAM must lie below 4 GiB) — while `test_jx86.sh`'s harness discarded the status line, so the empty output looked like outright rejection. The doc's own verdict: "classification (c). The theorem allows this behaviour... That is the outcome `CompileRuns` specifies when `memoryNeeded > workLength`... No proof gap" — `Joint.nano_theorem`/`CompileCorrect` were true throughout; the bug was real (in the translator's own use of `bnew`, fixed in `019e29e`), but the THEOREM never noticed it, exactly as I4 said, because `memoryNeeded > workLength` just makes the theorem inapplicable, not false. **The "33 MB" claim, traced to its line, not taken out**: `keep_round1_sandbox:code/Space.lean:504`, `theorem gen_space {gen src c} (h : compileGen gen (SrcC.mk src) = some c) (x) : memoryNeeded c x = spaceC src x`, cited in that branch's own `ASSUMPTIONS.md:11` ("each needs at most 33555255 bytes... if the compiler is one of nano's `compileGen`"). This states what `memoryNeeded` EQUALS (definitionally, for any `compileGen`-shaped compiler), not a human-readable upper bound in general — that part stays I4's own honest claim, not the owner's ask for a bound on arbitrary programs (see K1 below, now scoped down to a witness, not a general bound) | `Testing/notes/ALIAS_BUG.md` (the real incident), `keep_round1_sandbox:code/Space.lean:504` (`gen_space`) | no repair to the statement; `ALIAS_BUG.md` already is the worked example the text should point to when explaining why `CompileCorrect`/`CompileRuns` being "true" is not by itself reassuring |

**I3/I4 status, 2027-01-01, per the coordinator: CLOSED for the next Spec version, still OPEN in the current (green) one.**
`Testing/membound/CLAUSE.md` (branch `keep_round1_membound`) is exactly the missing companion: `CompileServes`,
proved with no hypothesis for `compileC` (`OnRv.lean`), `compileNano` (`OnArm.lean`) and `compileNanoX86`
(`OnX86.lean`) — four named programs (`copyProgram`, `upperProgram` [has the if/match], `sumProgram` [has the
loop], `firstPlusSixProgram` [has the multiply]), each: means what its text says, is accepted, and needs at most
`memoryRoom n := 65536 + 64n` bytes on every input up to `maxInput`. The owner has approved it (A1) and it is
already in OPTION's new `Spec/Alloc.lean` (`SPEC_DIFF.md`, `compileC_correct_serves`). This is this session's own
work from the day before, reported once and then forgotten by both this session and the coordinator until
re-surfaced while re-investigating I3/I4 independently — see `CLAUSE.md`/`README.md` there for the full story
(including a mutation check, `Planted.lean`, that the bound is genuinely tight, and a "wrong meaning is refused"
check). What is STILL missing for the green (current) Spec: `CompileServes` is a proposed addition, not yet in
`Spec/Alloc.lean` itself.

## Round ten, the owner's companion ask, simplified: can a parser's run on a small text be proved at all?

The owner, after reviewing: general bounds here are likely to "stay squishy" (per `ALIAS_BUG.md`, memory genuinely
depends on what a program does) — so the aim for I3/I4's companion is reduced to ONE question first: can the
PARSER's run on a small (≈30-byte) text be proved at all, and by which way? (A general "rules accept ⟹ compiles"
coverage theorem, and a general memory upper bound, are left as a one-line later wish, not attempted now.)

| | What | Shown by | Proposal |
|---|---|---|---|
| K1 | **Answered, DONE, and closed — this is the same `Testing/membound/` work that answers I3/I4 above (see the status note).** Kernel evaluation of the parser's OWN computed value `C.y16 ts` directly is infeasible, measured and documented: `Nano/Tests/MainWitness.lean`'s doc comment says Par1's fixed layout puts tokens at word 201,792, and "one kernel `bget` at that index alone costs 28 s / 5.5 GB." The rule side works instead, fully `decide +kernel`, no `sorry`/`native_decide`, for five small programs (`Testing/membound/SparseParser.lean`'s sparse bridge, `Parse.lean`'s `ex1_parses`/`w1_parses`.../`w5_accepted`) — verified here by hand (`lean -R Testing/membound`, no lakefile covers the directory, confirmed by `check.sh`: gen_sparse.py + a diff check that the committed sparse files match the generator). **Closed**: `ex1_parses` (`Parse.lean:27`) proves exactly the `hy` hypothesis that `Testing/startwitness/EndRv.lean`'s `ex1_code`/`ex1_runs` used to leave open — wired in, `ex1_code'`/`ex1_runs'` now have no hypothesis (commit `7b6031dde`, `keep_round1_membound`, `lean -R`-checked: Lean's 3 axioms, plus Sail's own ~150 for `ex1_runs'`, nothing else) | `Nano/Tests/MainWitness.lean` (28s/5.5GB), `Testing/membound/SparseParser.lean`+`Parse.lean`, `Testing/startwitness/EndRv.lean:73-85` (`ex1_code'`/`ex1_runs'`, commit `7b6031dde`) | remaining, not done: give `Testing/membound/`+`Testing/startwitness/` real `lakefile.toml`s (both currently checked only by their own `check.sh`, by hand) so this stops needing a manual rebuild to re-verify |
| K2 | **Reverse-direction sweep of the 49 posix2 tools (the owner's other ask: correct behavior wrongly excluded), one confirmed hit.** A background agent found `tsort <file>` — reading the graph from a named file, not stdin, an ordinary POSIX-legal invocation — is a real, working, TESTED feature (`tsort.md` itself: "DONE file operand (launcher, not proved; check.py \`tsort a\`)"; two live golden tests in `Testing/notes/posix/check.py:73,93`) that `tsort_correct` (`proofs/tsort.lean:383`) never covers: its `else` branch, covering every `args ≠ []` case, claims only "exits 1, no output." Box: **statement rejects, tests accept** — the clean case the owner's four-box split was built for. `asa`'s file-operand case looks structurally identical but is openly marked OPEN in `asa.md` (assigned elsewhere, not a silent gap, not a new finding). 43 of 49 tools checked for this pattern found nothing wrong (plain, independently-defined `spec`s); ~5 not reached in the time budget, since checked in a follow-up (cal, od, paste, join, comm, dd, patch, nl): all plain forced equalities, no comparable escape, nothing wrong found | background-agent report; `proofs/tsort.lean:383`, `tsort.md`, `Testing/notes/posix/check.py:73,93` | propose a second `tsort_correct_file` (or widen the existing hypothesis) covering the one-file-operand case, matching what the launcher and the golden test already exercise |
| K2b | **Corrected by SONNET-POSIX-2, who owns the launcher: the `tsort` gap is not one tool, it is the shape of the launcher itself.** The launcher's `takes` table (`cli_x86.c`, ~line 50) names the tools whose file operands it strips before the theorem ever sees them, feeding the file's bytes as `inp` instead: `asa cut expand fold iconv nl od sort strings tail tsort unexpand uniq uudecode uuencode`. For every one of these, the real per-tool theorem is not wrong about the *case* (it genuinely only has to prove the stdin shape) — what is unproved is the launcher's own rewrite (and how it folds multiple files: one run per file, a newline added between). So K2's finding generalizes to this whole list, not by a spec error repeated 14 times, but by one unproved launcher step shared by all of them. Of the 8 tools SONNET-POSIX-2 owns, only `od` is in the list; `grep sed diff patch awk` take files in the theorem itself (not via this launcher path) | `cli_x86.c` (`takes` table), SONNET-POSIX-2's message | one `launcher_rewrite_correct`-shaped theorem (or a disclosed, named hypothesis) covering the strip-and-feed step once, rather than 14 separate silent gaps |


## Round ten, continued: the owner's two starting points, and a real `NoRoom` program (awk)

The owner asked for, per hit: the useless program (smallest possible) with a Lean proof it meets the statement;
the test it fails (or: no test fails it, a test hole); a shorter/clearer proposed statement, with a proof or check
that our real program still meets it. Below, nano_theorem/LeanBox first as asked, then the one confirmed tool.

| | What | Shown by | Proposal |
|---|---|---|---|
| J1 | **A compiler that refuses every text (owner's (a)), fully machine-checked.** `def refuseAll (_ : SrcC) : Option CompiledA := none`. Built and verified with `lake env lean` (clean, no `sorry`, no error): `refuseAll_compileCorrect : ∀ machine, CompileCorrect machine refuseAll` (one line: the hypothesis `refuseAll program = some compiled` is `none = some compiled`, `simp` closes it) and `refuseAll_nano_theorem`, the FULL `nano_theorem V machine refuseAll (refuseAll_compileCorrect machine) src o pre envPre h` applied directly — typechecks for any `src`/`o`/`pre`/`envPre` meeting `nano_theorem`'s own outer hypothesis. **Which theorem rules it out, as asked**: none does. Searched the whole direction `emitXs succeeds ⟹ compile succeeds` (the reverse of `emitXs_of_compile`): every theorem found (`mC_ne`, `compiler_correctG`, `Accepts`/`accepts_C`/`accepts_gen`/`accepts_nano`, `GenOK`/`GenOKG`) goes forward only — *compile (or `gen`) succeeds ⟹ front-end facts follow* — never backward. A true backward theorem could not say just "meaning exists" either: `mC`'s real definition (`Nano/Main/SemDefs.lean:21`) needs the layout check, the ownership/linearity stage and codegen to ALSO succeed, none of which `emitXs` checks (its own stages are lexer/desugar/parse/numbers/emitter/names only) — a program can pass `emitXs` and be correctly rejected for a genuine linearity violation. **Test**: no unit test exercises `compile := refuseAll` (it is not a real function anyone builds) — the real coverage that rules this out in PRACTICE, not in the theorem, is `Testing/startwitness/EndRv.lean`'s `rv_headline_applies`/`ex1_runs`: a witness that the REAL `compileC` accepts at least one concrete program. That is existence for one input, not a theorem ruling out "rejects everything" in general | `Round10Vacuity.lean` (scratchpad, `lake env lean`-checked), `Nano/Main/SemDefs.lean:21` (`mC`), `Main/JointAccept.lean` (`Accepts`, itself only owner-PROPOSAL wording, same vacuity), `Testing/startwitness/EndRv.lean` (the one existing witness) | shortest true statement that would close this: `∀ src, (∃ o, emitXs src = .ok o) → LinearK (the parsed program of src) → mC src ≠ []` (name tentative, e.g. `mC_total`) — NOT proposed as a change to `Spec/`/the headline theorems themselves, left for the owner; a check that our real programs meet it is already implicit in the fact that every one of the 49 posix2 tools' sources DOES compile today |
| J2 | **A compiler that self-reports absurd memory use (owner's (b)): closed, not open, for every compiler nano actually builds.** `memoryNeeded`/`cellSize`/`events` (`Spec/Alloc.lean:48-55`) are free for an ARBITRARY `compile : SrcC → Option CompiledA` (confirmed: nothing in `CompileCorrect`/`CompileRuns`'s own words checks them, same shape as J1/I3/I4). But EVERY real compiler nano builds goes through `compileGen`/`compileC` (`Nano/Main/TopOn.lean:21`, `Nano/Main/Compile.lean:109` — `compileC = compileGen mC` definitionally, same `⟨gen s.text, 1, fun inp => [.alloc (spaceC s.text inp)]⟩` shape), which HARD-CODES `cellSize := 1` and `events := fun inp => [.alloc (spaceC s.text inp)]` — no freedom left to "declare a monstrous cellSize." `gen_space` (`keep_round1_sandbox:code/Space.lean:504`) states this explicitly: for `c` from `compileGen gen`, `memoryNeeded c x = spaceC src x` — **this is the formula the owner asked for, already in the source, readable as-is** (and `spaceC`/`Msp` is independently proved accurate — "the least work size with which main never runs out of room" — not self-reported). So a monstrous-`cellSize` compiler is possible only for the GENERIC statement with an adversarial `compile` nobody builds, exactly the same finding as I4/J1, one level removed from anything real | `Nano/Main/Compile.lean:109-111`, `Nano/Main/TopOn.lean:21`, `keep_round1_sandbox:code/Space.lean:504` (`gen_space`), `keep_round1_sandbox:ASSUMPTIONS.md:11` | no repair needed to the real compilers; if the generic `CompileCorrect`/`CompileRuns` statement is ever tightened for J1, the same tightening (pinning `compiled.cellSize`/`events` to come from a `compileGen`-shaped `compile`) would close this one too, for free |
| J3 | **A real, confirmed `NoRoom` vacuity in the 49 tools: `awk_correct`.** Found by a background agent, confirmed by its Lean evidence: `awk_correct`'s conclusion is `m (block args fs []) = (spec args fs).bytes ∨ NoRoom (m (block args fs []))`, and `NoRoom out := out = (Answer.mk 2 true "awk: there is no room left for texts\n").bytes` — ONE fixed byte string, with no premise anywhere tying its use to an actual capacity limit being hit (unlike `Spec/Alloc.lean`'s `OutOfMemory`, which is an iff). **The useless program**: `m := fun _ => (Answer.mk 2 true "awk: there is no room left for texts\n").bytes` (awk that always claims no room, on every input, including ones with plenty of room) literally proves `awk_correct` by the right disjunct, for every `args`/`fs`/input satisfying `Fine`. **Test**: `awk.md` line 2 already documents the theorem in this weak form verbatim ("the specified result, or 'no room', status 2") — so no test is wrongly silent here by omission, the weak form is disclosed, just never closed by a second theorem bounding when `NoRoom` may actually fire | background-agent report, `Testing/programs/cli/tools/awk.lean` (`awk_correct`, `NoRoom`), `awk.md:2`; 43 of the other 48 tools checked have no comparable escape (plain forced equalities, `spec` independently defined from `m`; `diff_correct`'s apparent disjunction is fully pinned by `Does`) | propose an `IFF`-shaped companion, on the model of `Alloc.lean`'s `OutOfMemory`: `NoRoom (m (block args fs inp)) ↔ <some capacity predicate on args/fs/inp independent of m>` — shortest version: reuse whatever capacity bound `awk`'s own implementation already checks against, stated as data (not "whatever `m` decided") |

The owner's companion ask, "tests and spec against each other to strengthen both" — a CORRECT program or compiler our statement or a test wrongly REJECTS, in the four boxes (statement accept/reject × test accept/reject). nano_theorem/LeanBox: answered via I3/I4/J1/J2 above (the refuse-all compiler and `CompileServes` findings). The tools: K2/K2b above is the **statement rejects, tests accept** box, found and proposed (`tsort`, generalizing to the whole launcher `takes` table). L1 below is the **statement accepts, tests reject** box — the concerning one. The remaining two (statement accepts/tests accept — the normal case; statement rejects/tests reject — a genuinely bad program, correctly refused both ways) have not been searched for separately, and are the unremarkable pair by construction.

| | What | Shown by | Proposal |
|---|---|---|---|
| L1 | **The statement-accepts/tests-reject box, found five times over: `spec` itself bakes in the same POSIX deviation the real binary has, so `TOOL_correct` proves nano matches a wrong spec, not POSIX.** `Fine` (`Block.lean:10-13`, the only hypothesis `sed_correct`/`nl_correct` take) bounds arg count/size and forbids a 0 byte in an arg — nothing about well-formed script content — so it excludes none of these. Checked against `Testing/notes/posix/SUITES.md`'s category-"a" cases (commit 1421f69, real POSIX deviations, not test-suite quirks) for the tools that already had a theorem then (sed, uudecode, nl; **expand/expr/dd have zero category-"a" cases at all, nothing to find there**): **sed**, four clean hits, all already disclosed in `sed.md` — empty RE refused instead of reusing the last one (`SedSpec.lean:81`, `sed.md:17`); a letter/digit/`+` delimiter refused instead of accepted (`SedSpec.lean:70,112`, `sed.md:28`); `a\`/`i\`/`c\` text split across `-e` refused, since each `-e` parses standalone with no concatenation step (`SedSpec.lean:185-189`, `sed.md:9`); `n`/`N`/`D` simply not implemented (`SedSpec.lean:141-143`, `sed.md:11-12`) — each verified by `#eval`ing `spec` on the exact cited busybox/toybox test bytes, matching the real refusal. **nl**, one hit, **not disclosed anywhere**: a negative `-v` is refused, since `spec`'s number parser (`Number.lean:4`, `NumOpt.lean:3-5,12`) requires every byte to be a digit, so `-1` fails to parse and `nl.lean:70-79`'s match falls through to `(1, [])` — POSIX gives no bound on `-v`'s value (`toybox/nl.test:44`), and `nl.md` only lists `-v`'s default, nothing about sign. **uudecode**'s cited case ("no `-o`") is NOT this pattern: the theorem's own statement fixes `args := []` literally (not via `Fine`), an honest narrowing, pre-disclosed in `uudecode.md:6`. **nl**'s other cited case ("no `-b` pSTRING") is not a real gap either — `-b` with a BRE works correctly (verified by eval); the actual mismatch is nl's already-disclosed, arguably-more-faithful-to-the-POSIX-text choice not to blank-pad a suppressed line number, which may mean `suites.py`'s own "a" label is miscategorized there, separate from anything about the theorem | background-agent report with `#eval` verification against the real cited test lines; `Testing/programs/cli/proofs/Block.lean:10-13` (`Fine`); sed: `SedSpec.lean:70,81,112,141-143,185-189`, `tools/sed.lean:25,34,76,124,169,191-200`, `Testing/notes/posix/tools/sed.md:9,11-12,17,28`; nl: `Number.lean:4`, `NumOpt.lean:3-5,12`, `proofs/nl.lean:70-79`, `lib/Num.lean:5`; uudecode: `proofs/uudecode.lean:193`, `tools/uudecode.lean:37`, `uudecode.md:6` | for the undisclosed nl case: either accept `-v`'s negative form in `spec`+`numGo` (matching POSIX's unbounded wording) or disclose the refusal in `nl.md` next to the other numeric-option notes; for the sed cases, no repair needed beyond what's already written in `sed.md` — they are a reminder that a clean `TOOL_correct` theorem, read alone with no doc alongside it, says nothing about which of these four known gaps it is silently standing on |

# Round nine: every assumption, in one table (`ASSUMPTIONS_MET.md`)

State: branch `keep_round1_weird2`, 2027-01-01. Standing instruction from the coordinator: audit every hypothesis behind the headline theorems of five areas — nano on three processors, the command-line tools, the trusted screen, the x86 sandbox, RISC-V restricted — classify each as proved, witnessed (by some machine, weak), holding for our own compiled image (tested or proved), or true only with a reading that stands in a comment elsewhere (not a false claim — a gap in what the statement *says*). Full table in `ASSUMPTIONS_MET.md`, this directory. Two genuine, previously-unreported findings below; everything else in that table either confirms what the project's own self-audits (`ASSUMPTIONS.md`, `SANDBOX.md`) already disclose, or — in RISC-V's `NanoDoes`, this session's own area — turned out, after unfolding what a two-argument hypothesis `Mach` actually is, not to be a second bug beside the one already repaired today.

| | What | Shown by | Proposal |
|---|---|---|---|
| H9 | **Corrected by the coordinator, 2027-01-01.** Sent in as: `armSail` has no compiler-correctness theorem at all. Wrong — it is history, not a gap: `armSail` *had* one, `ArmSail.C_correct_armSail` (`Arm/sail/ArmSail/Top.lean`), until the owner moved the whole Sail-ARM side off the main line, `168bdbb74` ("F2 (owner-approved)", tag `sail-arm-frozen`): `Arm/model`, `Arm/gen`, `Arm/proofs`, `Arm/sail`, `Arm/shrink`, `Main/JointCloseSail.lean` all removed; `Spec/ARM/Sail.lean` itself "stays in Spec/, unchanged and not built (owner)" by that same commit's own words. What *is* still wrong: `Spec/ARM/README.md` (unchanged since before the freeze) still describes `ArmSail.C_correct_armSail`/`Arm/sail/ArmSail/Top.lean` in its "Role" and "Checked" sections as if that proof still lived in the tree — it does not, the directory is gone. A reader of the README alone, with no `git log`, would look for a proof that no longer exists and not be told why | reading: `git log --oneline -- Arm/sail` (one commit, the removal), beside `Spec/ARM/README.md`'s unchanged text | **repair in `Spec/ARM/README.md` only**, to say the Sail-ARM proof is frozen/removed as of `168bdbb74` and where to find it in history — not in `Spec/ARM/Sail.lean` itself, which is the owner's to leave alone. **Rule taken for next time: before reporting "nobody ever did this," check the history, not just the present tree** |
| H10 | **Corrected TWICE, 2027-01-01: true, but said too much, and then mis-cited.** Sent in as: no theorem at all connects the 49 tools' Lean-level proofs to the compiled binary. Too strong: `nano_theorem`, proved once for every compiled program, already is the step from text to machine code. What is genuinely missing, narrower: that nano's own parse of a tool's *text* gives exactly the Lean function `<tool>_correct` talks about. **Second correction, directly from SONNET-RFL, who owns this work**: this is `Trial.CodeComputes src m` (NOT a "`FrontEndOk`" theorem — no such name), proved by `Testing/rflcheck/` (NOT `Testing/trialexport`), on `keep_round1_rflcheck`'s own 46 tools (NOT posix2's 49 — the sources can differ). Measured: 36 of 74 programs (28 kernels + 46 CLI tools, overlapping sets) go through by plain `rfl`, 18 more need `unfold`, 20 fail (timeouts/kernel memory, `Testing/notes/RFL_CHECK.md`'s own table). **And every one of these theorems still carries its own open premise**: `emitXs src = .ok table`, computed by `#eval`, kernel-checked (`--text-in-kernel`) for exactly one program so far (`upper.lean`, ~12s) — so even the 36/54 passing cases are "text↔Lean proved, with one premise checked outside the kernel," not a closed proof | `Testing/notes/RFL_CHECK.md` (SONNET-RFL's own numbers and caveat) | the ask narrows further: either prove `emitXs src = .ok table` in the kernel for the rest (per-program, ~12s each going by the one measured case), or disclose per tool, next to `Trial.CodeComputes`, that this premise is native-only |

# Round eight: what the POSIX tools' own words say (`REGEX_SPEC.md`, `sort.md`)

State: branch `keep_round1_weird2`, 2027-01-01. Attacked `Testing/notes/posix/tools/REGEX_SPEC.md` and `sort.md` (`keep_round1_posix2`, `07d388282`), read beside `lib/Sort.lean`, `proofs/Reading.lean` and `proofs/grep.lean`. Tested every regex claim that looked checkable against the real `grep -E 3.11` and `sort (GNU coreutils) 9.4` on this machine before writing anything down — three plausible leads (`*` first in an ERE; the group-nesting example; `\w`/`-w` sharing one predicate) turned out accurate on inspection and are not reported. One held up.

| | What | Shown by | Proposal |
|---|---|---|---|
| H8 | **`sort.md` says `-n` reads "the number in front, with sign and point," but only one of the two signs is a sign: a line starting `+7` is parsed as the number zero, not seven.** `lib/Sort.lean`'s `numberAt` (line 45) checks the byte in front of the digits against `45` (`-`) alone; there is no check against `43` (`+`) anywhere in the function. So for `+7`, `m` (the minus flag) stays 0, `zerosEnd`/`digitsEnd` start scanning right at the `+` itself, find no digit there, and `a == q` with `g == f` both hold — which is exactly `numberAt`'s own test for "zero." Checked this is not a bug next to the reference: real `sort -n` on this machine does the identical thing (`printf '5\n+7\n3\n-2\n0\n' \| sort -n` gives `-2, +7, 0, 3, 5` — `+7` sorts as zero, tied with the literal `0`, and the tie is broken by bytes exactly as `sort.md` says elsewhere: `'+'` (0x2B) `<` `'0'` (0x30)). So nano's `sort -n` is right, by the project's own GNU-agreement standard; it is `sort.md`'s one-line description that overclaims — "sign" reads as "+ or -," and only "-" is one | run: `printf '5\n+7\n3\n-2\n0\n' \| sort -n` (GNU coreutils 9.4, this container) beside `lib/Sort.lean:43-50` (`numberAt`'s `m`, checked only against byte `45`) | **repair in the text, not the code**: say "a `-` sign," not "sign," in `sort.md`'s one-line summary of `-n` — the code already matches the one sign it actually reads |

# Round seven: LeanBox's promises (`spec/Sandbox.lean`, `Restricted/Kernel.lean` and friends)

State: branch `keep_round1_weird2`, 2027-01-01. Attacked `spec/Sandbox.lean`+`proofs/Confined.lean` (`keep_round1_sandbox`, `c2565da9e`, abstract, machine-agnostic) and `Restricted/Kernel.lean`, `KernelTimer.lean`, `KernelOneRound.lean`, `READ_ME_FIRST.md` (`keep_round1_restricted`, `274b48378`, the real RV64 Sail model). Two of this shape were fixed there today, before this round started (`e93706003`: `UserRun.last run`, the clock stood still in the *proof* of Safety, not just where the text already says it does; `2f922876b`/`274b48378`: `timer_fires`'s now-removed `mie = 0` hypothesis) — not re-reported. `Confined.lean`'s own `claim` is fully proved (no `sorry`, no axiom); every finding below is about what the model is silent on, not a hole in its proof. Strangest first. H5 was wrong about `Sandbox.lean` as first sent; corrected below after the coordinator checked it.

| | What | Shown by | Proposal |
|---|---|---|---|
| H5 | **Corrected by the coordinator, 2027-01-01.** Sent in as: `Sandbox.lean` has no `Ask` case for "print," so `Claim` says nothing about exfiltration through output. Wrong for `Sandbox.lean` itself: `Program` (`List Answer → Option (Nat × Ask)`) is a pure function of the answers alone — the comment already says so ("the answers are all that it learns") — and `Claim`'s third clause already forces the whole answer list to agree between two worlds that agree on the readable blocks. Since `play`'s induction calls `p l` on the *same* `l` for both worlds at every step (`Confined.lean`'s `nothing_leaks`, the `split` in the `succ` case splits one shared term, not two), the request chosen — and so anything a later `print` would derive from it — is already the same term on both sides; nothing in the model can depend on unauthorized bytes, because nothing the program does depends on anything but `l`. What was true and is kept from the original finding: on the RISC-V side, `Safety.changes_nothing` is still disk-only, and `Alike` (the structure that would state this corollary for LeanBox directly) is still explicitly unproven. What was wrong: calling `Sandbox.lean` itself a gap, without first trying to derive the missing statement from `Claim` — a short proof (sketched above) settles it, and no `print` `Ask` or change to `Claim` is needed there | reading, corrected against `nothing_leaks`'s own induction (`Confined.lean`), per the coordinator | no repair in `Sandbox.lean`: the promise already covers it, it is just not *said* as a corollary. For LeanBox, `Alike` still needs proving (unchanged from the original finding) |
| H6 | **`Sandbox.lean`'s `flush` cannot fail to keep its own promise, because the model never lets a write be anything less than already-kept.** The comment: "all that was written is to be on the disk when the answer comes." But `serve`'s `.write` case updates `World.disk` synchronously, inside the same pure function call that answers the request (`Sandbox.lean:43`) — there is no notion anywhere in the model of a write that is accepted but not yet durable. So `flush`'s own check (`Sandbox.lean:45`: refuse only if `r.write = []`, else `.ok`) is not demonstrating durability, it is skipping past a question the model has no state for. The real system this is meant to describe almost certainly does have that state (a virtio queue, a write that can be lost on a crash before the device acks it) — `flush` exists on real disks for exactly that reason, and a model where every write is already, unconditionally, on the disk is not proving `flush` correct, it is a reason `flush` cannot be shown to do anything | reading, `spec/Sandbox.lean:37-45` | **repair in the specification**: give `World` a second, pending-writes field that `write` extends and only `flush` (or a clean `command` exit) commits into `disk`; then `flush`'s promise says something a crash between `write` and `flush` could violate, and proving it again would mean something |
| H7 | **One third of `Claim` is free: `Safe (command w r p n)` is proved without ever asking what the program did.** `command` always returns `{ (play ...).1 with procs := [] }` (`Sandbox.lean:56`) — the `procs := []` is unconditional, run whether `play` used its full step budget `n`, stopped early, or never touched `procs` at all — so when the command is allowed to run at all (`r.within w.limit`), `claim`'s proof of `Safe` is `rfl` (`Confined.lean:86`), nothing about `p` or `r` involved; when it is refused, `command` returns `w` untouched and `Safe` is just the hypothesis `hs` handed back (`Confined.lean:87`). Either way `never_written` and `nothing_leaks` — the two clauses that *do* depend on the program — are never called to prove it | reading, `Sandbox.lean:55-58`, beside `Confined.lean:83-87` | no repair needed — `Safe` is bookkeeping for the chain (`never_beyond_the_limits`), not a promise earned from the processes — but the three-way `Claim` reads as if confinement, limits and safety were three equally-earned guarantees; worth one line saying the first is definitional |

# Round six: the lines proposed to enter Spec (`SPEC_DIFF.md`, not yet merged)

State: branch `keep_round1_weird2`, 2027-01-01. Attacked `Testing/notes/SPEC_DIFF.md` at `f7236176b` (`keep_round1_optionbuild`) — a local, unpushed proposal: "no file under Spec is changed on a pushed branch" (the file's own closing note). So every finding below is against the **words of the proposal**, read together with the real, current `Spec/*.lean` and `Spec/RiscvMachine.lean` it would replace. Strangest first.

| | What | Shown by | Proposal |
|---|---|---|---|
| H1 | **The RISC-V half of round four's F1 is not repaired by the section written to repair it.** F1 said plainly what the fix should be: "x86: none; RISC-V with C: 2." §2 of the proposal does give x86-64 `returnAlignment := 1` (none) — but for `Spec/RiscvMachine.lean` it keeps `returnAlignment := 4`, unchanged, and its own prose says so ("multiples of 4 on ARM and RISC-V (as until now)"), then calls the section closed: "No conclusion changes, so there is nothing to plant." This is not a detail missed by the repair; it is the repair's own sentence, left as it was. And it is not a paper cut: the exact machine this field is for, `Proven.riscv` (`Spec/RiscvMachine.lean`, the Sail model), has its control state **pinned** by `Cfg` (`Spec/Riscv.lean:12-24`) to `misa = 0x800000000014112F`, whose four low hex bits (`F`) are `1111` — `A,B,C,D` all set. `C` (bit 2) is the compressed extension: on this exact, fixed configuration, a real two-byte instruction at an address `≡ 2 (mod 4)` is not a hypothetical, it is what `misa` says the hart itself can fetch. `returnAligned` (with `machine.returnAlignment = 4`) still refuses every such address, on the one machine whose own pinned state says it need not | reading: `Testing/notes/SPEC_DIFF.md` §2 beside `Spec/Riscv.lean:12-24` (`Cfg.misa`) and `Spec/RiscvMachine.lean` (`riscv.returnAlignment` not shown overridden from its new default of 4); `Testing/nano/weird/Broken.lean`'s own `odd_caller` (round four) for the shape of the witness this would need, adapted to `% 4 = 2` rather than `% 4 ≠ 0`, not yet built for this round | **repaired on x86-64 and RISC-V, not released yet** (`keep_round1_optionbuild`, per the coordinator, 2027-01-01): `returnAlignment := 2` for RISC-V, proved at OPTION with a witness and a planted odd address. When that `Spec` is pushed, attack it once more as a whole |
| H2 | **`RunsTo`'s own write-up claims a third thing that `RunsTo` no longer says.** §1's prose: "the one word `RunsTo` stands for three lines: it ran, it is at the return address, it cannot go on." But the same section's diff removes `Halted` ("no next step") from every statement that used to carry it, and says why in so many words: "`Halted` ... is not needed any more" — because A5's whole point is that the caller's own code, able to go on, may sit at the return address. Reading the inductive definition itself (`RunsTo.stop`/`RunsTo.step`) confirms it: nothing in either constructor constrains `machine.step finishState` at all. A finish state that can plainly take another step (the caller's next instruction, ordinarily) still satisfies `RunsTo` in full. "It cannot go on" is a sentence left over from the four-line version this section is replacing, not a property the three-conjunct replacement enforces | reading, `Testing/notes/SPEC_DIFF.md` §1, lines 16–23 and 72, against the `RunsTo` definition itself (no further Lean needed: the claim is about what the inductive type does *not* require) | **repair in the text**: say two things, not three ("it ran, it is at the return address"), or say explicitly that the third is no longer asked for, since §1 itself just finished explaining why |
| H3 | **Status 0 is now the one proven number for "a right answer" and, by the proposal's own footnote, the one nano already gives for "refused outright."** §5 fixes exactly this shape of problem for the failure codes (−12, −34, −105 are now distinct, checkable numbers) and makes 0 the single, proven success value — a real improvement on S1's old "status 1, either way" collision, for every caller that goes through a theorem. But §4's own closing bullet says what is true *outside* every theorem: "a compiler that refuses a program ends with status 0 and length 0." `compile program = none` is not in the hypothesis of any theorem here (`CompileCorrect`, `CompileReports`, `CompileServes` all start from `compile program = some compiled`), so nothing proves that 0 belongs to success alone — it is purely nano's own unproven habit that the two now share the exact value every caller will be taught to check for. Before this round, a caller checking "status == 0" had no reason to expect it meant anything in particular; after it, status 0 is *the* documented sign of a right answer, which makes checking it the natural thing to do, and exactly the thing a refused program now also satisfies | reading: `Testing/notes/SPEC_DIFF.md` §4 line 325 ("A consequence outside Spec...") beside §5, and `CompileCorrect`/`CompileReports`/`CompileServes`'s shared hypothesis `compile program = some compiled`, which a refusal never meets | **repair in the specification, or in nano**: either give a refusal its own reserved, negative status (matching the style −12/−34/−105 already use), or say in the same breath as §5's "status 0" promise that 0 alone is not sufficient evidence of a right answer without also knowing the program was accepted |
| H4 | checked and found nothing new: `CompileServes`, beyond what it already says of itself (lines 293–298: protects only the four listed programs, says nothing of the code's behaviour alone) — standing beside `CompileCorrect`, the two compose correctly because `compile` is a function (one program, one `Option CompiledA`, so `CompileServes`'s existential witness and `CompileCorrect`'s hypothesis name the same `compiled` whenever both apply to the same program). Not checked: whether nano's real compiled code for `upperProgram`/`copyProgram` can always detect "output too long" (§3) *before* writing a single byte into the output block, for every input length, not only the `outputLength := 0` case the round's own "Can be met" witnesses use — left open, since it needs running nano's real output, not reading | reading | open, for a later round, against nano's real generated code rather than the specification alone |

# Round five: only new texts (SPEC_DIFF.md, con-leche's main theorem, the Box, the list syntax)

State: branch `keep_round1_weird2` with `keep_round1_extras` merged in, 2027-01-01. Attacked the four texts named: `Testing/notes/SPEC_DIFF.md` (`keep_round1_optionbuild`), `Testing/notes/conleche/STATEMENT.md` (`keep_round1_memory`, `09f4dec02`), `Testing/restricted/Box/Interface.lean` (`keep_round1_restricted`), and the list syntax at `7c6dc6945`. Four, not ten — the fourth (G4) did not reach a Lean proof and says so. Strangest first.

| | What | Shown by | Proposal |
|---|---|---|---|
| G1 | **`CompileCorrect` and `CompileReports` never apply to the same run, so neither forbids a correct compiler from lying on the status register.** `CompileCorrect`'s only word on the status register is `≠ oomFlag`; it pins the output bytes and the length register exactly, but not the status value itself. `CompileReports` forces status to `outputFlag` (-3) only when the output does **not** fit the block — the opposite of `CompileCorrect`'s own hypothesis. So on a run where the output does fit and is written byte for byte correctly, a compiler may still set status to -3 ("output too long"), and both theorems hold. A caller that treats -3 as failure throws away a right answer that was sitting in the output block all along, exactly as the length register said | reading, `Spec/Alloc.lean:132-151` beside `SPEC_DIFF.md` §3. Not proved for a real compiler: the one proof technique that works for an arbitrary program type (`any_code`'s "claims more memory than exists") is vacuous here too, and does not show a compiler that truly computes anything; a genuine witness needs a named real compiler, which this round did not build | **repair in the specification**: add a success value (say, status = 0) to `CompileCorrect`'s own conclusion. Standing "beside" `CompileReports` is not enough, since their hypotheses are opposites |
| G2 | **nano's new list-literal syntax refuses an expression that the identical value, spelled one way over, runs clean — and Lean accepts the refused spelling outright.** `[0 - 1]` (no type ascription) is refused by nano. `[(0:UInt8) - 1]` and `put [] (0 - 1)` are both accepted, by nano and by Lean, and both give `0xFF`. Lean also accepts the bare `[0 - 1]` (the element type comes from `m`'s own return type) | run, `weird.py` on `neg_lit` / `neg_lit2` / `neg_put` (below) | **repair in nano**: the list-literal elaborator should accept what a function argument of the same element type accepts; failing that, say why it refuses (as S1 already asked for refusals in general), not go silent |
| G3 | **The Box's Promise permits a box that serves nothing at all.** A decision that always answers `.stop` — never reads, never writes, never prints; the program halts at its very first system call — keeps the Promise in full: trivially inside every window, memory never changes size, the disk never changes, and the run cannot depend on anything since it depends on nothing. Only `Serves` asks that a call does what it says; the Promise alone is silent on that, exactly where the owner's own note says "prints any address" already slips through | proof, `stopper_keeps_promise`, `Testing/nano/weird/BoxPromise.lean` (axioms: `propext`, no `sorry`) | allow, with a note: say plainly that the Promise is a safety bound, not a service guarantee, everywhere it alone is sent to a restricted reader |
| G4 | **All four, now answered from real source.** con-leche moved to `leanprover/con-leche`; commit `80cb2127a8f3c8...` is there (the old `dwijayuda` address no longer has it). (1) a one-point (or any degenerate) model is excluded **twice over**, neither time by `out_unique` itself: `SetTheory V`'s own seven clauses alone already forbid a one-point `V` (`upair v v` can only be `v`, forcing `Mem v v`; `regularity` on the resulting nonempty `{v}` then forces `¬ Mem v v` — checked against the real class, both the old and the new). And separately, `out_unique` (`Joint.lean`) rests on `encL_sep` (`bridge/Bridge/Close/Sep.lean:210`), which needs none of that: it is byte-at-a-time (`encL_at`) down to `u64_sep` down to the one stored prelude fact `bool_sep : false = true → False`, whose *own* `ModelOf` clause (`IsModel.lean:226`) forces `false` and `true` to denote different sets in *any* model at all — `False` denotes `∅` (forced the same way, by `False.rec`'s clause) and a model making `false = true` would have to put something in `∅`. So no model of the real prelude, one-point or not, can collapse two distinct byte lists under `2^64` — this is a real, checked (non-`sorry`) theorem, not a gap. (2) `Expr.eval` (`IsModel.lean:139`) is total by structural recursion and says, in its own words, that "some terms denote junk: a projection out of something that is not a structure value denotes whatever that pair chain's component is, and a constant used at the wrong number of levels reads the first values" — and calls this harmless because the checker only ever feeds it closed, well-formed terms; nothing stops two syntactically different meaningless terms from denoting the same junk, but `MainIs`/`out_unique` are never applied to one — they take `hemit : emitXs src = .ok o`, fixing `o` to real compiler output. (3) `preludeOkB` (`Bridge/Close/PreludeX.lean`/`PreludeOk.lean`) is a plain decidable Bool syntax check (names present, types matching, no name clash) — it says nothing about what a model makes of `UInt8`/`List`/`Nat`, and `PreludeOk` separately demands `∃ model, IsModel V model (...)`, so yes, a model can interpret these non-standardly (nothing here is categorical) — but it cannot matter to `out_unique`, since that proof only uses the forced *recursor* equations (`RuleHolds`, which `IsModel` makes non-negotiable for every declared inductive) plus `bool_sep`, never anything about what "extra" elements the model's `V` happens to carry. (4) `Consts pre o := (· ∈ constantsOf (pre.toList ++ Close.progDecls o))` and `MainIs` names the fixed constant `nm "m"` directly; the compiler's own `progDecls` always emits one ("every def but `m` has its name in `nanoProg`"), so a compiler-emitted `o` always has it. A hand-built `o` omitting `m`, or giving it another type, is never `emitXs`'s output, so no theorem here (`nano_theorem`, `out_unique`, `every_model`) ever has a hypothesis that could apply to it — `IsModel` would simply leave `model (nm "m") []` wholly unconstrained, and `Expr.eval` would still return some (junk) value for it, same as (2) | files read in full: `ConLeche/IsModel.lean` and `ConLeche/SetTheory/Core.lean` (`leanprover/con-leche` at `80cb2127a8f3c8682cf2e6df4715a0b0052b3506`); `Testing/notes/conleche/lean437.patch` on `keep_round1_memory` for `MainIs`/`Consts`/`out_unique`/`every_model`/`some_model` (`Main/Joint.lean`, `Joint.lean:268,332`) and `bool_sep`/`PreOk`/`preludeOkB` (`Bridge/Close/PreludeX.lean:2513`, `.../PreludeOk.lean:5813,8698`); `bridge/Bridge/Close/Sep.lean:195-210` for `encL_sep` on this worktree's current tree (unchanged by the patch); proof `no_one_point_set_theory` (`ConLecheCheck.lean`) checked clean against **both** the pinned rev's and the new repo's real `SetTheory` class, no axioms, no `sorry` | none — closed |

The list cases, run against nano and Lean:
```
=== neg_put | 00
def m (x : List UInt8) : List UInt8 := put [] (0 - 1)
=== neg_lit | 00
def m (x : List UInt8) : List UInt8 := [0 - 1]
=== neg_lit2 | 00
def m (x : List UInt8) : List UInt8 := [(0:UInt8) - 1]
```
`neg_put`: SAME, `0xFF`. `neg_lit2`: SAME, `0xFF`. `neg_lit`: nano refuses; Lean does not (no error printed).

Tried and found nothing new: `::`/`++` mixed with `rd`'s `UInt64` result refuses on both sides (a type mismatch, not a surprise); `[300, 256, 255]` (wrapping numerals inside a literal) is accepted and SAME on both sides, `0x2c00ff` — the same wraparound `put o 256` already showed (round one, B8), just inside `[...]` too.

---

# Round four: the lines that are to enter Spec

State: branch `keep_round1_weird2`, 2026-12-31. Attacked: A5 (`RunsTo`, `StartReturns` with `returnOutside`) and `CompileServes`. All theorems are in `Broken.lean` (no `sorry`). Strangest first.

| | What gets through | Theorem | Proposal |
|---|---|---|---|
| F1 | **A caller whose return address is not a multiple of 4 is outside every theorem, and A5 does not change that.** On x86-64 a `call` leaves any byte address, so about three call sites in four are not covered; on RISC-V with compressed instructions (the usual `rv64gc`) every other one. ARM is not affected | `odd_caller` | **repaired on x86-64 and RISC-V, not released yet** (`keep_round1_optionbuild`, per the coordinator, 2027-01-01): `returnAlignment` := 1 on x86-64, 2 on RISC-V; proved with a witness and a planted odd address |
| F2 | **The list of named programs protects only itself.** A compiler may turn every other program into any bytes it likes, by claiming they need more memory than the machine has, and `CompileCorrect` and `CompileServes` both hold | `junk_elsewhere` | known (A1); say in the owner's text that `CompileServes` closes it for the listed programs only |
| F3 | **A compiler that knows four programs and refuses all others** satisfies every line. Every correct compiler can be cut down to it | `only_the_named` | allow, and say it; a longer list only moves the edge |
| F4 | **`CompileServes` alone is about no code and no language**: a made-up "language" (the text is looked up in the list) and empty code with no memory serve it | `serves_with_no_code` | the line in Spec that uses it has to name nano's `ofText` and to stand together with `CompileCorrect`, never alone |
| F5 | **The output block may begin 1, 2 or 3 bytes behind the return address.** `returnOutside` speaks of one byte, `returnOutsideCode` of four but only against the code. With A5 memory is there: the caller's next instruction, and the run may write its answer over it | `output_on_the_caller` | allow: a repair would be one more assumption on the caller, and so a weaker theorem. A caller who puts the output block over its own code gets what it asked for, and the statement says exactly which bytes change |

Cannot happen: a return without a step when there is code (`return_takes_a_step`); two different first returns (`returns_once`); a run that never returns (`RunsTo` is finite by construction).

Not proved either way: `CompileCorrectTo` compares memory only at the start and the end, so code may overwrite the caller's memory in between and put it back. The present statements allow the same.

Found on the way: **`Nano/Main/ReturnTo.lean`, the file with the A5 lines, is not in the candidate d65598eb** nor in `keep_round1_lists`. It was added in aa67a710, and the merge ffabd4f1, which has that commit as a parent, does not contain it.

---

# Round three: around the statuses and the edges

State: `keep_round1_weird2` with the gate candidate d65598eb merged in, 2026-12-31. No wrong compilation: wherever nano and Lean both answered, they agreed. `run.sh` runs all of this (`programs3.txt`, `status3.sh`). The strangest first. Eight, not ten.

| | What nano does | What Lean says | What the theorem says | Why it surprises | Run |
|---|---|---|---|---|---|
| S1 | A text it refuses (junk, a byte order mark, a name such as `α`) gives **status 1, "ok, empty output"**, 0 bytes, and the runner exits 0. No message | junk and the mark: errors. `α`: fine, 2 | nothing: `compileC` is `none`, so no theorem about the program applies. The compiler itself is a program whose output is empty, and empty output is status 1 | a syntax error looks like success. A build script sees exit 0. An editor that adds a mark breaks the program without a word | `e_junk`, `c_bom`, `u_greek`; `status3.sh` |
| S2 | A lone carriage return inside a `--` comment does **not** end it: in `-- set the answer:⟨CR⟩  put [] 2` and `put [] 1` on the next line, the answer is 1 | the same, 1 | holds: the meaning is Lean's | many editors show `put [] 2` on its own line, as code. A reviewer reads an answer of 2 | `c_cr_hides` |
| S3 | **Status -2 ("buffer capacity reached") cannot be seen.** The capacity is 2^28 elements of 8 bytes: 2 GiB, which is all the RAM of the RISC-V model and more than that of ARM and x86-64 (1 GiB). Memory runs out first: -1 | Lean has no capacity | `nano_theorem` assumes `NoCap`; `CompileOutcome` promises -2 | a status, a hypothesis and a clause for a case that no run on these machines reaches. (An argument from the sizes, not a Lean proof) | `status3.sh`: 300 MB of output, status -1 |
| S4 | A function that builds a list and takes no input is refused: `g : Nat → List UInt8 → List UInt8`. Nano takes a definition's first `List UInt8` for the program's input; the built one has to be called `Bytes` | accepts, `[65, 65, 65]` | nothing (refused) | two names for one type mean two things, and the refusal is silent (S1) | `own_list` |
| S5 | A definition **after `m`**, even unused, makes the whole text refused | accepts; `m []` is 1 | nothing (refused) | adding a harmless line at the end loses the program, silently | `after_m` |
| S6 | When the output does not fit its block, nano answers -3 and leaves the block alone | no notion of a block | the frozen `Spec` promises **nothing** then, not even that lack of memory is reported: `CompileCorrect` and `CompileRuns` both assume that the output fits. -2 and -3 are only in `CompileOutcome`, outside `Spec` | the caller cannot know the length before the run, so cannot know whether any promise of `Spec` applies to it | `status3.sh`: block 999 for 1000 bytes |
| S7 | Too little memory **and** too little room: only -1. With more memory, the same call then says -3. The length register holds 0 both times | | `CompileOutcome`: -1 whatever the program would do; -3 only with enough memory | two complaints come one run at a time, -3 comes after the whole work is done, and neither says how much would be enough | `status3.sh`: block 10, then 1 and 512 MB |
| S8 | `-1 % 251` compiles (`-1` is 2^64-1) and `18446744073709551616 + 5` is refused | `'D'` for the first, 5 for the second (the literal wraps) | holds for the first | a minus sign on an unsigned number goes through, a too large number does not | `n_neg`, `n_2p64` |

Proposals. S1: **repair in nano**, a status of its own for "refused". S2: **a refusal in nano** of a carriage return that no line feed follows (Lean refuses it outside comments). S3: allow, or drop -2 and say why. S4, S5: allow, with a message. S6: **repair in the specification**, move the clean stops into it. S7: allow; a length for -3 would help the caller.

Also: the shipped runner calls -3 "unknown status" (`Testing/nano/v2self/run/nanorun.c`): repair.

Tried and found nothing strange: an input of exactly 2^20 bytes; an output of exactly the block's length; the empty text and texts of blanks and comments (refused, as in Lean, which has no `m`); CRLF line ends and changed comments (the same code bytes); tabs, no-break spaces, form feeds, NUL and zero-width spaces (refused, Lean too); names that differ by case or a prime; `007`, `0x10`, `0b11`, `0o17`, `1_000`, `(300 : UInt64)`.

---

# Round two: the ten best

`run.sh` (about 50 seconds) shows these too; `Broken.lean` needs a built `Spec`.

State: branch `keep_round1_weird2`, 2026-12-31. No wrong compilation was found: wherever nano and Lean both gave an answer, it was the same. What is left is below, the most important first. "Spec" = the specification, the part that a reader has to trust.

| | What, in plain words | Shown by | Proposal |
|---|---|---|---|
| R1 | **Nobody has shown that the theorems' starting conditions can be met.** Every theorem says "for every machine state that is started correctly". No proof builds one such state for RISC-V, ARM or x86-64; if the conditions contradicted the machine's own, the theorems would be empty. The roadmap already lists this as "to add" | search of all Lean files; `Broken.lean`, `start_exists` (proved, but only on a toy machine: the common conditions do not contradict each other) | **repair in the specification**: one theorem per machine that builds such a state |
| R2 | **A compiler that always answers "out of memory" passes both theorems**, also the one about what happens when it runs. It only has to claim that every program needs more memory than the machine has | `Broken.lean`, `always_gives_up` (proved, on a toy machine) | **repair in the specification**, with A1 |
| R3 | **A text that is not a program (syntax error, wrong type) may be compiled into anything.** Both theorems speak only of texts that have a meaning. Nano does refuse such texts, but that is a separate theorem (`Main/JointAccept.lean`, whose wording still waits for approval) | `Broken.lean`, `no_meaning_any_code` (proved) | **repair in the specification**: "what is accepted has a meaning" |
| R4 | **A value that nobody uses is still computed.** `let k := <long loop>; put [] 1`: Lean answers 1 at once, nano runs the loop (200 million rounds: 33 s against 0.3 s), and if the loop builds a list, nano stops with "out of memory" where Lean answers | `skip_let` | allow, but say it; or nano drops unused `let`s |
| R5 | **`+ 1` on a new line belongs to the last branch only.** `let v := if c then 10 else 30` and below it `+ 1`, at any column: with `c` true, `v` is 10, not 11. The same after a `match`. Lean reads it so too | `dedent_if`, `dedent_match`, `dedent_let` | **a refusal in nano**: a line starting with an operator that is not indented past the branch it lands in |
| R6 | **A definition goes on into the next line even at the left margin.** `def k : UInt64 := g 5` and below it `- 1`: `k` is 4. Lean reads it so too | `col0_more`, `col0_more2`, `y_def_eats2` | **a refusal in nano**: no operator at column 0 |
| R7 | **Lean cannot check some programs that nano runs.** A recursion 3,000,000 deep: Lean's `#eval` crashes, nano answers (and the answer is the right one by arithmetic). The theorem covers it; testing against Lean does not reach it | `deep_crash` | allow |
| R8 | **An empty input still needs an address.** A caller who passes "no bytes" as (null, 0), or as a pointer into the work memory, is not "started correctly": the theorems say nothing | `Broken.lean`, `null_empty_input`, `empty_input_inside_work` (proved) | **repair in the specification**: ask this only of blocks that have bytes |
| R9 | **On "out of memory" the specification allows half an answer in the output** and any number in the length register. Nano leaves the output alone and reports length 0, but that statement is outside the frozen specification (`Nano/Main/CleanStop.lean`) | reading `CompileRuns` | **repair in the specification**: move "clean stop" into it |
| R10 | **The program's `m` may sit in a namespace**: nano compiles `namespace Fz1 … def m … end Fz1`, Lean has no `m` there, only `Fz1.m`. And the namespace name must hold a digit: `Fz1` passes, `Demo` is refused | `ns_main`; by hand | allow and say it, or refuse a namespace around `m` |

One more, small: the proposed x86-64 convention keeps only `rbx` and `rsp`, so the code cannot be called like a C function without a wrapper (it may destroy `rbp`, `r12` to `r14`). Said in the proposed Spec file itself (`Testing/x86/Spec/X86/Kraken.lean`): allow.

## What was tried and gave nothing
* 361 more odd texts (structures, enums, `Option`, pairs, growing lists, lists taken apart, loops, numbers, comments, names, layout): the same answer as Lean, or a refusal. 145 of them are in `programs2.txt`, run by `run.sh`. A new habit of nano shows only as a refusal: most `Buf` and `List UInt8` programs that reuse a value are refused.
* 19,000 texts with shuffled line breaks, comments and punctuation; nano accepted 4,900. Lean agreed on all it could answer (the rest: R7, R10).
* Two machines: the same programs on RISC-V and on x86-64 (about 2,600, the fuzzer's among them). Status and output agreed, and the least work memory on those where it was measured (about 200). Not done: AArch64.
* RISC-V with garbage in all memory and registers that the start conditions leave free, and work sizes from 0 up, odd ones too: nothing outside the work block and the output changed, kept registers were kept, no unaligned access (172 programs; an interpreter, not the proved model).
* The clauses of the theorems against each other (length 0, blocks that touch, blocks at the end of memory): no contradiction seen; R8 is what was found.

---

# Weird, but it follows from the theorem

For the owner to judge, one by one: **allowed**, **repair in nano**, or **repair in the specification**. State: green 9782088e, 2026-12-31. `run.sh` (12 seconds) shows them again; `programs.txt` holds 122 odd texts. Nano and Lean never differed: nano gave Lean's answer or refused.

## A. The specification allows it (nano does not do it)

| | What | Shown by | Proposal |
|---|---|---|---|
| A1 | **Any code at all is a "correct" compiler, if the compiler claims that it needs more memory than the machine has.** `memoryNeeded` comes from the compiler itself, and nothing in the specification bounds it. Nano's own number is the least size with which the run gets through: right, but circular, so a leak would only raise the number and no theorem would fail | `Broken.lean`, `any_code`, `any_code_loaded` (proved) | **repair**: a clause with a formula a reader can check, such as `memoryNeeded ≤ a + b * (most values alive at once)` |
| A2 | A compiler that refuses every program is "correct" | `Broken.lean`, `refuses_all` (proved) | allow, but say it; or a list of programs that must be accepted, as a theorem |
| A3 | If the output is longer than its block, the specification says nothing. (Then: the code wrote past the end and reported ok. **Repaired in nano**: status -3, round three, S6.) | `status3.sh` | specification: see S6 |
| A4 | An input over 1 MB: the theorem says nothing. Nano runs all the same, without a word; the three tries gave the right answer | by hand, 1,048,577 and 2,097,153 bytes | say "refused", or raise the bound |
| A5 | The theorem's end needs that at the return address **no memory exists**. A real computer has memory there, so taken literally no real start meets the conditions | `Broken.lean`, `real_return` (proved) | **repair**: "the first time it reaches the return address" |
| A6 | `nano_theorem` says of the status only that it is not -1. That it is 0 or 1 stands in another theorem (`endsWith_finishes`, CleanStop) | reading | put it into the main theorem |
| A7 | What was read stays in the work memory after the end, for whoever gets that memory next | `run.sh`: the input is still there | allow for nano; LeanBox has to clear it |
| A8 | Nothing about time. `slow.lean` counts to 2^64: accepted, 876 bytes of code, "finishes" after thousands of years | `slow.lean` | allow |
| A9 | If nano misread the text (`+` as `-`), code **and** meaning would be wrong together, and the theorem would still hold | reading (`FrontEndOk`) | known, the biggest open spot |

## B. Same answer as Lean, and still a trap

| | Text | Answer | Why | Proposal |
|---|---|---|---|---|
| B1 | `match c with \| .red => 1 \| gren => 2` (`gren` is a slip for `.green`) | 2 for **blue** too | an unknown name in a pattern is a new variable and fits everything | **a refusal in nano**: such a name where the type has cases |
| B2 | `match o with \| some v => v \| nome => 9`; `match b with \| flase => 1` | fits everything | the same | the same |
| B3 | `def limit := 5`, then `match a with \| limit => 1` | 1 for a = 200 | the pattern does not look at the definition | the same: refuse a pattern variable with the name of a definition |
| B4 | a loop with too little fuel: `f 3 x 0 []` on 5 bytes | 3 bytes, status "ok" | the case `0` returns what is there | allow; a program can say so itself |
| B5 | `rd x 1000000` behind the end of the input | 0 | `getD .. 0` | allow; a checked read with a proof is planned |
| B6 | `rd x 0 / 0`, `% 0`, `>>> 64`, `<<< 65` | 0, the number itself, not shifted, shifted by 1 | Lean's `UInt64` | allow |
| B7 | `0 - 1`, `len x - 1` for an empty input | 18446744073709551615 | wraps | allow |
| B8 | `put o 256` | the byte 0 | only the low byte is kept | allow, or refuse a constant above 255 |
| B9 | an empty output | status 1, not 0 | nano's own choice | allow, or 0 for both |
| B10 | `def g (a a : UInt64) := a`, `g 1 2` | 2 | the later name hides the earlier one | refuse in nano? Lean takes it |
| B11 | a comment with signs that turn the direction of writing | runs, but an editor may show it in another order | Lean takes it too | **a refusal in nano**: such signs anywhere |
| B12 | bytes in a comment that are no valid UTF-8 | accepted | Lean as well | refuse with B11 |

## Memory, measured
`cat` needs between 8 and 32 MB for an input of 1 MB, a sum by recursion between 32 and 64 MB (64 bytes for each byte). With less: status -1, and the output block is untouched.

## The owner's answers
* **A1: repair** (2026-12-31). The owner's idea: a known limit in the specification, and small programs have to work within a small one, such as 1 GB; it can grow later. Proposed form: named small programs, each with a theorem that `memoryNeeded` stays below 1 GB for every input up to `maxInput`. A limit for all programs alone does not close the hole: a program may truly need more, and then the compiler has to be allowed to say so.
* **A5: repair** (2026-12-31).
* The others: open.
