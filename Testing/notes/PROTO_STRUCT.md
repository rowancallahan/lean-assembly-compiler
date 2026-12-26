# PROTO_STRUCT: prototype of non-recursive structures (FEATURE_BLOCKERS #1, DECISIONS_TYPES (a) A1, stage 1)

Branch `keep_round1_protostruct` from `keep_round1_final-green` @ 52b8f82f (not moved at the end). **Prototype, not for
merge** until the owner answers D2 / D3 (DECISIONS_TYPES.md, branch `keep_round1_plantypes`) and the questions in §5.
New files only; no existing file changed (C's sources, Spec/, the generated files, the headline: untouched).

## 1. What landed

| file | kind | contents |
|---|---|---|
| `Nano/Parser/StructSpec.lean` | spec (would be trusted) | `StructSpec.lower : List UInt8 → Option (List UInt8)`: a text with structures ↦ a plain nano text |
| `Nano/Main/StructTop.lean` | defs + proof | `SrcS`, `srcRunS`, `compileS`; `compileS_correct : CompileCorrect machine compileC → CompileCorrect machine compileS`; `lower_plain` |
| `Nano/Tests/StructTests.lean` | test | 32 `#guard`s (lowered text, accepted forms, nominal rejections) |
| `Testing/nano/struct/` | test glue | `struct_check.py`, `struct_fuzz.py`, `cases.py`, `Lower.lean`, `StructE2E.lean` |

Surface: `structure P where` + fields `x : T` (one per line, one column; `T` = `UInt64` or an earlier structure);
`P` as a type anywhere (parameters, results, loop states, tuple components); `P.mk a b`; `⟨a, b⟩` and
`{ x := a, y := b }` where the expected type is known (def / arm body, call argument, field value, and the branches,
`let` bodies and parentheses of such a position); `e.x` on an atom, also chained (`q.p.x`), `P.x e`;
`{ e with x := a, y := b }`.

Lowering (the D2 translation): `P` ↦ `(T1 × … × Tn)`, and per structure generated defs in the lowered text:
```
structure P where                 def s_m0 (s_a0 : UInt64) (s_a1 : UInt64) : (UInt64 × UInt64) := ((s_a0), (s_a1))
  x : UInt64                      def s_g0_0 (s_p : (UInt64 × UInt64)) : UInt64 := let (s_0, s_1) := s_p; s_0
  y : UInt64                      def s_u0_1 (s_p : (UInt64 × UInt64)) (s_v : UInt64) : (UInt64 × UInt64) := let (s_0, s_1) := s_p; ((s_0), (s_v))
def f (p : P) : P :=              def f (p : (UInt64 × UInt64)) : (UInt64 × UInt64) := (s_u0_1 (p) ((s_g0_0 p)))
  { p with y := p.x }
```
A getter / setter is generated only for a field name that some `.x` / `x :=` uses. Generated names start with `s` and
one more `_` than any identifier of the text. A text that does not use the extension is returned unchanged.
D3: projections are pair lets inside the getters, i.e. `Prod.casesOn` in the emitted term; no `.proj`.

Typing is nominal, as Lean's: structure k is equal only to itself; a one-field structure is not its field; every place
the existing parser compares shapes is checked on the structure part (arguments, bodies, branches, tuple components),
and operands, conditions, literal patterns and prim arguments may not be structures. Types with no structure in them
are left to the existing parser, which runs on the lowered text.

## 2. Where it sits, and why not where the packet put it

The packet's stage 1 says "the front end lowers structures to pairs". I looked at three places:

| place | result |
|---|---|
| token rewrite like the `match` desugar (`DsSpec.ds` / `C.t10`) | **cannot be honest**: `p.x`, `⟨a, b⟩`, `{ … }` need the type of `p` / the expected type, and two structures with the same field shapes must stay different types. A token pass has no types; with structural typing nano accepts `def f (p : P) : Q := p` and `w + 1` on a one-field `w`, which Lean rejects (Invariant 1) |
| `ParSpec` + `Par1` + `emitXs` (a nominal `Sh` constructor) | honest, but it is the multi-week item of the packet: `Sh` is matched in 55 Parser files and ~100 bridge files, `Par1` and the Expr emitter `E` are compiled nano code with proofs, all three self-host fixpoints regenerate. Not started |
| **a typed lowering in front of the unchanged compiler (done here)** | honest on typing (it type-checks itself, nominally); every existing proof applies to the lowered text as it is; no fixpoint or statement changes. Cost: see §3 |

Two findings fixed the form of the lowering:
* `NumSpec.numOkP` rejects a `let` in an operand (it may be a desugared `match`) and a literal-only tuple in a `let`.
  So inline lowering (`p.x + p.y` ↦ two pair lets inside `+`; `let p := P.mk 1 2` ↦ `let p := (1, 2)`) is rejected by
  the existing front end. Calls of generated defs pass: each argument gets its parameter's type, as with Lean's `P.mk`.
* Getters as defs also keep frames small (a `let` slot is never reused; the frame limit is 250 words).

## 3. What is proved, what is not, what would be trusted

Proved (3 standard axioms): `compileS_correct` (correctness of `compileC` carries over to "lower, then compile"; the
meaning of a structure text is *defined* as the meaning of its lowering) and `lower_plain`.

**Not proved, and not "proved like existing syntax"**: existing syntax is nano code in C proved against a spec. `lower`
is a Lean function only. It is not part of C, so B2/B3 and the native ARM / x86 compilers do not read structure texts;
a structure text is lowered by Lean (`Lower.lean`), then compiled by the unchanged binary. Nothing is proved about
`lower` itself.

Would become trusted if merged as is (new, all in `StructSpec.lean`, 666 lines):
1. the translation itself (D2 / D3): Lean elaborates the original text to terms over `P`, `P.mk`, projections; nano's
   meaning is the emitted term of the lowered text over `Prod` and the generated defs. The two agree up to the
   isomorphism `P ≅ T1 × … × Tn`; that is checked by tests only (§4), not by the kernel. This is the same trade as A1
   in the packet, with one difference: the translation is visible as a nano text instead of being inside `emitXs`;
2. the typing rules (`fits`, `join`, where an expected type is passed);
3. the lexer wrapper `stepS` (five new tokens; `.` must touch both sides), and the layout rules: `LaySpec.layOk` on the
   text with `{ } ⟨ ⟩` read as parentheses and declarations blanked (`mask`), `braceOk`, one column for fields;
4. name rules (`okVar`, `badField`, `badStruct`: heuristic lists; like def names today, a structure's name is read as
   inside a fresh namespace).

Is the Denotes link honest on this route? For the lowered text: yes, unchanged (con-leche links the emitted term).
For the structure text: only as far as item 1 is trusted. I did not find a case where it fails; I also cannot prove it
without A2 (the emitted stream carries the user's `structure` and con-leche checks `P.casesOn` / projections).

## 4. Tests against Lean 4.35.0-rc3 (all run here)

| check | result |
|---|---|
| `struct_check.py`, 13 programs × 6 inputs: Lean's `m` on the original = on the lowered text | 78 / 78 equal |
| same programs: code from the checked-in `B2.bin` for the lowered text, on `nanorun` | = Lean's `m` on the original, all 13 |
| `struct_check.py`, 105 probes: nano accepts ⇒ Lean accepts | 0 violations; 36 accepted, 12 rejected though Lean accepts |
| `struct_fuzz.py`, seed 20261226, 400 mutants; seed 7, 1500 mutants (token edits, name swaps, layout) | 70 + 224 accepted, all accepted by Lean with equal outputs; 0 FAIL |
| `StructE2E.lean`: the bridge's `ProgCkN` / `ProgCkE` on every lowered text | all true (51 texts) |
| `Nano.Tests.StructTests` | 32 `#guard`s |

Risks named in the packet: no universe mismatch on nested `Prod` seen. The bridge's program check is slow on wide
structures: 5 fields 3.6 s, 8 fields 11 s, **16 fields 157 s** (by evaluation, one program with one update and 16
projections). A 16-field `GW` is usable but this needs a look before lean-align.
Found on the way: compiling a text with `match` on `nanorun` needs more than its default 512 MiB work memory (plain
nano texts too); the check passes 1024.

Stricter than Lean (rejected though Lean accepts; from the probes): fields at column 0 or not right of `structure`;
`p.1`; `{ p with }`; `let p := ⟨a, b⟩` typed by a later use; `⟨a, b⟩` at a `×` type; a local named like a structure;
fields of type `Buf` / tuple / keyword-named fields; a doc comment before `structure`; a recursive field.
Not supported: `deriving`, default values, `match` on a structure pattern, `{ x, y }` abbreviation, structure update of
several levels in one path (`{ q with p.x := 1 }`), fields other than `UInt64` and structures (ownership of a `Buf`
field under projection is open).
Costs at run time: every construction, projection and update is a call (no inlining); each structure adds 1 + used
getters + used setters to the 511-def limit.

## 5. For the owner

1. D2: approve "structures mean nested `Prod`" as a trusted translation (item 1 of §3), or wait for A2?
2. D3: approve projections as pair lets (`Prod.casesOn`) in generated getter defs?
3. If D2 = yes: is a Lean-side lowering in front of C acceptable as a first stage (the binary does not read structures),
   or must the feature wait until it is in `ParSpec` / `Par1` / `E` with proofs and fixpoints (guess 2–3 agent-weeks,
   the packet's number; I did not start it)?
4. The surface and its limits (§1, §4), the nominal typing rule, and the layout rules (§3 item 3).
5. Generated defs are visible in the emitted stream under names like `s_m0`; acceptable?

Next step if approved: move the typing into `ParSpec` (a nominal `Sh.st`), keep this file's tests as the differential
check, and decide whether getters stay calls or become inline once `NumSpec` can tell a generated `let` from a `match`.

## 6. Checks

Container: 4 cores, 15 GB, Lean 4.35.0-rc3, con-leche 3b37939f. `../deps/sail-riscv-lean-435` and `../deps/kraken` are
not on this machine, so `ROOT=1` / `X86=1` steps SKIP. ARM closure: no existing file touched; the three new modules fall
under the `Nano.+` glob of `Main/lakefile-arm.toml` and are imported by nothing. Self-host fixpoints: C's sources and
all generated files are unchanged (`generated.py --check`).
Build time: +2.2 s of module time (StructSpec 1.9 s, StructTop and StructTests < 0.4 s each); no slowdown.

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` at d831045e: exit 1, only from the two steps whose dependency is missing.

| step | result |
|---|---|
| generated, spec | PASS (222 generated inputs/outputs as recorded; Spec/ = FROZEN.sha256) |
| joint | PASS (8 finals: propext, Classical.choice, Quot.sound) |
| leanchecker | PASS (838 s) |
| nocap | PASS |
| bridge, close_e2e | PASS (BridgeReal builds; 16/16 fragments true) |
| prelude | PASS (sha256 pins, PreOk true) |
| selfhost | PASS (SELFHOST GATE PASSED: B3 = B2, ARM fixpoints, cross matrix, subset, ast) |
| fuzz_lean, fuzz_qemu, fuzz_j | PASS |
| leanc | PASS (LeanC regenerates identically; CLean builds) |
| x86 | **FAIL: `../deps/kraken` not on this machine** (not run; x86 fixpoint not checked here) |
| root | **FAIL: `../deps/sail-riscv-lean-435` not on this machine** (not run) |
| rv, mathlib | SKIP (same missing dependency) |
| arm | SKIP (ARM=1 not set: no ARM model here) |
| prelude_reexport, nk_lean | SKIP (no `leanexport`; not in this tree) |

Not run for lack of the dependency: `review_axioms.sh`, `sorry_scan.sh` (root package); the three new files contain no
`sorry` / `admit` / `native_decide` / `axiom` (grep), and `compileS_correct`, `lower_plain` print the 3 standard axioms.
