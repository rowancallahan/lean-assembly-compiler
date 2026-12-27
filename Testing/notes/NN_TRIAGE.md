# NN_TRIAGE: next cheapest front-end unblocks (keep_round1_nntriage, 2026-12-26)

Base: `keep_round1_final-green` @ 52b8f82f. Lean 4.35.0-rc3. Container: 4 cores / 15 GB.
Scope: front-end rejections that no other session has taken. Taken elsewhere, not done here: comparisons / `&&` `||` `!`
(compare), pipes (fepipe), newline `let` (feletnl), scalar `match` forms (fematch), fuel spellings (fefuel),
namespace / section / attributes (fetrivia), ascription (feascribe), variable shifts (varshift), UInt32 (uint32),
enums / structures (protoenum / protostruct).

## 1. Probe rerun on green

Three probe sets, each program elaborated by Lean (Prelude inlined) and compiled by `B2.bin` under
`qemu-riscv64 shim_rv`:

| set | source | probes | accepted | Lean-valid, nano rejects | both reject | nano accepts, Lean rejects |
|---|---|--:|--:|--:|--:|--:|
| NN | `Testing/nano/narrow/probe.py` (branch keep_round1_narrow) | 432 | 319 | 95 | 18 | 0 |
| B | BOOK_SURVEY_2's probes (branch keep_round1_book-survey2; 37 files) | 37 | 13 | 13 | 11 | 0 |
| X | `Testing/notes/nn_triage/extra_probe.py` (new: the candidate forms named in the task) | 155 | 74 | 73 | 8 | 0 |

After this branch: NN 93, X 68 (the 7 probes that moved are `->` and `have`); B unchanged.

**Measurement fix.** NANO_NARROWER ran B2 through `Testing/nano/v2self/run/nanorun.c`. That emulator returns an empty
output for 10 programs that B2 compiles under qemu (all `match` forms: probes 251, 252, 253, 255, 259, 260, 262, 265,
267, 271, and BOOK_SURVEY_2's `match_scalar`). With `nanorun` the NN count on green reads 105; the true count is 95.
Not investigated further; `probe.py` should use the shim. The B set's 11 "both reject" probes are not Lean-valid as
written (`array`, `bool_result`, `int`, `list_uint8_len`, `namespace`, `nat_param`, `option`, `string`, `tuple`,
`uint32`, `uint8`), so they say nothing about nano.

Candidates from the task that green already accepts: `if … then … else if …` chains (X 4/4, NN 76), comments in odd
spots (X 25/26; the one reject is not Lean-valid), hex / binary / octal / `_` numerals (FRONTNARROW §1, §5, §6).

## 2. Rejection causes, taken ones (for the totals only)

| cause | NN | X | B |
|---|--:|--:|--:|
| fuel-loop spellings (fefuel) | 16 | – | – |
| attributes / commands / namespace (fetrivia) | 11 | – | – |
| comparisons, boolean operators, `(cond)` (compare) | 11 | 7 | 7 |
| `match` forms (fematch) | 10 | – | – |
| `let`: newline, operand, ascribed (feletnl, feascribe) | 8 | – | – |
| ascription `(n : UInt64)`, `([] : T)`, `show` (feascribe) | 7 | 2 | – |
| pipes `<|` `$` `|>` (fepipe) | 5 | 2 | – |
| variable shift amounts (varshift) | 5 | – | – |
| structures, inductives, classes, polymorphism (proto*) | – | – | 4 |

## 3. Ranked list of causes NOT taken (Lean-valid, rejected on green)

Count = NN + X + B probes. FE = lexer / desugar / parser only, provable without Sem or codegen changes.

| # | cause | count | examples | kind | size (guess) | status |
|--:|---|--:|---|---|---|---|
| 1 | `fun` definition forms | 13 (NN 3 + X 10) | `def g : UInt64 → UInt64 → UInt64 := fun a b => a + b`, `λ`, `↦`, typed binders, `def g : … \| a, b, c => …` on non-fuel types | FE: rewrite to the binder form | M (Ds header rewrite + DsSound) | **done** (keep_round1_fefun, FE_FUN.md): 11 of the 13; left: p419 (`match n with` as a fuel loop), p249 (an applied `fun`) |
| 2 | unary minus, bitwise complement | 12 (X 10 + 2) | `-1`, `a + -1`, `-a`, `a * -2`, `-(a + b)`, `~~~a` | FE: `-e` = `0 - e`, `~~~e` = `e ^^^ 0xFFFF_FFFF_FFFF_FFFF` (Lean's prefix precedences); a `-N` in a `Nat` (fuel) slot must stay rejected, as in Lean | M (parser prefix rule + ParInv) | open |
| 3 | named spellings of existing operators | 10 (X) | `a.add b`, `UInt64.add a b`, `a.land b`, `a.xor b`, `id a`, `max a b`, `min a b`, `a ^ 2`, `2^10`, `a + 2^3` | FE alias for `add/land/xor/id`; `max/min` need the math library's defs; `^` needs semantics (out of scope) | S each for the aliases; `^`: out | open |
| 4 | `do` / `return` / `Id.run` | 9 (X 8 + NN 1) | `Id.run do return a + b`, `Id.run do let v := …; return v`, `pure`, early `return`, `let mut` + `for` | pure `Id.run do` with `let` + final `return` / `pure`: FE (M). `let mut`, `for`, early `return` (3 of the 9): loop / join-point synthesis, out of scope here | M / L | open |
| 5 | local definitions | 8 (X 7 + B 1) | `where h (z : UInt64) : UInt64 := …`, `let rec h …`, `let h (z : UInt64) := …`, `let h := fun z => …`, `(fun z => z + 1) a` | FE lambda lifting when the local def is closed; a captured variable needs closure conversion (memory): out of scope | M–L | open |
| 6 | fuel expressions | 6 (NN) | `f (len' x + 1) …`, `f (len' x * 2) …`, `f x.length …`, `f (len x).toNat …` | needs a bound argument (semantics): out of scope | – | out |
| 7 | Bool / Prop conditions other than comparisons | 5 (X) | `if True then …`, `if true then …`, `bif c then …`, `cond c a b`, `if h : a == 1 then …` | FE; `if h :` and `bif` are spellings of `if` for nano's conditions; literals need a constant condition form | S–M | open (borders compare's area) |
| 8 | term-mode `have` | 4 (NN 1 + X 3) | `have v := a + 1; v + b` | FE, lexer + layout | S | **DONE here (§4.2)** |
| 9 | ASCII arrow `->` | 3 (NN 1 + X 2) | `def f : Nat -> UInt64 -> UInt64` | FE, lexer | S | **DONE here (§4.1)** |
| 10 | entry shape | 3 (NN) | `def m … := x`, `if len x == 0 then [] else x`, a program whose last def is not `m` | ownership model / entry rule: out of scope | – | out |
| 11 | conversions and projections | 3 (X) | `Nat.toUInt64 5`, `a.toNat.toUInt64`, `(a, b).1` | `Nat` values: out; `.1` / `.2` on a pair: FE (S–M) | – | open |
| 12 | `(` touching the def name | 2 (NN 1 + X 1) | `def g(a b c : UInt64) : UInt64 := …` | FE: `LaySpec` rule W exempts the token after the def name (`adj := !s.hdr` in `word`'s identifier case; `Lay` + `LaySound3`) | S | open (next cheapest) |
| 13 | unparenthesized `if` operand | 2 (NN) | `a + if c then b else d` | deliberate rejection (regress_operand_if.txt) | M | open |
| 14 | identifiers: dotted def name, non-ASCII | 2 (NN) | `def x.y`, `def αβ` | dotted: name resolution (fetrivia); non-ASCII: lexer identifier class | S–M | open |
| 15 | def without a type | 2 (NN 1 + X 1) | `def g (a b c : UInt64) := a + b`, `def f2 := 0` | needs type inference: out | – | out |
| 16 | `Nat` as data | 1 (B) | `match n with \| 0 => … \| k + 1 => …` on a non-fuel `Nat` | Spec question (FEATURE_BLOCKERS #2): out | – | out |
| 17 | numeral ≥ 2^64 | 1 (NN) | `18446744073709551616 + a` | deliberate (LEAN_RULES M2) | – | out |

Top 5 by count: `fun` definition forms 13, unary minus / `~~~` 12, named operator spellings 10, `do` / `return` /
`Id.run` 9, local definitions 8. Totals: NN 73 taken + 22 not taken = 95; X 11 taken + 62 not taken = 73; B 11 taken + 2 not
taken = 13.

What was implemented is #9 and #8, not the top of the list: they are the two smallest items, lexer-only, and outside
the desugarer and parser files where the other sessions work. #1 and #2 unblock more programs but are parser / Ds work
with soundness proofs of a different size. #12 is the next lexer-side item (not done: 2 probes, rare style).

## 4. What landed

Each is its own commit; Spec/ untouched; no new axiom, `sorry` or `native_decide`; headline statements unchanged.

### 4.1 ASCII arrow `->` (391342bd)
Lean's arrow is `unicodeSymbol " → " " -> "`: one syntax, two spellings.
* Spec: `LexSpec.step` (Nano/Lexer/Lex2Spec.lean) emits the arrow token `17` for the bytes `-` `>`, after the `--`
  comment case. `opTable` is unchanged, because its kind decides the token's byte length (`→` is 3 bytes, `->` is 2).
* C: `Lex2.s4` returns kind 99 for `-` `>`; `s9` emits 17 and advances 2 bytes.
* Proof: Lex2Sound `s4'`, `s4'_eq`, `kind`, `kind_spec` (one more disjunct), `s9_sound` (one more case), `op_props2` /
  `kw_props2` (`≠ 99`); `MainTokWF.step_tok`, `Sem.step_len`, `SrcLink.step_app` (one more branch of `step` each).
* Layout: unchanged. `LaySpec.go` already reads `-` and `>` as two operator bytes, 2 columns.
* Tests: widen_probe.py +17 probes: 9 accepted with Lean's `#eval` output (plain, mixed with `→`, tight, line break,
  comment, list types, CR LF, `-->` stays a comment), 8 rejected by Lean and nano (`- >`, `->>`, `-->`, `->` for `=>`,
  `->` / `<-` in a term, `>-`, `=>` in a type).

### 4.2 Term-mode `have x := v; b` (b6c4d28b)
Lean's term `have` has `let`'s syntax shape (`withPosition`, optional `;`); for the values nano binds (words, pairs,
lists, buffers; never `Nat`) it has the same value. Checked in Lean first: every `let` form nano accepts, with `have`.
* Spec: `LexSpec.kwTable` maps `have` to the `let` token `2` (last entry); `LaySpec.word` saves the same position for
  `have` as for `let`.
* C: `Lex2.s3`, one more keyword line. `Lay` reads `s3`'s tag, so it needed no change.
* Proof: Lex2Sound `s3'` (`s3'_eq` unchanged); LaySound3 `t2` (tag 2 names `let` and `have`) and the two word-case
  blocks.
* Tests: widen_probe.py +18 probes: 10 accepted with Lean's output (chain, shadowing, mixed with `let`, pair pattern,
  parentheses, `if` branches, fuel arm with a non-tail self call, list and buffer values, `match` value, next-line
  body, the name `haven`), 7 rejected by both (`have` as a variable or def name, no body, `=`, `Have`, unbound name,
  offside value argument), 1 narrow (a `Nat` value, as for `let`). layout_probe.py repeats its 12 `let` probes with
  `have`: 0 GAP.
* Meaning: nano treats it as `let` (same tokens from the lexer on). Lean elaborates `have` to a non-dependent `let`;
  the two agree in value. This is checked by the `#eval` comparison of the probes, not by a kernel proof: the same
  status as nano's `match` desugaring (Lean's `match` is not an `if` chain either).

Regenerated in each commit with the repo generators: `self_S.lean`, `self_S_input.txt`, `B2.bin` / `B3.bin` /
`B2.sha256`, `Nano/SelfHost/Cert`, `Nano/SelfHost/SrcLink`, `Nano/Expr/CData.lean`, `LeanC.lean`,
`native_arm/GA_arm.bin` + `SHA256SUMS`, `generated.sha256`. B2: 609,692 → 609,972 → 610,616 bytes.

## 5. Checks

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` at b6c4d28b's sources (base 52b8f82f, green not moved): **no FAIL**, 103 min wall.

| step | result | time |
|---|---|---|
| generated (222 files) | PASS | 0s |
| spec (FROZEN.sha256) | PASS | 0s |
| joint (8 finals, axioms propext/Classical.choice/Quot.sound) | PASS | 836s |
| leanchecker --fresh Joint, JointLean | PASS | 806s |
| nocap | PASS | 1s |
| bridge | PASS | 214s |
| close_e2e (16/16) | PASS | 25s |
| prelude | PASS | 127s |
| x86 image_check (28397 instr, 0 mismatches) | PASS | 686s |
| rv (77 pinned axioms; leanchecker JointCloseRV) | PASS | 1425s |
| root (8 theorems, axioms as pinned) | PASS | 1408s |
| selfhost | PASS | 79s |
| fuzz_lean (114 probes rv/arm/x86, 0 FAIL, 6 narrow) | PASS | 158s |
| fuzz_qemu, fuzz_j, mathlib | PASS | 41s, 23s, 104s |
| leanc | PASS | 256s |
| prelude_reexport | SKIP | no leanexport on PATH |
| arm | SKIP | S5's (ARM=1 not set) |
| nk_lean | SKIP | not in this tree |

Not measured: build time against green (no A/B run), so no slowdown claim either way.

ARM-closure files touched (the `arm` step is S5's, not run here): Nano/Lexer/Lex2.lean, Lex2Spec.lean, Lex2Sound.lean,
MainTokWF.lean, LaySpec.lean, LaySound3.lean, Nano/Main/Sem.lean, Nano/SelfHost/SrcLink/SrcLink.lean, and the
regenerated Nano/SelfHost/{Cert,SrcLink}, Nano/Expr/{CData,LeanC}.lean.
