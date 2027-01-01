# TRUST — what must be believed for the main theorem

**Since 2027-01-01: Lean 4.37.0, con-leche `80cb2127`, and a new wording of the main theorem** (approved by the owner;
old and new: notes/conleche/STATEMENT.md). The tables of this section are of the version BEFORE that and name theorems
that are gone (`nano_close…`, `nano_correct…`). The models of RISC-V and ARM are the same files as before (content hashes:
notes/MODEL_PROVENANCE.md); Kraken is newer (notes/conleche/KRAKEN.md). The check on the prelude is now
`denotes_real/check_preludeok437.sh` (gate step `prelude`), not `check_prelude.sh`.

The 2×2 table below was measured 2026-11-30 at close-b `cdce74c` (merged), Lean v4.35.0-rc3, con-leche `3b37939f`,
4 cores; the status table under it at keep_round1_final-green @f9ee5129. Neither was re-run for later commits.

## The 2×2 checks
| object \ checker | (L) Lean kernel re-check (`leanchecker --fresh`) | (C) con-leche `--verified` |
|---|---|---|
| (P) fixed prelude `closePre tinyg` (+ `preludeX`) | accept (TinyG module, exit 0, 65 s) | accept, 2837 constants (2836 before `bool_sep`), 2m32 (interpreted); `PreOk` = true |
| (T) `Joint.nano_close` + closure | accept (whole `Joint` module, exit 0, 7m10) | accept, 36,059 declarations, 61 s, peak 0.87 GiB |

Scripts: `denotes_real/check_prelude.sh`, `denotes_real/check_theorem.sh [outdir] [theorem]`. Axioms of `nano_close`: propext, Classical.choice, Quot.sound.
The Lean-kernel results are NOT covered by a soundness theorem (con-leche's are: a file declaring `False` is never accepted in `--verified`).
The (P)×(L) cell is leanchecker on the module TinyG.lean (the prelude without `preludeX`/drops); `preludeX` is only seen by con-leche.

### Status on keep_round1_final-green @f9ee5129 (= 6b14e886's tree), clean build in a fresh worktree, Lean 4.35.0-rc3, con-leche 3b37939f
| theorem | axioms | export (lines) | con-leche `--verified` | peak RSS |
|---|---|---|---|---|
| `nano_correct_loaded` | propext, Classical.choice, Quot.sound | 14,024,564 | accepted 41,797 | 1.52 GiB |
| `nano_close_loaded` | same | 14,024,177 | accepted 41,792 | 1.58 GiB |
| `nano_correct` | same | 14,024,406 | accepted 41,796 | 1.58 GiB |
| `nano_close` | same | 14,024,000 | accepted 41,791 | 1.55 GiB |

`leanchecker --fresh Joint`: exit 0 (10m13). `check_prelude.sh` with `REEXPORT=1`: TinyG.lean re-export reproduces tinyg.ndjson (sha256 42c7672b…), `PreludeOk`: acc ACCEPTED (2836 constants), `PreOk` true.
Earlier: 555b8bcf (clean) `nano_close` 38,117 / `nano_close_loaded` 38,118 accepted, leanchecker exit 0.
**Rule: rebuild from clean (fresh worktree or `rm -rf Main/.lake/build`) before running the checkers.** An incrementally-built `Nano/Expr/Correct.olean` once failed both leanchecker and con-leche at `ExprSpec.emit.eq_def`; recompiling that module passed. Oleans are not byte-reproducible between builds, so run the checkers on the build they certify.

## THE ONE CHECK
`check_prelude.sh` checks `Close.PreludeOk pre envPre` for `pre := closePre tinyg`: con-leche `.verified` with `closePins` accepts `pre` (acc) and `PreOk pre = true` (ok).
It exits nonzero on any failure, on a sha256 mismatch (tinyg.ndjson `b3d8d7fa…`, PreludeX.lean) or if the constant count is not 2895 (2892 before the three `Nat` lines `br_subn`, `br_toNat`, `br_toU64`; 2889 before the rc3 `==` instance; 2837 before the A3/A4 `^^^` `/` `%` lemmas; 2836 before `bool_sep : (false = true) → False` joined `preludeX`, Testing/notes/archive/SEPARATION.md); `REEXPORT=1` also re-exports TinyG.lean with leanexport and checks it reproduces the committed tinyg.ndjson. con-leche's soundness then gives the model in which `Denotes` is defined.
It prints the con-leche commit and sha256 of `tinyg.ndjson`, `PreludeX.lean`, `Prelude.lean`.

## What Lean's kernel checks
All proofs, incl. `joint_close` / `nano_close`.

## Empirical Denotes spot-check
`denotes_real/spotcheck/spotcheck.sh` (not in the tree at green afd07e0a; recorded result only): 200 `theorem t_i : a op b = c := rfl` on UInt64 (ops + - * &&& ||| ^^^ / % <<< >>>; c computed in Python
with Lean semantics, not from nano runs) exported with leanexport: con-leche accepts all; 5 wrong variants (RHS literal patched +1) are each rejected (type mismatch).

## Set theory
The denotational claims are relative to any V satisfying con-leche's SetTheory class (ZF + ω universes), exactly as con-leche's model_exists; no instance is constructed.

## Trusted tools
Lean kernel/elaborator/compiler; lean4export (`leanexport`); `leanchecker`; the con-leche binary (run once on the prelude); the machine models: Sail RISC-V, DeepMind ARM, and Kraken x86-64 for the opt-in x86 theorem (Testing/notes/TRUST.md). The Sail ARM model is no longer used (removed from the tree, Testing/notes/ARCHIVE.md).

**Known defect in the Sail ARM model (found on the A4 track, 2026-12-02; record only: the model and the `Arm/model`
files cited here were removed from the tree in consolidation, Testing/notes/ARCHIVE.md; no theorem uses it).** The Sail→Lean
translation implements Sail's `real` as `Float` (`Arm/model/Armv9/FakeReal.lean:6` `abbrev real := Float`), and the
integer divide goes through it: `execute_aarch64_instrs_integer_arithmetic_div` (`Arm/model/Armv9/Instrs64.lean:34643`)
computes `RoundTowardsZero (div_real (to_real a) (to_real b))` (`Prelude.lean:190`; `FakeReal.lean:21,30,33,36`) in IEEE
doubles, and `round_down`/`round_up` saturate through `toInt64`. So the model's UDIV/SDIV are wrong once an operand is
above 2^53, and nothing about them is provable (Lean's `Float` operations are opaque). Concrete values (the model's
formula copied verbatim and run with `#eval`, Lean 4.34.1):

| a / b (unsigned) | model | correct |
|---|---|---|
| (2^64−1) / 1 | 9223372036854775807 | 18446744073709551615 |
| (2^64−1) / 3 | 6148914691236516864 | 6148914691236517205 |
| (2^53+1) / 1 | 9007199254740992 | 9007199254740993 |

**Policy (owner, 2026-12-02; supersedes the A4 decision (a)).** ARM is proved against the DeepMind model only; RISC-V
against Sail RV. Sail ARM is not a target. The Sail ARM theorems (`JointCloseSail.joint_close_sail`,
`nano_correct_sail`, `nano_theorem_sail`; Sail ARM v9.4-A, `C_correct_native_release_armSail`) were proved and gated
only at keep_round1_backend-divxor @ 051035f0; their files (Main/JointCloseSail.lean, Arm/proofs, Arm/sail, Arm/model)
are not in the tree (removed in consolidation; recovery: Testing/notes/ARCHIVE.md). `Main/lakefile-arm.toml` has the
roots Joint and JointCloseDM. Division on ARM is proved on DeepMind: `A64Sem` alu op 9 = `udiv` (`Reg.dm_udiv`),
rv2arm blocks `blk_div`/`blk_rem`, `armOK` accepts ops 9/10; the native compiler `compileNano` translates J ops 9/10
to 4-word blocks (`ArmNat.n_div`/`n_rem`).

**Lean 4.35.0-rc3 + regenerated RV model (owner, 2026-12-02).** Trusted Lean is v4.35.0-rc3 (lean, lake, leanexport,
leanchecker, con-leche from that toolchain), following con-leche's version. The Sail RV64 model is the regeneration
keep_round1_deps-rv-regen435 @ dc3e7a5e (`../deps/sail-riscv-lean-435`), produced by the Sail tooling for 4.35; it is
trusted as Sail's output (MANIFEST.sha256 checked, no hand edits).
Trusted-base change to `trName`: see below.

**Axioms on rc3.** `Cert.sem_C` (pinned in Testing/scripts/review_axioms.txt) was `[propext, Quot.sound]` and is now
`[propext, Classical.choice, Quot.sound]`. Choice comes from Lean core, not nano: on rc3 C's definitions elaborate UInt64
`==` through `_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64` (489 reference sites), and
`Cert.DenT/DenK.iteEq` use `UInt64.instLawfulEqOrd`/`instLawfulOrderOrd`; each of these is
`[propext, Classical.choice, Quot.sound]` in rc3 core. Still the standard three.

**Trusted-definition change (G5, owner-approved 2026-12-03, D4): `NanoMain.Sem`** (Nano/Main/Sem.lean), read by the
`NoCap` hypothesis of the headline theorems; their text is unchanged. Before: `means` gave def `d` the meaning
`defMean inp κ ms d` (callees = the earlier defs `ms`). After: `means` gives it `defMeanX inp κ ms d ps =
defMeanR inp κ ms d (depthOf ps) ps`, where `defMeanR … j` answers the def's own self-calls (`call ms.length …`, G5's
non-tail self-calls) with `defMeanR … (j - 1)` (depth 0: `cap`, never reached), at the depth `depthD d ps` =
first argument word + 1 (the fuel) when `d`'s body is a fuel loop, 0 otherwise (only a loop's step arm self-calls).
The pre-G5 definitions are kept verbatim as `meansOld` / `SemOld` (Nano/Main/SemSelf.lean) and
`Sem_old : (∀ i d, p[i]? = some d → callsLt i d.body) → Sem κ p inp = SemOld κ p inp` (axioms propext, Quot.sound):
on every program without a self-call (all programs accepted before G5) the meaning is unchanged. Also extended for G5,
same release: the front end (`ParSpec.pApp`, `ExprSpec.emit`/`emitSelf`) accepts non-tail self-calls (`emitSelf`
requires the fuel argument to be the fuel binder's slot `LOCAL s 1`); `Ev` is unchanged. `OwnSpec.defOk` (the walk
behind the `LinearK` hypothesis): a loop def's self-calls get its own parameter kinds and the zero arm's result kinds,
and the step arm's result kinds must be `[]` or equal to the zero arm's (before: `join` of the two), so a self-call's
result contract is the def's own. This can reject a loop def whose two arms give the same result position different
ownership tags (accepted before by `join`); not yet measured on the self-host source and the test corpus (pending:
the A6 regeneration and the selfhost/fuzz gates).

**Trusted-definition changes (changed 2026-12-27, not yet reviewed by the owner; Testing/notes/ACCEPT.md, with the old and new lines).** Both only
reject more. 1. `ParSpec` (`Ty.join`, the two `let` clauses of `pExpr`): the input cannot be the value of an `if` or a `let`; the compiler always refused
these. 2. `NameSpec.rootNames` also has `bgetN` and `bsetN`, names of nano's own helpers in the term. With them it is proved that `emitXs` accepts every
program the compiler accepts (`ExprSpec.emitXs_of_accept`, `emitXs_of_compile`).

**Trusted-definition change: THE NUMBER RULE IS NEW (changed 2026-12-27, not yet reviewed by the owner; Testing/notes/NUM_RULE.md).** `NumSpec.numOkP`
(Nano/Parser/NumSpec.lean) was 445 lines grown case by case, and wrong in at least nine ways (programs nano accepted and Lean rejects; no
wrong value known). It is replaced by one pass, `NumSpec.ty`, about 110 lines with `nilOk`, which stays. Everything written below about
`shapeOk`, `lateOk`, `evt`, `mixIte`, `reach`, `marked` is history. The new rule refuses more: valid programs that need a written type, `let v :
UInt64 := …` (listed in Testing/nano/v2self/numrule/refused.txt). `ExprSpec.natList` now takes the Nat slots from the same pass.
What is argued and tested, not proved: that Lean gives every number the type the rule gives it. After a Lean update: Testing/notes/LEAN_UPDATE.md.

**Trusted-definition changes (strictness, STRICT_GAPS 2026-12-26, NOT yet owner-approved; Testing/notes/STRICT_GAPS.md).**
All only REJECT more; an accepted program keeps its meaning.
1. `NumSpec.numOkP`: (a) `reach` also holds for a let (a desugared `match`, a tuple let); (b) new conjunct of `numOkD`:
   a def with a let-bound UInt64 numeral (a group with a slot and UInt64 evidence) has no default event that can reach a waiting let (`evt`;
   a let waits if its value is not typed at once, `typedV`; `d` = the waiting lets in scope). Off the tail walk
   (`sc` / `hit`): no let while a let waits, no tuple or match-like let with an untyped value, no shift while a let
   waits unless its amount is typed at once or is the one waiting let. On the tail walk: no let whose body starts
   `if literal == slot` (a desugared literal `match`, `mLike`; since 2026-12-27 the desugaring puts the literal left, and a hand-written `if slot == literal` is no event; also the or-pattern and two-scrutinee tests, in any arm of the chain) unless its value is typed at once. What is argued
   and tested, not proved: that these are all the places where Lean defaults a waiting numeral (375 probes in
   Testing/nano/v2self/strictgaps, amount_probe, feat_fuzz: 0 violations); (c) `mixIte`: also a literal then-branch with a default event anywhere in the else-branch (`reach`).
   (d) new conjunct `nilOk`: no let's value has `[]` as a result leaf (through `if` branches, let bodies, tuple
   fields): Lean rejects an untyped `[]` that no later use fixes; nano rejects every such let.
2. `DsSpec.ds` ends with `NameSpec.keep`: no def is named like a root name of Lean's initial environment
   (`NameSpec.rootNames`, Nano/Lexer/NameData.lean: 2003 names, generated from Lean 4.35.0-rc3 by
   Testing/nano/v2self/names/gen_names.sh; `gen_names.sh check` re-derives them). New trusted data: NameData.lean.
3. `DsSpec.ds` has a new step before `NameSpec.keep`, `AscSpec.dsA` (Nano/Lexer/AscSpec.lean, 50 lines, new trusted
   file): `let x : UInt64 := E; B` is read as `let x := @ (E); B`, with `def @ (a : UInt64) : UInt64 := a` put before
   the first def (`@` is not a name a text can write). What is argued and tested, not proved: that Lean elaborates the
   two forms alike (`E` against the expected type `UInt64` in both; strictgaps probes `as*`, `av_*`: 0 violations, and
   the term check proves the two terms equal by unfolding `@`, Testing/notes/TERM_CHECK.md). A text without such a
   let is unchanged.

**Trusted-definition change (strictness, owner-approved 2026-12-03): `NumSpec.numOkP`** (Nano/Parser/NumSpec.lean), a
conjunct of `pOf` (Nano/Main/Compile.lean): the numeral check only REJECTS more; every accepted program keeps its
meaning and code (self_S, self_A, examples, edge, align: byte-identical; fixed point). Found by the strengthened
fuzz_syntax (programs nano accepted and Lean rejects).
1. `shapeOk`. Before: a literal-only operand left of an operand that IS a shift (`.bin 6|7 _ _`) in an operator tree or
   comparison is rejected. After: left of an operand that HOLDS a shift (`reach`: the node or any node below it, `if`
   conditions included), e.g. `1 - (if c then x else (a >>> 2))`, `1 - f (a >>> 2)` (Lean defaults the literal to Nat
   while the shift's instance waits).
2. `lateStep` (inside `lateOk`). Before: a let only binds its slots' marks. After: a let whose value (or a tuple
   value's field, `wlF`, field by field) waits and has a literal-only leaf (`wl`) is rejected, e.g.
   `let v := match b with …; match (a, 10 - v) with …` (a desugared `match` discriminant: Lean defaults the 10 first).
   nano cannot tell a desugared `match` from a plain `let`, so `let w := 10 - v` (v late) is rejected too.
Narrower than Lean, intended (both over-approximations reject programs Lean accepts; never the reverse): a shift
inside an `if` CONDITION also counts for `reach` (`1 - (if (a >>> 2) < b then a else b)` is fine in Lean); a plain
`let w := 10 - v` with `v` late is rejected like a `match` discriminant (Lean accepts it).
**Definition change in the closure of the per-target headlines (keep_round1_codelimit, Testing/notes/CODE_LIMIT.md, old and new text there):
`sv`/`st` (Nano/Run/NdSem.lean) and `svF`/`stF` (Nano/SelfHost/Bridge/SemX.lean)**, read by `compileC`, which sets
the value of `memoryNeeded` (`st`/`stF` are not reached by `nano_theorem_rv`; same change). The right operand
of an arithmetic operation or an `if` comparison that is a constant or a one-word local is no longer pushed by the compiler, so
these definitions have no room check for it. `memoryNeeded` gets smaller and stays the exact least memory of the emitted code
(`nano_stop_memory`, `nano_outcome_full`, proved on all three targets). Theorem texts unchanged.

**Trusted-definition extension (keep_round1_fefuel, Testing/notes/FE_FUEL.md): `DsSpec.ds`** (Nano/Lexer/DsSpec.lean, read
by `pOf` through `LexesD`). `ds` is now the old `ds` (renamed `dsM`: scope frame + match desugaring) followed by two
steps on fuel-loop clauses; a text they do not touch keeps its words, so every program accepted before keeps its meaning,
except that a single wildcard binder is now named by two dollar signs instead of `_` (a name the body cannot spell either way).
1. `dsS` / `swap`: a loop whose FIRST clause starts with a name (`| n + 1, … => S | 0, … => Z`) gets its two clauses
   exchanged. The parser then requires the forms `0, names` and `name + 1, names`, which are disjoint patterns, so
   Lean's first-match rule gives both orders the same function.
2. `dsW` / `wild`: between a clause's `|` and its `=>` the j-th `_` becomes the identifier of j + 2 dollar signs (not a
   Lean name), so `| 0, _, _, a => a` has distinct binders that no body can name; a `_` in a body stays `_` and is
   unbound, as Lean rejects it there.
What is trusted: that after the match desugaring a `|` only starts a fuel-loop clause and a `=>` only ends its
patterns (ParSpec accepts them nowhere else), and the two Lean-equivalence claims above. `widen_probe.py` (main_checks)
checks 20 such texts against Lean (verdict and output).
**LAYOUT (Testing/notes/LAYOUT.md).** What is in the headline closure: `emitXs` itself runs the SPEC check
`LaySpec.layOk` (Nano/Expr/ExprSpec.lean:424; `emitXs src = .ok o` implies `layOk src`, Nano/Expr/ChkEmit.lean:66), so
`layOk` (Nano/Lexer/LaySpec.lean) is a trusted definition of the statement. C's driver gates on its own check
`C.l10 x == 1` (Nano/Main/SemDefs.lean:21-22); the back-end proofs only use that `l10` returned 1 (`mC_ne`). What is NOT in
the closure: `LaySpec.l10_eq : C.l10 x = bv (layOk x)` and `l10_sound` (Nano/Lexer/LaySound.lean, for texts with
`x.length + 8 < 2^32`) are proved, but no theorem outside Nano/Lexer uses them; they are a stand-alone agreement
result between C's check and the spec, not a link of the headline chain (nothing is lost: C only rejects more, and
the headline gets `layOk` from `emitXs`). `layOk` is: Lean's `checkColGt` of arguments against the
saved positions of their paren depth (declaration, `let`, first arm `|`), `many1Indent` of match arms, `checkColGe` of
an arm's right-hand side, `checkWsBefore` of arguments. `layout_probe.py` (main_checks) checks 50 probes against Lean.
**Widenings (keep_round1_frontnarrow, Testing/notes/FRONTNARROW.md):** the trusted lexer spec `LexSpec.step` reads hex
numerals, binary `0b` / octal `0o` numerals and `_` digit separators (`numLit`: `radix`, `sepOk` = Lean's `takeDigitsFn`,
value `numV`; the same number token
as the plain decimal; keep_round1_lexsmall) and CR LF line ends (CR is whitespace only before LF, as in
Lean); `widen_probe.py` (main_checks) checks them against Lean.
**`let` without `;` (keep_round1_feletnl, Testing/notes/FE_LETNL.md):** the lexer's specification is now
`LexSpec.LexesN` (Nano/Lexer/NlSpec.lean, trusted, inside `pOf` and `emitXs`): `Lexes` when the token words have as many
`;` as `let` tokens (`bal`); otherwise `LexesS`, which is `Lexes` with one `;` token before the token starting at each
byte offset of `LaySpec.sites` (Nano/Lexer/LaySpec.lean, trusted: the layout scan's list of tokens that start the body
of a `let` without `;`, Lean's `optSemicolon` = `checkLinebreakBefore`, rule NL). `layOk` also requires that a `;`
closes a `let` of its depth (rule S). With this the scan's offsets ARE in the headline chain: `l28_eq` (C's scan
returns exactly `sites x` and the verdict) is used by `s10_sound`. `letnl_probe.py` (main_checks) checks 46 accept and
reject probes against Lean, among them C's own source with its 1232 line-ending `;` removed (same code).

**Pipeline sugar (keep_round1_fepipe, Testing/notes/FE_PIPE.md):** the trusted specs gained `<|`, `$`+space (token 52)
and `|>` (token 53) in `LexSpec.opTable`, the two operators in `LaySpec` (`|>` is not an arm bar), and the rewrite
`PipeSpec.pipe` inside `DsSpec.ds` (to plain application `f a ( x )`, before the match desugar). That the rewrite is
Lean's meaning of the three notations is NOT proven (Lean's macros are not modelled): it is read off Init/Notation.lean
and checked by 42 probes in `widen_probe.py` and 24 in `layout_probe.py` against real Lean. A text without these
tokens passes `pipe` unchanged (`DsSpec.ds_id`, `noPipe_tokL`).

**Definition forms (keep_round1_fefun, Testing/notes/FE_FUN.md):** the trusted specs gained the tokens `↦` (71), `fun` (72)
and `λ` (73) in `LexSpec.opTable` / `kwTable`, and `FunSpec.fnDs` inside `DsSpec.ds` (Nano/Lexer/FunSpec.lean, the first
step after the scope frame). `fn` rewrites a def `: A → B → R := fun a b => e`, or with equations, to named parameters (and
a `match` on them). `chk` rejects a pattern that repeats a name or uses a core constructor (`none`, `true`, …) as a name;
nano accepted those before, Lean rejects them. That the rewrite is Lean's meaning is NOT proven here: main_checks' `terms`
step compares nano's term with Lean's def by def, and `fun_probe.py` / `feat_fuzz.py` (feature `fun`) compare verdict and
output. A text without these tokens, equations and pattern names passes unchanged (`DsSpec.ds_id`, `SrcFacts.noFun`).

**Loops as a `match` on the counter (keep_round1_counter, Testing/notes/COUNTER.md):** the trusted specs gained `CtrSpec.go` (Nano/Lexer/CtrSpec.lean,
106 lines) inside `DsSpec.ds`, after `FunSpec.fnDs`: `def f (n : Nat) (a : T) : R := match n with | 0 => Z | k + 1 => S` becomes the clause form, and the
name `n` in an arm is rejected. That the two forms mean the same in Lean is NOT proven: the `terms` step compares nano's term with Lean's, and
`fun_probe.py`, `numrule/grid.py` and `counter/ctr_fuzz.py` compare verdict and output. A text without `match` passes unchanged.

**Keywords (keep_round1_lexkw, Testing/notes/LEX_KEYWORDS.md):** `step`'s identifier rule rejects `KwRes.reserved`
(Nano/Lexer/KwRes.lean, trusted, 167 Lean keywords probed against Lean, and `'`-initial words), `ds0` rejects an output
that still holds a `match` or `with` identifier (`noMatch`), and `holes` (the last step of `ds`, after the fuel-loop wildcards `dsW`) gives a `_` in binder position
(`zone`) the unspellable name `#` and rejects any other `_`; `kw_probe.py` (main_checks) checks them against Lean.
The fuzz generator indents such text past every `match` / `|` column (its first line's prefix included).
C: `u86`/`u87` (a shift below a node) in `u33`; `u88`/`u89` (a literal-only leaf) in `u75`/`u85`; proofs NumPLw
(`u87_ok`, `shR`), NumPDef (`U88_ok`, `u89_ok`, `u85_ok`/`u76_ok`/`u75_ok` with `wl`/`wlF`).

**Operator and comparison tables are part of the statement.** `Nano/Base/OpTab.lean` (`row`, `OpOk`) and
`Nano/Base/CmpTab.lean` (`sem`, `CmpOk`) are read by the reference semantics `Sem` (Nano/Main/SemCore.lean:37-38
`binop`; `ev`'s `.ite` case, :80) and by `emitXs` (Nano/Expr/ExprSpec.lean: `binX`, `emit`). A wrong `lean` / `sem`
column changes what the headline says about a program, so both files are read as spec (they are not under `Spec/` and
not hash-pinned). The other columns (encodings) are used by proofs only.

**Trusted-base change (rc3, owner-approved 2026-12-02): `Bridge.Real.trName`** (bridge/Bridge/Real/Tr.lean).
Before: `trName s = (splitDots [] s.toList).foldl (fun n p => .str n p) .anonymous` (every component a string).
After: `trName s = (splitDots [] s.toList).foldl trComp .anonymous`, with
`trComp n p = if p = "0" ∧ rootStr n = "_private" then .num n 0 else .str n p` and `rootStr` = the first string
component. Only the component `"0"` of a `_private.…` name becomes `Name.num _ 0` (rc3's UInt64 `==` instance is
`_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`); all other names translate exactly as before. Narrower
than "every all-digit component → `Name.num`" (`String.toNat?`/`String.all` are not kernel-reducible on rc3, and no
other numeric component occurs in the emitted names).

## Final theorem, in words (from the docstrings of `Joint.nano_theorem`, Main/Joint.lean)
> **Theorem (`Joint.nano_theorem`; per machine `JointCloseDM.nano_theorem_dm`, opt-in `JointCloseX86.nano_theorem_x86`).**
> Let `src` be a source text the reference front end accepts, `emitXs src = .ok o`, and let `pre` be a prelude that has a
> model in con-leche's sense and passes a test on what nano's terms need (`PreludeOk V pre`; con-leche's "accepted" gives the
> first half: `preludeOk_of_accepted`).
> Then the prelude and the program together have a model (`IsModel`). And for every input (as long as it lies in the machine's RAM, from `StartCorrect`),
> on a correctly started machine with enough work memory, there is a byte list `out` with
>   - in EVERY model, `m` applied to the input is the same set as `out` (`MainIs`; `out` is the only byte list shorter than
>     2^64 with this property, `out_unique`: read it together with the theorem);
>   - IF `out` fits the output block (`out.length ≤ call.outputLength`): the code compiled from `src` finishes with
>     `out` there (`Finishes`: returns, no out-of-memory flag, output and its length, other memory unchanged, kept registers
>     kept). If `out` does not fit, the run stops with status −34 (`nano_outcome_full`, below).
>
> (If the program adds or multiplies `Nat`s, the theorem also assumes that no number reaches 2^64 on this input: `UsesNat src = true → NoBig src input`.)
>
> (The general `nano_theorem` also assumes a correct compiler for its machine and `NoCap src input`; for the three
> processors both are proved.)
>
> **Trusted:** Lean's kernel (checks all proofs; axioms propext, Classical.choice, Quot.sound); the statement's
> definitions (`Spec/`, `emitXs` with `LaySpec.layOk` and the tables `OpTab` / `CmpTab`, `Sem` (inside `NoCap`),
> `tr`, `encL`, `progDecls`, `preludeOkB`; list with file:line in Testing/notes/TRUST.md); con-leche's `Expr.eval`/`IsModel`
> definitions and a `SetTheory V` (no instance is constructed); the Sail RISC-V / DeepMind ARM / Kraken x86-64 models
> and that the real CPU and loader match them (`StartCorrect`, `LoaderMaps`); that nano's parse of a source text is
> what Lean means by it (the link to Lean is at the level of the emitted expressions; fuzzed, not proved).
>
> **The one external check:** `Testing/denotes_real/check_preludeok437.sh`: con-leche accepts the export of
> `NanoPrelude.lean` (hash pinned) and `preludeOkB` is true on it; a wrong proof and two damaged preludes are refused.
> This is a run, not a kernel proof.
>
> **Must be fixed:** `Nat`/`Int` are to stop at 64 bits while Lean's do not (Testing/notes/MUST_FIX_NAT_64BIT.md).
>
> **Not claimed:** anything when `emitXs` rejects the text or `compile` returns `none`; what the caller does after the return
> (`RunsTo`: the statement ends when the run arrives at the return address for the first time; the caller's code may be there).
>
> **Runs that stop** (not in the headline; companion theorems in Main/CleanStop.lean, per target in
> `Main/JointClose{RV,DM,X86}.lean`, Testing/notes/CLEAN_STOP.md): a correctly started run that hits the capacity
> (`NoCap` fails; proved impossible on the three machines) returns with status -105, one that lacks work memory returns with status −12, one whose output is longer than its
> block returns with status −34, one that computes a `Nat` of 2^64 or more (`NoBig` fails) returns with status −75; all report output length 0, change only the work block and keep the kept registers. Every correctly
> started run ends with the output main denotes and status 0, or stops in one of these ways
> (`nano_outcome_full`). Trust, beyond the headline's: the definitions `StopsWith`, `EndsWith` (Nano/Main/CleanStop.lean).
>
> The older form (hypotheses `chkD o` and `ProgCkN K kf o`, statement `joint_close`) is in
> Main/Side/Corollaries/Joint.lean; it is not the headline.

## Later
- Compile con-leche with nano and check our own proofs with it (bootstrap / self-hosted proof check); for now the con-leche binary runs ONCE on the fixed prelude, never per program.
- nanoda and other independent checkers (the toolchain bundles `nanoda_bin`, `lean4lean`, not yet run).
- Re-run this table at the end.

## x86-64 (opt-in; added 2026-12-10)
`JointCloseX86.nano_theorem_x86` (Main/JointCloseX86.lean, built by Main/lakefile-x86.toml, `X86=1` gate) is the headline on Kraken's x86-64 model. It is NOT frozen and NOT part of `Spec/`: the machine `x86K` and its decoder are the PROPOSED file `Testing/x86/Spec/X86/Kraken.lean`, pending owner Spec review. What a reader must trust for it: Testing/notes/TRUST_READ.md, section "x86-64 (Kraken)"; status and checks: Testing/notes/X86_STATUS.md.
