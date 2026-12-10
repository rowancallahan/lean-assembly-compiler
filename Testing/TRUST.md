# TRUST — what must be believed for the main theorem

Measured 2026-11-30, close-b `cdce74c` (merged), Lean v4.35.0-rc3, con-leche `3b37939f`, 4 cores.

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
It exits nonzero on any failure, on a sha256 mismatch (tinyg.ndjson `f5f477aa…`, PreludeX.lean) or if the constant count is not 2892 (2889 before the rc3 `==` instance; 2837 before the A3/A4 `^^^` `/` `%` lemmas; 2836 before `bool_sep : (false = true) → False` joined `preludeX`, Testing/notes/archive/SEPARATION.md); `REEXPORT=1` also re-exports TinyG.lean with leanexport and checks it reproduces the committed tinyg.ndjson. con-leche's soundness then gives the model in which `Denotes` is defined.
It prints the con-leche commit and sha256 of `tinyg.ndjson`, `PreludeX.lean`, `Prelude.lean`.

## What Lean's kernel checks
All proofs, incl. `joint_close` / `nano_close`.

## Empirical Denotes spot-check
`denotes_real/spotcheck/spotcheck.sh` (not in the tree at green afd07e0a; recorded result only): 200 `theorem t_i : a op b = c := rfl` on UInt64 (ops + - * &&& ||| ^^^ / % <<< >>>; c computed in Python
with Lean semantics, not from nano runs) exported with leanexport: con-leche accepts all; 5 wrong variants (RHS literal patched +1) are each rejected (type mismatch).

## Set theory
The denotational claims are relative to any V satisfying con-leche's SetTheory class (ZF + ω universes), exactly as con-leche's model_exists; no instance is constructed.

## Trusted tools
Lean kernel/elaborator/compiler; lean4export (`leanexport`); `leanchecker`; the con-leche binary (run once on the prelude); the Sail ARM and DeepMind ARM models.

**Known defect in the Sail ARM model (found on the A4 track, 2026-12-02; not used by any theorem).** The Sail→Lean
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
against Sail RV. Sail ARM is no longer a required target. Frozen (owner, 2026-12-02): `JointCloseSail.joint_close_sail`, `JointCloseSail.nano_correct_sail`, `JointCloseSail.nano_theorem_sail` (Sail ARM v9.4-A, `C_correct_native_release_armSail`) are proved and gated only at keep_round1_backend-divxor @ 051035f0 (S5: 1296 jobs, standard axioms, `leanchecker --fresh JointCloseSail` rc 0).
**Update 2026-12-10: the Sail ARM files named here (Main/JointCloseSail.lean, Arm/proofs, Arm/sail, Arm/model) were REMOVED from the tree in consolidation; recover them as listed in Testing/notes/ARCHIVE.md. The sentence below is the 2026-12-02 state.** After that commit the Sail ARM proof files stayed in-tree, outside the
required targets (`Main/lakefile-arm.toml` roots = Joint, JointCloseDM). Division on ARM is proved on DeepMind:
`A64Sem` alu op 9 = `udiv` (`Reg.dm_udiv`), rv2arm blocks `blk_div`/`blk_rem`, `armOK` accepts ops 9/10; the native
compiler `compileNano` translates J ops 9/10 to 4-word blocks (`ArmNat.n_div`/`n_rem`) (branch
keep_round1_backend-armdiv). The Sail model is unchanged (not hand-edited); an upstream fix is the owner's call.

**Lean 4.35.0-rc3 + regenerated RV model (owner, 2026-12-02).** Trusted Lean is v4.35.0-rc3 (lean, lake, leanexport,
leanchecker, con-leche from that toolchain), following con-leche's version. The Sail RV64 model is the regeneration
keep_round1_deps-rv-regen435 @ dc3e7a5e (`../deps/sail-riscv-lean-435`), produced by the Sail tooling for 4.35; it is
trusted as Sail's output (MANIFEST.sha256 checked, no hand edits). Sail ARM stays at 4.34.1 (frozen, see above).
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
**LAYOUT (closed on keep_round1_strict-layout, Testing/notes/LAYOUT.md):** C's driver, `genNano` and `emitXs` first
run the layout check (`C.l10 = LaySpec.layOk`, proved: `LaySpec.l10_eq`): Lean's `checkColGt` of arguments against the
saved positions of their paren depth (declaration, `let`, first arm `|`), `many1Indent` of match arms, `checkColGe` of
an arm's right-hand side, `checkWsBefore` of arguments. `layout_probe.py` (main_checks) checks 50 probes against Lean.
**Widenings (keep_round1_frontnarrow, Testing/notes/FRONTNARROW.md):** the trusted lexer spec `LexSpec.step` reads hex
numerals, binary `0b` / octal `0o` numerals and `_` digit separators (`numLit`: `radix`, `sepOk` = Lean's `takeDigitsFn`,
value `numV`; the same number token
as the plain decimal; keep_round1_lexsmall; the same branch makes `step` reject a second `reducible` in an attribute
list, `attrOnce`, as Lean does) and CR LF line ends (CR is whitespace only before LF, as in
Lean); `widen_probe.py` (main_checks) checks them against Lean.
The fuzz generator indents such text past every `match` / `|` column (its first line's prefix included).
C: `u86`/`u87` (a shift below a node) in `u33`; `u88`/`u89` (a literal-only leaf) in `u75`/`u85`; proofs NumPLw
(`u87_ok`, `shR`), NumPDef (`U88_ok`, `u89_ok`, `u85_ok`/`u76_ok`/`u75_ok` with `wl`/`wlF`).

**Trusted-base change (rc3, owner-approved 2026-12-02): `Bridge.Real.trName`** (bridge/Bridge/Real/Tr.lean).
Before: `trName s = (splitDots [] s.toList).foldl (fun n p => .str n p) .anonymous` (every component a string).
After: `trName s = (splitDots [] s.toList).foldl trComp .anonymous`, with
`trComp n p = if p = "0" ∧ rootStr n = "_private" then .num n 0 else .str n p` and `rootStr` = the first string
component. Only the component `"0"` of a `_private.…` name becomes `Name.num _ 0` (rc3's UInt64 `==` instance is
`_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`); all other names translate exactly as before. Narrower
than "every all-digit component → `Name.num`" (`String.toNat?`/`String.all` are not kernel-reducible on rc3, and no
other numeric component occurs in the emitted names).

## Final theorem, in words (REVIEWER's draft, `Testing/notes/REVIEW.md` §D @78502c9; the file is not on green, see Testing/notes/ARCHIVE.md "Branch-only work")
> **Theorem (`Joint.nano_close`, per machine `joint_close_dm` / `joint_close_sail`).**
> Let `o` be a program table (name, type, value per def) such that
> 1. `chkD o`: nano's reference front end, run on the canonical text `decText o`, yields `o` again;
> 2. `ProgCkN K kf o` for some `K`, `kf`: a computable check that `o` is in the fragment the bridge handles
>    (run per program; not yet proved for all programs);
> and let `pre` be a declaration list that con-leche accepts (`.verified`) and that contains the required
> definitions and equations (`PreludeOk pre envPre`).
> Then there is a con-leche model `M` of `envPre` extended with `o`'s definitions (renamed into `nanoProg.`, the entry
> `m` keeps its name) such that
> * every def's interpretation in `M` is the `Denotes` of its value (for a fuel loop: of its `Nat.rec` form);
> * for every input `inp` (≤ 2^20 bytes) and `v` with `Ev o m inp = v` (nano's big-step semantics), if the
>   reference semantics does not hit the 2^21-word buffer cap (`NoCap`):
>   - on a correctly loaded machine with enough output and work memory, running the code compiled from `decText o`
>     reaches a state whose output block holds `v`;
>   - in `M`, `m` applied to the encoding of `inp` denotes what the encoding of `v` denotes.
>
> **Trusted:** Lean's kernel (checks all proofs; axioms propext, Classical.choice, Quot.sound); the statement's
> definitions (`Spec/`, `Ev`, `tr`, `encL`, `PreOk`, `ProgCkN`); con-leche's `Denotes`/`Model` definitions and a
> `SetTheory V`; the Sail / DeepMind ARM models and that the real CPU and loader match them (`StartCorrect`,
> `LoaderMaps`); that nano's parse of a source text is what Lean means by it.
>
> **The one external check:** `Testing/denotes_real/check_prelude.sh` evaluates, on `closePre` of `tinyg.ndjson`
> (sha256 `f5f477aa…`; `0836705b…` before rc3, `42c7672b…` before A3/A4), that con-leche accepts it and `PreOk` holds. This is a run, not a kernel proof.
>
> **Not claimed:** anything about `compile src` for the original text; termination/return of the machine code,
> the output length register, or untouched memory (the back-end theorem has these, the joint statement drops them);
> inputs with no `Ev` value.

## Later
- Compile con-leche with nano and check our own proofs with it (bootstrap / self-hosted proof check); for now the con-leche binary runs ONCE on the fixed prelude, never per program.
- nanoda and other independent checkers (the toolchain bundles `nanoda_bin`, `lean4lean`, not yet run).
- Re-run this table at the end.

## x86-64 (opt-in; added 2026-12-10)
`JointCloseX86.nano_theorem_x86` (Main/JointCloseX86.lean, built by Main/lakefile-x86.toml, `X86=1` gate) is the headline on Kraken's x86-64 model. It is NOT frozen and NOT part of `Spec/`: the machine `x86K` and its decoder are the PROPOSED file `Testing/x86/Spec/X86/Kraken.lean`, pending owner Spec review. What a reader must trust for it: Testing/notes/TRUST_READ.md, section "x86-64 (Kraken)"; status and checks: Testing/notes/X86_STATUS.md.
