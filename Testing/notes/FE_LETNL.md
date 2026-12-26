# FE_LETNL: `let x := e` without `;` (newline-separated let)

Branch `keep_round1_feletnl`, base `keep_round1_final-green` @ 52b8f82f. FEATURE_BLOCKERS row 22 remainder (NN-7).
Front end only: layout scan, lexer, their specifications and proofs. Parser, desugarer, ownership, codegen, back ends,
`Spec/`: untouched.

## What is accepted now

Lean's rule: `let` is `withPosition("let " letDecl) optSemicolon term`, and `optSemicolon` is `";"` or
`checkLinebreakBefore`. So the body of a `let` may start on a new line with no `;`. Where the value ends is decided by
Lean's argument rule (`checkColGt` against the innermost saved position): a token that is first on its line ends the
value when it cannot be an argument at all (`if`, `let`, `match`), or when it could be one but is at or left of that
position's column.

nano now accepts exactly that case, and reads it as if the `;` were there:

    def f (a b : UInt64) : UInt64 :=
      let c := a + b
      let d := c * 2
      if d < 5 then c else d

Still rejected, as in Lean: the body on the same line with no `;`; a "body" indented right of the let that Lean reads
as an argument of the value (then no body is left); a `let` with no body.

## New strict rule (S)

A `;` must close a `let` of its paren depth. Before, a stray `;` could pass the layout check and was left to the
parser. Lean rejects all such texts, so nothing Lean-valid is lost. The rule is what makes "as many `;` as `let`
tokens" mean "no `let` without `;`" (used below).

## How

1. Layout scan (`LaySpec.go`, C: `l9`). It already keeps Lean's position stack. At a token that is first on its line,
   after a term, with a `let` open at its depth (rule NL, `LaySpec.nlR`): the `let` is closed there, as at a `;`, and
   the token's byte offset is recorded. `LaySpec.sites x` is that list; `layOk x` is the verdict. C: `l28 x` returns
   the offsets with the verdict as last word; `l10` reads the last word.
2. Lexer. Specification `LexSpec.LexesN x t` (Nano/Lexer/NlSpec.lean, trusted):
   * if the plain token words of `x` (`Lexes`) have as many `;` as `let` tokens (`bal`): they are `t`;
   * else `t` is `LexesS`: the same token words with one `;` token before the token that starts at each offset of
     `sites x`. Every offset must be the start of a token and be used.
   C: `s10 x` runs the raw lexer `s43`; if balanced (`l27`) that is the result; else it runs the lexer loop `s9` with
   the offsets from `l28 x`. `s9` got two parameters (offset Buf, index) and one test at the top of each round.
3. Everything after the lexer sees ordinary `let … ;` tokens. Parser, `Sem`, code generation: no change.

Why the `bal` shortcut: the self-source link (`hsrc_C`) must show what C's own text lexes to. With the shortcut it needs
only `bal W0 = true` by kernel evaluation of a token count, not a kernel run of the layout scan over 190 KB.

Why a `;` TOKEN and not a `;` byte put into the text: a first version re-lexed a copy of the text with `;` bytes
inserted. C cannot do that (it can only read the input region, not a list it built), and proving "token at offset" =
"byte inserted" would need the lexer's lookahead rules to commute with the insertion. The token form needs neither.

## Proofs (no sorry, no new axioms)

| statement | file |
|---|---|
| `l9_eq`: C's scan = `LaySpec.go`, offsets and verdict (`fin`) | Nano/Lexer/LaySound.lean, LaySoundNl.lean |
| `l28_eq : l28 x = (sites x) as words ++ [bv (layOk x)]`; `l10_eq`, `l10_sound` (statements unchanged) | LaySound.lean |
| `s9_sound`: the loop with an offset Buf is sound for `LexesS` | Nano/Lexer/Lex2Sound.lean |
| `s43_sound` (was `s10_sound`): raw lexer sound for `Lexes` | Lex2Sound.lean |
| `l27_bal`, `s10_sound : s10 x = t → t ≠ [] → LexesN x t` (x under 2^31 bytes), `s10_len` | Nano/Lexer/NlSound.lean |
| `lexesN_tokWF`, `lexesN_det`, `lexesS_det` | Nano/Lexer/MainTokWF.lean, Nano/Main/Compile.lean |
| `lexN_sound` (the computed lexer of `emitXs` / `chkText`) | Nano/Expr/Chk.lean |
| `bal_C`, `hsrc_C` (statement unchanged) | Nano/Main/SelfC.lean |

`DsSpec.LexesD` is now `LexesN` then `ds`. `compiler_correctG`, `pOf`, `emitXs` use it through the same names.
Headline theorem texts unchanged.

## Trusted surface added

`LexSpec.LexesN`, `LexesS`, `bal`/`cnt` (NlSpec.lean, 60 lines) and `LaySpec.sites` with rule NL/S inside `LaySpec.go`.
They are part of what `pOf` (the meaning of a source text) says. Listed in Nano/Main/REVIEW.lean and Testing/TRUST.md.

## Limits

* nano's layout check stays stricter than Lean elsewhere (rule R1 at all positions); see Testing/notes/LAYOUT.md.
* A body start that could be an argument must be at or left of the innermost saved position's column. Lean's rule is
  the same; no known Lean-valid newline-let is rejected by the scan. Rejections that remain come from older rules
  (e.g. a parenthesized `let` as an operand, `( let y := a ; y ) + 1`, is rejected with or without `;`: NN-6).
* Soundness only, as before for the lexer: a text C rejects is outside the theorems.
* `s10_sound` needs the text under 2^31 bytes (was 2^32); `compiler_correctG` already assumes at most 2^20.

## Tests

`Testing/nano/v2self/fuzz/letnl_probe.py` (new, in main_checks step fuzz): 46 probes, each elaborated by real Lean and
compiled by nano. 29 accept probes (Lean accepts; nano must accept and emit the same code as the twin with every `;`
written), 16 reject probes (Lean rejects; nano must reject), and C's own source with its 1232 line-ending `;` removed
(Lean accepts it; nano emits byte-identical code). Fails if Lean's verdict is not the listed one.

## Checks (this box: 4 cores, 15 GB, no ../deps, so ROOT / X86 / ARM lake builds cannot run here)

`Testing/scripts/main_checks.sh` on the final tree, 34m21s, no FAIL:

| step | result |
|---|---|
| generated | PASS (224 files; hashes re-recorded for self_S, Cert, SrcLink, CData, LeanC) |
| spec | PASS (Spec/ untouched) |
| joint | PASS: `Joint` + `JointLean` build, 8 finals on the 3 standard axioms |
| leanchecker | PASS: `--fresh Joint`, `--fresh JointLean` (1102 s) |
| nocap | PASS |
| bridge, close_e2e, prelude | PASS (16/16 fragments; prelude pins unchanged) |
| prelude_reexport | SKIP (no leanexport) |
| arm, x86, rv, root, mathlib | SKIP (need ARM=1 / X86=1 / ROOT=1 and ../deps) |
| selfhost | PASS: RISC-V fixpoint B3 = B2, Cert + SrcLink regenerate identically, ARM GA_arm fixpoint, cross matrix 17 x 3 x 2 |
| fuzz_lean | PASS: layout_probe 50 probes 0 GAP 0 narrow; widen_probe 79, 0 FAIL; letnl_probe 46, 0 bad (RV + A64) |
| fuzz_qemu, fuzz_j | PASS |
| leanc | PASS: LeanC regenerates identically, `CLean` builds |

Run by hand because the root package needs the Sail model:
* plain `lean` over the import closure (no lake): `Nano.Tests.SelfInQuiet` (push-free list regenerated, 253 defs),
  `Nano.Tests.SelfInPath` (def indices renumbered; new path lemmas for `s44`, `s9`, `s43`, `l27`, `s10`, `l9`, `l28`,
  `l10`), `Nano.Tests.MainWitness`, `Nano.Tests.MainCert`, `Nano.Tests.AuditSpace`, `Nano.Expr.Chk`, `ChkEmit`,
  `SelfSrc`, `CLean`, all of `Nano.SelfHost.Cert` and `SrcLink`: compile.
* NOT compiled here (import the Sail RISC-V model): `Nano.Main.SelfC` (`hsrc_C`: its new proof body was checked in a
  scratch file against `Nano.Expr.SelfSrc`'s copies of the same facts), `Nano.Tests.SelfInWitness`, `REVIEW.lean`
  (3 `#check` lines added), `JointCloseRV`. ROOT=1 must be run on slot 6.
* x86-64: `native_x86/test_jx86.sh` all PASS (translator fixpoint, self_X fixpoint, B2 as x86-64 compiles C to B2.bin).
  The Kraken lake build (X86=1) was not run.
* ARM lake build (ARM=1) not run. Touched files in the ARM closure: Nano/Lexer/{Lex2, Lay, LaySpec, NlSpec, DsSpec,
  Lex2Sound, LaySound, LaySoundNl, NlSound, MainTokWF}.lean, Nano/Main/{Compile, TopOn}.lean, Nano/Expr/{ExprSpec, Chk,
  ChkEmit, SelfSrc, CData, LeanC}.lean, bridge/Bridge/Gen/{XshProg, DdAll}.lean, Nano/SelfHost/{Cert, SrcLink}/*.

Sizes: B2.bin 609692 -> 620080 bytes (+1.7%), GA_arm.bin 614908 -> 624388.

Build time, cold `cd Main && lake build Joint JointLean` with con-leche already built, same box, 4 cores:
base 52b8f82f 8m04s wall / 27m23s CPU; this branch 8m43s wall / 28m20s CPU (+8% wall, +3.5% CPU). The added CPU is in
Nano/Lexer (about 80 s -> 139 s summed over its modules; `Lex2Sound` +26 s, the `LaySound*` files +30 s, `NlSound` new).
