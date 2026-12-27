# FE_TRIVIA — commands and attributes that do not change the program (keep_round1_fetrivia, 2026-12-26)

Task: FEATURE_BLOCKERS row 23, the cheap part. Base: keep_round1_final-green @ 52b8f82f. Lean 4.35.0-rc3.
Rule kept: nano accepts a text only if Lean accepts it, with the same meaning. Everything below was checked against
real Lean (`lean` on the text with the prelude inlined), not against my reading of Lean's source.

## 1. What was already accepted (unchanged)
Line and block comments, doc comments (`/-- -/` before a declaration, `/-! -/` before a command), `private def`,
`@[inline]`, `@[reducible]` (at most one `reducible` per list), and `namespace N` / `section` / `end` / `end N` lines
around the whole program (`N`: a capital letter, small letters, then digits: FRONTNARROW, archive/SYNTAX_EXP.md).

## 2. New: attribute names `simp`, `noinline`, `specialize` — DONE
**`simp` and `reducible` were taken out again on 2026-12-27: section 7.  The claims about them below are wrong.**

`@[ name , … ]` now takes the names `inline`, `reducible`, `simp`, `noinline`, `specialize`, in any order, repeated
(only `reducible` at most once, as before).
* Why these: NN-10 probes `@[simp] def` and `@[specialize]`; `noinline` was named in FRONTNARROW §7.
* Why they do not change the meaning: an attribute does not change the definition's value in Lean's kernel, which is
  what the Denotes link reads. The emitted program has no attributes.
* Why Lean accepts them wherever nano does. This is evidence, not a proof:
  * every def shape nano has (constant, scalar def, `match` def, tail and non-tail fuel recursion, `Buf` def, pair
    `let`, `m`) with each name and with mixed lists: accepted (lp probes, now in widen_probe.py);
  * the compiler's own source (381 defs) with `@[simp]` on every def, and with `@[simp, specialize, noinline]` on
    every def: Lean accepts, 0 errors (`@[simp]` makes Lean build equation lemmas for each def: 100 s instead of 9 s);
  * lists Lean rejects were looked for and are not in the accepted set: see the table below.
  * `@[simp]` adds simp lemmas for later text. Lean's elaboration of nano's subset (arithmetic, `if`, `let`, literal
    `match`, structural recursion on the fuel) does not call `simp` with the default simp set, so a later def is not
    affected. I did not find a counterexample; I have no proof of this.
* Not accepted (nano rejects; Lean's verdict in brackets): attribute arguments `@[simp ←]` (rejects), `@[specialize a]`
  (accepts for a real parameter name: narrow), `@[simp 100]`, `@[local simp]` (accepts: narrow); `always_inline`,
  `inline_if_reduce`, `nospecialize`, `irreducible`, `expose`, `never_extract` (accepts: narrow, not added, each would
  need its own case in `C.s16` and its proof); `macro_inline` (rejects recursive defs), `semireducible` (rejects:
  "already semireducible"), `instance` (rejects), `@[reducible, irreducible]`, `@[irreducible, irreducible]` (rejects).
* Spec: `LexSpec.attrNames` (three more names). `attrOnce` is unchanged and still right: of the five names only
  `reducible` has a byte `b`.
* Code: `C.s16` (three more word tests; the names have 4, 8 and 10 bytes, so one length test each).
* Proof: Lex2Sound `s16'`, `s16'_eq`, `s16_eq` (same technique, one more byte read: 10). Nothing else changed in the
  lexer proof; SrcLink's `attrEnd_app` did not need an edit.

## 3. New: an unnamed `section` … `end` between two definitions — DONE
Before: scope lines were allowed only before the first definition (opening) and after the last (closing). Now an
unnamed `section` line and its `end` may also stand between two definitions, nested, any number of times.
* Meaning: an unnamed section changes no name and nano has no `variable` / `open` / `universe`, so the definitions
  mean the same with or without the lines. All definitions are still in one namespace.
* Lean accepts such a line only where a command can start. Rule (`DsSpec.bnd`): after the first definition, the word
  after a `section` or `end` marker must be `def`, another scope marker, or the end of the text. Then the tokens before
  the marker must parse as complete definitions (the parser sees `def` or the end right after them), which is where
  Lean's term parser stops too (`section` and `end` are keywords for Lean). The existing modifier rules still hold:
  a doc comment or an attribute cannot be followed by `section` (`declNext`).
* `namespace` is unchanged: it may open only before the first definition and close only after the last. A namespace
  between definitions changes the names of the definitions inside, and later definitions outside could only reach
  them by a dotted name, which nano does not have. Rejected, as before.
* Spec: `DsSpec.bnd` (new, 4 lines), `DsSpec.frame` (cases 50 and 51 with `ph = 1`). Programs accepted before are
  still accepted with the same tokens (the old closing `end` after the last definition is followed by a marker or the
  end, so `bnd` holds there).
* Code: `C.t16` (two `let`s for the next word and the test; no new def, so def numbers do not shift:
  Nano/Tests/SelfInPath.lean names defs by number).
* Proof: DsSound `t23_eq`, the 50 and 51 cases of `t16_sound`; DsTok `frame_tokWF` (scope case).
* Layout check (LaySpec / `C.l10`): not changed. It already resets its state at a scope word at a line start.

## 4. Looked at, not done
| item | Lean | nano | why not |
|---|---|---|---|
| named section `section S` … `end S` | accepts | rejects | needs its own marker tokens (48/49 mean a namespace) through the lexer, MainTokWF, frame: not cheap |
| a comment after `section` / `end` on its line | accepts | rejects | `scopeLine` wants the line to end; lexer + proof change |
| `protected def` | rejects at the root; accepts inside a namespace | rejects | inside a namespace later defs must write `N.f`; nano has no dotted names |
| `namespace N` with any name | accepts | only capital + small letters + digits | the shape is what makes a clash with an existing Lean namespace impossible (SYNTAX_EXP) |
| `namespace` between definitions, several namespaces, `N.f` | accepts | rejects | name resolution (the L part of row 23) |
| `open`, `open … in`, `#eval`, `example` | — | rejects | FRONTNARROW §7: Lean must elaborate a term or changes name resolution |
| `set_option … in`, `partial def`, `termination_by` | — | rejects | not trivia: they change how Lean checks the def |

## 5. Tests
* Testing/nano/v2self/fuzz/widen_probe.py: +43 probes (attributes: 12 accepted with Lean's output, 9 rejected by both,
  2 narrow; sections: 10 accepted with Lean's output, 10 rejected by both, 5 narrow where Lean accepts). Run on RISC-V
  and A64 (and x86-64 in the X86=1 gate).
* Testing/nano/v2self/fuzz/fuzz_syntax.py: valid programs now use the new attribute lists and sections between
  definitions; mutants insert `section`, `end`, `section X`, `protected`, new attribute lists (Lean's verdict decides).

## 6. Results
Container: 4 cores / 15 GB, Lean 4.35.0-rc3, `../deps/sail-riscv-lean-435` @ dc3e7a5e, Kraken 120924f9. Green did not
move during the work (still 52b8f82f), so no rebase.

`ROOT=1 X86=1 Testing/scripts/main_checks.sh`. The run was cut by the session's 2 h limit inside step `root`; `root`
and the steps after it were then run with the same script (finished steps removed). No step was run on other code.

| step | result | time |
|---|---|---|
| generated | PASS (225 files as recorded) | 0s |
| spec | PASS (Spec/ = FROZEN.sha256, 16 files) | 0s |
| joint | PASS (Joint + JointLean; 8 finals on the 3 standard axioms) | 521s |
| leanchecker | PASS (`--fresh` Joint, JointLean) | 1240s |
| nocap | PASS | 3s |
| bridge | PASS | 384s |
| close_e2e | PASS (16/16) | 37s |
| prelude | PASS | 228s |
| prelude_reexport | SKIP (no `leanexport` on PATH) | |
| arm | SKIP (ARM=1 not run here: the DeepMind build does not fit this session's time limit) | |
| x86 | PASS (X86K, `nano_theorem_x86`, leanchecker, objdump check, native fixpoints, image check) | 1017s |
| rv | PASS (`nano_theorem_rv`: pinned axiom list, 77; leanchecker `--fresh`) | 2765s |
| root | PASS (8 theorems, axioms as pinned) | 815s for the part after the cut; about 2600s in all |
| selfhost | PASS (B3 = B2, ARM fixpoints, cross matrix, subset, ast) | 91s |
| fuzz_lean | PASS (widen_probe: 122 probes on rv arm x86, 0 FAIL, 12 narrow) | 193s |
| fuzz_qemu | PASS | 48s |
| fuzz_j | PASS | 28s |
| mathlib | PASS | 123s |
| leanc | PASS (LeanC regenerates identically; CLean builds) | 280s |

ARM (S5 must run `ARM=1`): touched files in the ARM closure are Nano/Lexer/{Lex2, Lex2Spec, Lex2Sound, Dsg, DsSpec,
DsSound, DsTok}.lean and the regenerated Nano/SelfHost/{Cert, SrcLink}/*, Nano/Expr/{CData, LeanC}.lean. No file under
Arm/ or Nano/Run changed. The ARM self-host fixpoints (qemu) are in `selfhost` and pass.

Binaries: B2.bin 614,780 bytes (sha256 c7f22018…; before 8421d5d4…), GA_arm.bin rebuilt. Def count unchanged: 381.

Build time: Main `lake build Joint JointLean`, cold, on this box at base 52b8f82f: 1056 s (the 450 s in the task text
is from another machine). I did not run a second cold build on the branch. The two proof files that changed, compiled
alone before / after: Lex2Sound 21.0 s / 20.9 s, DsSound 9.2 s / 9.0 s. Warnings in the Main build: 79 before, 79 after.
Generated files grew by three (Cert/Defs74, SrcLink/Chk56, SrcLink/Data56). So no slowdown above 10% is expected; it
was not measured cold.

Left: the "not done" table in §4; the `ARM=1` step; a cold build timing on the branch.

## 7. `simp` and `reducible` are refused (keep_round1_nosimp, 2026-12-27)
Both make Lean do work that fails for some programs, so nano accepted programs Lean rejects. nano now refuses both names, whatever the body: a nano program needs neither.

**`simp`** (found by CONSOL-A): Lean proves equation theorems for the def.
* nested literal matches, also inside a fuel loop: "failed to generate equational theorem";
* 256 and more patterns or arms: "maximum recursion depth", or a timeout.

**`reducible`**: Lean unfolds the def while it checks later ones. An ordinary program is enough:
```
@[reducible] def f : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i else f n x (i + 1)
def g (x : List UInt8) (b : UInt64) : UInt64 := let j := f (len' x) x 0; if j < b then 1 else 2
```
Lean: "typeclass instance problem is stuck, Decidable (j < b)"; the same for `<=` and `b < j`, not for `==`. nano's own source with `@[reducible]` on every def fails for this reason.
The rule "at most one `reducible` per list" (`LexSpec.attrOnce`, `C.s40`) had no other use and is deleted.

**Kept: `inline`, `noinline`, `specialize`, `private`, doc comments.** Each was tried on 41 bodies (nested literal matches, or-patterns up to 600, 300 arms, fuel loops, big defs, chains of calls),
on every def or on all but `m`; the first four also on every def of nano's own source. The only failures: long chains of `inline` defs, a resource limit (STRICT_GAPS.md). This is testing, not a proof.

widen_probe.py: `attr refused:` texts must be rejected, `attr:` texts must be accepted.
