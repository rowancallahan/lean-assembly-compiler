# STRICT_GAPS (2026-12-26, branch keep_round1_strictgaps, base green 52b8f82f)

Two strict-subset holes (nano accepted, Lean 4.35.0-rc3 rejected) closed by making trusted definitions stricter.
Both changes only REJECT more; an accepted program keeps its meaning and code. NOT owner-approved yet (Testing/TRUST.md).

## 1. Numeral defaulting (NumSpec)

Hole: `let v0 := 1 ; let v1 := rd x 1 >>> 42 ; put ( put [ ] v0 ) v1`. NumSpec assumed a let-bound numeral stays an
open metavariable until a later use fixes it to UInt64. Lean does not wait in three situations (a "default event":
Lean runs the default instances on ALL pending numerals, so `v0 : Nat`, and the later UInt64 use fails):

- a shift whose result type is not known (`binop%` does not cover `>>>`/`<<<`; the `HShiftRight ?a ?b ?c` instance
  problem is stuck and Lean falls back to default instances): e.g. the value of a `let` with no type ascription;
- `elabMatchAux` (a `match`, a tuple `let (a, b) := …`) synthesizes pending metavariables with defaulting;
- an `if` whose then-branch is a bare literal and whose else-branch contains such an event.
`binrel%` (`==`, `<`) shields its operands (`withSynthesizeLight`): a comparison is not an event.

Rules (Nano/Parser/NumSpec.lean, header paragraph "DEFAULT EVENTS"):

- (a) `reach` is true for a `letE` (a desugared `match` / tuple let reaches the numeral group).
- (b) new conjunct of `numOkD`: a def that has a let-bound numeral (a group with a slot) has no default event.
  `evt` walks the body's tail position (`tl`); an event is a shift or a `let` anywhere off positions where Lean has an
  expected type.
- (c) `mixIte`: literal then-branch and a default event anywhere in the else-branch (was: only on its spine).

Conservative on purpose: (b) rejects the whole def, not only the lets pending at the event (tracking which
metavariables are still open at each event means modelling Lean's postponement order; not attempted). Not probed:
a `let` inside the RIGHT operand of a shift.

Implementation `u70/u80/u86/u87/u90–u92` (Nano/Parser/NumC.lean); proofs Nano/Parser/NumPEv.lean (new), NumPLw,
NumPDef, NumSound (`numOk` soundness statement unchanged).

Compiler source the rule rejected, rewritten the way Lean forces (a literal let gets an explicit UInt64 operand):
`s9` (Lex2), `o13 o32 o33 o38` (Own), `e48 e65` (Expr/Emit), `w32` (Expr/Dec). Lean accepted the old text of these
(the lets were fixed before any event); they are casualties of the conservative rule (b).

## 2. Def names vs Lean's root names (NameSpec)

Hole: `def flip (a : UInt64) : UInt64 := a + 1` (Lean: `flip` already declared). Only top-level names clash; a
parameter or let named `flip`/`id`/`max` is fine in Lean and stays accepted (probes g).

- Data: Testing/nano/v2self/names/dump_root.lean prints, for the `import Init` environment (what a file without
  imports sees), the first component of every constant AND of every `export` alias (`max` → `Max.max`: `def max` is
  accepted by Lean, but every use is then "ambiguous"). 2260 names, 2001 spellable by a nano identifier;
  `root_names.txt`, `lean.version`, `gen_names.py`, `gen_names.sh [check]` (re-derives with the pinned toolchain).
- Spec (trusted): Nano/Lexer/NameSpec.lean `namesOk` (the identifier after a `def` token is not in `rootNames`,
  Nano/Lexer/NameData.lean), hooked into `DsSpec.ds := (dsM ts).bind NameSpec.keep`. `pOf` and every statement over
  it are textually unchanged. Separate from the lexer's identifier rule (LEX-KEYWORDS); new files.
- Compiler: `t10 := let o := t30 t; if j10 o == 1 then o else []` (Dsg), `j10/j1/j2/j3/j4` (NameC), table `j9`, `j20`
  (NameTab, generated). `j4` rejects by shape every name `inst` + capital letter (Lean's instance names, 846 of the
  2001); the other 1155 are looked up by the 64-bit hash `h*257 + c` of the def name in a sorted table (binary search
  down to 16 values, one def). A hash collision only rejects.
- Proof: NameTabP (every listed name has the shape or its hash hits, kernel), NameSound `j4_ok`, `j10_sound`, DsSound
  `t10_sound` (statement unchanged). C's own names: `NameSpec.namesOk_short` (every def name is one character or has a digit/`_` second;
  no root name is).

Conservative: also rejects a clashing name inside `namespace N`, an unused `def min`, names like `Lean`,
`Function`, `get` that Lean would accept as a def (probes g06 g07 g08 g11 g12 g17), and every `inst` + capital name
(`instFoo`, g18; `instr` is accepted, g21).

Why the table has this shape (found by the x86 self-host test, which main_checks runs only with X86=1):
the compiler takes at most 512 defs and 1 MiB of code. C with the x86 back end (self_X) had 499 defs / 707,056 bytes
on green. A compiled table entry costs ~150 bytes (a 64-bit constant is 16 instructions). The first version (2001
entries in 32 chain defs) made self_X 540 defs: rejected. All 2001 in a tree: over 1 MiB. Hence shape rule + 1155
entries in one def. self_X is now **510 defs / 905,940 bytes: 2 defs and 142 KiB below the limits**; other branches
that add defs to C will hit the 512-def limit on x86.

## Counts

| | before (green B2) | after |
|---|---|---|
| probe_count.sh (507 probes of keep_round1_probes; script copied, data not) | nano 349, violations 0 | nano 349, violations 0; gained 0, lost 0 |
| strictgaps/run.sh (161 new probes, Testing/nano/v2self/strictgaps) | VIOLATION 46 | nano 59, VIOLATION 0, MISCOMPILE 0 |
| Lean-valid strictgaps probes nano rejects that it accepted before | | 36 (29 numeral, 7 names) |
| compiler defs rewritten | | 8 (list above) |
| qfuzz.py generator programs (seed 20261203, 150) nano rejects that it accepted before | | 6, all Lean-valid |

The 36 are all boundary probes written for this task; no program of the 507-probe set, the examples or the self
sources other than the 8 defs is lost.

The 6 fuzz programs show the cost of rule (b): e.g. `(let f51 := 147; (let j := i; 36))`: an unused numeral let (Nat
in Lean, harmless) next to an off-tail let. A possible refinement, not done (spec + proofs + full regeneration):
require "no default event" only when some let-bound numeral group has UInt64 evidence; a group that stays Nat is
defaulted to Nat by Lean whenever the event happens.

Other test data changed: Testing/denotes_real/CloseE2E.lean fragment "clash" used `def id` (Lean rejects that text
at root); now `def idn`. Testing/nano/v2self/arm/B2_arm.bin (B2 translated by rv2arm) regenerated, SHA256SUMS.

## Costs

- B2.bin 612,584 → 808,576 bytes (+32%), GA_arm.bin 614,908 → 739,480, self_X 707,056 → 905,940: mostly the table.
  C has 392 defs (was 381: `j1 j2 j3 j4 j9 j10 j20 t30`, `u90 u91 u92`).
- Nano/Expr/LeanC.lean 5.6 MB; Cert has 76 Defs files (was 74).
- Testing/nano/v2self/srclink/gen.lean: Data files get `maxRecDepth 1000000`, `maxHeartbeats 0` (the table def is a
  58,000-byte list literal).
- Nano/Main/SelfC and Nano/Expr/SelfSrc: the kernel `numOkP` check of C's AST no longer fits one evaluation in
  15 GB (killed at 13.5 GB); split into 7 parts of 64 defs (`nk0..nk6`, `all_split`).
- Build time: see "Checks".

## Index-dependent tests

Nano/Tests/SelfInQuiet (`S` regenerated: 258 push-free defs), SelfInPath (indices shifted, new step `X27d`/`X28t`
for the `t10` wrapper), no other change needed.

## feascribe (`let x : UInt64 := E` ⇒ `let x := E ||| 0`), checked, not fixed

Their B2 against Lean on 26 probes: the rewrite adds no violation of its own. E of another type (list, Bool) is
rejected by both. The violations seen there are the base holes of section 1 (closed here). Two remarks:
- after a merge with this branch `let x : UInt64 := 1` becomes `let x := 1 ||| 0`, still literal-only, so rule (b)
  rejects it in any def with a shift or an off-tail let although Lean accepts the ascribed form. A typed zero (an
  operand NumSpec counts as UInt64 evidence) would avoid that.
- `||| 0` is appended without parentheses: for `E = if c then a else b` it binds to the else-branch only. Same value,
  but the elaboration differs from the ascribed form (the then-branch gets no `||| 0`).

## Checks (final tree)

`ROOT=1 ROOT_JOBS=1 Testing/scripts/main_checks.sh`: **no FAIL** (6777 s):

```
PASS generated [0s] generated files: 239 inputs/outputs as recorded
PASS spec [0s] Spec/ matches FROZEN.sha256 (16 files)
PASS joint [255s] Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound]
PASS leanchecker [989s] leanchecker --fresh Joint, JointLean: exit 0
PASS nocap [1s] ExprSpec.noCap_iff builds; axioms [propext, Classical.choice, Quot.sound]
PASS bridge [243s] bridge/: lake build BridgeReal: exit 0
PASS close_e2e [32s] CloseE2E: 16/16 fragments all true; PreOk true (prelude, closePre)
PASS prelude [183s] check_prelude.sh: exit 0 (tinyg.ndjson + PreludeX.lean sha256 as pinned; PreludeOk: acc AC
SKIP prelude_reexport REEXPORT=1 check_prelude.sh (TinyG.lean re-export = pinned tinyg.ndjson): needs leanexpo
SKIP arm JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointCloseDM: S5 (Main/lakefile-arm.toml); set 
SKIP x86 x86-64 back end on Kraken (Main/lakefile-x86.toml, native x86-64 self-host): set X86=1 to run here
PASS rv [1359s] nano_theorem_rv: axioms = pinned C_correctLO list (77: standard 3 + Sail RV model's); leanchec
PASS root [1610s] OK: 8 theorems, axioms as pinned
PASS selfhost [134s] SELFHOST GATE PASSED
PASS fuzz_lean [209s] widen_probe: 79 probes on rv arm, 0 FAIL, 5 narrow
PASS fuzz_qemu [52s] qfuzz seed 20261203 n 150 nin 3: OK=186 REJ=85 RESOURCE=9
PASS fuzz_j [34s] PASS remu: 344 pairs (RISC-V = translated A64 = model)
PASS mathlib [137s] math_diff seed 20261203: 728 cases (681 checked against Lean's own definitions), 4 example
PASS leanc [1539s] LeanC regenerates identically; CLean (C_lean_all) builds
SKIP nk_lean nk_lean: DEPFREE's checker, not in this tree
MAIN CHECKS: no FAIL (see SKIP lines for the parts slot 6 / S5 must run)
```

- X86=1 not run (no ../deps/kraken here). Run separately: `Testing/nano/v2self/native_x86/test_jx86.sh`: all PASS
  (examples, translator fixpoint, self_X fixpoint, B2 as x86-64 compiles C to B2.bin, divu/remu).
- ARM=1 not run (S5). ARM-closure files touched: every Nano/ file listed below (Main/lakefile-arm.toml globs
  `Nano.+`): Lexer/{DsSpec,Dsg,DsSound,DsTok,Lex2,Lex2Sound,NameC,NameData,NameSound,NameSpec,NameTab,NameTabP},
  Parser/{NumSpec,NumC,NumPEv,NumPLw,NumPDef,NumSound}, Ownership/{Own,OwnPFrame}, Expr/{Emit,Dec,SelfSrc,CData,LeanC},
  Main/SelfC, SelfHost/{Cert,SrcLink}/*, Tests/{SelfInPath,SelfInQuiet}.
- `Testing/nano/v2self/arm/test_arm.sh`: 80 OK (not part of main_checks; it caught the stale B2_arm.bin).
- `Testing/nano/v2self/strictgaps/run.sh`: 161 probes, 0 VIOLATION, 0 MISCOMPILE. `probe_count.sh`: 349/507 before
  and after, lost 0. `names/gen_names.sh check`: current. `fuzz/slotnat_test.lean`: passes.
- No sorry/admit/native_decide/new axiom; Spec/ untouched (spec step); review_axioms: 8 theorems, axioms as pinned.
- Base keep_round1_final-green did not move (52b8f82f).
- Build time: clean root `lake build` 1588 s (green, same machine: 1636 s): no slowdown. BUT the `leanc` step of
  main_checks (Nano.Expr.LeanC + CLean) takes 1539 s, of which Nano.Expr.LeanC alone 1311 s: the table def `j20` is
  one very large Expr. With the earlier 32-def table the same step took 460 s. This is well over the 10% mark for
  that step; splitting `j20` would fix it but costs defs (512-def limit on x86, see section 2).
