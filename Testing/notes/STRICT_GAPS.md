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
- Compiler: `t10 := let o := t30 t; if j10 o == 1 then o else []` (Dsg), `j10/j1/j2/j3` (NameC), table `j9`,
  `j20..j51` (NameTab, generated): compares the 64-bit hash `h*257 + c` of the def name. A hash collision only rejects.
- Proof: NameTabP (every listed name's hash hits, kernel), NameSound `j10_sound`, DsSound `t10_sound` (statement
  unchanged). C's own names: `NameSpec.namesOk_short` (every def name is one character or has a digit/`_` second;
  no root name is).

Conservative: also rejects a clashing name inside `namespace N`, an unused `def min`, and names like `Lean`,
`Function`, `get` that Lean would accept as a def (probes g06 g07 g08 g11 g12 g17).

## Counts

| | before (green B2) | after |
|---|---|---|
| probe_count.sh (507 probes of keep_round1_probes; script copied, data not) | nano 349, violations 0 | nano 349, violations 0; gained 0, lost 0 |
| strictgaps/run.sh (159 new probes, Testing/nano/v2self/strictgaps) | nano 140, VIOLATION 46 | nano 59, VIOLATION 0, MISCOMPILE 0 |
| Lean-valid strictgaps probes nano rejects that it accepted before | | 35 (29 numeral, 6 names) |
| compiler defs rewritten | | 8 (list above) |

The 35 are all boundary probes written for this task; no program of the 507-probe set, the examples or the self
sources other than the 8 defs is lost.

## Costs

- B2.bin 612,584 → 918,544 bytes (+50%), GA_arm.bin 614,908 → 809,212: the name table (2001 compare-and-branch).
  C has 422 defs (was 381, +41: 33 table defs, `j1 j2 j3 j10 t30`, numeral helpers).
- Nano/Expr/LeanC.lean grows to 6.7 MB; Cert has 105 Defs files (was 74).
- Nano/Main/SelfC and Nano/Expr/SelfSrc: the kernel `numOkP` check of C's AST no longer fits one evaluation in
  15 GB (killed at 13.5 GB); split into 7 parts of 64 defs (`nk0..nk6`, `all_split`). Peak now 8.5 GB each.
- Build time: see "Checks".

## Index-dependent tests

Nano/Tests/SelfInQuiet (`S` regenerated: 288 push-free defs), SelfInPath (indices shifted, new step `X27d`/`X28t`
for the `t10` wrapper), no other change needed.

## feascribe (`let x : UInt64 := E` ⇒ `let x := E ||| 0`), checked, not fixed

Their B2 against Lean on 26 probes: the rewrite adds no violation of its own. E of another type (list, Bool) is
rejected by both. The violations seen there are the base holes of section 1 (closed here). Two remarks:
- after a merge with this branch `let x : UInt64 := 1` becomes `let x := 1 ||| 0`, still literal-only, so rule (b)
  rejects it in any def with a shift or an off-tail let although Lean accepts the ascribed form. A typed zero (an
  operand NumSpec counts as UInt64 evidence) would avoid that.
- `||| 0` is appended without parentheses: for `E = if c then a else b` it binds to the else-branch only. Same value,
  but the elaboration differs from the ascribed form (the then-branch gets no `||| 0`).

## Checks

FILL
