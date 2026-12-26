# STRICT_GAPS (2026-12-26, branch keep_round1_strictgaps, base green 52b8f82f, merged with keep_round1_wave1 ecd10d0)

Three strict-subset holes (nano accepted, Lean 4.35.0-rc3 rejected) closed by making trusted definitions stricter.
All changes only REJECT more; an accepted program keeps its meaning and code. NOT owner-approved yet (Testing/TRUST.md).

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
- (d) literal `match` on a discriminant with no type yet (`match 31 with | 5 => a | p => p`,
  `let v := 3; match v with | 2 => a | _ => v`, `match (if a < b then 1 else 2) with | 1 => a | p => p`: Lean makes
  the discriminant a Nat at the match, and defaults every other pending numeral there). After desugaring the match is
  `let μ := E; if μ == literal then … else …`, the same tree as a hand-written let + if (which Lean accepts). `tl`
  therefore counts a let on the tail walk whose body starts `if slot == literal` (`mLike`) as an event, unless its
  value is typed at once (`typedV np`: a prim, a call, a parameter (slot below `npw`), or an operator whose left
  operand is one of these). Under (b) such a def is then rejected only if it has a let-bound numeral; μ itself is
  one when E is literal-only.
  Lost to (d), all Lean-valid: the hand-written `let v := 3; if v == 2 then a else v` (accepted when written
  `if 2 == v`), a literal `match` on a let-bound typed variable (`let c := a; match c with | 3 => …`) or on an
  operator tree whose left operand is not a parameter / prim / call, in a def that has a let-bound numeral.

Conservative on purpose: (b) rejects the whole def, not only the lets pending at the event (tracking which
metavariables are still open at each event means modelling Lean's postponement order; not attempted). Not probed:
a `let` inside the RIGHT operand of a shift.

Implementation `u70/u80/u86/u87/u90–u94` (Nano/Parser/NumC.lean); proofs Nano/Parser/NumPEv.lean (new), NumPLw,
NumPDef, NumSound (`numOk` soundness statement unchanged).

Compiler source the rule rejected, rewritten the way Lean forces (a literal let gets an explicit UInt64 operand):
`s9` (Lex2), `o13 o32 o33 o38` (Own), `e48 e65` (Expr/Emit), `w32` (Expr/Dec); for (d) `s22` (Lex2: `if v == 0` is
now `if 0 == v`). Lean accepted the old text of these (the lets were fixed before any event); they are casualties
of the conservative rules (b) and (d).

## 1b. Untyped `[]` in a let (NumSpec `nilOk`)

Hole (found by keep_round1_termcheck): `let t := (if 1 == 1 then [] else []); put [] 1`, and the same through let
bodies, `match` arms, tuple fields, a match discriminant, doubled parentheses (`let t := (([]))`). Lean gives `[]`
the type `List ?α` and rejects the def unless a later use of the variable fixes `?α` (an alias `let u := t` does
not). `DsSpec.noNilLet` only caught the token form `let t := []` / `let t := ([])`.

Rule (new conjunct of `numOkD`): `nilOk`: no let's value has `[]` as a result leaf (`rl`: through `if` branches,
let bodies, tuple fields; `match` arms and discriminants are these after desugaring), used later or not.
Smallest rule without violations; it does not track later uses. Lost, all Lean-valid (probes n): a let whose `[]`
is fixed by a later use (`let t := (if c then [] else []); put t 1`, `let (p, q) := ([], 1); put p q`,
`let t := (if c then [] else put [] 2); …`), and `let b := bnew` (`[]` and `bnew` are the same node `.prim 5`;
the AST does not keep which was written). `put [] 1`, `if c then [] else []` as a def body or an argument are
untouched. No program of the probe set, the examples or the self sources uses a lost form.

Implementation `u95` (the result-leaf walk), `u96` (every let of the body), `u97`, called from `u80`; proof
Nano/Parser/NumPNil.lean (new), NumSound.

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
- Compiler: `t10 := let o := t30 t; if j10 o == 1 then o else []` (Dsg), `j10/j1/j2/j3/j4` (NameC), table `j9`, `j5`
  (NameTab, generated). `j4` rejects by shape every name `inst` + capital letter (Lean's instance names, 846 of the
  2001). The other 1155 are looked up by a 21-bit hash `g = (h * A) >>> 43` of the 64-bit name hash `h` (`h*257 + c`):
  the sorted values are packed three to a 64-bit constant (385 constants), binary search down to 8 constants, each
  tested by `j5 r g k`. A def name that is no root name is rejected with probability 1155 / 2^21 = 0.06%; the
  multiplier `A` was searched (seed in gen_names.py) so that none of the 8282 def names in this repository
  (compiler, examples, tests, probes) is.
- Proof: NameTabP (every listed name has the shape or its hash hits, kernel; same statement as with the 64-bit table), NameSound `j4_ok`, `j10_sound`, DsSound
  `t10_sound` (statement unchanged). C's own names: `NameSpec.namesOk_short` (every def name is one character or has a digit/`_` second;
  no root name is).

Conservative: also rejects a clashing name inside `namespace N`, an unused `def min`, names like `Lean`,
`Function`, `get` that Lean would accept as a def (probes g06 g07 g08 g11 g12 g17), and every `inst` + capital name
(`instFoo`, g18; `instr` is accepted, g21).

Table size (the compiler takes at most 1 MiB of code; a compiled 64-bit constant costs 64 bytes, a compare-and-branch
about 88). Measured on C with the x86 back end (self_X), the largest self source:

| | defs | self_X code bytes |
|---|---|---|
| wave1 ecd10d0 (no name check) | 506 | 720,576 |
| first version of this branch on green (64-bit hashes, one def `j20`, 1155 entries) | 510 | 905,940 (green: 707,056; +198,884) |
| now (21-bit hashes, 3 per constant) | 522 | 787,612 (**+67,036** over wave1, all rules included) |

## Lean-valid programs now rejected, most likely to be written first

1. `let b := bnew; …` (probe n23). Rule: nil lets. `[]` and `bnew` are the same node `.prim 5 []` (ParSpec.pAtom), so
   the AST rule cannot tell the typed `bnew` from the untyped `[]`.
   To get it back: a separate node (or prim number) for `bnew` in ParSpec.pAtom / Par1, carried through Own, Gen and
   the three back ends (same code as `[]`), then `isNil` excludes it. Touches the parser spec and its proofs.
2. `let v := 3; if v == 2 then a else v` (u10, a18), `let v0 := 1; if v0 == 1 then … else …` in general: a hand-written
   let + `if slot == literal`. Rule (d): after desugaring it is the tree of `match v with | 2 => a | _ => v`, which
   Lean rejects. Workaround today: `if 2 == v`.
   To get it back: a mark on desugared matches, so only they are events. E.g. DsSpec emits the match's `if` with its
   own token (or the let with a reserved slot name) and the parser gives the `.ite` a distinct comparison code, kept
   to code generation as `==`. Touches DsSpec / Dsg, ParSpec / Par1 and their proofs; NumSpec.mLike then tests the
   mark and `typedV` is no longer needed for hand-written code.
3. `let v := 1; let c := a; match c with | 3 => v | y => y` (v07), `match v + a with …` (v03), `match a * 2 + v with …`
   (v04), a literal `match` on a fuel variable (v12) or on a tuple-let field (v13), in a def that has a let-bound
   numeral: the discriminant is typed in Lean, but `typedV` only sees a prim, a call, a parameter, or an operator on
   one. To get it back: decide "typed" from the numeral groups (the let's slot is in no group) instead of from the
   value's shape; NumSpec + NumC + proof only (the event check then needs the groups, as in 5).
4. `let t := (if c then [] else put [] 2); …` (n07, n28), `let (p, q) := ([], 1); put p q` (n09),
   `let t := (if c then [] else []); put t 1` (n03, n04, n11, n17): a `[]` leaf that Lean types from another branch
   or a later use. To get it back: for the first form, require only that not EVERY result leaf is `[]` (a second
   walk; tuples need the per-field version); for the others, track whether a later use of the slot fixes the type
   (an alias does not): a use analysis, not attempted.
5. A def with a let-bound numeral and any shift or off-tail let, where Lean had already fixed the numeral or it
   stays Nat harmlessly: rule (b), e.g. `(let f51 := 147; (let j := i; 36))`; 9 of 143 feat_fuzz programs, 6 of 150
   qfuzz programs. To get it back: require "no default event" only when some let-bound numeral group has UInt64
   evidence (the event check needs the class marks `u50` computes; NumSpec + NumC + NumSound).
6. `let x : UInt64 := 1` next to a shift or an off-tail let (w03–w05; needs the ascription branch): see feascribe.
7. Def names: `instFoo` (any `inst` + capital), a root name inside `namespace N`, names Lean has only as a
   namespace (`Lean`, `Function`), and 0.06% of other names (hash collision). To get the first three back: an exact
   table (costs code size) and namespace tracking in NameSpec.

## Counts

"before" = the compiler of keep_round1_wave1 ecd10d0 (the first version of this branch was measured against green
52b8f82f: 349/507 before and after).

| | before (wave1 B2) | after |
|---|---|---|
| probe_count.sh (507 probes, Testing/nano/probeset) | nano 365, violations 0 | nano 365, violations 0; lost 0 |
| strictgaps/run.sh (245 probes, Testing/nano/v2self/strictgaps) | VIOLATION 70 | nano 81, VIOLATION 0, MISCOMPILE 0 |
| Lean-valid strictgaps probes nano rejects that it accepted before | | 64 (47 numeral, 10 nil lets, 7 names) |
| varshift/amount_probe.py (4,038 programs, variable shift amounts) | | both accept 1588, Lean only 1803, violations 0 |
| feat_fuzz.py seed 20261226, 40 per feature (base, match, shift, asc, mix) + 40 mutants | accepts 90 + 53, violations 0 | accepts 85 + 49, violations 0 |
| compiler defs rewritten | | 9 (list above) |
| qfuzz.py programs (seed 20261203, 150) rejected that green accepted (first version, before rule (d)) | | 6, all Lean-valid |

The 64 are boundary probes written for this task (a–f, r, u, v, w: numerals; n: nil lets; g: names; r01–r14 are the repros sent by
the coordinating session, t13 included as r14). No program of the 507-probe set, the examples or the self sources
other than the 9 defs is lost. On generated programs the cost is visible: 9 of the 143 programs wave1 accepts in
the feat_fuzz run (6%) are now rejected, all Lean-valid (2 base, 3 shift, 4 mutants).

The cost is rule (b): e.g. `(let f51 := 147; (let j := i; 36))`: an unused numeral let (Nat in Lean, harmless) next
to an off-tail let. A possible refinement, not done (spec + proofs + full regeneration): require "no default event"
only when some let-bound numeral group has UInt64 evidence; a group that stays Nat is defaulted to Nat by Lean
whenever the event happens. For (d): decide `typedV` from the numeral groups (the let's slot is in no group) instead
of from the value's shape.

Other test data changed: Testing/denotes_real/CloseE2E.lean fragment "clash" used `def id` (Lean rejects that text
at root); now `def idn`. Testing/nano/v2self/arm/B2_arm.bin (B2 translated by rv2arm) regenerated, SHA256SUMS.

## Costs

- B2.bin 623,212 (wave1) → 690,248 bytes (+11%), GA_arm.bin 627,948 → 669,236, self_X 720,576 → 787,612.
  C has 404 defs (wave1: 388; new: `j1 j2 j3 j4 j5 j9 j10 t30`, `u90`–`u97`).
- Nano.Expr.LeanC elaborates in 49 s (wave1's file: 44 s, same machine, `lake env lean`), measured before the nil
  rule; the one-def 64-bit table had made it 1311 s.
- Nano/Expr/LeanC.lean 3.9 MB → 4.2 MB; Cert has 77 Defs files (was 74).
- Testing/nano/v2self/srclink/gen.lean: Data files get `maxRecDepth 1000000`, `maxHeartbeats 0` (the table def `j9`
  is a 13,000-byte text, a 39,000-character list literal in SrcLink/Data9).
- Nano/Main/SelfC and Nano/Expr/SelfSrc: the kernel `numOkP` check of C's AST no longer fits one evaluation in
  15 GB (killed at 13.5 GB); split into 7 parts of 64 defs (`nk0..nk6`, `all_split`).
- Build time: see "Checks".

## Index-dependent tests

Nano/Tests/SelfInQuiet (`S` regenerated: 264 push-free defs), SelfInPath (indices shifted, new step `X27d`/`X28t`
for the `t10` wrapper), no other change needed.

## feascribe (`let x : UInt64 := E` ⇒ `let x := E ||| 0`), checked, not fixed

Their B2 against Lean on 26 probes: the rewrite adds no violation of its own. E of another type (list, Bool) is
rejected by both. The violations seen there are the base holes of section 1 (closed here). Two remarks:
- after a merge with this branch `let x : UInt64 := 1` becomes `let x := 1 ||| 0`, still literal-only, so rule (b)
  rejects it in any def with a shift or an off-tail let although Lean accepts the ascribed form. A typed zero (an
  operand NumSpec counts as UInt64 evidence) would avoid that.
- `||| 0` is appended without parentheses: for `E = if c then a else b` it binds to the else-branch only. Same value,
  but the elaboration differs from the ascribed form (the then-branch gets no `||| 0`).

With default events in mind (asked later): feascribe's compiler alone accepts `let v := 1; let y : UInt64 := a >>> 3;
v + y` and `let v := 1; let w := a >>> 3; let y : UInt64 := v; y + w`; Lean rejects both (an ascribed shift is still
an event: its amount literal is pending, and Lean defaults `v` to Nat there). That is the base hole, not the
rewrite; rule (b) rejects both. Probes w01–w05 run them on this tree (wave1 ecd10d0 merged): rejected, as on wave1
itself, which rejects every ascribed let of these probes (w03–w05 are Lean-valid).

## Checks (final tree)

CHECKS_PLACEHOLDER
