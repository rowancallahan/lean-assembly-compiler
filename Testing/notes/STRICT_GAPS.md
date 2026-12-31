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
- (b) new conjunct of `numOkD`: a def that has a let-bound numeral (a group with a slot) has no default event that
  can reach a waiting let. Scoped (second version, after the first one, "any shift or off-tail let", rejected two
  gate programs of wave1: varshift's `let k := 65; a <<< k` and letnl's `let y := match a with | 1 => 2 | _ => 3`).
  `evt` walks the body's tail position (`tl`) and keeps `d`, the lets in scope whose value has no type at once
  (`typedV`); a let on the walk starts to wait at the end of its value, a let off it at its own node (earlier than
  needed: the scan `sc` is one tail-recursive pass in pre-order = elaboration order; C's source may not call itself
  off the tail). Off the tail walk a `hit` is:
  - a let while a let waits (it may be a `match`; `let k := 3; let y := h (match a with | 1 => 5 | p => p); y + k`
    is rejected by Lean: as an argument a `match` is elaborated with defaulting);
  - a tuple let or a match-like let whose own value has no type at once (`let t := (let (p, q) := (1, 2); p); c + t`
    is rejected by Lean), whatever waits;
  - a shift, while a let waits, whose amount has no type at once and is not the one waiting let itself. A typed
    amount needs no default instance (`let k := 3; let w := a <<< b; w + k` is accepted by Lean); `a <<< k` with
    only `k` waiting types `k`; with a second waiting let Lean rejects (`let v := 1; let k := 65; (a <<< k) + v`).
  A tuple makes its fields wait (`let (p, q) := (1, a >>> 3)`: rejected by Lean).
- (c) `mixIte`: literal then-branch and a default event anywhere in the else-branch (was: only on its spine).
- (d) literal `match` on a discriminant with no type yet (`match 31 with | 5 => a | p => p`,
  `let v := 3; match v with | 2 => a | _ => v`, `match (if a < b then 1 else 2) with | 1 => a | p => p`: Lean makes
  the discriminant a Nat at the match, and defaults every other pending numeral there). After desugaring the match is
  `let μ := E; if μ == literal then … else …`, the same tree as a hand-written let + if (which Lean accepts). `tl`
  therefore counts a let on the tail walk whose body starts `if slot == literal` (`mLike`) as an event, unless its
  value is typed at once (`typedV np`: a prim, a call, a parameter (slot below `npw`), or an operator whose left
  operand is one of these). Under (b) such a def is then rejected only if it has a let-bound numeral; μ itself is
  one when E is literal-only.
  wave1 26ce131 added or-patterns and two scrutinees (FE_MATCH): `mLike` also recognises their tests
  (`(if μ == 3 then μ else 7) == μ`; since the match fix, wave1 c20cb51, the nested
  `(if μ == 3 then (if μ' == 7 then 1 else 0) else 0) == 1`, `pat2`), in ANY arm of the `if` chain, and looks
  past one let (the second scrutinee). Lean: `let v := 3; match a, v with | 1, _ => a | _, 2 => b | _, _ => v` is
  rejected (a literal pattern for `v` in a later arm), `… | 1, _ => a | _, _ => v` accepted. wave1's compiler
  accepted `match 3 with | 1 | 2 => a | p => p` and four more of these (probes wk01, wk03, wk07, wk08, wl03, wl04).
  Lost to (d), all Lean-valid: the hand-written `let v := 3; if v == 2 then a else v` (accepted when written
  `if 2 == v`), a literal `match` on a let-bound typed variable (`let c := a; match c with | 3 => …`) or on an
  operator tree whose left operand is not a parameter / prim / call, in a def that has a let-bound numeral.

Still conservative: `typedV` is a shape test (a let of a typed local, `let c := a`, counts as waiting; so does any
let whose value is an operator on a local), every tuple counts as waiting fields, a waiting let never stops
waiting, and any off-tail let is a hit while a let waits although Lean accepts most hand-written ones and matches
in let values or operands. 130 probes (x, y, z, q) were run against Lean for this version.

Implementation `u70/u80/u86/u87/u90–u94`, `u98–u104` (Nano/Parser/NumC.lean); proofs Nano/Parser/NumPEv.lean (new), NumPLw,
NumPDef, NumSound (`numOk` soundness statement unchanged).

Compiler source the rule rejected, rewritten the way Lean forces (a literal let gets an explicit UInt64 operand):
`s9` (Lex2), `o13 o32 o33 o38` (Own), `e48 e65` (Expr/Emit), `w32` (Expr/Dec); for (d) `s22` (Lex2: `if v == 0` is
now `if 0 == v`). Lean accepted the old text of these (the lets were fixed before any event); they were casualties
of the first version of (b) and of (d), and were not changed back.

## 1a. A postponed `match` / `let` block compared with a literal inside a match arm (NumSpec `lateOk`, arm rule)

Hole (found by FE-FUN, reported 2026-12-26): `match a with | 0 => 1 | n => let v := (match n with | 1 => a | _ => n);
if v < 5 then 7 else a`. In a let value or in parentheses Lean postpones the inner `match` (or `let (c, d) := …`
block); `v` has no type yet. Directly under `def … :=`, in an `if` branch or in a fuel clause the later `v < 5`
unifies `v` with the numeral and the block is elaborated at UInt64 afterwards: accepted. Inside an arm of a `match`
that has a literal pattern, and in the value or body of a tuple `let` (a `match` too), the comparison is elaborated
with defaulting: the literal becomes a Nat, `v : Nat`, and the def is rejected. 65 programs were run against Lean
(probes pm01–pm65: 29 rejected by Lean, 36 accepted); rejected: `<`, `==`, `!=`, `5 < v`, `v + 1 < 5`, through an
alias `let u := v`, in an operand, a call argument, a let value, an `if` branch inside the arm, with `&&`, or-patterns
and two scrutinees; accepted: the same lines outside an arm, `v < b`, `v < u` (both waiting), `a >>> v`.

Rule: `NumSpec.lateOk` already tracks the slots that wait (`lv`: bound to a let block or to an operand tree whose
leaves all wait or are literal) and the literal-only slots (`le`). New: `lateC`, an `if x cmp y` where every leaf of
`x` and `y` waits or is literal-only, some leaf waits and some is literal-only, is rejected when it stands in an arm.
`armStep` finds the arms from the tree in the same pre-order pass: after desugaring a `match` is
`let μ := E; if μ == 3 then A else if μ == 4 then B else C`, so the body of a one-word let is read as a chain of
tests (operands built from `if`, literals and variables only; from the second test on, of the let's slot only) whose
then-branches are arms; what follows the last test (the default arm) is an arm; every one-word let value is an arm
(it may be a discriminant); a tuple let's value and body are arms. Nothing outside these is an arm.

Wider than Lean, all Lean-valid and now rejected: (i) the same comparison in the then-branch of a hand-written
`let u := …; if u == 5 then … else …` and in any let value (`let y := (let v := (match …); if v < 5 then 7 else a); y + b`,
pm34); (ii) `if v < b then (if v < 5 …)` in an arm: `v` was typed by `v < b` first, the rule does not see that (pm24);
(iii) an inner match whose arms are all literals, `let v := (match n with | 1 => 2 | _ => 3); if v < 5 …` (pm26);
(iv) `match v with | 5 => …` on the postponed value inside an arm (pm28: the tree of `let u := v; if u == 5`, which
Lean rejects, pm46); (v) the comparison after a tuple let in a fuel clause (pm61). 5 of the 36 Lean-valid probes are
newly lost (7 more were already rejected by rules (b), (d)); none of the 525-probe set, the 393 feat_fuzz programs of
2026-12-26, the examples or the self sources.

Code `u105`–`u114` (NumC.lean; `u73` carries the state), proofs in NumPDef.lean (`u107_ok`: `u107` computes `armStep`
exactly or reports an error; `u108_ok`; `u73_ok`, `u79_ok` restated for `lateStepM`). `numOk` soundness statement
unchanged. Cost: B2 760,436 → 769,532 bytes (+1.2%), C 462 → 472 defs, self_X 845,916 → 855,012.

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

`let b := bnew` given back (2026-12-27, `nilN` / `bufAt`): a let whose value is the node `.prim 5 []` itself is
allowed when its slot is the buffer operand of a buffer prim (`bsize`, `bget`, `bset`, `bpush`) somewhere in the
body. ParSpec's types keep lists and buffers apart (`tyMatch`), so the value was written `bnew`, which Lean types at
once. Probes bn01–bn20 against Lean. Still lost: `let b := bnew` that is only returned or passed to a def (bn17), in a
tuple (bn15), under an `if` (bn11).

Implementation `u95` (the result-leaf walk), `u96` (every let of the body), `u97`, `u115`–`u117` (`bufAt`, `nilN`),
called from `u80`; proof Nano/Parser/NumPNil.lean (new), NumSound.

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
| now (21-bit hashes, 3 per constant) | 526 | 792,024 (**+71,448** over wave1, all rules included) |

## 1c. A desugared `match` puts the literal left (`if 3 == μ`), so a hand-written `if v == 3` is no event

Rule (d) of section 1 counted every let whose body starts `if slot == literal` as a desugared literal `match`
(`mLike`), because the desugaring wrote exactly that. Lean defaults the discriminant of such a `match` at once, but
not the operand of a hand-written `==`, so `let v := 3; if v == 2 then a else v` (Lean-valid, the most likely loss
of this branch) was rejected. Now `DsSpec` writes the tests of a `match` with the literal LEFT: `if 3 == μ`, the
or-pattern value `if 3 == μ then μ else …`, the two-scrutinee test `if 3 == μ then (if 7 == μ' then 1 else 0) else 0`;
`NumSpec.pat` / `pat2` look for that order. A hand-written `v == 3` is no longer taken for a `match`; a hand-written
`3 == v` now is.

Changed: DsSpec.lean (`orCode`, `armCode`, `armCode2`: operand order only), Dsg.lean (`t60`, `t64`, `t7`), DsTok.lean
(5 fragment proofs; DsSound needed no change), NumSpec.lean (`pat`, `pat2`), NumC.lean (`u103`), NumPEv.lean
(`u103_ok`), terms_lemmas.lean (`lit_T` gives `k = s`, `T_or1` / `T_or2` give `y = x`).
Code size: B2 780,288 bytes before and after; 212 programs with a `match` (probes, probe set, examples) compile to
the same size with both compilers. Term check: same counts (below).

Probes hw01–hw28 against Lean (22 accepted, with Lean's output). Given back: u10, a18, cm02, ts15 and the hw forms
`let v := 3; if v == 2 …`, also next to `&&`, `||`, `!=`, an alias, a tuple let, inside a match arm.
Lost (Lean-valid, accepted before): a hand-written literal-left test of a numeral let that is used as a UInt64
later: `let v := 3; if 2 == v then a else v` (u11, hw07, hw28), the same inside an or-pattern-like or two-test
value (hw04, hw20), and `let v := 3; if 2 < v && v != 4 then a else v` (cm06: `&&` desugars to
`(if 2 < v then … ) == 1`, which `pat` takes for a two-scrutinee test whatever the inner comparison is; before the
change the mirror form `v < 2 && …` was the lost one). On the 525-program probe set nothing changes.

## 3. Type ascription on a let (AscSpec; replaces keep_round1_feascribe)

`let x : UInt64 := E; B` is read as `let x := @ (E); B`, and `def @ (a : UInt64) : UInt64 := a` is put before the
first def of a text that has such a let (`@`: no text can write it). Token stage `AscSpec.dsA` (new trusted file, 50
lines), the step of `DsSpec.ds` after `dsN` and before the def-name check; code `t132`–`t137` (Dsg.lean), proof
Nano/Lexer/AscSound.lean (`t137_sound`), `asc_tok` / `dsA_tokWF` in DsTok.lean. No parser and no NumSpec change: for
NumSpec `E` is a call argument, which Lean also elaborates against `UInt64`. A text without `let x : UInt64 :=` is
unchanged (C's own source: `SrcFacts.noAsc`).

Why not "a typed E passes through, a literal E gets a typed numeral" (the first plan): tested before building, on 284
ascribed variants of accepted probes. Lean accepts 280; one of the 4 it rejects has a typed-looking value:
`let v := 3; let w := a <<< 2; let z : UInt64 := (if v == 3 then v else 2); w` (the plain form is accepted by Lean and
nano; probe as01). The ascription is elaborated at once, the unascribed let waits. So only values typed at once
(prim, call, parameter, operator on one) could pass through, and every other E needs a mark in the AST.
What a type mark with no run-time cost would take:
* (P) parser rule + marked IR: a new `Nd` constructor (66 files, among them Spec/Code.lean and Spec/ArrCode.lean:
  not allowed here) or a parser clause `let x : UInt64 :=` with a typed-numeral context (`Cx`), which changes
  ParSpec and about 22,700 lines of ParInv* / ParRun* proofs. 4+ days.
* (T) token stage that deletes `: UInt64` and hands NumSpec the ordinals of the ascribed lets, with a patched copy
  of the IR for the number check only. About 3 days; NumSpec and its proofs get a second input.
Chosen (C): the def above. Cost: +21 instructions per executed ascribed let (measured: the 100,000-iteration loop of
probe as02 run twice, 13,800,236 against 9,600,236 instructions) and +100 bytes once per program. Not chosen:
`E ||| bsize bnew` (16 MiB reserved per execution), `E ||| 0` (literal-only E stays literal-only, and binds to an
else-branch only).

Probes (strictgaps/probes, against Lean): as01–as32 by hand, av_* the 284 variants. nano accepts 277 of the 284
(Lean 280) and 20 of as01–as32 (Lean 26); 0 violations, 0 miscompiles. Lean-valid and rejected:
* an ascription to another type: `: List UInt8` (as03), `: UInt64 × UInt64` (as04, as24) (`: Nat`, as05, is accepted since part 3d of `NAT_STEP3.md`),
  `: UInt8` (as29): the tokens stay and the parser rejects them;
* what NumSpec rejects in a call argument as well: a shift with a literal operand next to a waiting numeral
  (as18, as19, av_nn03_1, av_nn03_2, av_nn14_1);
* `let z : UInt64 := 18446744073709551616` (as23): nano has no numeral ≥ 2^64.
w03–w05 (ascribed lets rejected before) are accepted now.

Term check (Testing/nano/expr): nano's table has an entry `@`. terms_main.lean checks that entry against
`TermCheck.idU` (terms_lemmas.lean) and the rule `idU_eq` unfolds its calls; the old rule `UInt64.or_zero` is gone.
Proof tool (keep_round1_trialexport, not merged here; read, not run): it uses `DsSpec.ds` as a whole, by kernel
evaluation, so texts without an ascribed let are untouched. For a text with one, nano's table has the extra entry
`@` and calls of it; ProofGen walks Lean's term and nano's table together and has no rule for that entry yet, so
checked mode fails visibly on such a text until it gets one (unfold `@`, as the term check does).

## Lean-valid programs now rejected, most likely to be written first

1. (given back 2026-12-27 for a `b` used as a buffer, section 1b; what follows is the general fix)
   `let b := bnew; …` (probe n23). Rule: nil lets. `[]` and `bnew` are the same node `.prim 5 []` (ParSpec.pAtom), so
   the AST rule cannot tell the typed `bnew` from the untyped `[]`.
   To get it back: a separate node (or prim number) for `bnew` in ParSpec.pAtom / Par1, carried through Own, Gen and
   the three back ends (same code as `[]`), then `isNil` excludes it. Touches the parser spec and its proofs.
2. (given back 2026-12-27, section 1c: the desugaring now puts the literal left, and `if 2 == v` is the form that
   is lost instead; what follows is the state before and the general fix)
   `let v := 3; if v == 2 then a else v` (u10, a18), `let v0 := 1; if v0 == 1 then … else …` in general: a hand-written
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
5. In a def with a let-bound numeral: a let in an operand, argument or let value while a let waits
   (`let k := 3; (let t := b; t) + k`, `let k := 3; let y := (match a with | 1 => 5 | p => p); y + k`); a literal
   shift amount after a let of a typed local (`let c := a; let w := c >>> 3; …`); two numeral lets and a shift by
   one of them after the other was typed (`let k := 3; let w := a <<< k; let j := 4; (w >>> j) + j + k`): rule (b),
   probes x, y, z, q. None in the 143 feat_fuzz programs wave1 accepts (the first version lost 9).
   To get more back: decide "waits" from the numeral groups instead of `typedV`, and stop a let's waiting at its
   first typed use (NumSpec + NumC + proof).
   Also here (wave1 forms, probes wk, wl, wr): a `match` in a let value or operand while a numeral let waits
   (`let v := 3; let w := (match a with | 1 | 2 => 7 | _ => 8); w + v`), a two-scrutinee match on a literal
   (`match a, 3 with | 1, 2 => a | p, q => p`) or with a second scrutinee that is a let of a local.
6. `let x : UInt64 := 1` next to a shift or an off-tail let (w03–w05; needs the ascription branch): see feascribe.
7. Def names: `instFoo` (any `inst` + capital), a root name inside `namespace N`, names Lean has only as a
   namespace (`Lean`, `Function`), and 0.06% of other names (hash collision). To get the first three back: an exact
   table (costs code size) and namespace tracking in NameSpec.
8. A def that nobody calls and that would be refused if it were called with lists, such as `f b := bpush (g b b) 1` with `g b c := c`. By design: the
   ownership rules hold for every def of the text, and without a caller nothing says that the arguments are numbers (`Testing/nano/memory/free/README.md`).

**Since programs free their lists (2026-12-30), ownership:** a def that nobody calls, in which nothing but a second, unused name shows that a parameter is a list, and that
changes it: `def f (x : List UInt8) (j : UInt64) (u : Buf) : Buf := bpush (let z := u; u) j`.  Lean accepts it; nano takes `u` for a number and refuses (OwnSpec `wOk`).  Before,
nano accepted it as long as nothing called `f`; with a call it was refused before, too.

## Counts

"before" = the compiler of keep_round1_wave1 c20cb51 (fepipe, fefuel, fematch, compare, lexkw, termcheck, numsplit,
matchfix merged; earlier versions of this branch were measured against wave1 26ce131, ecd10d0 and green 52b8f82f).

| | before (wave1 B2) | after |
|---|---|---|
| probe_count.sh (525 probes, Testing/nano/probeset) | nano 408, violations 0 | nano 408, violations 0; lost 0 |
| strictgaps/run.sh (526 probes, Testing/nano/v2self/strictgaps) | nano 425, VIOLATION 110 | nano 206, VIOLATION 0, MISCOMPILE 0 |
| Lean-valid strictgaps probes nano rejects that wave1 accepts | | 109 (boundary probes written to find the edge; 10 nil lets, 9 names, the rest numerals) |
| varshift/amount_probe.py (4,038 programs, variable shift amounts) | | both accept 1813, Lean only 1578, violations 0 |
| feat_fuzz.py seed 20261226, 40 per feature (13 features) + mutants, 1028 programs | | accepts 262 + 122, violations 0, none pre-existing |
| match_probe.py seed 20261203 (246 texts) | 81 accepted, 16 narrow, 0 FAIL | the same |
| lit_probe.py (678 texts) | 284 accepted, 394 narrow | 282 accepted, 396 narrow, 0 FAIL |
| cmp_probe.py (76), letnl_probe.py (50) | | 0 FAIL / 0 bad |
| kw_probe.py (585) | 0 FAIL | 0 FAIL, 2 narrow (`def true`, `def false`: below) |
| compiler defs rewritten | | 9 (list above) |

Rule (b) counts an event only if some let-bound numeral group has UInt64 evidence (`g.d == 1` or a slot marked
UInt64): a numeral let that stays a Nat (a literal `match` scrutinee whose arms are literals / `_`, a let only
compared with literals) is the same before and after a default event. This gave back fuel19, nn16, pipe32 and
`match 7 with | 0 | 7 => b | _ => c` (match_probe), 9 probes in all (nn series: 25 more forms vs Lean, 0 violations).
A Lean-valid feat_fuzz program still lost (probes f_*): pipe2: `let v3 := (c + c) * (h2 b b); … v3 <<< 6` (`typedV` only sees a parameter, prim or call as the DIRECT left
operand, here the left operand is a literal: `4294967295 + a`; deciding "typed" from the numeral groups would give
it back). Items 3 and 5 above.

wave1 26ce131 miscompiled a two-scrutinee match on a literal scrutinee with arithmetic (probes mm1, mm4, mm5:
`match 5 - 7, b with | 0, 0 => 111 | _, _ => 222` gave 222, Lean 111); found here, fixed on keep_round1_matchfix
(nested tests, merged in c20cb51). With that fix `match 7 , b with | 7 , 0 => c | _ , _ => a` (match_probe "two:
first scrutinee a literal", probes mm3, nn09, wl06, wl08) is accepted by rule (b) as it stands; mm1, mm4, mm5 and
`match 7 with | 0 => 111 | x => x`, `let c := 7; match c with | 0 => 111 | _ => c` (co1–co4) stay rejected.

Conditions (compare, probes cm01–cm18), `_` binders and keywords (lexkw, hk01–hk12), the nested two-scrutinee test
(ts01–ts20): 0 violations; Lean-valid and rejected: cm02 `let k := 3; if k != 2 then a else k` (item 2: `!=` is
`==` with the branches swapped), cm03, cm14, cm16, hk03, ts04, ts05, ts15, ts20 (items 2 and 5).

Def names, aliases: the table has Lean's `export` aliases too (`true`, `false`, `max`, `not`, `or`, …). At root
`def max (a b : UInt64) …` with a call is rejected by Lean (ambiguous), and so is `def true : UInt64 := 3` with
`let k := true; k`; wave1 accepts both (probes al2, al3). `def true (a : UInt64) …` with calls only is Lean-valid
and rejected here (al1, al4). kw_probe.py lists `true`, `false` as names that must stay names and runs Lean inside
`namespace P`, where no alias shows; its two `def` cases are now marked narrow there (`ALIAS`).

p01, p02 are the two gate programs the first version of (b) rejected (letnl's match in a let value, varshift's
shift.lean). These are boundary probes written for this task (a–f, r, u, v, w, x, y, z, q: numerals; n: nil lets; g: names;
r01–r14 are the repros sent by the coordinating session, t13 included as r14). No program of the 507-probe set, the
examples, the feat_fuzz run or the self sources other than the 9 defs is lost.

The first version of rule (b) (any shift or off-tail let in a def with a let-bound numeral) lost 9 of 143
feat_fuzz programs (6%) and 6 of 150 qfuzz programs; the scoped version loses none of them. For (d): `typedV` could be decided from
the numeral groups (the let's slot is in no group) instead of from the value's shape.

Other test data changed: Testing/denotes_real/CloseE2E.lean fragment "clash" used `def id` (Lean rejects that text
at root); now `def idn`. Testing/nano/v2self/arm/B2_arm.bin (B2 translated by rv2arm) regenerated, SHA256SUMS.

## Costs

- B2.bin 782,248 (wave1 c20cb51) → 857,372 bytes (+9.6%), GA_arm.bin 749,836 → 798,484 (+6.5%), self_X 879,612 →
  954,736 (+75,124, +8.5%; 555 → 578 defs).
  C has 460 defs (wave1: 437; new: `j1 j2 j3 j4 j5 j9 j10 t92`, `u90`–`u104`; wave1's `t10` is now `t92` and
  `t10` = `t92` + the name check).
- Nano.Expr.LeanC elaborates in 50 s (`lake env lean`; before the wave1 merge: 49 s against 44 s for wave1's
  file); the one-def 64-bit table had made it 1311 s.
- Nano/Expr/LeanC.lean 3.9 MB → 4.2 MB; Cert has 92 Defs files (wave1: 88).
- Testing/nano/v2self/srclink/gen.lean: Data files get `maxRecDepth 1000000`, `maxHeartbeats 0` (the table def `j9`
  is a 13,000-byte text, a 39,000-character list literal in SrcLink/Data9).
- The kernel `numOkP` check of C's AST no longer fits one evaluation in 15 GB; the split into parts of 64 defs made
  here is now wave1's generated Cert/Num*.lean (keep_round1_numsplit), used as is. `SrcFacts.names` (C's def names
  pass NameSpec) is added to wave1's Nano/Expr/SrcFacts.lean.
- gen_cert.py: `maxHeartbeats 4000000` for `Cert.all_ok` (one anonymous constructor over all defs; the default
  limit is passed between 437 and 449 defs).
- Build time: see "Checks".

## Index-dependent tests

Nano/Tests/SelfInQuiet (`S` regenerated), SelfInPath (indices shifted; wave1's `X28T` is now about `t92`; new step
`X27j`/`g28n`/`X28N` for the `t10` wrapper), no other change needed.

## feascribe (`let x : UInt64 := E` ⇒ `let x := E ||| 0`), checked, not fixed (retired: section 3)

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

## Words where a declaration must stand (found by ATTACKS, 2026-12-30): wrong accept up to 3ead5591, repaired after it

Smallest program that nano compiled and Lean refuses:

    section
    foo
    end
    def m (x : List UInt8) : List UInt8 := if true then x else x

* **Cause.** Nothing marks the end of an enum in the words, so names behind it become its constructors. (a) nano writes `inductive Bool ..` in front of a program that uses `Bool`, `true`, `false` or `Option`; names behind an opening `section`
  or `namespace` line then belonged to it. The check of the first word (`DsSpec.first`) saw only the scope line. (b) The word `Bool` behind an enum (`| red | blue Bool`, `deriving BEq Bool`) was not yet a name when the rule looked.
* **Harm.** Junk words were ignored. No wrong value was found: the accepted programs compute what they compute without the junk. The specification accepted them too, so no theorem was contradicted.
* **Repair.** Two rules say what must stand there: a declaration behind the opening scope lines, before any stage (`StrSpec.start`), and only a declaration or the end behind an enum (`DotSpec.go`).
* **Test.** `Testing/nano/texts/stray.py`, and `lexgen.py stray` on `keep_round1_attacks`.

## Checks (final tree)

Tree 3758a5e (wave1 c20cb51 merged; af27f20 adds probes and this note only).
`ROOT=1 ROOT_JOBS=1 PROBES=full FEAT=1 Testing/scripts/main_checks.sh`: exit 0.

| step | result |
|---|---|
| generated, spec, nocap | PASS (Spec/ matches FROZEN.sha256) |
| joint | PASS 514 s (12 finals, standard 3 axioms) |
| bridge | PASS 307 s |
| close_e2e, prelude | PASS (16/16; 2892 constants) |
| leanchecker | PASS 1188 s |
| rv, rv_leanchecker | PASS 659 s (77 axioms as pinned), 614 s |
| root | PASS 412 s (8 theorems, axioms as pinned; under the ~450 s mark) |
| selfhost | PASS 129 s (RISC-V, ARM fixpoints) |
| fuzz_lean | PASS 611 s (match_probe, lit_probe, cmp_probe, kw_probe 0 FAIL; kw_probe 2 narrow) |
| fuzz_qemu, fuzz_j, varshift, mathlib, cleanstop | PASS |
| fuzz_feat | PASS (1028 programs, rv + arm, 0 violations, 0 mismatches) |
| leanc, terms | PASS (terms: 0 different, 0 programs Lean rejects) |
| probes | PASS (408/525, 0 violations, 0 miscompiles) |
| prelude_reexport, arm, x86, kernels, nk_lean | SKIP (tools / ARM=1 / X86=1 not available here) |

Also: Testing/nano/v2self/native_x86/test_jx86.sh all PASS (x86 self-host source compiles and its fixpoint holds
under nanorun); strictgaps/run.sh 526 probes, 0 violations. A from-scratch `lake build` of the root after
regeneration takes 26–29 min here (all of Cert and SrcLink rebuild).

Not run here: X86=1 and ARM=1. Files of this branch in the ARM / x86 closure: Nano/Parser/NumSpec, NumC, NumPEv,
NumPNil, NumPDef, NumPClass, NumSound; Nano/Lexer/NameData, NameTab, NameTabP, NameSpec, NameC, NameSound, Dsg,
DsSpec, DsTok, HoleSound; Nano/Expr/SrcFacts; the generated Cert, SrcLink, CData, LeanC.

wave1 moved to dcf2e6f (codelimit d1, a code generator change) after this gate; merged as b05e127 (B2 760,436
bytes, self_X 845,916, C 462 defs), no full gate here (CONSOL-A gates the merged tree).

Arm rule commit (section 1a), on b05e127, no full gate here: RISC-V fixpoint (B2 769,532), GA_arm fixpoint,
test_arm 80 OK, test_jx86 all PASS, numOk true for the S, A, X, E, D sources, root `lake build` exit 0,
generated.py --check OK, strictgaps/run.sh 591 probes (nano 230, Lean 428, 0 violations, 0 miscompiles),
probe_count 408/525 lost 0, amount_probe 0 violations, feat_fuzz 1028 programs 262 + 122 accepted (unchanged) 0
violations, match_probe 81 / 16 narrow / 0 FAIL, lit_probe 282 / 0 FAIL, cmp_probe 0 FAIL, kw_probe 0 FAIL 2 narrow,
letnl_probe 0 bad.

bnew commit 9dd3998 (section 1b, `let b := bnew`; NameC linter option), on c089c6e, no full gate here: RISC-V fixpoint
(B2 771,564 bytes, C 475 defs), GA_arm fixpoint (813,648), test_arm 80 OK, test_jx86 all PASS (self_X 857,044), numOk
true for S, A, X, E, D, root `lake build` exit 0, generated.py --check OK, strictgaps/run.sh 611 probes (nano 244,
Lean 446, 0 violations, 0 miscompiles), match_probe / lit_probe / cmp_probe / kw_probe 0 FAIL, letnl_probe 0 bad,
probe_count 408/525 lost 0, amount_probe 0 violations, feat_fuzz 1028 programs 0 violations.

Ascription commit (section 3), branch keep_round1_ascribe on 9dd3998, no full gate here: RISC-V fixpoint (B2 780,288
bytes, C 481 defs), GA_arm fixpoint (821,072), test_arm 80 OK, test_jx86 all PASS (self_X 865,768), numOk true for S,
A, X, E, D, root `lake build` exit 0 (832 jobs), generated.py --check OK (296), strictgaps/run.sh 927 probes (nano 542,
Lean 752, 0 violations, 0 miscompiles), match_probe / lit_probe / cmp_probe / kw_probe 0 FAIL, letnl_probe 0 bad,
probe_count 409/525 lost 0, amount_probe 0 violations, feat_fuzz 1029 programs (275 + 120 accepted) 0 violations,
terms fast: 1425 programs, 4969 defs, 0 different (22 programs with the entry `@`, each checked equal to
`TermCheck.idU`), self-test 470 changed programs 0 not reported, 444 pairs 0 wrong.
Files in the ARM / x86 closure added by these two commits: Nano/Lexer/AscSpec, AscSound, NameC (linter option only).

Match-order commit (section 1c), on the ascription commit, no full gate here: RISC-V fixpoint (B2 780,288 bytes, the
same size; C 481 defs), GA_arm fixpoint (821,072), test_arm 80 OK, test_jx86 all PASS (self_X 865,768), numOk true for
S, A, X, E, D, root `lake build` exit 0 (832 jobs), generated.py --check OK (296), strictgaps/run.sh 955 probes (nano
566, Lean 778, 0 violations, 0 miscompiles), match_probe / lit_probe / cmp_probe / kw_probe 0 FAIL, letnl_probe 0 bad,
probe_count 409/525 lost 0, amount_probe 0 violations, feat_fuzz 1029 programs 0 violations, terms fast: 1425
programs, 4969 defs, 4482 the same term, 487 equal by proof, 0 different (the counts of the commit before), self-test
0 not reported, 0 wrong pairs.

Merge of wave1 b7e519d (FE-FUN) into keep_round1_ascribe, 1e766ad, no full gate here: the ascription defs are
`t132`–`t137` now (t93–t111 stay free for feunary); `ds_id` takes `noFun` and `noAsc`; gen_cert.py gives Specs.lean
`maxRecDepth 100000` (`rfl` on `(specs inp)[i]?` fails at a def index near 500 with the default depth; C has 501 defs);
bridge/lakefile.toml lists Nano.Lexer.AscSpec. RISC-V fixpoint (B2 804,504 bytes; wave1 alone 795,780), GA_arm
fixpoint (842,672), test_arm 80 OK, test_jx86 all PASS (self_X 889,984), root `lake build` exit 0 (841 jobs; one run
with all cores lost Cert.Defs75 to the memory limit, alone it builds in 77 s), `lake build BridgeReal` exit 0 (792
jobs), generated.py --check OK (303), strictgaps/run.sh 955 probes (nano 566, Lean 778, 0 violations, 0 miscompiles),
match_probe / lit_probe / cmp_probe / kw_probe / fun_probe 0 FAIL, letnl_probe 0 bad, probe_count 411/525 lost 0,
amount_probe 0 violations, feat_fuzz 1110 programs 0 violations, terms fast: 1710 programs, 6341 defs, 0 different,
self-test 0 not reported, 0 wrong pairs. Not checked on the merge: numOk of the A, X, E, D sources by my scratch
checker (the interpreted spec did not finish on C's 76,081 tokens in 27 min after the merge; C's own numOk is
`SrcFacts.num` in the root build).

## Lean's resource limits (keep_round1_nosimp, 2026-12-27): known, not fixed
nano accepts these programs, Lean stops with "maximum recursion depth has been reached". It is not a difference in meaning: Lean gives no other value, it gives up. nano has no such limits.
1. **Inlined defs that call each other twice**, 13 deep (12 are accepted; without `@[inline]` 30 are accepted):
   `@[inline] def g0 (a : UInt64) : UInt64 := a * 3 + 1`, then for i = 1 … 12 `@[inline] def gi (a : UInt64) : UInt64 := g(i-1) (g(i-1) a + 1)`, and `m` calls `g12`.
   Lean's compiler inlines 2^12 copies. A chain where each def calls the one before only once is accepted at 400 defs.
2. **An else-if chain with 200 branches**, no attribute needed (60 are accepted):
   `def g (a : UInt64) : UInt64 := if a == 0 then 1 else if a == 1 then 2 else … else a`.
