# Nano/Parser — map

* **code**: `Par1.lean` (the parser `y16`, part of C's source), `NumC.lean` (numeral typing `u10`).
* **spec** — layer 1, the grammar: `ParSpec.lean` (`refParse`, `serialize`; a statement word of the headline via `pOf`),
  `NumSpec.lean` (`numOkP`, also a conjunct of `pOf`); their lemmas `ParSpecLen`, `ParSpecTail` are proof. Operator codes,
  tags and precedences of `Nano/Base/OpTab.lean` are duplicated in, and checked against, the literal table `ParSpec.opInfo`
  (`MainTyP.opInfo_rng`, `MainTyP.opInfo_tab`; `ParSpec.lean` does not import `OpTab`).
* **proof** — `ParInduct.lean`: one induction principle (`p_induct`, `p_fuel`) for the grammar's 8 mutual functions. A new
  grammar clause adds one field here; see `Testing/notes/INDUCT.md`.
* **proof** — layer 2, Par1's task machine on abstract data: `ParRun*.lean` (35 files; `ParRunWF*` well-formedness, `ParRunExprMain`).
* **proof** — layer 3, the real machine's memory ↔ layer 2: `ParInv*.lean` (48 files; the statement `ParserSound` is in
  `ParInv.lean`, the theorem `ParInv.parserSound` in `ParInvRun.lean`).
* **proof** — the numeral check: `NumP*.lean` (7 files: `NumPBase`, `Lw`, `Main`, `Col`, `Walk`, `Class`, `Def`) and
  `NumSound.lean` (`u10_sound`: `C.u10` accepts only if `NumSpec.numOkP` holds, and then returns its input).
* **proof** — facts other stages take: `ParSerLen`, `NdSerLen`, `MainTyP`, `DBPar`, `ParTreeOK`, `ParRep`, `SelfOKP`.
* Entry point for the rest of the proof: `ParInv.parserSound` (`ParInvRun.lean`; used by `Nano/Main/Compile.lean` `parStage`).

| kind | files | lines |
|---|--:|--:|
| code | 2 | 2,252 |
| spec | 2 | 851 |
| proof | 100 | 29,580 |
| total | 104 | 32,683 |

Counted on 2026-12-10 with `ls Nano/Parser/*.lean | wc -l` and `cat Nano/Parser/*.lean | wc -l` (code = `Par1`, `NumC`;
spec = `ParSpec`, `NumSpec`; proof = the rest).

Labels in file headers name the work package that wrote the file, not a layer. From the handoff sections of
`Testing/notes/archive/NANO_V2_PARINV_DESIGN.md`: **box B** = layer 2 (`ParRun*`); **box G** = the layer-3 handlers for
arguments, calls, prims and types, plus the loop-arm handlers (`ParInvArm`); **parser lead** = the layer-3 top glue
(`ParInvTop`, `ParInvInit`, `ParInvRun`) and the def-level and self-call handlers. **box C** is not defined in that note; the headers
use it for the layer-3 core (`ParInvRep`, `ParInvState`, `ParInvStep`). **box D** is not defined there either.

# The parser stage (Par1), layers 1–2 and side facts

(`ParInv*` — layer 3, machine ↔ layer 2 — is documented in its own section below.)

Par1 (`Nano/Parser/Par1.lean`, the parser) turns Lex2's token words into the serialized AST that Gen reads. The proof is three
layers: **L1** `ParSpec` (reference grammar, independent of the C code), **L2** `ParRun` (Par1's task machine with
abstract data: a frame stack and a state `St`), **L3** `ParInv*` (the real machine's memory ↔ L2). This folder holds L1,
L2 and the facts that other stages take from the parser.

Where it sits: fed by Lex2's tokens (`tokens ts = some toks`, well-formedness of the token words). The result
`Accepts ⇒ refParse ts = some p ∧ output = serialize p` is consumed by `Nano/Main` (`Sem`, `Compile`, `DBStageE`),
`Nano/SelfHost/Bridge` (`MainOk`, `MainShift4`) and `Nano/Ownership/OwnWF.lean`. `ParSerLen`, `MainTyP`, `DBPar` give those stages the
bounds / typing / operand-count facts about `p`.

## Files
* `Par1.lean` — the parser `y16` (code, part of C's source). `NumC.lean` — the numeral typing stage `u10` (code).
* `ParSpec.lean` — reference grammar `refParse`, `serialize`, resolved program `List DefA`.
* `NumSpec.lean` — the numeral typing check `numOkP` (trusted). `NumSound.lean`, `NumP*.lean` — `u10` is sound for it. `NumPEv.lean`: the default-event conjunct (`evt`, code `u90`–`u94`, `u98`–`u104`). `NumPNil.lean`: the nil-let conjunct (`nilOk`, code `u95`–`u97`, `u115`–`u117`). `NumPDef.lean`: the late-slot check `lateOk` (code `u73`–`u89`) with its arm rule (`armStep`, `lateC`; code `u105`–`u114`).
* `ParInduct.lean` — the induction principle over the grammar's 8 mutual functions (`p_induct`, `p_fuel`, `p_fuel_le`).
* `ParSpecLen.lean`, `ParSpecTail.lean` — small spec-side facts (`len'` has type Nat; the tail flag only admits self-calls).
* `ParSerLen.lean` — `ser_len`: serialization is linear in the tokens.
* `NdSerLen.lean` — `ser_pos`, `len_le_serL`, `mem_serL_len`: length facts of `Nd.ser` / `serL`, shared with `Nano/Ownership` and `Nano/Run`.
* `MainTyP.lean` — parsed programs are well-kinded, hence never `.stuck` (`parsed_not_stuck`).
* `DBPar.lean` — parsed bodies have Gen's prim operand counts.
* `SelfOKP.lean` — `refParse_selfOK`: every def the reference parser accepts satisfies `SelfOK` (calls go to earlier defs; self-calls only in a loop's step arm).
* `ParLayout.lean` — names of Par1's memory layout for the proofs: `ly%cap`, `ly%tok`, … are read from Par1's layout block and
  elaborate to numerals (raising the def cap: `Testing/notes/DEF_CAP.md`).
* `ParRep.lean` — how Par1's tables represent ParSpec's context `Cx` (shape codes).
* `ParRun.lean` — L2 machine: `Frame`, `St`, `stepF`/`stepS`, `findB`, `RN` (arena nodes).
* `ParRunStar.lean` — generic run facts (`Star`, determinism, frame discipline `Star.append`).
* `ParRunShape/Small/CInv/Bnd/Names/Obl/Arena.lean`, `ParTreeOK.lean` — run invariants: stack shape, width cap, mode/stash, bounds, non-empty names, arena.
* `ParRunWF.lean`, `ParRunWFStep/WFInv/WFFr/WFPres.lean` — invariant `WF` and its per-frame preservation (`wf_star`).
* `ParRunTy/Atom/Args/Call/CallSpec/Prim/PrimS/HCall/Self/Tup.lean` — L2 → ParSpec for types, atoms, arguments, calls, primaries, tuples.
* `ParRunExpr/ExprInv/ExprMain.lean` — expressions: frame inversions, binary-operator loop, assembled refinement.
* `ParRunHdr/Body/Row/Def/Defs/Loop/Flat.lean` — def level: headers, plain and fuel-loop bodies, rows, flatten tasks.
* `ParRunProg.lean` — program level: `loopStep`, `accepts_sound`.
* `ParInv*.lean` — L3 (see below).

## Design decisions
* L2 is pure and fuel-free: frame lemmas are proved once per task code and L3 only has to show the machine implements
  `stepF`. Alternative not taken: simulating ParSpec directly from machine memory (mixes memory and grammar in one invariant).
* ParSpec is a plain recursive descent over decoded tokens (one clause per grammar rule; fuel is a bound never reached), so it
  reads as the language definition. Design: `Testing/notes/archive/NANO_V2_PARINV_DESIGN.md`.
* WF is preserved per frame (`ks_/cx_/bs_` in WFFr, `si_` in WFInv, `gh_` in WFStep) rather than by one big case split:
  each file stays within elaboration limits. The many same-shaped lemmas are intentional.
* Shared helpers live in the lowest file that can host them (`ParRun.lean:findB_mem`, `RN.sh_mk`).

## Main results
| file:name | what |
|---|---|
| `ParSpec.lean:refParse`, `ParsesProgram`, `serialize` | the reference parse and its output format |
| `ParRunProg.lean:loopStep`, `accepts_sound` | L2 accepting run ⇒ `refParse = some p ∧ o = serialize p` |
| `ParRunWFPres.lean:wf_star` | every state reachable from `init toks` is `WF` (so `none` of `stepF` is a true failure) |
| `ParRunSmall.lean:stepS_small` | the width cap `Small` is preserved by every step |
| `ParSerLen.lean:ser_len` | `(serialize p).length ≤ 4 * ts.length + 1` |
| `MainTyP.lean:parsed_not_stuck` | parsed programs are well-kinded: `Sem κ p inp ≠ .error .stuck` |
| `MainTyP.lean:refParse_ty` | a parse has a `TyProg` typing |

Assumes: token words well-formed (`tokens ts = some toks`, non-empty identifier spellings, `ParRunNames`). Guarantees to
L3/other stages: the theorems above.

## Build / check
`lake build Nano.Parser.ParRunProg Nano.Parser.MainTyP Nano.Parser.ParSerLen`;
full check: `lake build` and `Testing/scripts/review_axioms.sh` ("OK: 8 theorems, axioms as pinned").

## Limits
Only the `Nano` surface Par1 accepts is covered (no error recovery claims: a rejected input says nothing about which
error). A sweep for dead declarations was done once (each name referenced from elsewhere); it is not re-run
automatically, and unused hypotheses were not covered. The per-frame lemma families in `ParRunWF*` are the main repetition left and are not
mergeable without changing statements used by the dispatch.

## `ParInv*` (L3)
Per-handler proofs that each step of the parser's machine code preserves the representation `Rep` between the real
machine memory and the L2 state (one file per handler: `ParInvAtom`, `ParInvCall`, `ParInvIte`, …; shared helpers in
`ParInvOps`, `ParInvStep`, `ParInvTop`; the dispatch `step_sim` and the final `parserSound` are in `ParInvRun`). A sweep
for dead declarations was done once; same-statement copies are merged (`status_bset0`, `ite0`, `shRow0`, `drop_bset0`, `nt_code`).

Lean compatibility (owner rule: nano accepts only what Lean accepts, with the same result): the front end's reject rules
(misplaced modifiers, attribute whitelist, module docs, duplicate arms, doc whitespace, the scope frame) are listed with
examples in Testing/notes/archive/SYNTAX_EXP.md "Reject rules". That note lists two items as open; both are implemented:
Nat defaulting of literal-only operands (B) is the check `NumSpec.numOkP` (code `NumC.lean` `u10`, sound by
`NumSound.u10_sound`; a Nat class may compare and select, Nat arithmetic is rejected), and Lean's offside rule (D) is
`Nano/Lexer/LaySpec.lean` `layOk` (C's check `l10`, `Nano/Lexer/Lay.lean`).
