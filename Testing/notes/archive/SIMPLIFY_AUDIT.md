# SIMPLIFY_AUDIT

Branch keep_round1_simplify, from keep_round1_final-green. 2026-12-03, Lean 4.35.0-rc3, 4 cores, 15 GB.
Scope: `Main/Joint.lean` (`nano_theorem`, `nano_correct`, `nano_close`), `Main/JointLean.lean` (`nano_correct_lean`)
and their import closure. Ranked by value. "Measured" = counted or timed here; "est." = an estimate, not measured.

Numbers used below (measured, `wc`/import-graph script):

| tree | files | lines |
|---|--:|--:|
| Spec | 14 | 1,208 |
| Nano (all) | 714 | ~144,700 |
| bridge/Bridge | 281 | 142,342 |
| Legacy | 336 | 86,658 |
| Arm/model (Sail ARM, generated) | 35 | 593,443 |
| Testing (`.lean`) | 479 | 47,564 |

Import closure of `Joint` + `JointLean` at final-green: 498 modules, ~201,600 lines. Nano: 278 in (70,122 lines),
436 out. Bridge: 214 in (130,833 lines, of which 83,181 are one data file, see 3.1), 67 out (11,511 lines).
After the `natPin` split on this branch: 497 modules, 118,422 lines.

## 1. Trusted base

### 1.0 Summary table

| definition | where | own size | import closure of its file | appears in | can it leave the statement? |
|---|---|--:|--:|---|---|
| `emitXs` | Nano/Expr/ExprSpec.lean:421 | 12 lines + `emitAll`/`emit` (~440-line file) | 6 modules, 1,666 lines | hypothesis `emitXs src = .ok o` | no (it is the front end); shrink, 1.1 |
| `Ev`/`EvB`/`EvL` | Nano/Expr/Correct.lean:11 | 45 lines; `prim`/`binV`/`strip` in Eval.lean (~40) | Correct: 23 modules, 10,964 lines | `nano_close` premise; not in `nano_theorem` | already gone from `nano_theorem`; move, 1.3 |
| `NoCap` | Nano/Expr/Entry.lean:25 | 1 line; unfolds to `pOf` + `Sem κC` | Entry: 277 modules, 69,423 lines | run premise of all headline theorems | not without new proof; see 1.2 (top item) |
| `pOf` | Nano/Main/Compile.lean:41 | 2 lines, `Classical.choose` over `LexesD`/`ParsesProgram`/`numOkP` | 269 modules, 67,003 lines | inside `NoCap` | yes, 1.2 |
| `Sem`, `means`, `defMeanR` | Nano/Main/Sem.lean:174–209 | ~200 lines | 18 modules, 8,596 lines (imports Gen, Par1, Own, Lex2Sound) | inside `NoCap` | only by 1.2(b) |
| `Finishes` | Nano/Expr/EntrySrc.lean:12 | 10 lines | 282 modules | conclusion | restates `CompileCorrect`'s conclusion; 1.4 |
| `StartCorrect`, `memoryNeeded`, `LoaderMaps`, `Runs`, `Halted`, `CompileCorrect` | Spec/Top.lean, Alloc.lean, Loader.lean | 20 + 2 + 9 lines | ≤ 4 modules, 355 lines | premises / `H` | no. Already minimal. No change proposed (Spec frozen) |
| `Bridge.Real.tr`, `trName`, `trComp`, `splitDots`, `rootStr` | bridge/Bridge/Real/Tr.lean | 36 lines | 7 modules, 1,713 lines | `MainDenotes`, δ clause | no; `trComp` can be characterised, 1.6 |
| `encL` | bridge/Bridge/Real/NanoDen.lean:35 | 3 lines + `consC`/`byteC`/`nilC` (~15) | 37 modules, 13,063 lines | `MainDenotes`, `sep` | no; move, 1.3 |
| `Close.renameProg` (`renN`, `renX`, `renDom`) | bridge/Bridge/Close/Rename.lean:21–34 | 13 lines | 24 modules, 11,171 lines | type of `EmittedModel` | yes, by a statement change, 1.5 |
| `Close.envClose` = `extL envPre (groupsOf kf o)` | bridge/Bridge/Close/Final.lean:25, Gen.lean:60–83, RecFold.lean:49 | 1 line, but `groupsOf` → `genClose` → `defRecs` → `auxEqs`… several hundred lines | Final: 133 modules, 117,415 lines | the env of the model | characterise by lemmas, 1.5 (second most valuable) |
| `Gen.genDef` (`loopShape`, `remap`, `lamX'`, `piX'`) | bridge/Bridge/Gen/Prog.lean:59 | ~45 lines of de Bruijn remapping | 21 modules, 3,667 lines | δ clause (`EmittedModel.defs`) | for non-loop defs yes, 1.7 |
| `Close.PreludeOk`, `PreOk` | Close/Final.lean:349, Close/Gen.lean:156 | 3 + 7 lines; `PreOk` calls ~10 checkers | Gen: 117 modules, 113,839 lines | hypothesis | no (it is the external check) |
| `Joint.DenotesMainV`, `EmittedModel`, `MainDenotes` | Main/Joint.lean | 4 + 14 + 2 lines | — | conclusion | no. `DenotesMain` (non-V) is legacy, 2.1 |
| con-leche `Denotes`, `Model`, `Env`, `checkDecls`, `SetTheory` | dependency | — | — | everywhere | no |

General finding: every trusted definition except the Spec/ ones lives in a file that also holds proofs, or imports
proof modules. A reader cannot read "the statement" without opening files whose import closure is 10k–117k lines.
The definitions themselves total roughly 1,000 lines (est.: emitXs closure 1,666 incl. comments; Sem ~200; Ev+Eval ~90;
Tr 36; encL ~20; rename 13; genDef ~45; envClose chain several hundred).

### 1.1 `emitXs`: four trailing checks could become theorems

`emitXs` ends with five post-filters after `emitAll`: `names` (no duplicates, none reserved), `namesB`, `main sig`,
`dd` (`ddAllB`: every `ite` carries the emitter's decision term). `ddAllB`/`ddShapeB` are 15 lines of trusted pattern
matching whose only role is to reject outputs `emitAll` presumably never produces.
Proposal: prove `emitAll … = some o → o.all (ddAllB ·.2.2)` (and likewise `namesB`), then delete the check from
`emitXs`. This changes `emitXs` (a trusted definition), so it needs owner approval, but it strictly widens nothing if
the lemma holds, and `emitXs_old = emitXs` is then a theorem.
NOT verified here: whether `emitAll` alone implies `ddAllB`. The bridge has `emitXs_dd_ren` (Close/PdNok.lean:94) which
consumes the check; I did not find a lemma that produces it. Est. 1–2 days for `dd`, unknown for `names` (`eraseDups`
on names depends on the parser rejecting duplicate defs; if it does not, the check is semantic and must stay).

### 1.2 `NoCap` drags `pOf` and `Sem` into every headline statement (highest value)

`NoCap src inp := ∀ p, pOf src = some p → Sem κC p inp ≠ .error .cap`.
* `pOf` is `Classical.choose` over the relational parser spec, in Nano/Main/Compile.lean (closure 67k lines).
* `Sem` is the flat-word reference interpreter (~200 lines incl. the G5 `defMeanR` depth recursion); its file imports
  the compiler itself (`Nano.Codegen.Gen`, `Par1`, `Own`, `Lex2Sound`): 8,596 lines of closure for a definition
  that needs none of them semantically.
* So the reader of `nano_theorem` must trust two semantics: `Sem` (only through `NoCap`) and con-leche's `Denotes`.
  `Ev` is not in `nano_theorem` at all.

Options, cheapest first:
* (a) Proof-free, statement text unchanged: prove `NoCap src inp ↔ ∀ p, refParse-based computable form`. Since
  `emitXs src = .ok o` already determines the parse (`emitXs_slice` gives `pOf src = some p`), state the lemma
  `noCap_iff (hemit) : NoCap src inp ↔ Sem κC p inp ≠ .error .cap` for the `p` of `emitXs_slice`. This removes `pOf`
  and `Classical.choose` from what the reader must understand. Est. 0.5 day (all ingredients exist: `pOf_eq`,
  `emitXs_slice`).
* (b) Statement change (owner decision): replace `NoCap` by a size condition on the `Ev` derivation or by an explicit
  bound. Needs a new theorem "`Ev` value with all intermediate lists < κC words ⇒ `Sem ≠ cap`". `ev_sem` already
  returns `Sem = ok v ∨ Sem = cap`; the missing direction is a cap-freedom criterion. Est. 1–2 weeks; removes `Sem`
  from the trusted base entirely.
* (c) Module hygiene only: move `Sem`/`means`/`defMeanR`/`κC` to a file importing only `ParSpec` (they do not use
  Gen/Par1/Own; the imports serve the `OwnStage`/`BndStage` defs at Sem.lean:224–228). Est. 0.5 day, mechanical;
  drops the closure of the trusted file from 8,596 to ~1,000 lines. Blocked today: Sem.lean is G5-fresh and NumSpec /
  NumC are on the active branch keep_round1_fuzzfix.

### 1.3 A "statement closure" library (module hygiene, no definition changes)

Move, verbatim, into modules with minimal imports: `Ev` + `prim`/`binV`/`strip` (out of Correct.lean, which is 1,389
lines of proof after line 45), `progOf`, `mainX`, `NoCap`, `Finishes` (out of Entry/EntrySrc, closures ~70k lines),
`encL` and its constants (out of NanoDen), `renameProg` (out of Rename.lean), `genDef` (already nearly isolated),
`envClose`/`groupsOf` chain, `PreOk`. Then `Main/Joint.lean`'s statements depend on a lake lib `Statement` of est.
1,500–2,500 lines that a reviewer reads top to bottom, and a CI check can assert the lib imports no proof module.
`Sem_old`-style equalities are not needed: definitions are unchanged, only relocated. Est. 2–3 days; touches many
import lines; do it after the active branches merge.

### 1.4 `Finishes`

A 10-line copy of `CompileCorrect`'s conclusion (Spec/Alloc.lean:132). Two copies of the same conjunction must be
kept in sync by hand; `entrySrc` proves one from the other by `exact ⟨fs, h⟩`, which would fail on drift, so the
duplication is checked. Simplest: none needed. A Spec-side `def` for the conclusion would remove the copy, but Spec/
is frozen.

### 1.5 `envClose` and `renameProg`

The model `S.M` is a model of `Close.envClose envPre kf (renameProg o)`. What `Denotes … env …` means depends on this
env, and its definition is the whole record generator (`genClose`, `defRecs`, `auxEqs`, `dedupRK`, `RK.toG`, `extG`).
That is the largest trusted definition outside con-leche, and it is not listed as such in TRUST.md's "in words"
section (FINAL_STATUS lists `Close.envClose` by name only).
* Proposal A (lemmas, statements unchanged): prove and cite next to the headline
  1. `envClose_pre : envPre.find? n = some c → (envClose envPre kf o').find? n = some c` (prelude constants unchanged);
  2. `envClose_def : d ∈ renameProg o → the env has a definition record for `trName d.1` with type `tr d.2.1` and
     value `tr (genDef …).1.val``;
  3. every other added record is a theorem record (aux equations), which cannot change `Denotes` of a term that does
     not mention it.
  With 1–3 the reader does not need to read `groupsOf`. I found `extL_flatten` (LoopGroup.lean:43) but no lemma of
  form 1 or 2 by name; the facts are certainly inside `close_frag`'s proof. Est. 2–4 days.
* Proposal B: `kf` is an existential fuel inside `EmittedModel`; if `envClose` is monotone in `kf` the fuel could be
  fixed by a function of `o` and disappear from the structure. Not checked.
* `renameProg`: 13 lines, needed because the prelude and the program share a namespace. It disappears from the
  statement only if `emitXs` emits `nanoProg.`-qualified names itself (trusted-definition change; then
  `renameProg o = o`). Low value: it is short and readable.

### 1.6 `trName` / `trComp`

Changed for rc3 (TRUST.md). A two-line lemma makes the special case inspectable without reading `splitDots`:
`trName_str : (∀ c ∈ splitDots [] s.toList, c ≠ "0") → trName s = (splitDots [] s.toList).foldl .str .anonymous`
(the pre-rc3 definition on every name without a `0` component). Est. 1 hour. Not done here: bridge was not built
in this session outside the Joint closure.

### 1.7 `genDef`

For a def whose value is not a fuel loop, `genDef n ty val = (⟨n, ty, val⟩, …)`: the δ clause then says "M interprets
`n` by `tr val`". A lemma `genDef_plain : loopShape val = none → (genDef n ty val).1.val = val` lets the reader skip
the 40 lines of `remap` arithmetic unless the program has loops (`genDef_loopVal` exists for the loop case,
Close/LoopGen.lean:39). Est. 1 hour.
Larger: the δ clause is not needed for `MainDenotes`; moving `defs` out of `EmittedModel` into a separate theorem
about the same `S` removes `genDef` from the headline's trusted base. `EmittedModel` is a structure in the statement,
so this is a statement change (owner decision).

## 2. Redundant layers, dead modules, duplicates

### 2.1 Main/Joint.lean: 15 theorems, 4 statements

| theorem | status |
|---|---|
| `nano_theorem`, `nano_theorem_loaded` | headline (restatement of `nano_correct*`, 2-line proofs) |
| `nano_correct`, `nano_correct_loaded` | headline |
| `nano_close`, `nano_close_loaded` | headline (exposes `Ev`, `kf`) |
| `nano_close_ck`, `nano_close_loaded_ck` | internal step of `nano_close*` |
| `nano_close_ckN`, `nano_close_loaded_ckN` | used only by Testing/denotes_real/CloseE2E (per-program Bool check) |
| `joint_close` | superseded by `nano_close` (`chkD` + `ProgCk` instead of `emitXs`); no user in Main, bridge, Arm (grep) |
| `joint_gen`, `joint_gen_loaded` | pre-"close" form (`GenOkF`, con-leche run per program); no user found (grep) |
| `DenotesMain` | used only by the three `joint_*` and as the shape of `close_prog`'s conjunct |

* Delete candidates (owner decision; TRUST.md and ROADMAP cite the names): `joint_gen`, `joint_gen_loaded`,
  `joint_close` (~70 lines of Joint.lean). The import closure does not shrink: `Bridge.Gen.Frag` and `Nano.Expr.Chk`
  are both reachable from `Bridge.Close.Final` / `Nano.Expr.EntrySrc` (import-graph check), so `nano_close` needs them
  anyway.
* Every `_loaded` theorem duplicates its plain twin with one more premise (6 pairs). `CompileCorrect` is
  `CompileCorrectLoaded` with `X = W = fun _ _ => True` if `LoaderMaps` is then trivially true; a lemma
  `CompileCorrect m c → CompileCorrectLoaded m (fun _ _ => True) (fun _ _ => True) c` would let the plain theorems be
  one-line corollaries of the loaded ones. Statements unchanged. Est. 1 hour. Not done: needs the Spec defs to line
  up exactly, and I ran out of verified build time.
* Done here (commits below): the `DenotesMainV` construction repeated 6× is one lemma; `nano_close_ck` is a corollary
  of `nano_close_ckN`.

### 2.2 bridge: 67 modules outside the headline closure (11,511 lines)

* `BridgeLegacy` lib (20 modules: Cmp, Ite, IteLt, IteNat, Len, Push, Index, Bytes, Arith, Shift, Bits, Final,
  Final3–9, TopC): parked, pre-rc3 `==` instance, not default, imported only by each other. Safe to delete.
* Mini-model spike (lib `Bridge`: EvSkeleton, Typed, EvBridge, MiniModel, EvMini, TermTyping, HeadTyping, Iota, Iota2,
  Call, Assembly, Add, Check, CheckExamples, Top, StoredFacts): default target of bridge/, not in the Joint closure
  except what `Typed`/`EvSkeleton` export. Candidates for the same parking.
* Demos inside the closure or beside it: `Bridge.Main` (see 3.1), `Bridge.Real.Main` + `Data/DsTiny` (2,898 lines,
  out), `Gen.Demo`, `Gen.DemoFrag`, `Close.Demo`, `Close.LoopDemo`, `Real.LamDemo` (imported by `Bridge.Main`).
* 13 `Close.*` and 12 `Gen.*` modules are outside the closure (e.g. `Close.FullG6`, 243 lines). List them with the
  import-graph script and decide per module; some are roots only for gates in Testing/denotes_real.

### 2.3 Legacy/ (336 files, 86,658 lines) is not dead

288 files under Testing/ import `Legacy.*` (top: `Legacy.Compiler.S3.Front` 49, `Legacy.Nano.S3Stage` 47,
`Legacy.Riscv.Frontx.S3IO` 41), and Testing/scripts/check.sh, release_check.sh, statement_check.sh mention it.
lakefile says "REFERENCE ONLY, NOT BUILT". So either those Testing files are dead too (then delete both, ~300 files),
or Legacy is live for tests and the lakefile comment is wrong. Decide which; do not delete Legacy alone.

### 2.4 Arm

* Arm/model: 593,443 lines / 77 MB, the Sail ARM v9.4-A model. Frozen, wrong UDIV/SDIV above 2^53 (TRUST.md), no
  longer a required target. With `Arm/sail`, `Arm/proofs` (7,574 lines) and `Main/JointCloseSail.lean` it is the
  largest removable block: move to a branch/tag at 051035f0 (where it is gated) and delete from the main line.
  Owner decision; never edit, only remove whole.
* `Main/lakefile-arm.toml` duplicates `Main/lakefile.toml` (NanoSrc, BridgeSrc blocks) by hand.

### 2.5 Stale lake config

`Chain434` in lakefile.toml: a ~330-entry hand-generated `roots` list for the 4.34 chain. It lists `Cert.Defs0–42` and
`SrcLink.Chk0–30`/`Data0–30`, but the tree has 68 `Defs*`, 52 `Chk*`, 52 `Data*` files, so it is out of date. Its only
users are sorry_scan.sh and stages/apply.sh. Since the repo is on rc3 everywhere except Arm/sail, replace by the
`Nano` glob lib or delete.

### 2.6 Generated files in-tree

`Nano/Expr/LeanC.lean` 3.5 MB, `bridge/Bridge/Real/Data/DsM.lean` 5.7 MB, `Nano/SelfHost/Cert/Defs*` (68 files),
`SrcLink/Data*`+`Chk*` (104 files, 1.8 MB), `Testing/denotes_real/tinyg.ndjson` 8.1 MB, Testing/denotes_real 86 MB,
Testing/asm 28 MB. No byte-identical duplicate `.lean` files > 2 kB were found (md5 scan). Regenerable files could be
built by a lake `extern`/script target and checked by sha256 instead of committed; est. depends on the generators
being runnable in CI.

### 2.7 "sorry" grep

`grep -l 'sorry\|native_decide'` hits Nano/Base/Riscv/Steps/Branch.lean and ~10 bridge files (IteLt, TopC, General,
Bytes, MiniModel, Ite, Transfer, Final9, EvBridge). Not inspected line by line here; FINAL_STATUS states no `sorry`
in the theorems' closure (axiom lists are the standard three), so these are expected to be comments. A comment-aware
scan exists (sorry_scan.sh).

## 3. Proof-engineering hot spots

### 3.1 `Bridge.Main` puts an 83,181-line data file in the headline closure

`Bridge.General`, `Bridge.GenMain` and `Bridge.Gen.Check` import `Bridge.Main` and use only `natPin` (1 line) and
`natPin_of` (5 lines) from it. `Bridge.Main` imports `Bridge.Real.Data.DsM` (5.7 MB `Repr` dump of a con-leche
stream) and proves three `decide +kernel` facts about it for the demo `nano_tiny`. So `lake build Joint`,
`leanchecker --fresh Joint` and the con-leche export all carry DsM for nothing.
Fix: move `natPin`/`natPin_of` to a small module; the three importers import that plus the `*Den` modules they need.
Statements unchanged. Implemented on this branch (commit "bridge: split natPin out of Bridge.Main").

### 3.2 Slowest modules (measured, `lake build Joint`, this session)

See the table at the end ("Build timings"), filled from the build log.

### 3.3 Counts (grep, not a measurement of time)

| | Nano | bridge |
|---|--:|--:|
| `decide +kernel` | 1,443 | 431 |
| `by decide` | 4,571 | 1,067 |
| `omega` | 15,996 | 715 |
| `simp` occurrences | 21,673 | 7,042 |
| `set_option maxHeartbeats` | 105 (79× 4,000,000; 18× 0) | 11 |
| `set_option maxRecDepth` | 165 | 19 |

`maxHeartbeats 0` files: Nano/Base/Riscv/Steps/{GenBranch, MemStep, GenMem, GenMul, WordsBase, Arr2Step, Branch, Step,
GenRegs, GenALU, GenTac}, Back/Halt, Direct/Compiler, Nano/Run/{NdCGw, NdCGt, NdWidthB, ExprBridge}, Lexer/{DsSound,
Lex2Sound}, Tests/SelfInPath. An unbounded heartbeat hides regressions; replace 0 by a measured bound ×2.

### 3.4 Repeated boilerplate (exact-duplicate lines ≥ 70 chars, generated data files excluded)

| count | line | where | fix |
|--:|---|---|---|
| 84 + 20 + 16×3 + 15 | `exact DenT.call hF (DenP.cons h0 (… (DenP.one hk))) (hS a0 … ak)` | Nano/SelfHost/Cert/Specs.lean, CertArm/Specs.lean (generated by gen_cert.py) | per-arity lemmas `DenT.call₃ hF h0 h1 h2 hS` or a macro `den_call`; shrinks Specs.lean (229 kB) |
| 46 | `step_norm <;> simp [KOK, finalsLast, Frame.final, Frame.isTy] <;> omega` | Nano/Parser/ParRunWFFr.lean | a `macro "kok_step"`; or one lemma over the frame kind |
| 40 ×3 | `step_norm <;> simp [SInv, leaf] at hi ⊢ <;> (try simp_all) <;> …` (3-line block, with a 40× repeated theorem signature) | Nano/Parser/ParRunWFFr.lean | the 40 theorems differ only in the step constructor; one theorem quantified over the step, or a macro generating them |
| 42 | `have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h` | bridge/Bridge/Real/Nano{S,R,N,Let,…}Den.lean | `theorem GammaOk.nil` once |
| 31 | `\| ⟨k+31, h⟩ => obtain rfl : k = 0 := (by omega); simp [xval, Std.ExtDHashMap.get?_insert]` | Nano/Base/Riscv/Steps/Regs.lean | 31-case `Fin 32` match: prove once by `decide`/`Fin.forall` reflection |
| 19 | `obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0` | bridge/Bridge/{General, GenRd, GenPrims, GenOps}.lean | a corollary `conv_sound_den` returning only `d1 d2` |
| 18 | the `∀ Y, Denotes … (encL out) Y → Denotes … (tr NanoTiny.mainX) Y` conclusion | bridge/Bridge/Main.lean demos, General, Gen, Close | `def` it once (`Joint.DenotesMain` exists but lives in Main/, above the bridge); move the def down into the bridge and use it in `close_prog`/`close_frag` |
| 53 + 48 + 16 | identical `open …` header lines | bridge/Bridge/Close, Gen | cosmetic |

`NanoTiny.mainX` is a "verbatim copy" of `ExprSpec.mainX` (`Joint.mainX_eq : … := rfl`). Two names for one term in
the trusted statement chain; replace `NanoTiny.mainX` by `ExprSpec.mainX` in the bridge (the bridge already imports
ExprSpec via Tr.lean). Est. 1 hour, mechanical.

### 3.5 File families

`Nano/Parser/ParInv*` 48 files / 10,987 lines, `ParRun*` 35 / 9,010, `Ownership/OwnP*` 31 / 4,594,
`SelfHost/Bridge/Main*` 44 / 10,786, `bridge/Close/Full*` 47 / 6,030, `Close/Avoid*` 12 / 2,554. The numbered ones
(OwnP0–30, MainBridge1–15, MainConv*, FullG1–6) are splits for build parallelism, fine. `ParInv*` and `ParRun*` are not duplicates:
`ParRun` is layer 2 (the task machine with abstract data vs `ParSpec`, imports only `ParSpec`), `ParInv` is layer 1
(Par1's heap cells vs the abstract machine; 15 import edges ParInv → ParRun, 0 back). No merge proposed.

### 3.6 Proposal with a concrete proof: plain theorems from the `_loaded` ones

`fun p c f ei eo a s call hc hcomp hst _ hfit hmem => H p c f ei eo a s call hc hcomp hst hfit hmem` turns
`H : CompileCorrect machine compile` into `CompileCorrectLoaded machine (fun _ _ => True) (fun _ _ => True) compile`,
and `LoaderMaps (fun _ _ => True) (fun _ _ => True) s call code` is `⟨fun _ _ _ => trivial, fun _ _ => trivial⟩`.
Then `nano_correct`, `nano_close_ckN` (and through them `nano_close`, `nano_theorem`) are corollaries of their
`_loaded` twins, and `entrySrc` of `entrySrc_loaded`. Removes two duplicated proofs in Joint.lean and one in
EntrySrc.lean; statements unchanged. Not implemented (kept to three commits); est. 30 min with a built tree.

## Implemented on this branch

Each is proof-only or module-structure-only; no Spec/ change; no headline statement changed.

| commit | change | verified |
|---|---|---|
| c52fce3 | `natPin`/`natPin_of` moved from `Bridge.Main` to new `bridge/Bridge/Real/NatPin.lean`; `Bridge.General`, `Bridge.GenMain`, `Bridge.Gen.Check` import `Bridge.Main`'s imports minus `Data.DsM`; `Bridge.Main` imports `NatPin`; `"Bridge.Real.NatPin"` added to `BridgeReal` roots in bridge/lakefile.toml | Main/: `lake build Joint` rc 0 (1044 jobs); `lake build Bridge.Main` rc 0 |
| 6f744ab | Main/Joint.lean: new lemma `denotesMainV_of`; the 3-line `obtain/obtain/exact` block repeated in 6 proofs replaced by it | `lake build Joint` rc 0 with Joint.lean at this commit |
| d5f47a3 | Main/Joint.lean: `nano_close_ckN` / `nano_close_loaded_ckN` moved before their `_ck` twins; `_ck` proofs are now `nano_close_ckN … (Close.progCkN_of_emit hemit hprog)` | `lake build Joint` rc 0 |

At d5f47a3, `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `Joint.nano_theorem`,
`nano_theorem_loaded`, `nano_correct`, `nano_close`, `nano_close_loaded`, `nano_close_ck`, `nano_close_ckN`,
`nano_correct_lean`.

NOT run on this branch (so not claimed): `lake build BridgeReal` inside bridge/ (the lakefile root addition is
untested there; Main/ builds the same sources through the `Bridge.+` glob), the root targets (Spec, NanoBase, NanoSelf,
Arm), `JointCloseDM` (needs the ARM deps), Testing/denotes_real files that import `Bridge.Main` (CheckNano, CheckLam,
GenE2E, CheckNanoS: they still get `natPin` through `Bridge.Main`'s import of `NatPin`, not compiled here),
con-leche `--verified` on the export, main_checks.sh. `lake env leanchecker --fresh Joint` at d5f47a3: exit 0, 9m37 (final-green recorded 10m13 in TRUST.md, different machine).
The three commits were pushed before the build finished (commit messages say "verification in progress"); the results
above were obtained afterwards on the same tree.

## Build timings (measured, this session, 4 cores)

`lake build Joint` in Main/ after the `natPin` split, from an empty Main/.lake/build except ~190 Nano modules already
built: 13m26 wall, 1044 jobs, includes con-leche. Slowest modules (seconds, lake's per-module time):

| s | module |
|--:|---|
| 80 | Bridge.GenBits |
| 67 | Bridge.Gen.InferN.Lit |
| 59 | ConLeche.Verify.Cached.DiscC5 |
| 48 | Nano.Lexer.Lex2Sound |
| 43 | ConLeche.Frontend.Scan.Equiv |
| 42 | ConLeche.Verify.PairM |
| 36 | Bridge.Close.NTr |
| 36 | Nano.Parser.ParSpecTail |
| 36 | ConLeche.Model.InstallRun |
| 29 | Bridge.Close.LoopNoCEmit |
| 26 | Bridge.GenIte |
| 25 | Bridge.Close.Prefix |
| 15 | Bridge.Typed, Bridge.Gen.RenProg, Nano.Parser.ParRunNames |
| 14 | Bridge.Gen.IteThmsOk, Gen.InferN.Ite, Gen.Calls, Nano.Parser.ParRunWFStep |

`Bridge.Real.Data.DsM` 23 s + `Bridge.Main` 6.4 s: the build time the split removes from `lake build Joint` (the
larger effect is on the export / leanchecker / con-leche input size, not measured before vs after).
First things to look at: `Bridge.GenBits` (80 s) and `Gen.InferN.Lit` (67 s) are 147 s of a ~13 min build; no profile
was taken, so the cause (kernel `decide` vs `simp`) is not established here.
