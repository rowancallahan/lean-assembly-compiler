# ABSTRACT_SURVEY: why the proof is ~20× the code, and which abstractions would shrink it

Read-only survey of `keep_round1_proofclean` (e17b0c4), 2026-12-04. Only this file was added. Scratch work was under
`/tmp/scratch` (Lean 4.35.0-rc3 installed there; **not** in git). Builds done: the Sail-free closure of Parser/Ownership/
Codegen/Lexer/SelfHost (272 modules, 118k lines, `lake build`, **5 m 16 s wall**, 4 cores, clean) as baseline, and two
patched copies of it (below). **Not built** (no Sail RV model, no DeepMind checkout, con-leche not fetched): `Nano/Base/Riscv`,
`Arm/apc`, `bridge/*`, `Nano/Main/{RvTop,REVIEW}`. Everything about those areas is an estimate. Numbers from other
verified projects are from memory and unverified.

Builds on, and does not repeat: CONSOLIDATION.md (baseline sizes), PROOF_AUDIT.md (R1, W1/W2, P2–P5, B1–B3; W1/W2/R1/P4 are
already applied on this branch, see `git log`).

## 0. Summary

* The ~20:1 is real but is **not mostly the machine models**. The target-specific files (Nano/Run `Rv*/Arm*/A64*/Nat*/Sim*/
  JArm*/Target*` 12.2k lines in 57 files, `Arm/apc` 4.8k, `Nano/Base` 4.8k) are about 19k of 150k hand-written lines (13%),
  and they are target back ends (rv2arm blocks, native ARM), not only Sail/DeepMind glue. The bulk is relating nano code to
  its reference specs: Parser 25.7k, Run 19.3k (Gen's words ↔ machine), bridge Close+Gen+top 30k (`Ev` ↔ `Denotes`),
  SelfHost/Bridge 10.6k (proof lines).
* Mechanical repetition is real but moderate: 29.5k of 115k proof lines (26%) sit in 271 clusters of ≥3 structurally
  similar declarations. Only a fraction of that collapses; the rest of the proof (74%) is a long tail of bespoke lemmas
  (median 6 lines, 8,899 declarations).
* Two abstractions were prototyped and **verified** (−298 lines, builds faster). One was tried and **failed** (generic
  `grind` tactic for the parser fuel induction: 6 of 8 cases, 2× slower, 2 cases do not finish).
* Realistic reduction by abstraction: **low −3k, likely −10k, optimistic −25k** proof lines of 115k (3% / 9% / 22%).
  The ROADMAP's long-term "50k proof" is not reachable by abstraction alone.

## 1. Where the lines go

Counts on this branch. "proof" = lines inside `theorem`/`lemma` declarations (comments and blank lines inside a
declaration included); "stmt" = lines before the top-level `:=` (the lemma statement).
Whole tree: 149.9k hand-written Lean lines (700 files; 111k proof, 21k defs, 18k other), 19.4k generated, 12.9k test.
Running compiler code is 6.6k (README); a stage's own code: Lex2+Dsg 489, Par1+NumC 2,252, Own 601, Gen 516.

| area | proof lines | stmt % | code (defs) | what is proved | why it is long |
|---|--:|--:|--:|---|---|
| Nano/Parser | 25,738 | 17 | 4,934 | `y16` (token buffer → serialized AST) = `ParSpec.refParse`; numeral typing `u10` = `NumSpec` | Code is 2.2k lines of numbered UInt64/`Buf` functions (`y5`, `u29`, …). Three layers: L1 spec (`ParSpec`), L2 task machine on abstract data (`ParRun*`, 8.6k), L3 memory image ↔ L2 (`ParInv*`, 11k, one file per handler). `NumP0..27` (7.1k) is the same L3 pattern for `u10`'s own machine. Plus facts the later stages need (`ParSerLen`, `MainTyP`, `DBPar`, `SelfOKP`, `ParTreeOK`) |
| Nano/Run | 19,285 | 21 | 2,564 | Gen's emitted words = J-machine templates (`*Exact`, `NdCG*`), safe/cap/room runs (`EVS*`, `Cap*`), then simulation onto RISC-V and two ARM targets (`Rv*`, `Arm*`, `JArm*`, `Nat*`) | One theorem per node kind × outcome (ok / room / cap) × mode (value / tail); every instruction template needs its own step lemma (`stepAt_N`, `blk_*`, `sim_*`) |
| bridge/Close | 17,286 | 27 | 1,663 | checker-free close: records of an emitted program extend the prelude env; `Full*`, `Loop*`, `Prefix`, `Pd*` | per construct × per property; `Loop*` re-does the node induction for fuel loops |
| SelfHost | 10,599 (+16.8k generated) | 23 | 559 | `MainBridge/Conv/ConvX/ConvF/Shift`: E's kinded machine semantics ↔ `Sem`; certificate for C's own text is generated | five layers, each a per-node induction (§3 cluster 1) |
| bridge/Gen | 8,228 | 28 | 1,072 | generator + checks (`ThmOk`, `XshOk`, …) hold for every `emitXs`-accepted program | 4 properties × 14 emit cases (`*_case_c/_s`) |
| bridge top | 4,606 | 24 | 896 | general theorem over any stream (`GenIte`, `GenBits`, …) | per prelude function |
| Nano/Lexer | 4,603 | 13 | 862 | `s10` sound for `Lexes`; `t10` sound for `ds` | char-class tables, 2 files of 2k lines |
| Nano/Ownership | 4,571 | 16 | 957 | `o41` accepts ⇒ `Linear` | `OwnP8–22`: one walk step per frame kind |
| Nano/Codegen | 4,334 | 15 | 1,684 | Gen's words satisfy relation `CG/CT/W` per node | `GenRef`: 14 node kinds × value/tail |
| Arm/apc | 3,697 | 30 | 355 | per-instruction AArch64 step lemmas; rv2arm blocks | `dec_*`, `blk_*` families |
| bridge/Real | 2,721 | 34 | 852 | `tr`, typing engine against con-leche | per-prim `hty_/cong_` pairs |
| Nano/Base, Expr, Main | 2.1k, 1.7k, 1.2k | 41/26/31 | | machine interface, `eval_emit`, top glue | |

Cross-cutting causes (measured where a number is given):

1. **24% of proof lines are lemma statements** (27.8k of 115k): every machine-level lemma carries its invariant, the
   2^64 bounds (`x.length < 2^23`, …) and the abstract/concrete pairing as hypotheses.
2. **Anonymous conjunction invariants**: 290 `.2.2.2.2.2` projections and 1,602 `obtain ⟨a,b,c,d,e,…⟩` lines with ≥5
   binders in Nano/ and bridge/ (e.g. `hB.2.2.2.2.2.2.2.1`). No named structure, so every lemma re-destructs.
3. **Literal-branch plumbing**: 372 `show (… == …) = true/false from rfl`, 166 `if_neg (by decide)`/`if_pos rfl`; e.g.
   `OwnP12.fin_pair` spells out `show (u 6 == u 3) = false from rfl, if_neg (by decide)` per dispatch arm.
4. **The code is table/fuel style** (numbered functions, `Buf = List UInt64`, fuel counters, no data types), so each
   function needs "equals spec function on the decoded abstraction" plus length/frame/bound side lemmas; the subset
   offers nothing to abstract over, so the proofs do the abstracting by hand.
5. **Files are split for elaboration** (ParRun README: "each file stays within elaboration limits"), which forces
   re-stated hypotheses and many small lemmas. Declaration sizes: ≤5 lines 11.2k lines, 6–15: 25.5k, 16–40: 32.3k,
   41–100: 28.8k, >100: 17.5k.

## 2. Method for repeated patterns

All 8,899 theorem/lemma declarations (1,056 non-generated files, `Arm/model` excluded). Each declaration's text (statement +
proof, own name masked) is tokenized; identifiers not in a tactic/keyword list → `I`, numerals → `N`; 5-gram token
shingles; MinHash (64 hashes, LSH 16×4); pairs with Jaccard ≥ 0.4 are joined; clusters with ≥3 members are kept
(0.6 gives 15.5k lines in 175 clusters; 0.4 gives 31.2k in 281; the 29.5k above excludes `Testing/`). Script not committed
(`/tmp/an/clus.py`); rerunning needs ~2 min. Misses: proofs with the same plan but different closing arithmetic, and
anything shorter than 4 lines.

## 3. Top 15 clusters (0.4 threshold; lines = statement + proof of the members)

| # | lines | n | where | what repeats | collapsing abstraction (§4) |
|--:|--:|--:|---|---|---|
| 1 | 922 | 4 | SelfHost/Bridge `prog_ok/_both/_fail/_three` (MainBridge15, Conv7, ConvF7, ConvX7) | the whole-program induction, once per outcome layer | A: outcome-parametric E bridge |
| 2 | 878 | 4 | Codegen/GenRef `v_if, v_sif, t_if, t_sif` | if / short-circuit if × value/tail mode; v_if vs t_if 85% identical lines (measured) | B: mode-parametric node lemma |
| 3 | 713 | 5 | Parser NumP `U82_ok, U88_ok, U14_ok, …` | one machine function = spec function per numbered function | C: step-lemma generator |
| 4 | 696 | 29 | Parser (21) + Ownership (8) `qE_step, qB_step, sE_step, …` | fuel induction over the 8 mutual parser functions, per property | D: parser induction principle |
| 5 | 688 | 28 | bridge Gen (20) + Close (8) `bin_case_c, ite_case_c, let_case_c, …` | 14 emit cases × 4 properties | E: emit induction principle |
| 6 | 539 | 12 | Run/JArmStepB `stepAt_6 … stepAt_19` | one lemma per J instruction, same skeleton (`bSu0`, `cases j0`, `refine ⟨…⟩`) | F: instruction table + generic lemma |
| 7 | 501 | 4 | SelfHost/Bridge `loop_run/exc/fail/ex` | loop node, once per outcome layer | A |
| 8 | 485 | 9 | Codegen/GenRef `v_const, v_local, v_bin, v_let, …` | node-kind visit lemmas | B |
| 9 | 477 | 4 | SelfHost/Bridge `def_ok/_fail/_ex/_exc` | def node per outcome layer | A |
| 10 | 466 | 7 | Ownership `ph1_*`, `ph2_*` | walk phase × frame kind | C |
| 11 | 451 | 9 | SelfHost/Bridge `tail_let, tfail_let, fail_bin, fail_let, …` | let/bin per outcome layer | A |
| 12 | 450 | 3 | SelfHost/Bridge `exc_prim, fail_prim, ex_prim` | prim node per outcome layer | A |
| 13 | 443 | 3 | Parser `expr_if, expr_let, expr_letpair` | expression frames refine ParSpec | D |
| 14 | 441 | 10 | bridge `bin_and, bin_or, bin_shl, bin_shr, …` | one denotation lemma per UInt64 operator | G: table-driven by `decide`/`simp` over the operator list |
| 15 | 437 | 4 | SelfHost/Bridge `tail_ite, tfail_ite, node_ite, fail_ite` | if node per outcome layer | A |

By area, lines in clusters (n ≥ 3): Run 5.7k, Parser 5.0k, SelfHost/Bridge 4.8k, bridge/Gen 3.3k, Codegen 1.9k,
Close 1.5k, Ownership 1.4k, bridge top 1.3k, Arm/apc 1.2k. File families (all proof lines / lines inside clusters):
`MainBridge1..15` 3.5k / 1.1k, `MainConv1..8` 1.5k / 1.0k, `MainConvX1..7` 1.7k / 1.2k, `MainConvF2..7` 1.2k / 1.0k,
`MainShift1..4` 0.8k / 0.1k, `NumP0..27` 6.2k / 2.2k, `OwnP0..30` 4.0k / 1.4k, `GenRef` 2.9k / 1.7k,
`ParInv*` 9.7k / 1.1k (not textually repetitive: 48 distinct handlers), `ParRun*` 6.7k / 0.4k.
Already-macro'd families (not clusters but still line cost): per-frame `gh_*`, `si_*` (46 each, 3 lines of statement
per 1 line of proof).

## 4. Abstractions per cluster, and what was built

### 4.1 Built and verified (scratch copy of the 272-module closure; no `sorry`/axiom added)

| id | change | before → after | module time | verified |
|---|---|--:|---|---|
| **V1** | `ParRunWFStep`: 46 theorems `gh_<frame>` → one `gh_all f` (`cases f` with the 5 frames that had hand bullets dispatching to their existing lemmas; the other 41 by `ghost_auto`) | 245 → 94 (−151) | 15 s → 8.1 s | yes |
| **V2** | `ParRunWFInv`: 46 theorems `si_<frame>` → one `si_all f` (hypothesis `hb` typed by `match f`; 6 special frames dispatch) | 226 → 79 (−147) | 11 s → 8.4 s | yes |
| | call sites in `ParRunWFPres` (`gh_x h hi.1 he` → `gh_all _ h hi.1 he`, `si_x h he hi` → `si_all _ h he hi trivial`) | same lines | 4.9 s → 2.6 s | yes |

Full `lake build S` (all 274 jobs incl. everything downstream of `ParRunWFPres`, e.g. `ParInv*`, `Main/*`): success,
**49 s** wall for the incremental rebuild. No statement of any headline theorem changed; no headline module (those
outside the closure: REVIEW, RvTop, JointCloseDM) uses `gh_*`/`si_*` (grep). Code in Appendix A.
This is W1/W2's idea applied to the two remaining 46-frame families; PROOF_AUDIT's R1/W2 estimate (−1.1k, −0.3k) is
consistent with it.

### 4.2 Tried and failed (parser fuel induction, cluster 4)

Goal: replace `qE_step … qU_step` + `q_all` in `ParSerLen` (516 lines) by one `pstep` tactic
(`unfold` → `repeat' split at h` → `simp_all [Option.bind_eq_some_iff, …]` → `grind`, IHs in context, no hand
`obtain`). Result: closes 6 of 8 properties (QE, QL, QC, QG, QT, QU) in the default heartbeat budget, but
the file takes ~16–19 s vs 9.1 s baseline, QB and QA time out, and with `maxHeartbeats 800000` the file still
did not finish in 110 s. Extra `∀`-hypotheses in context (e.g. the `∀ g ≤ f` projections) make E-matching explode.
**Verdict: automation by `grind` is not a drop-in for D.** A real principle is needed instead (§4.3 D). This agrees with
PROOF_AUDIT N1 (grind: 0 of 92 long proofs).

### 4.3 Proposals, by cluster (all estimates unless stated)

| id | clusters | abstraction | lines now → after | effort | risk |
|---|---|---|--:|--:|---|
| **A** | 1, 7, 9, 11, 12, 15 | **Outcome-parametric E bridge.** The five layers (`MainBridge` ok, `MainConv` success, `MainConvX` cap, `MainConvF` fail-kind, `MainShift`) prove the same per-node induction against a result in `Except Stop`. Define E's kinded run as one relation with outcome `o : Ok v ∣ Cap ∣ Room`, state one node theorem `∀ o, E ⇓ o ↔ Sem ⇓ o'` (per-node case split on the outcome only where it matters), and derive the layer theorems as corollaries | 8.7k → 4–5.5k | 8–15 agent-days | statements are used by name in `Run/SemCases`, `Main/TopOn`, `Tests/AuditSpace`; keep old names as corollaries. README: "a new node kind needs a case in every layer" is the maintenance cost this removes |
| **B** | 2, 8 | **Mode-parametric node lemma.** `v_if`/`t_if` are 85% identical; abstract the continuation (`value` vs `tail` exits) as a parameter of one `if_node` lemma; same for `sif`, `let`; and one `g36_*` per kind instead of `g36_x`, `g36_x_bad`, `g36_tx` | GenRef 2.9k → 1.9–2.2k | 4–6 d | GenRef is 38 s and sits on the critical path; the `ProofClean` rule "keep statements" holds if `v_*`/`t_*` stay as instances |
| **C** | 3, 10 | **Step-lemma generator.** A macro `walk_step` that does the common spine of `fin_*`/`ph*_*`/`U*_ok` (`reach_one`, `rw [stp_eq, …]`, literal dispatch, `rcases o29_ok … with … ∣ herr`) plus a `simp` set/simproc that decides `(u a == u b)` literals (removes the 372 `from rfl` rewrites). Named invariant structures instead of `.2.2.2.2` chains | OwnP+NumP+ParInv 22.7k → 17–19k | 10–15 d | high: the 3 families have different invariants (`LI`, `RS/RF/RV/RT`, `Rep`); gain depends on how much of the spine is truly shared (not measured) |
| **D** | 4, 13 | **Parser induction principle.** One theorem `p_induct` over the 8 mutual functions (`pExpr … pTup`): motives per function, one closure obligation per equation clause stated on sub-results, `Option.bind/map` plumbing proven once. The five users (`OwnWF`, `SelfOKP`, `MainTyP`, `DBPar`, `ParSerLen`, 2.7k lines) keep only the arithmetic. Not a `grind` tactic (4.2) | 2.7k → 1.5–1.9k (PROOF_AUDIT: 1,244 → ~650) | 4–6 d | the five users are in the Joint closure |
| **E** | 5 | **Emit induction principle** (PROOF_AUDIT P3). `Gen/Calls, EmitScope, NoFuel, XshOk` each re-prove the 14 emit cases | 1.1k → 0.55–0.8k | 3–5 d | needs con-leche build (not run here) |
| **F** | 6 | **Instruction table.** `stepAt_N` (J instruction N) → one `stepAt_gen` over an instruction-description record (operands, template, expected bytes) + `decide`/`simp` over the 20-entry table; same for `blk_*` (Arm/apc), `sim_b*` (Run/SimW), `dec_*` (PROOF_AUDIT P5) | JArmStep*+ArmRA*+Blocks ~8k → 5–6k | 6–10 d | JArm/Nat are on the native-ARM headline (`NativeRelease`); not built here (needs DeepMind for Arm/apc) |
| **G** | 14 | **Table-driven denotation lemmas** for UInt64 operators in `bridge`: one lemma over an `Op` enumeration, `decide` for the 10 instances | 0.45k → 0.1k | 1–2 d | PROOF_AUDIT N2: `decide +kernel` gave no time gain in GenBits |
| H | all | **Frame-family collapse** beyond V1/V2: `ParRunWFPres` dispatcher (46 arms, ~45 lines of 250-column lines), `ParRunCInv` (5), `ParRunSmall` (4, also the slowest module at 146 s: split per frame), `ParInvHdr/Expr2/Let` | ~0.3k | 1–2 d | low; builds got faster in V1/V2 |

Not collapsible by abstraction (judgment, not measured): `Lex2Sound`/`DsSound` (4.2k; character-class case analysis,
already `decide`-driven), `Expr/Correct` (1.4k, one induction), `bridge/Close/LoopNoCEmit`, `NokComplete` (bespoke), the
SelfHost certificate (already generated).

## 5. Is ~20:1 normal?

From memory, **unverified in this session**: seL4 ≈ 8.7k lines C → ≈ 200k lines Isabelle proof at the 2009 SOSP
paper (≈ 23:1; later versions larger). CompCert (Leroy, CACM 2009) ≈ 42k lines Coq in total with the compiler proper a small
fraction, so roughly 5–6:1 proof/spec to code, growing as passes and targets were added. CakeML: the verified compiler
is on the order of 10^5 lines of HOL4 script for a compiler of ~10^4 lines of definitions, i.e. ≲10:1 (least certain). Low-level
machine-code verification projects (Ironclad, seL4) are usually quoted at 10–30×.
Here: 111k proof lines / 6.6k running-code lines = **17:1**, or 115k / (6.6k + 2.2k reference specs) ≈ 13:1.
Reading: 20:1 is normal for "prove an imperative low-level program correct against a machine model" and high
for a compiler written in a high-level language. Reasons it lands on the high side here, not found in CompCert/CakeML:
(a) the compiler is proved at the level of its own machine-word code (`Buf = List UInt64`, fuel, numbered functions)
rather than a high-level functional definition, (b) three independent semantic targets (Sail RV, DeepMind ARM, con-leche
`Denotes`) each with glue, (c) a self-hosting certificate chain (SelfHost) and a capacity/room failure semantics
(`NoCap`, `Cap*`, `ConvX/F`) that multiplies each node theorem by the outcomes. (a) is the part abstraction cannot fix
without changing the code; (c) is where A pays.

## 6. Bottom line

Reduction of the 115k proof lines. "Likely" assumes A, B, D, E, H, part of C and F succeed; "optimistic" additionally
assumes a shared L3 framework (C at the top of its range) and F fully generated.

| scenario | what is included | lines saved | % of 115k | agent-days |
|---|---|--:|--:|--:|
| low | H (−0.3k, V1/V2 verified −0.3k are part of it), D, E at audit estimates, G, literal simproc | 3k | 3% | 6–10 |
| likely | low + A (−3.5k) + B (−0.8k) + F (−2k) + C partial (−2k) | 10–12k | 9–10% | 25–40 |
| optimistic | likely + shared L3 framework for ParInv/NumP/OwnP (−6k more) + A at its top end + F generated | 25–30k | 22–26% | 70–120 |

The verified part is −298 lines (0.3%), 15 + 11 s → 8 + 8 s. Everything else is unverified. "Likely" is my judgment from
the cluster sizes and from how much of each family's spine I saw to be shared; the largest uncertainty is C.
Risks: (1) statements used by name across stages (`prog_ok`, `gen_all`, …): keep them as corollaries, never rename;
(2) build time: generic lemmas with big `simp` sets or `grind` raised time in the one attempt (4.2); structural
abstractions (V1/V2) lowered it; the critical path is `ParRunSmall` (146 s), `Lex2Sound` (50 s), `GenRef` (38 s), and B touches
`GenRef`; (3) every area in A, B, C, D is in the Joint closure, so each step needs `lake build Joint JointLean` + `review_axioms`
(PROOF_AUDIT: 19 m 15 s); (4) F and the Run/Arm parts need the Sail and DeepMind checkouts, absent here.

**Do first (in this order):**
1. **H/V1/V2, the frame-family collapse** (done in scratch, verified, −298, faster): apply to this branch, then extend
   to the `ParRunWFPres` dispatcher and `ParRunSmall`. 1–2 days.
2. **A, the outcome-parametric E bridge.** Largest single repeated block (8.7k, 4.8k of it in clusters) and the stated
   maintenance cost in the README. Start with a 2-day spike on one node kind (`let`) across Conv/ConvX/ConvF and compare
   line count before committing 8–15 days.
3. **B + E, the mode-parametric node lemma and the emit induction principle** (GenRef `v_/t_`; bridge `*_case_*`): the same
   idea (abstract the continuation / the case list once), 7–11 days together, ≈ −1.5k. Do D (parser induction principle)
   next; it should be a real principle, not a tactic (4.2).

Do not expect a ~50k-line proof from abstraction alone: that needs changing the code style (data structures in the nano
subset, or generated code from the spec) so that the L3 layer (22.7k lines of "machine-word code = spec") shrinks, which
is a different project from this survey.

## Appendix A: V1 and V2 (what was built)

`Nano/Parser/ParRunWFStep.lean`: delete the 46 `theorem gh_<frame>` but keep `gh_prim`, `gh_mkCallN`, `gh_selfArgs`,
`gh_argCheck`, `gh_assign` (the five with hand bullets), then:

```lean
theorem gh_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome)
    (he : effF st.ctx f st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final f ∨ g1.le g2) := by
  cases f with
  | prim tl => exact gh_prim h hv he
  | mkCallN c d => exact gh_mkCallN h hv he
  | selfArgs nt => exact gh_selfArgs h hv he
  | argCheck c n => exact gh_argCheck h hv he
  | assign a sz => exact gh_assign h hv he
  | _ => ghost_auto
```

`Nano/Parser/ParRunWFInv.lean`: keep `si_argCheck, si_mkCall, si_mkCont, si_argName, si_mkLoop, si_defClose`, then:

```lean
theorem si_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (he : effF st.ctx f st.g = some g1)
    (hi : SInv st) (hb : (match f with | .prim _ | .argAtom => ∀ bd ∈ st.binds, bd.sh.isSome | _ => True)) : SInv st' := by
  cases f with
  | argCheck c n => exact si_argCheck h he hi
  | mkCall c n => exact si_mkCall h he hi
  | mkCont f n => exact si_mkCont h he hi
  | argName => exact si_argName h he hi
  | mkLoop => exact si_mkLoop h he hi
  | defClose => exact si_defClose h he hi
  | _ => dsimp only at hb; si_auto
```

(`si_prim`/`si_argAtom` fall in the last arm: their hypothesis `hb` is taken from the `match` type.) Call sites in
`ParRunWFPres`: `gh_x h hi.1 he` → `gh_all _ h hi.1 he`; `si_x h he hi` → `si_all _ h he hi trivial` (for `prim` and `argAtom` the
existing `hb` argument stays in place of `trivial`).

## Appendix B: reproducing

Toolchain: `curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0-rc3/lean-4.35.0-rc3-linux.tar.zst | tar --zstd -x`.
Scratch lakefile: one `lean_lib` with `globs` = import closure of `ParSerLen, DBPar, MainTyP, SelfOKP, OwnWF` (272 modules; a
15-line script over `import` lines), no `require`. Baseline per-module times (s): ParRunSmall 146, Lex2Sound 50, GenRef 38,
DsSound 31, ParSpecTail 24, ParRunCInv 23, ParInvHdr 21, ParInvDefs 21, ParRunWFFr 17, NdSem 15, ParRunWFStep 15.
