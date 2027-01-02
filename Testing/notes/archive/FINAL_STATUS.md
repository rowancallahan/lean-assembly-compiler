# FINAL_STATUS — the integration lines

Maintained by INTEGRATOR.

* **keep_round1_final-green**: the always-building line. Nothing is merged here before it builds.
* **keep_round1_final**: everything stacked, including work not yet ported to close-port (currently red: ALT-A's
  Close/Heads.lean, Orig.lean, Stored.lean are on close-b's names). Its own FINAL_STATUS.md lists what is stacked.
* keep_round1_final-green-f: the staging branch the last fast-forward came from.

## Green: contents

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | 635488f4 | Close/* on position names; ite/dd lifted (Ite.decX, dropHead); new tinyg |
| keep_round1_close-b | aa759627, 8ede561d | dedupRK by record equality; C1: `close_frag`/`close_prog` 5th conjunct (`encL bs` denotes), `DenotesMainV`, `encL_den_unique`; R6/C3 docstrings |
| keep_round1_pathnames | 5e51f24c | Gen/*: emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_renDom, emitXs_chk, emitXs_slice, NamesOk, Ann, Calls, MidTab |
| keep_round1_entry-src-joint, -joint2 | 5beab24e, f4a07c3c | Main/Joint*.lean + Nano/Expr/EntrySrc.lean only: no chkD, `compile ⟨src⟩`, `NoCap src`, conclusion `Finishes` |
| keep_round1_progck-alt-a3 | 15dd291 | ALT-A on close-port: Close/Names, Heads, Orig, Stored, Hd; `ProgCk0` = 7 conjuncts (closeName, hdB, heads, m, thmIn, defIn derived) |
| keep_round1_progck-alt-b-green | ecb3519 | Close/Prefix.lean (equality dedup), ShNInj.lean, RecNodup.lean (`recNames_emitXs`); ProgCkSplit.lean (alt-b-pn2 42b5cdae, adapted to `ProgCk0`) |
| keep_round1_gen-facts | 9b7910e | Gen/RenProg (`emitXs_ren_prog`, no side hypothesis), ShapeB (`emitXs_shapeB_ren`), ProgMono, EmitScope; Close/NGood, ItClosed, ItTab, LoopNoC; brings pathnames 6382cc54 (reserved ∋ instDecidableEqBool) |
| keep_round1_progck-facts, -align | 6f05eabc, b2f8e702 | ENTRY-SRC: Gen/ProgCkFacts (`emitXs_progCk_facts`, `_ev`), Close/ProgCkSuf (`SufE`, `SufOften`, `progCkE_of_suf`) |
| keep_round1_progck-alt-c-green, -greenc | 012f0a52, 4dc5c615 | ALT-C on green: Close/Avoid*.lean (13 files), ALT-B's LoopAvoid, LoopSuf; `allSuf_prog`, `avoidP_ren`, `allSuf_emitXs'`, `allSuf_emitXs_full` |

Integration files (INTEGRATOR): Close/ProgCkEmit.lean (`ProgCkE`, `progCkN_of_emit`); `progCkE_of_suf` adapted to the 4-conjunct `ProgCkE`; `ProgCk0'`/`ProgCk'`/`ProgCkN'` in
Close/ProgCkSplit.lean follow ALT-A3's `ProgCk0`; Close/Final.lean = ALT-A3's + CLOSE-B's 5th conjunct.

| keep_round1_fullok (+ -hks, -stage3; via keep_round1_fullok-green-trial fef62af0, CLOSE-PORT's merge) | 5138175… | FullOk at all large fuels for every accepted program: Close/Full*.lean, FullP*.lean (namespace Close.P), NokComplete, PdNok, FullOkMain (`fullOkEv_emitXs`); Gen/DdAll; `emitXs` additionally requires `ddAllB` (every `ite`'s decision term is the emitter's) |
| keep_round1_progck-alt-c-fullok2 | 405e9aa7 | ALT-C: loop slice, Close/FullLpMain: `lpSlice_emitXs`, `sufOften_emitXs`, `progCkE_emitXs` |
| keep_round1_nano-correct | b0e562c9 | REVIEWER: `ev_exists`, `EmittedModel`, `nano_correct`, `nano_correct_loaded`, `nano_correct_dm`, `nano_correct_sail` |
| keep_round1_nano-headline | bbe93d1c | REVIEWER: `nano_theorem`, `nano_theorem_loaded`, `nano_theorem_dm`, `nano_theorem_sail` (the owner's style: explicit binders, grouped hypotheses; = `nano_correct*`); docstrings: trust boundary, NOT STATED, SET THEORY |
| keep_round1_nano-lean2 | e9d1a5cd | ENTRY-SRC: Main/JointLean.lean only (`FrontEndOk`, `nano_correct_lean`), Joint lib root `JointLean`, NANO_LEAN.md |
| keep_round1_trust-settheory | fbf6a317 | SECOND-OPINION + REVIEWER: Testing/TRUST.md (merged with SECOND-OPINION's refresh @2629487c: status at f9ee5129) |
| keep_round1_separation3 | ef0adb8b (green 543c3de + separation) | ALT-A, owner-approved fix (c): `preludeX` + `PreOk` gain `bool_sep : (false = true) → False` (closePre: 2837 constants); Close/Sep.lean `encL_sep`; `close_frag`/`close_prog` separation conjunct; `EmittedModel.sep`, `EmittedModel.out_unique`; NOT STATED docstrings replaced; check_prelude.sh/check_theorem.sh/CheckPrelude.lean with the new pins; Real/DecodeL.lean (`decodeL_encL`) |

Halting (owner-approved Spec change, 2026-11-30) is on green: keep_round1_halt3 @9c7bf7c, see Testing/notes/HALT.md.
`StartCorrect` gains `returnInRam` / `returnAbsent`; `CompileCorrect` / `CompileRuns` (and the Loaded forms) end with
`∧ Halted machine finishState` (`Halted m s := m.step s = none`); `Finishes` carries it to `nano_correct*` / `nano_theorem*`.

Backend growth A2' (signed compare, coordinator-approved; keep_round1_backend-align, Testing/notes/BACKEND_GROWTH.md):
nano's codegen recognises `b + 2^63 < a + 2^63` and emits one signed branch (new J kind `blt`; RV `blt`; ARM `subs; b.lt`).
Statements unchanged. Interface change: `A64Sem.cmpbr` takes `c < 4 ∨ c = 11`, `condV 11` = signed `<`
(`SignedCmp.lt_flags`); rv2arm `b3 4 = 11`. Regenerated: self_S, B1/B2 (B3 = B2), Cert, SrcLink, CertArm, Expr CData/LeanC,
GA_arm, B2_arm, rv2arm binaries; root tests SelfInQuiet/SelfInPath/AuditSpace follow the +3 def shift. Native A64 encoder
(JArm) still rejects `blt` (kind 0).

A3/A4 (`/`, `%`; keep_round1_backend-divxor → -armdiv 1566a610 → -bridgediv 71056c0d, all on green): alu ops 9/10,
RV `divu`/`remu` with zero guard, ARM DeepMind `udiv` (rv2arm `blk_div`/`blk_rem`, native `n_div`/`n_rem`), bridge Close
side for ops 8–10. Sail ARM frozen at 051035f0 (see Trusted base).

**rc3 migration (green 74d23956 = merge of keep_round1_gatefix b9790bd5 and keep_round1_rc3 16233746, tree = 16233746;
final f6cd68d8).** The whole repo is on Lean 4.35.0-rc3 (root, Main, bridge, Arm/apc, Arm/model; Arm/sail frozen on
4.34.1); RV model = keep_round1_deps-rv-regen435 @ dc3e7a5e (`../deps/sail-riscv-lean-435`, MANIFEST 171/171). Owner
decisions (ROADMAP "Standing decisions"): follow con-leche's Lean version; the emitter tracks elaboration. Changes:
- UInt64 `==` elaborates via `Std.PreorderPackage.toBEq … _private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`:
  `ExprSpec.beqInstU`, EmitStr phrase, bridge `instBU`/GenIte/Close/Gen simp sets, TinyG `beq_u64_pkg` (tinyg 2892
  constants), LeanC regenerated (CData, Cert, SrcLink, self_S, B2.bin unchanged).
- Trusted `trName` folds `trComp` (Trusted base); Close `deqB` fuel 13 → 19; InferN instance fuel 40.
- `Cert.sem_C` axioms gain `Classical.choice` from rc3 core (review_axioms.txt note, TRUST.md "Axioms on rc3").
- bridge/: legacy Mini spikes (Cmp, Ite, IteNat, Final*, …, TopC) parked in non-default lib `BridgeLegacy`.
- selfhost_gate.sh step() no longer masks `set -e` (keep_round1_gatefix): gate PASS lines before b9790bd5 are not evidence.

**G5: non-tail self-recursion on fuel (keep_round1_g5, fast-forwarded to green 61e2054e).**
Testing/notes/G5_DESIGN.md, §12–§15. A fuel loop's step arm may call itself in any expression position (`f n e…`, `n` =
the fuel binder). Plain defs and mutual recursion stay out; tail self-calls stay CONTINUE. Headline statements are
unchanged.
- Trusted-definition extensions, owner-approved D4, recorded in TRUST.md (HALT):
  - `NanoMain.Sem`: depth-indexed self meaning `defMeanX`. `Sem_old`: unchanged on every program without a self-call.
  - `ParSpec.pApp`: a non-tail self-call is `CALL k (LOCAL 0 1, …)`.
  - `ExprSpec.emitSelf`.
  - `OwnSpec.defOk`: a self-call gets the zero arm's result kinds; the step's kinds must be `[]` or equal to them.
- C (self-hosted):
  - Par1: non-tail self-call. At the end of a tail self-call, a `v208` lookahead builds the CALL when an operator or
    comma follows. Deep pending operands, e.g. `(if c then f n x else y) + 1`, stay rejected: a Par1 completeness gap.
  - Own: self-call destinations and the defOk rule.
  - Gen/GenArm: unchanged.
  - Regenerated: self_S, B1.lean, B2 = B3 (559008 bytes, 4614c17f…), B2_arm, GA_arm, Cert, SrcLink, CData, LeanC.
- Acceptance: 27 programs (examples, examples_syntax, edge, align, fuzz regressions, self_S, self_A) give
  byte-identical code with the pre-G5 B2 and the new compiler. DEPFREE nk's parse is unchanged. nk's o41 rejection
  predates G5. Pending after merge: nk_fe.sh on depfree + g5.
- Proofs, all statements unchanged:
  - parser B7: Layer-2 `stepF`, ParRun*/ParInv*;
  - ownership B8: OwnP*;
  - bridge NoFuel/EmitScope/Ann/Calls: guard `ncs`, discharged from SelfOK and distinct names;
  - Cert.Asm `callsAll` (no def of C calls itself), SelfInQuiet (224 push-free defs), SelfInPath (indices +4), GenMain,
    DBPar, MainCert, AuditSpace.
- Tests:
  - G5 fuzz families in fuzz_syntax, nanogen and pargen;
  - examples/fibrec; edge/rec_deep (depth 10^6 correct, 8·10^7 → OOM status −1 on RV and A64); edge/rec_shapes;
  - G5Probe re-run on emitXs output (v1–v4, all checks true, `con-leche --verified` accepts).
- main_checks.sh fixes:
  - the axiom step imported the nonexistent `Main.Joint`;
  - fuzz_j never built `jarm_rv.bin`.

**Ops tokens `^^^ / %` (keep_round1_ops-tokens, fast-forwarded to green 69b2c534).** nano source can use BIN ops 8–10;
before, only the Lean-elaborator Expr entry reached them. Spec/ and headline statements unchanged.
- Lexer: Lex2Spec `opTable` + Lex2 `s4`/`s5`: `^^^` tag 22, `/` 24 (the `/-` opener is still checked first), `%` 25.
  Tags 22/24/25 were unused (their old `≠ && ||` meanings are never emitted), ≤ 47 (`okTag_le` holds).
- Parser: ParSpec `okTag`/`opInfo`, Par1 `y8`/`y10`, ParRun `opNext`: ops 8/9/10 at Lean precedence 58/70/70.
- Back ends: RV Gen already had 9/10. GenArm (prototype) accepted BIN 1–8 only: now `/` = `udiv` (x/0 = 0), `%` =
  `udiv` + `msub` (x%0 = x).
- Proofs: Lex2Sound (`s4'` mirror, `^`/`%` cases, 24 opTable entries, `s5_word`), ParInvBuild `op_corr`, MainTyP
  `opInfo_rng` (op ≤ 10), ParInvLook `v208_eq` (helper `kw_look`).
- Regenerated: B2 = B3 (560220 bytes, 24193bbe…), B1, Cert, SrcLink, GA_arm, B2_arm, CData, LeanC; def count 348.
  Acceptance: 30/30 programs byte-identical with the previous green B2.
- Tests: new `fuzz/prec_fuzz.py` (fuzz_lean step, `NP` default 300): unparenthesized chains over all 10 ops vs Lean
  `#eval`; seed 20261203: Lean accepts 207, nano 199, all nano-accepted chains Lean-accepted with equal values on RV and
  A64. fuzz_syntax and nanogen generate `^^^ / %`, including x/0 and x%0.
- main_checks.sh: aliases `qemu-*-static` when only the plain names exist (qfuzz.py needs them).
- MAIN CHECKS: HALT-2 container (ROOT=1): joint, leanchecker, root, selfhost, fuzz_lean, fuzz_qemu, fuzz_j and leanc
  PASS. S5: JointCloseDM (1383 jobs), its axioms, and `leanchecker --fresh` of JointCloseDM, Joint and JointLean PASS;
  `check_prelude.sh` REEXPORT=1 PASS.
- Known: nano rejects some Lean-valid forms, e.g. `7 + (b <<< 3)`. The subset stays strict.

## Green: verified

Criteria: `lake build BridgeReal`; CloseE2E (PreOk, ProgCkN, ProgCkE true on all 16 programs); `lake build Joint`;
`#print axioms` = [propext, Classical.choice, Quot.sound]; `lake env leanchecker --fresh Joint` exit 0 — from a CLEAN
`.lake/build`.

**f9ee5129** (the commit that drops the last program hypothesis), clean run in INTEGRATOR's container, build dirs deleted
first, Lean 4.35.0-rc3: `lake build Joint` pass (1031 jobs); `#print axioms` of `Joint.nano_close`, `nano_close_loaded`,
`nano_correct`, `nano_correct_loaded`, `ev_exists`, `nano_close_ck`, `nano_close_loaded_ck`, `nano_close_ckN`,
`nano_close_loaded_ckN`, `Bridge.Close.sufOften_emitXs`: each [propext, Classical.choice, Quot.sound];
`lake env leanchecker --fresh Joint` exit 0, no output; `lake build BridgeReal` pass (813 jobs);
CloseE2E: PreOk true (prelude and closePre), `ProgCkN true; ProgCkE true` on all 16 programs, no `emit failed`.
ARM (S5, Main/lakefile-arm.toml, JArmStepA local patch) at f9ee5129: `joint_close_dm`, `nano_correct_dm`,
`joint_close_sail`, `nano_correct_sail` build (1527 jobs), each [propext, Classical.choice, Quot.sound].
Self-host (slot 6) at f9ee5129: 13 targets + full root `lake build` pass, review_axioms OK.
**5d2cffd6** (f9ee5129 + `nano_theorem*`, Main/JointLean.lean, Testing/TRUST.md), clean run on PIPE-4, build dirs deleted
first: `lake build Joint` (Joint + JointLean) pass; `#print axioms` of `Joint.nano_close`, `nano_close_loaded`,
`nano_correct`, `nano_correct_loaded`, `nano_theorem`, `nano_theorem_loaded`, `nano_correct_lean`, `ev_exists`: each
[propext, Classical.choice, Quot.sound]; `lake env leanchecker --fresh Joint` exit 0 and `--fresh JointLean` exit 0
(one module per call: leanchecker refuses `--fresh` with two); `lake build BridgeReal` pass; CloseE2E 16/16, PreOk true ×2.
`leanchecker --fresh JointCloseDM` and `--fresh JointCloseSail` at f9ee5129 (S5, ARM lakefile): exit 0 each.
**9c7bf7c** (keep_round1_halt3: halting on e00c89f), clean run on PIPE-9: `lake build BridgeReal` exit 0; CloseE2E 16/16,
PreOk true; `lake build Joint` pass (1032 jobs); `#print axioms` of `Joint.nano_close`, `nano_close_loaded`, `nano_correct`,
`nano_correct_loaded`, `nano_theorem`, `nano_theorem_loaded`, `nano_correct_lean`, `ev_exists`: each [propext,
Classical.choice, Quot.sound]; `leanchecker --fresh Joint` and `--fresh JointLean` exit 0.
ARM (S5, halt3-sail = halt3 + JArmStepA patch): JointCloseDM + JointCloseSail build (1530 jobs); `joint_close_dm/sail`,
`nano_correct_dm/sail`, `nano_theorem_dm/sail` std axioms; `leanchecker --fresh JointCloseDM` / `JointCloseSail` exit 0.
Machine halting lemmas: `riscv_halts` (slot 6: full root build 859 jobs, review_axioms OK, `--fresh Nano.Main.RvTop` clean),
`armDM_halts` (Arm/apc 604 jobs, `--fresh` clean), `armSail_halts` (S5, Arm/sail 521 jobs, std axioms).
`nano_theorem_dm`, `nano_theorem_sail`: built by S5 at c42db87d (ARM lakefile, 1527 jobs, 0 errors), each
[propext, Classical.choice, Quot.sound], as are `joint_close_dm`, `nano_correct_dm`, `joint_close_sail`, `nano_correct_sail`
there; `leanchecker --fresh` on the two ARM modules was last run at f9ee5129, not at this sha.
**A2' (keep_round1_backend-align, merged to green as the merge of 9a1c77c with green 5ebf0a8)**:
- Main line at d1fa241 (PIPE-9, clean rebuild): `lake build BridgeReal` exit 0 (815 jobs); CloseE2E 16/16, PreOk true ×2;
  `lake build Joint JointLean` exit 0 (1033 jobs); the 8 `Joint.*` theorems [propext, Classical.choice, Quot.sound];
  `leanchecker --fresh Joint` / `JointLean` exit 0. After d1fa241 only Nano/Tests, fixpoint.sh/selfrun.py and notes changed.
- Slot 6 at 9a1c77c (build-slot-6-a2d): SelfInQuiet, AuditSpace, SelfInPath, SelfInWitness, CLean exit 0; full root
  `lake build` exit 0 (0 errors, 0 sorry); review_axioms OK (as pinned). Earlier a2b/a2c: SimW (`sim_blt8`), RvTarget, RvTop,
  SelfC, CExprTop exit 0.
- ARM at 36b6ada (S5, 4.35.0-rc3 + its local patches): JointCloseDM 1374 jobs, JointCloseSail 1296 jobs; `joint_close_dm/sail`,
  `nano_correct_dm/sail`, `nano_theorem_dm/sail`, `armSail_halts` std axioms; `leanchecker --fresh` both exit 0.
  Arm/apc (HALT): `C_correct_armDM`, `C_runs_armDM`, `a64DM`, `armSteps` std axioms; `leanchecker --fresh Blocks.ArmDMTop` 0.
- Self-host: B3 = B2 (fixpoint.sh, fixed at e8cb192); native_arm fixpoints, cross matrix 14×3×2, test_arm.sh 44/44.
- The merge adds only green's JArmStepA proof fix (5ebf0a8); Arm/apc `lake build Nano` after the merge: only RvTop (root-only).
con-leche (SECOND-OPINION, fresh worktree, clean build, `con-leche --verified` on the `leanexport` of each theorem) at
f9ee5129: `nano_close` accepted 41,791 declarations, `nano_close_loaded` 41,792, `nano_correct` 41,796,
`nano_correct_loaded` 41,797; `leanchecker --fresh Joint` exit 0 there too; `check_prelude.sh` (REEXPORT=1): tinyg.ndjson
reproduced, `PreludeOk` accepted (2836 constants), `PreOk` true. Earlier, at 555b8bcf: 38,117 / 38,118. Details:
Testing/TRUST.md. Not exported/checked by con-leche: `nano_theorem*`, `nano_correct_lean` (added after f9ee5129; thin
wrappers of the checked theorems, kernel- and leanchecker-checked at 5d2cffd6).

**rc3 (keep_round1_rc3, merged as green 74d23956)**:
- PIPE-14 at 9cb51abc (clean): CloseE2E 16/16, PreOk true; `lake build Joint JointLean` 1033 jobs; `Joint.*` finals std
  axioms; `leanchecker --fresh Joint` / `JointLean` exit 0. `lake build BridgeReal` failed only at FullG4 (simp set lacked
  `instBU`), fixed at fe9e558e; then BridgeReal 815 jobs, Bridge, NanoExpr, NanoC, BridgeC build (HALT, and the coordinator
  clean on rc3: 0 errors, 0 sorry).
- S5 at 9bbd92ce (clean, no local patches): JointCloseDM 1374 jobs; `joint_close_dm`, `nano_correct_dm`, `nano_theorem_dm`
  std axioms; `leanchecker --fresh JointCloseDM` and `--fresh Joint` exit 0; `REEXPORT=1 check_prelude.sh` ACCEPTED
  (2892 constants, 2500 declarations), PreOk true. JointCloseSail not built (frozen).
- Slot 6 (SLOT6-RC3b) at 9bbd92ce (deps dc3e7a5e, MANIFEST 171/171): clean full root `lake build` exit 0 (864 jobs,
  0 errors, 0 sorry); `Nano.Expr.CLean`, `Nano.Tests.SelfInQuiet`, `SelfInPath`, `AuditSpace`, `SelfInWitness` exit 0
  (674 jobs); review_axioms: only diff `Cert.sem_C` +Classical.choice, re-pinned exactly at 9cb51abc (root Lean unchanged
  since 9bbd92ce; HALT's local check there "OK: 8 theorems").
- Self-host (HALT, fixed gate): selfhost_gate.sh fix/gen/arm/cross/subset/ast all PASS (B2 unchanged, sha 5ac95b7e…;
  cross 14 sources × 3 hosts × 2 compilers); test_arm.sh 74/74 OK.
**G5 (keep_round1_g5, green 61e2054e)**:
- HALT-2 container at 4a732719, `ROOT=1 Testing/scripts/main_checks.sh` (seed 20261203), no FAIL:
  - joint: 8 `Joint.*` finals use only [propext, Classical.choice, Quot.sound];
  - leanchecker: `--fresh` Joint and JointLean exit 0;
  - root: full root build; review_axioms "OK: 8 theorems";
  - selfhost: gate PASS (cross 17 × 3 × 2);
  - fuzz_lean: 147 runs, 0 FAIL (40 G5 programs);
  - fuzz_qemu: 150 programs, no ALARM;
  - fuzz_j: 39 ok, 0 mismatches; divu/remu 344 pairs each;
  - leanc: LeanC regenerates identically; CLean builds.
- S5 at af046e24 (= 4a732719 minus the main_checks fuzz_j fix, proofs identical), clean, rc3, con-leche 3b37939f, no
  local patches:
  - JointCloseDM 1383 jobs; `joint_close_dm`, `nano_correct_dm`, `nano_theorem_dm` std axioms;
    `leanchecker --fresh JointCloseDM` rc 0;
  - Joint 1045 jobs; `leanchecker --fresh Joint` and `--fresh JointLean` rc 0;
  - `REEXPORT=1 check_prelude.sh` ACCEPTED (2892 constants, 2500 declarations), PreOk true;
  - JointCloseSail not built (frozen).
Earlier clean 5-step runs on this line: 7cd3f66b, 6bf0ed36, 555b8bcf, 85b82374.
The `ExprSpec.emit.eq_def` rejection once reported at 445450a4 was a stale incrementally built `Correct.olean`; it does
not reproduce on a clean build.

## Statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect machine startState call compiled.code inp →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMainV M inp v

theorem nano_correct (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o, ∀ compiled inp startState call,
      compile ⟨src⟩ = some compiled → NoCap src inp → StartCorrect machine startState call compiled.code inp →
      memoryNeeded compiled inp ≤ call.workLength →
      ∃ v, S.MainDenotes inp v ∧ (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

`nano_theorem` / `nano_theorem_loaded` (the headline form): `nano_correct` / `nano_correct_loaded` with every binder explicit,
the hypotheses grouped (`emitXs src = .ok o ∧ Close.PreludeOk pre envPre`; the run's premises as one conjunction),
`input` / `out` for `inp` / `v`.
`nano_correct_lean` (Main/JointLean.lean): `nano_correct` with the front-end step as the hypothesis `FrontEndOk`.

`nano_close_loaded`, `nano_correct_loaded`: `CompileCorrectLoaded machine Xp Wp compile` and one more premise
`LoaderMaps Xp Wp startState call compiled.code`.
`JointCloseDM.joint_close_dm`, `nano_correct_dm` = the `_loaded` forms at `Proven.Top.armDM`, `compileNano`
(H := `C_correct_native_release_armDM`); `JointCloseSail.joint_close_sail`, `nano_correct_sail` = the plain forms at
`Proven.Top.armSail` (H := `C_correct_native_release_armSail`).
Frozen (owner, 2026-12-02): `JointCloseSail.joint_close_sail`, `JointCloseSail.nano_correct_sail`, `JointCloseSail.nano_theorem_sail` (Sail ARM v9.4-A, `C_correct_native_release_armSail`) are proved and gated only at keep_round1_backend-divxor @ 051035f0 (S5: 1296 jobs, standard axioms, `leanchecker --fresh JointCloseSail` rc 0). ARM is proved against DeepMind only from then on (Testing/TRUST.md, "Policy").
Their hypotheses are exactly: `hemit : emitXs src = .ok o` and `hpre : Close.PreludeOk pre envPre`.

Evaluable forms at caller-given fuels `{K kf}` (kept; no `∃ kf` in the conclusion):
`nano_close_ck` / `nano_close_loaded_ck`: `hprog : Close.ProgCkE K kf o = true`;
`nano_close_ckN` / `nano_close_loaded_ckN`: `hprog : Close.ProgCkN K kf o = true` (what CloseE2E.lean evaluates).

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`. **Reached**: nothing else is assumed about the program.

How each conjunct of the old program check `ProgCkN` (and `chkD`) went:

| was a hypothesis | theorem that replaced it |
|---|---|
| `chkD o` | ENTRY-SRC `entrySrc` / `entrySrc_loaded` (via `emitXs_slice`); conclusion is the full `Finishes` |
| `(renDom o).all (∉ builtins)` | EXPR-1 `ProgAll.emitXs_renDom` |
| `closeName`, `hdB`, `progHeadsF ⊆ recNames`, `m ∈ recNames`, `thmIn`, `defIn` | ALT-A (Close/Names, Heads, Stored, Orig, Hd), derived inside `close_frag` / `close_prog` |
| `(recNames R).Nodup` | ALT-B `recNames_emitXs` |
| `shapeB`, `sigFlatB` | GEN-FACTS `emitXs_shapeB_ren`, `emitXs_ren_prog` |
| `fragThms ok`, `progOkB`, `kbOkB` | ENTRY-SRC `emitXs_progCk_facts_ev` (all large fuels) |
| `allSuf` | `Close.sufOften_emitXs` (Close/FullLpMain): EXPR-1 `fullOkEv_emitXs` from the five slices (aux/cs: CLOSE-PORT, pd: ALT-A + ENTRY-SRC, it: GEN-FACTS/EXPR-1, loops: ALT-C `lpSlice_emitXs`), ALT-B Prefix / ALT-C Avoid for the order |
| the fuels `K kf` | chosen inside (`Close.progCkE_of_suf`) |

The theorems are stated for any `(V : Type w) [SetTheory V]`, as con-leche's own `model_exists` is; con-leche has no
hypothesis-free instance of `SetTheory` (see Testing/TRUST.md, "Set theory").

What the statement still rests on, by design: `CompileCorrect` (discharged per machine in JointCloseDM / JointCloseSail),
the prelude fact `PreludeOk` (checked once on tinyg.ndjson by check_prelude.sh), and the premises of the run
(`compile ⟨src⟩ = some compiled`, `NoCap src inp`, `StartCorrect`, the two size bounds; `Ev` in `nano_close`, not in `nano_correct`).

Open items outside this file's scope: the self-host (slot-6) rebuild for EXPR-1's `ddAllB` change to `emitXs`;
`Nano/Run/JArmStepA.lean` 4.35 fix (local patch for the ARM build, see Main/ARM_BUILD.md).

## Trusted base

What a reader has to trust for `nano_theorem` / `nano_correct` / `nano_close` and their DM / Sail instances:

* Lean 4.35.0-rc3's kernel (and, independently, `leanchecker --fresh` and con-leche `--verified` on the exports above);
  the three standard axioms propext, Classical.choice, Quot.sound; no `sorry`, no other axiom.
* The definitions the statements are written in (read them): `ExprSpec.emitXs` (the front end; a source is "accepted"
  iff it returns `.ok o`), `ExprSpec.Ev` / `progOf` / `mainX` (nano's big-step semantics; a premise of `nano_close`,
  produced by `ev_exists` in `nano_correct`), `ExprSpec.NoCap`, `ExprSpec.Finishes`, `Proven.Top.StartCorrect`,
  `memoryNeeded`, `LoaderMaps`, the machine models `Proven.Top.armDM` (DeepMind AArch64) and `Proven.Top.armSail`
  (Sail ARM v9.4-A), con-leche's `Denotes` / `Model` / `Env` / `checkDecls` and the translation `Bridge.Real.tr`,
  `Close.envClose`, `Close.renameProg`, `Gen.genDef`, `Joint.DenotesMainV` / `EmittedModel.MainDenotes`.
* `Close.PreludeOk pre envPre`: a hypothesis. It is checked once, outside Lean's kernel, by check_prelude.sh on
  `Close.closePre` of Testing/denotes_real/tinyg.ndjson (con-leche accepts the list; `PreOk` evaluates to true).
* `[SetTheory V]`: the denotational half is relative to any `V` with con-leche's `SetTheory` class (an ω-chain of
  Tarski–Grothendieck universes); con-leche has no hypothesis-free instance. NOT stated: that distinct byte lists
  denote distinct sets in the model.
* Quantitative premises carried by the back end (docstring of `nano_close_ck`): inputs ≤ 2^20 bytes (`StartCorrect`),
  source ≤ 2^20 bytes (`compile`), `NoCap` (no buffer reaches 2^21 words in the reference semantics), `memoryNeeded`
  an existential bound.
* For the ARM instances: the DeepMind semantics at code-verification b0f729a and the partitioned Sail model
  (Main/ARM_BUILD.md), and the local patch of Nano/Run/JArmStepA.lean.
* Not covered by any theorem here: Lean's own elaboration of the user's source (`nano_correct_lean` states that step
  as the hypothesis `FrontEndOk`); machine halting is now covered (`Halted` in `Finishes`); a
  halt is `step = none`, which does not distinguish a clean stop from a model fault.

**Trusted-base change (rc3, owner-approved 2026-12-02): `Bridge.Real.trName`** (bridge/Bridge/Real/Tr.lean).
Before: `trName s = (splitDots [] s.toList).foldl (fun n p => .str n p) .anonymous` (every component a string).
After: `trName s = (splitDots [] s.toList).foldl trComp .anonymous`, with
`trComp n p = if p = "0" ∧ rootStr n = "_private" then .num n 0 else .str n p` and `rootStr` = the first string
component. Only the component `"0"` of a `_private.…` name becomes `Name.num _ 0` (rc3's UInt64 `==` instance is
`_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`); all other names translate exactly as before. Narrower
than "every all-digit component → `Name.num`" (`String.toNat?`/`String.all` are not kernel-reducible on rc3, and no
other numeric component occurs in the emitted names).

## Hand-off

* Branches: `keep_round1_final-green` = `keep_round1_final` (same tree) is the result. `keep_round1_final-green-b` … `-g`
  and `keep_round1_final-altc` are INTEGRATOR's staging branches; nothing on them is missing from green. They can be deleted.
* To re-verify from a bare checkout: bridge/: `lake update con-leche` if `.lake/packages` is empty, `lake build BridgeReal`,
  `lake env lean ../Testing/denotes_real/CloseE2E.lean`; Main/: `lake build Joint`, `lake env leanchecker --fresh Joint`,
  `lake env leanchecker --fresh JointLean` (one module per call). ARM: Main/ARM_BUILD.md. Always from a clean
  `.lake/build` before running a checker.
* Open, in order of weight:
  1. `leanchecker --fresh JointCloseDM` / `JointCloseSail` were run at f9ee5129 (exit 0), not after `nano_theorem_dm` /
     `nano_theorem_sail` were added (those build, std axioms, at c42db87d); ~15 min per module on S5's machine.
  2. Nano/Run/JArmStepA.lean: the 4.35 fix (keep_round1_lean435 @dec02b0) is a required LOCAL patch for the ARM build; it
     is not committed because nobody checked it on the root package's 4.34.1.
  3. Merged: HALT (9c7bf7c), ALT-A separation (keep_round1_separation3, clean 7 checks, SEPARATION.md). Then the
     shim branch keep_round1_shim-fuzz2 @0faf3ac (Testing/ only: shim fixes, shim_min, qfuzz; see SHIM_FUZZ.md).
     Open: the ARM modules need a rebuild by S5 after separation. Run the five clean steps + the slot-6 self-host targets after each.
  4. `nano_close_ck` / `_ckN` (evaluable forms) and `ProgCkSplit.lean`, `ProgCkEmit.lean`, the older `Close/Avoid*`,
     `LoopSuf.lean`, `FullPdIt` vs `FullP*` duplicates are no longer needed by the headline theorems; pruning them
     would shorten the build (BridgeReal is 813 jobs) but was not attempted.
  5. Naming: three rename schemes were merged for one clash (`Hd.lfree_*`, `NGood.lfE_*`, `ItClosed.allCE`,
     `RecNodup.closeName_isAtR`, `Names.closeName_root_Names`, `Avoid.LpOkA`); they are consistent on green, ugly.
* History caveat: early in the session a force-push was refused, so the first tip (alt-a 4a9559da, alt-c af56b9c3) is
  still an ancestor of green although its content was replaced; several later merges of branches that carried older
  copies of the same files were therefore done as "take these files" merges (noted in each commit message).

## Checks after each merge

**MAIN CHECKS (owner, 2026-12-03): the merge gate.** `Testing/scripts/main_checks.sh [WORKDIR]` (env: `SEED` default
20261203, `NV`/`NM`/`NQ`/`NJ`/`ND` fuzz sizes, `ROOT=1` slot-6 root targets here, `ARM=1` JointCloseDM here). Steps and
commands:
1. `joint`: Main/ `lake build Joint JointLean`; `#print axioms` of Joint.nano_close, nano_close_loaded, nano_correct,
   nano_correct_loaded, nano_theorem, nano_theorem_loaded, nano_correct_lean, ev_exists = [propext, Classical.choice,
   Quot.sound]. `leanchecker`: `lake env leanchecker --fresh Joint`, `--fresh JointLean`. `arm` (S5):
   `lake -f lakefile-arm.toml build JointCloseDM`, `leanchecker --fresh JointCloseDM`. `root` (slot 6): `lake build`,
   `lake build Nano.Expr.CLean Nano.Tests.SelfInQuiet Nano.Tests.SelfInPath Nano.Tests.AuditSpace Nano.Tests.SelfInWitness`,
   `Testing/scripts/review_axioms.sh`.
2. `selfhost`: `Testing/scripts/selfhost_gate.sh` (fix, gen, arm, cross, subset, ast).
3. `fuzz_lean`: `fuzz_syntax.py DIR SEED NV NM` + `lean_check.py DIR SEED`; `fuzz_qemu`: `qfuzz.py SEED NQ WORK 3`
   (REFPKG = repo root); `fuzz_j`: `FAM=gen fuzz_jarm.py SEED NJ WORK`, `divrem_j.py NA ND SEED`.
4. `leanc`: `XOUT=true lean_side.sh OUT self_S_input.txt` + `gen_leanc.py` = Nano/Expr/LeanC.lean byte for byte;
   Main/ `lake build Nano.Expr.CLean`. `nk_lean`: DEPFREE (SKIP until its checker is in the tree).
The older list below stays as the minimum per-merge build set.

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk, ProgCkN, ProgCkE true on all programs
- `lake env leanchecker --fresh Joint` (Main/)
- Main/JointCloseDM.lean: S5, Main/lakefile-arm.toml (JointCloseSail frozen at 051035f0, not rebuilt)
- Testing/scripts/selfhost_gate.sh (needs qemu-riscv64/qemu-aarch64 on PATH; symlink the -static binaries if only those
  exist) and Testing/nano/v2self/arm/test_arm.sh
- Slot 6 (root package, RV model): full `lake build`, Nano.Expr.CLean, SelfInQuiet/AuditSpace/SelfInPath/SelfInWitness,
  Testing/scripts/review_axioms.sh
