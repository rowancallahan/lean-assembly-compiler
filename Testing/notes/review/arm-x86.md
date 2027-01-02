# Review: Arm/ (DeepMind route) and Testing/x86/ (Kraken route)

Read-only review of keep_round1_integ2 @ 46e2b4b7. Nothing was built: this container has no `../deps` (no DeepMind,
Kraken or Sail checkout), so every item is from reading and grep. "Unused" means "no other use found by grep", not a
linter result. Rows are ranked within each table.

Not covered: the proof bodies of `Arm/apc/Apc/Mach.lean` (774 lines), `Blocks/A64DM*.lean`, `Blocks/K*.lean`,
`X86K/XStep.lean`, `KInst.lean`, `KDiv.lean` (headers, imports and options only); `Arm/apc/NOTES.md` and
`Blocks/NOTES.md` past their first lines; `check/*.py`; the Kraken and DeepMind models themselves.

## How the two routes line up

| layer | ARM (DeepMind) | x86-64 (Kraken) | parallel? |
|---|---|---|---|
| Spec machine | `Spec/ARM/DeepMind.lean` (44 lines, model has its own decoder) | `Testing/x86/Spec/X86/Kraken.lean` (278 lines, decoder is ours, proposal) | same shape; x86 trusts more |
| register mapping | `armMapping` in `Spec/Machines.lean` | `x86Mapping` inside Kraken.lean:40 | no (planned, X86_PLAN §5) |
| translator (nano source) | `Nano/Codegen/JArm.lean`, `JArmTop.lean` | `X86K/JX86.lean`, `JX86Top.lean` | yes, different folder |
| abstract step facts | `Nano/Run/A64Sem.lean`, `A64SemN.lean` | `X86K/XSem.lean` | yes |
| target + laws, translator proof | `Nano/Run/{NatTarget,NatImg*,JArm*,NatA,NatT}` | `X86K/{XImg,XTarget,XStep,XLaws,XTrans,XTop}` | yes, different folder |
| model-bound instance | `Blocks/A64DM.lean`, `A64DMN.lean` (`a64DMN`) | `X86K/K*.lean`, `KSem.lean` (`x86Sem`) | yes |
| proof-side machine copy | `Blocks/ArmDM.lean` (`armDM`, `obsDM`, `XD`, `WD`) + `obs_spec` lift | none: proofs use Spec's `x86K` directly | no; x86 is simpler |
| halting | `Blocks/HaltDM.lean` | inside `XRelease.lean:13` (`x86K_halts`), lemma `halt` in `M1Prog.lean` | no |
| release theorem | `Blocks/ArmDMRelease.lean` | `X86K/XRelease.lean` | yes |
| headline | `Main/JointCloseDM.lean` (3 theorems) | `Main/JointCloseX86.lean` (1 theorem) | partly |
| axiom check | 7 `Axioms*.lean` files that only print | `#guard_msgs` (M1Top, X86Probe) + grep in main_checks:122 | no |
| namespace | `Proven.Apc.Blocks` | `X86K` | no |

## 1. Things that are wrong or do not make sense

| # | where | what | fix |
|--:|---|---|---|
| 1 | `Arm/apc/Blocks/ArmBlockDefs.lean:1-3`, `check_copy.sh:2` | Header says "VERBATIM copy" of `Testing/nano/v2self/arm/ArmBlock.lean` and that `check_copy.sh` checks it. Running the script's two `sed` extractions and its `diff` (temp file in the scratchpad) gives a difference: the copy has `aluC` through `OpTab.row` and two `.blt` arms (lines ~31, 73, 93-100) that the original lacks. No gate runs `check_copy.sh` (only mentioned in `Blocks/NOTES.md:66` and an archived note). | Decide which file is the source, bring the other in line or drop the "verbatim" claim and the script. |
| 2 | `Arm/apc/README.md:20-172` | Everything under the rule describes a removed tree: "Lean 4.34.1", `check.sh`, `stage.sh`, `cut.py`, `Apc/{Frame,Msort,Call,Calls,Wide,WideDec,Opt,Stack,Emit,Emit2,AgreeAll}`, `Bridge*.lean`, `test/`, the Sail bridge tables, "What remains for ARM" (line 165). Only 6 `Apc/` files exist. The 17-line map on top admits this, but a reader still gets 150 lines of wrong file tables. | Move lines 18-172 to `Testing/notes/archive/`; keep the map. |
| 3 | `Arm/apc/Blocks/ArmDMTop.lean:6`, `ArmDM.lean:1`, `Arm/apc/lakefile.toml:28`, `Blocks/NOTES.md:1` | "Interim target: the final theorem is on Sail." Owner policy since 2026-12-02 is DeepMind only (`Arm/README.md:3`). | Delete the phrase. |
| 4 | `Arm/apc/Blocks/Base.lean:2,10`, `Imm.lean:2`, `Branch.lean:2-4`, `Mem.lean:3-4`, `Apc/Small.lean:1-2` | Headers explain lemmas by reference to `Arm/proofs/Arm/*.lean`, `BridgeBr.*`, `BridgeMem.MemRel`, "the AL6 draft"; none of these exist in the tree. `Small.lean` also says "this Lean 4.34.0 environment". | Reword to say what the lemma is, or add "(removed; ARCHIVE.md)". |
| 5 | `Main/lakefile-arm.toml:5` and `:53-55` | Line 5: per-machine proofs "stay in their 4.34.1 packages"; they are built here on 4.35.0-rc3. Lines 53-55: "The file and the Sail libs above stay in-tree"; there are no Sail libs above and `JointCloseSail.lean` is removed (`Main/ARM_BUILD.md:3-4`). | Delete both comments. |
| 6 | `Arm/apc/Blocks/AxiomsDM.lean:2`, `Arm/apc/README.md:22`, `Blocks/NOTES.md:3` | "Lean 4.34.1"; `Arm/apc/lean-toolchain` is 4.35.0-rc3. | Fix the version or drop it. |
| 7 | `Testing/x86/X86K/Read.lean:1-2` | "restated here so that the x86 files import no Nano module". `XSem.lean:10`, `XImg.lean:9-11`, `XTarget.lean:9`, `XTrans.lean:6-7`, `XTop.lean:9`, `XRelease.lean:7` import Nano modules. The reason is stale, so the file is a plain duplicate of facts in `Nano/Run/HostGen.lean` / `HostOk.lean`. | Use the Nano lemmas, or correct the header (true only for the M1 chain). |
| 8 | `Testing/x86/README.md:10`, `X86_STATUS.md:35` | `KDivM` is listed as "Kraken-bound"; its header says "(no machine)" and it imports only `X86K.XSem` (`KDivM.lean:1-3`). | List it as machine-independent, or rename (see 3.5). |
| 9 | `Testing/x86/X86K/XSem.lean`, `X86_STATUS.md:34`, `Testing/x86/README.md:10` | "the 21 abstract block facts". `KSem.lean:11-32` fills 22 fields: `map`, `ram` and 20 block facts. | Say "20 block facts (+ `map`, `ram`)". |
| 10 | `Testing/x86/Spec/X86/Kraken.lean:20-21` | Header: "every memory operand is `[base + disp32]` through a SIB byte". Lines 176-180 decode `lea r64, [rip + disp32]`, which has no SIB byte. | Add "except `lea [rip+disp32]`". It is the trusted file, so the header should be exact. |
| 11 | `Testing/x86/Spec/X86/Kraken.lean:191-206` | `x86DecodeMem` first decodes `mov r64, imm64`, which is not a memory form; its `pc` argument is only passed on, and `x86DecodeMem2` ignores it (`_pc`). | Rename (`x86DecodeTail`, `x86DecodeMem`), drop the `pc` arguments. Owner's call since it is the proposal. |
| 12 | `Testing/notes/X86_PLAN.md:43,60-61,95,107,170` | The plan still says translator `e64x`, "13 of the 16 GPRs", "`rsp` is never a J register", two scratch GPRs, a ~300-line decoder. As built: `e124`/`e126`, all 16 GPRs, J2 = rsp, xmm scratch (`X86_STATUS.md:39-42`). Only line 43 carries an "as built" note. | One line at the top: "Phase-1 plan; as built see X86_STATUS.md". |
| 13 | `Testing/notes/X86_STATUS.md:1,67` | Title names branch `keep_round1_x86-build`; the gate table is from `fb454f0`. Neither is this branch/commit. | Date the table; drop the branch from the title. |
| 14 | `Arm/apc/Blocks/A64DMN.lean:1` | "the native generator `C/GenArm.lean`"; the file is `Nano/Codegen/GenArm.lean`. | Fix the path. |
| 15 | `Arm/apc/Apc/Agree.lean:1`, `Apc/Mach.lean:1,762`, `Arm/apc/NOTES.md:1` | "PROTOTYPE" and "AlphaProof-Code" for what every other file calls DeepMind's model; `Agree` is on the release theorem's import path (`Blocks/Base.lean:5`), so it is not a prototype. | Use one name; drop "PROTOTYPE". |
| 16 | `Main/JointCloseDM.lean:2-3` | "Build it on a merge of keep_round1_close-b and keep_round1_main-dm". Stale branch instructions. (Outside my area, on the ARM route.) | Delete. |
| 17 | `Arm/README.md:12` | `Spec/ARM/Sail.lean` "intentionally not built"; fine, but `Main/lakefile-arm.toml:27` globs `Spec.+`. Not verified whether that glob then tries to build `Spec.ARM.Sail`; `main_checks` builds only named targets. | Check once with `lake build NanoSrc`; if it fails, list Spec modules by name as lakefile-x86 does. |
| 18 | `Testing/x86/X86K/M1.lean:1`, `KProbe.lean:1`, `Arm/apc/Apc/Flags.lean:1` | No header comment, unlike every other file in both areas. | Add one line each. |

## 2. Build warnings and hints visible without building

| # | where | what | fix |
|--:|---|---|---|
| 1 | 14 `Arm/apc/Blocks` files, e.g. `KMem.lean`, `KBr.lean`, `A64DM.lean`, `A64DMN.lean`, `Block.lean`, `ArmDM.lean` | `set_option linter.unusedVariables false` file-wide. It hides unused hypotheses in the `K*` and `blk_*` lemmas, which is exactly where a too-strong premise would show. The x86 files have no linter opt-out. | Remove per file, rebuild, rename unused binders to `_`. Estimate: tens of warnings, mechanical. |
| 2 | 20 `Arm/apc/Blocks` files (`Reg`, `Mem`, `Imm`, `Enc`, `Frame`, `Branch`, `K*`, ...) | `set_option linter.unusedSimpArgs false` file-wide. | Remove and prune the simp sets; lower priority (affects speed only). |
| 3 | `Testing/x86/X86K/KDec.lean:25,27,36,42,53,66,116` | `maxRecDepth 4000` file-wide and `maxHeartbeats 2000000` on 6 lemmas (case split over 16 or 16x16 registers, then `rfl`). `X86_STATUS.md:49` says this file is 30 of the 55 s. | Acceptable; scope `maxRecDepth` with `in`. A symbolic decode (as `Arm/apc/Apc/Sym.lean` does) would remove both, needs design. |
| 4 | `Testing/x86/X86K/KDiv.lean:20` | `set_option maxRecDepth 20000 in`. | Note the reason in a comment. |
| 5 | `Arm/apc/Blocks/Enc.lean:14,89` | `set_option hygiene false in` on the `mask32` and `afetch` macros; `afetch` captures `hc hp hw hx hA` from the caller by name. | Works, but brittle: pass the hypotheses as arguments. Needs a rebuild to confirm. |
| 6 | `Arm/apc/Blocks/Axioms.lean:14-67`, `AxiomsDM*.lean` | 76 `#print axioms` lines in 7 files, all inside the `Blocks.+` glob, so every `BlocksSrc` build prints them and nothing compares the output. `AxiomsDM.lean:4-5` repeats `Axioms.lean:66-67`. | One file with `#guard_msgs` on the two release theorems (as `X86K/M1Top.lean` does); delete the rest. Safe mechanical. |
| 7 | `Testing/x86/X86K/KProbe.lean:6` | `k_movrr` has no use outside its file, yet `globs = ["X86K.+"]` builds it. | Delete the file or move it to `check/`. |
| 8 | `Testing/x86/X86K/M1.lean` (`addFlags`), `M1Mem.lean` (`get_storeInt1`, `low_byte`), `M1Top.lean` (`obs_reg`, `reg_bv`) | Used only inside their own file (grep). Not necessarily dead. | Mark `private` where they are local helpers. |
| 9 | `Testing/x86/X86K/XRelease.lean:6` | `import X86K.M1Prog` is needed only for the lemma `halt`; `KBase.lean:5` imports `X86K.M1Top` for `obs_code`, `obs_data`. Not unused, but see 3.1. | |
| 10 | `Testing/x86/check/M1Bytes.lean:8` | `#eval writeM1` writes a file at elaboration time. Intended (run by `m1_native.sh:10`), outside every glob. | None; keep it out of globs. |

No `sorry`, `admit`, `native_decide`, `axiom`, `bv_decide`, `decide +kernel`, `TODO` or `FIXME` in either area (grep).
One comment-level leftover: `ArmBlockDefs.lean:100` "A2' interim: rejected until the DeepMind N/V-flag proofs exist".

## 3. Organization and extensibility

| # | what | evidence | kind |
|--:|---|---|---|
| 1 | The x86 release proof depends on the M1 demo. General lemmas live in milestone files: `halt` (`M1Prog.lean`, used by `XRelease.lean`), `ofBitVec_add` (`M1Prog`, used by `KBase`), `obs_code`/`obs_data` (`M1Top`, used by `KBase`, `KBlkM`), `cmpFlags` (`M1`, used by `KInst`), `add_ofNat` (`Read`, used by `KBase`). Move them to `Step.lean` / `KBase.lean` so `M1*` becomes a leaf example. | grep of each name across `X86K/` | safe mechanical |
| 2 | Shared, target-neutral definitions carry ARM names and x86 uses them: `JT.ArmLoader` (`Nano/Run/A64Sem.lean:74`; `XTarget.lean:23`, `XTop.lean:116,121`), `FetchX`/`GoesK` (`A64Sem.lean:25,33`; `XSem.lean:10`), the J accessor layer `e20..e24` and `e70` (`Nano/Codegen/JArm.lean`, `JArmTop.lean`; `JX86.lean:12`, `JX86Top.lean:3`), `jArmBits` (`XTrans.lean:6-7`). A fourth back end would import ARM files again. Split a neutral `Nano/Run/TargetSem.lean` (loader, `FetchX`, `GoesK`) and `Nano/Codegen/JAcc.lean` (accessors). | as listed | needs design (touches the nano source and the self-host fixpoint) |
| 3 | The two routes sit in different places for the same layers: ARM's machine-independent half is in `Nano/Run`, `Nano/Codegen`; x86's is in `Testing/x86/X86K`. Deliberate while x86 is opt-in (`lakefile-x86.toml:1-4`), but `Testing/` is a wrong home for a headline's proof. When the Spec file is accepted: `X86K/X*`, `JX86*` to `Nano/`, `X86K/K*` to a top-level `X86/` (as `Arm/apc/Blocks`). | README table rows `Arm/` vs `Testing/` | needs design (owner) |
| 4 | ARM has two machines and two permission pairs: `Proven.Apc.Blocks.armDM` / `obsDM` / `XD` / `WD` (`Blocks/ArmDM.lean:17-29,83-84`) next to Spec's `Proven.Top.armDM` / `armDMObserve` / `ArmDMExecutable` / `ArmDMWritable`, joined by `obs_spec` and `armDM_lift` (`ArmDMTop.lean:15-45`). Inside `ArmDMTop.lean` an unqualified `armDM` (line 20) is the proof-side one and line 30 needs `Proven.Top.armDM`. x86 shows the proof works directly on the Spec machine. Cheap step: rename the proof-side ones (`armDMp`). Full step: remove them (~150 uses per `Arm/apc/README.md:13`). | as listed | rename: safe mechanical; removal: needs design |
| 5 | x86 file prefixes mean something (`X*` = any machine, `K*` = Kraken) but four names break it: `KDivM` (no machine), `Step`, `Read`, `M1*` (Kraken-bound). "layer 1/2/3" appears in `KDec`, `KBase`, `KBlk1` headers and then stops. | headers | safe mechanical |
| 6 | ARM lift vs x86 lift: `armDM_lift` / `armDM_lift_runs` (`ArmDMTop.lean:28-45`) and the bodies of `C_correct_release_x86K` / `C_runs_release_x86K` (`XRelease.lean:25-36`) are the same step "add `Halted` from `HaltsAbsent`". One generic lemma `loaded_of_P (h : HaltsAbsent M)` in `Nano/Main/HaltFrame.lean` serves both and any next machine. | the four proofs destructure the same 9 / 7 tuples | safe mechanical |
| 7 | Four ARM tops, one in use: `ArmDMTop` (rv2arm), `ArmDMNTop` (GenArm, still needs `NativeTemplatesOK`; `GenArm.lean:1` says "PROTOTYPE, UNPROVEN"), `ArmDMETop` (needs `EncOKN`), `ArmDMNanoTop` + `ArmDMRelease` (the headline). Each has an `Axioms*` twin. The premise-carrying ones read like results. Put the three non-headline tops in `Blocks/Alt/` or mark the header "not the headline; premise left". | `ArmDMNTop.lean:3-4`, `ArmDMETop.lean:4-5` | safe mechanical |
| 8 | `Arm/apc/lakefile.toml:37` is a hand list of ~330 Nano modules, with `Nano.Parser.+`, `Nano.Lexer.+`, `Nano.Expr.+`, `Nano.Main.+`, `Nano.SelfHost.+` and then the same folders' modules again one by one. Every new Nano module on ARM's path needs an edit here, and the gate does not use this lakefile (`main_checks.sh:105` uses `Main/lakefile-arm.toml`). No missing module today (checked each name against the tree). | as listed | Either delete the standalone package (and `Arm/apc/lake-manifest.json`, `lean-toolchain`) or reduce the list to `Nano.+`. Needs a build to confirm. |
| 9 | Adding one x86 instruction form touches (estimate) 8 files: `JX86.lean` (emitter), `Kraken.lean` (decoder), `KDec` (decode lemma), `KInst`/`KInstM` (step), `KBlk*` (block), `XSem` (field), `KSem` (instance), `XStep`/`XImg` (use), plus `objdump_check.py`. ARM is the same count through `A64Sem`, `Blocks/{Reg,Imm,...}`, `A64DM`, `A64Inst`. Not reducible without a table-driven decoder; acceptable, but write the checklist into `Testing/x86/README.md`. | file roles from headers | doc: safe mechanical |
| 10 | `Main/JointCloseDM.lean` exports `joint_close_dm`, `nano_correct_dm`, `nano_theorem_dm`; x86 exports only `nano_theorem_x86`. Docs cite only the `nano_theorem_*` form. | file contents | Keep one on ARM or say why three. Safe mechanical. |
| 11 | `Testing/x86/X86Probe.lean` + `lakefile.toml` + `lake-manifest.json` + `lean-toolchain` are the Phase-1 probe, built by nothing in `main_checks`. It makes `Testing/x86` look like a package root, while the real build root is `Main/`. | `Testing/x86/lakefile.toml:1` | Move to `Testing/x86/probe/` or delete. Safe mechanical. |

## 4. Soundness and trust risks (with evidence only)

| # | where | risk | suggested action |
|--:|---|---|---|
| 1 | `Testing/scripts/main_checks.sh:97-115` vs `:122` | The ARM step builds `JointCloseDM` and runs `leanchecker --fresh` but never compares the printed axioms of `nano_theorem_dm` with the standard three; the x86 step does (`grep -q` at 122). An extra axiom entering the ARM route would pass the gate. | Add the same `grep -q` for `nano_theorem_dm` (and for the other two if kept). |
| 2 | `Testing/scripts/main_checks.sh:45` | The stray-file check lists `Arm Nano bridge Main Spec`, not `Testing/x86`. `lakefile-x86.toml` globs `X86K.+` and `Spec.X86.+` from there, so an untracked `.lean` file under `Testing/x86/{X86K,Spec/X86}` would be built and could shadow or add to the checked set unnoticed. | Add `Testing/x86` to the list. |
| 3 | `Testing/x86/Spec/X86/Kraken.lean:94-216` | The decoder is trusted and hand-written (28 forms). I re-read each form against the Intel encoding: ModRM `reg`/`rm` roles for `01/09/21/29/31/39/89`, `0F AF`, `0F B6`, `88`, `8B/89/8D`; `/4 /5` for `C1`, `D3`; `/7` for `81`; `/3` for `F7`; `/4` for `FF`; VEX `C4` bytes for `vmovq` (R-bar fixed to 1, B-bar inverted at line 103). I found no mismatch. This is one more reading, not a proof; the tests in `check/` remain the evidence. | None beyond owner review. |
| 4 | `Kraken.lean:17-18` | "every 1-64-bit value and every flag combination is some `from_hash` image" is a claim about Kraken's `NondetSupportingType.from_hash`. The statement "a run exists for every resolution" depends on it. I could not check it (no Kraken checkout here) and found no lemma for it in `X86K/` (grep `from_hash`: none outside the Spec file). | State it as a lemma for the types used (`Bool`, the flag record), or weaken the header sentence. |
| 5 | `Kraken.lean:236-239` | `x86Resolve` passes all three `require_*_access` checks and maps every other effect to `none` with a catch-all. Passing access checks means the machine has no W^X: a store to a `dmem` byte that is also code changes `dmem` but `observe` keeps showing the code byte (lines 256-259). Sound for the theorem as stated because `X86Writable` (line 275) excludes code addresses and `LoaderMaps` is a premise, but it is a weaker loader contract than ARM's (`ArmDMWritable` is the model's own permission). | Say this in TRUST_READ's x86 section. |
| 6 | `Kraken.lean:49` | `kept := [3, 4]` (rbx, rsp): the compiled code clobbers rbp and r12-r14, which SysV callers expect preserved. Documented at lines 37-39; correctness on real hardware then rests on the untrusted trampoline in `shim_x86.c`. ARM's mapping has no such gap noted. | Keep visible in TRUST_READ; already in X86_STATUS:39. |
| 7 | `Arm/apc/Blocks/ArmBlockDefs.lean` (row 1.1) | Not a soundness hole (these are proof-side definitions, and the headline goes through `JArm`, not rv2arm), but the "verbatim, checked" claim is the kind a reader relies on, and it is false today. | As 1.1. |

No evidence found of a hole in either headline: both release theorems are stated on the Spec machine
(`ArmDMRelease.lean:8-9`, `XRelease.lean:25`), both headlines are direct applications of `Joint.nano_theorem_loaded`
(`JointCloseDM.lean:68-69`, `JointCloseX86.lean:25-26`).
