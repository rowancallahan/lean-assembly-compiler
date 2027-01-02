# Review: Spec/ and Main/ (area `spec-main`)

Branch keep_round1_integ2 @ 46e2b4b7, read-only. Nothing was built: `bridge/.lake/packages` (con-leche) and
`../deps` (Sail RV, DeepMind, Kraken) are absent in this container, so every "warning" below is read from the
source, not from a build log, and is marked (estimate) where the linter behaviour is my guess.
Covered: all 12 root-built Spec files' headers, in full `Top`, `Alloc`, `Machines`, `RiscvMachine`, `Loader`,
`Implements1`, `Riscv`, `ARM/*`, both READMEs; all of `Main/*.lean`, the three lakefiles, `README.md`, `ARM_BUILD.md`;
the head of `Side/Corollaries/Joint.lean`. Not covered: bodies of `Spec/{Code,ArrCode,Tree,Ty,Encode}.lean` (headers
and grep only), `Side/Corollaries/Joint.lean` past line 30, ROADMAP beyond a grep, the json package files.
`sha256sum -c Spec/FROZEN.sha256`: all 16 files OK. No `sorry`, `axiom`, `set_option`, `native_decide`, `TODO`,
`FIXME` in Spec/ or Main/ (grep).

Spec/ rows are suggestions for the owner; nothing there was edited.

## 0. Do Main's theorems say what README / TRUST_READ claim?

Yes for the shape, with four gaps a reader should know.

| # | Claim | What the code says | Evidence |
|---|---|---|---|
| 0.1 | README MAP: every such run "ends with an output `out`, main denotes `out` in `S`, and the machine writes it" | The machine half is conditional: `out.length ≤ call.outputLength → ∃ finishState, Finishes …`. If `out` does not fit, the theorem says nothing about the machine. README drops this condition | README.md:27-29 vs Main/Joint.lean:318-319 |
| 0.2 | README line 10: "C is proved correct against Sail RISC-V" as part of the headline | No Lean theorem states `nano_theorem` on `riscv`. `Joint.nano_theorem` takes `H : CompileCorrect machine compile` as a hypothesis; `C_correctLO` lives in the root package and is never applied to it in one environment (grep for `nano_theorem` outside Main: no hits). ARM and x86 have that instance (`nano_theorem_dm`, `nano_theorem_x86`); RISC-V is two theorems joined by the reader. TRUST_READ says so ("Roots: the TYPE of `Joint.nano_theorem` … and the TYPE of `C_correctLO`"); README and Main/README ("plug it into `Joint.nano_theorem` as `H`") do not make it plain | Main/Joint.lean:7,309-310; Main/README.md:18-19; TRUST_READ.md:7-8 |
| 0.3 | "the one prelude fact `Close.PreludeOk`" | It is a hypothesis of every headline, never a Lean theorem; it is established by running `Testing/denotes_real/check_prelude.sh` (an executable check outside the kernel). Stated in the docstrings; the tinyg hash prefix f5f477aa0732be0b matches the file | Main/Joint.lean:67-70; bridge/Bridge/Close/Final.lean:349 |
| 0.4 | `V` with `[SetTheory V]` | No `instance … SetTheory` exists anywhere in the repo (grep), so no headline is ever instantiated at a concrete `V`. The machine conclusion sits under `∃ S : EmittedModel V …`, so it is also only available given such a `V` (the model-free machine half is `entrySrc`). Documented at Joint.lean:303-305 | Main/Joint.lean:258,303-305,313 |

TRUST_READ line numbers for Joint.lean (26, 209, 227, 297) and `PreludeOk` (346, docstring start) are correct.
Main/README's count "proof 5 files, 652 lines" is correct (339+121+73+30+89).

## 1. Things that are wrong, stale or misleading (ranked)

| # | Sev | Finding | Evidence | Fix |
|---|---|---|---|---|
| 1.1 | high | `memoryNeeded`'s Spec docstring describes something the compiler does not do. Spec says a compiled program "reports the memory events of its abstract run; `memoryNeeded` is the most cells in use at any point". `compileC` reports one synthetic event: `cellSize = 1`, `events inp = [.alloc (spaceC text inp)]`, where `spaceC` is the noncomputable least-sufficient work size `Msp`. `MemEvent.free`, `inUse`, `peak` do no work; `AllocSpec`, `Inside` have no user outside Spec and `Nano/Base/Compiler/AllocSpec.lean` | Spec/Alloc.lean:13-15,42-44,52-54; Nano/Main/Compile.lean:57-66; Nano/Run/RunsDef.lean:48 | Owner: reword the Spec header to "a number the compiler defines; pinned by `CompileRuns` (flag ⇔ `workLength < memoryNeeded`)", or replace `events/peak` by a plain `space : List UInt8 → Nat` field. Needs design |
| 1.2 | high | The three texts on `memoryNeeded` disagree: Joint says "`spaceC`, an existential bound, not a computed one"; Compile.lean says "EXPLICIT, the exact threshold"; Spec says "peak cells in use" | Main/Joint.lean:94; Nano/Main/Compile.lean:57-58; Spec/Alloc.lean:14 | One sentence, used in all three: "least work size that suffices; noncomputable; bounded by `Msp_le`" |
| 1.3 | high | `StartCorrect.returnAbsent`: no byte is loaded at the return address, and the finish state is `Halted` (`step = none`). So the statements cover a run that ends by failing to fetch at `ra`, not a return into mapped caller code. On `riscv`, `step = none` also means "the next step is not a normal retire" (a trap), not that the Sail machine stops. Both are documented in place, but "returns to the caller" in the Alloc header reads stronger | Spec/Top.lean:28-29,91-93; Spec/Alloc.lean:4-10,128,151; Spec/RiscvMachine.lean:31-34 | Owner: add "(the return address must be unmapped: the run ends there)" to the `CompileCorrect` docstring and to README MAP |
| 1.4 | med | Spec/ARM/README.md is largely stale: `Arm/sail`, `Arm/gen`, `Arm/model`, `Testing/notes/SPEC_ARM.md` do not exist; it lists `ArmSail.C_correct_armSail` as a top theorem; it says the code is "C → RISC-V → `rv2arm`" while the headline uses `C_correct_native_release_armDM` with `compileNano`; the build line names `Arm/sail` | Spec/ARM/README.md:9-12,21,26,31-32; Main/JointCloseDM.lean:35 | Owner: rewrite for DeepMind only, point Sail to ARCHIVE.md (needs re-freeze) |
| 1.5 | med | Spec/README.md says `armSail` is "built by `Arm/sail`"; that folder was removed. Root lakefile and spec_check.sh say Sail.lean is intentionally unbuilt | Spec/README.md:7; lakefile.toml:8-9 | Owner: "kept, hash-pinned, not built" |
| 1.6 | med | Spec/ARM/Sail.lean is frozen but compiled by nothing, so its hash pins text that may no longer typecheck | Spec/ARM/Sail.lean:5; lakefile.toml:8-10 | Owner: move to the archive or mark "unbuilt" in the file header |
| 1.7 | med | Spec/Alloc.lean header: "Moved here from `Compiler/AllocSpec.lean`", "see `Compiler/AllocSpec.lean`", "kept for compiler #1's existing theorems" (compiler #1 is removed), and "`CompileCorrect → CompileCorrectWeak` … (below)": the proofs are in `Nano/Base/Compiler/AllocSpec.lean:11-23`, not below | Spec/Alloc.lean:2,11-12,104-105 | Owner: fix the path; say whether the `Weak` forms still have a user (the only user is that file) |
| 1.8 | med | Doc numbering in Alloc: the list defines (1)-(4); the docstrings of `CompileRuns`/`CompileCorrect` cite "(5) the finish state is Halted", which the list lacks | Spec/Alloc.lean:97-103,111-112,130-131 | Owner: add (5) to the list |
| 1.9 | med | Main lakefiles: "(keep_round1_main)" and "the per-machine compiler proofs stay in their 4.34.1 packages". Everything is on 4.35.0-rc3, and ARM/x86 proofs are built by these lakefiles | Main/lakefile.toml:1-4; Main/lakefile-arm.toml:2-5 | Replace by the current sentence from Main/README.md:3-5 |
| 1.10 | med | lakefile-arm.toml tail: "JointCloseSail … The file and the Sail libs above stay in-tree"; neither the file nor any Sail lib is in the tree or above | Main/lakefile-arm.toml:53-55 | Delete the three lines (ARM_BUILD.md:3-4 already says it) |
| 1.11 | med | JointCloseDM.lean header is branch history: "counterpart of keep_round1_main-dm's `JointDM.joint_dm`. Build it on a merge of keep_round1_close-b and keep_round1_main-dm". It also leads with `nano_close_loaded` although the file's headline is `nano_theorem_dm` | Main/JointCloseDM.lean:1-4 | Rewrite like JointCloseX86.lean:1-4 |
| 1.12 | med | Dead doc links from Main: `Testing/notes/REVIEW.md` (C3, §SetTheory instance) does not exist anywhere; `FINAL_STATUS.md`, `SEPARATION.md`, `EXPR.md`, `NANO_LEAN.md` are under `Testing/notes/archive/`; `check_prelude.sh` is cited without its path (`Testing/denotes_real/`) | Main/Joint.lean:69,77,89,251,305,307; Main/JointLean.lean:4,13; Main/JointCloseDM.lean:13 | Fix paths; REVIEW.md needs a real target (TRUST.md?) |
| 1.13 | low | Joint.lean header lists RISC-V and ARM instances, not x86 | Main/Joint.lean:6-8 | Add the x86 line |
| 1.14 | low | Spec/Code.lean and ArrCode.lean point to `Proven/Compiler.lean`, `Proven/Words.lean`, `Proven/ArrExp.lean`, `Proven/Arr.lean`, `gen_arr.py`; no `Proven/` folder exists | Spec/Code.lean:2; Spec/ArrCode.lean:2-3 | Owner: update or drop |
| 1.15 | low | Spec/Riscv.lean `Implements` is labelled "OLD … kept because existing theorems are stated with it"; no file outside Spec uses `Implements` or `calleeSavedKept` (grep -w) | Spec/Riscv.lean:55-57,63-68 | Owner: remove or correct the reason |
| 1.16 | low | ROADMAP: "the source bound 2^20 is Spec/Top.lean:76". Line 76 is `codeLoaded`; the input bound is `inputSmall` at :79; the source-text bound is in `compileC` | ROADMAP.md:127; Spec/Top.lean:79; Nano/Main/Compile.lean:66 | Fix the reference |
| 1.17 | low | Joint.lean:90 notes the premise `inp.length < 2^64` of `nano_close*` is redundant given `StartCorrect.inputSmall`, yet 6 statements keep it | Main/Joint.lean:53,90,104,124,144,165,185 | Drop the premise (derive as at :268) or drop the remark |
| 1.18 | low | JointLean header calls `FrontEndOk` "NOT proved … measured per program (run_check.py …)". No script or gate constructs a `FrontEndOk` or uses `nano_correct_lean`; the design note is archived as PAUSED | Main/JointLean.lean:12-13; Testing/notes/archive/NANO_LEAN.md:1 | Say "paused; no gate checks `FrontEndOk`" in the header and in Main/README |

## 2. Build warnings / noise visible statically

| # | Finding | Evidence | Fix |
|---|---|---|---|
| 2.1 | `#print axioms` left in two proof files (4 commands). The x86 gate greps the build log for it; the ARM gate does not assert the DM output at all (only `leanchecker`), unlike the plain gate, which generates its own `Ax.lean` | Main/JointCloseDM.lean:37,53,71; Main/JointCloseX86.lean:28; main_checks.sh:59-69,112-113,122 | Remove from the sources; have `s_arm` and `s_x86` generate an `Ax.lean` as `s_joint` does and assert the three axioms for `nano_theorem_dm`. Safe mechanical |
| 2.2 | Unused binders (estimate): `obtain ⟨K, kf, hE⟩` never names `K`; `fun compiled inp … s call …` never names `compiled`, `s`, `call` | Main/Joint.lean:61,130,151,191,265,267,285,287 | `⟨_, kf, hE⟩`, `fun _ inp v _ _ …`; confirm against a build log first |
| 2.3 | `lake build NanoSrc` (the lib as a whole) cannot succeed in the plain and ARM lakefiles (estimate): `globs = ["Nano.+", "Spec.+"]` claims `Spec.ARM.Sail` (imports `Armv9.Fetch`, absent everywhere) and, in the plain file, `Spec.ARM.DeepMind` and `Spec.Riscv*` (models absent there). Only import-driven targets work. The x86 lakefile already lists the Spec modules by name | Main/lakefile.toml:21; Main/lakefile-arm.toml:27; Main/lakefile-x86.toml:21-22,34 | Use the explicit list (plus `Spec.ARM.DeepMind` for ARM) in all three |
| 2.4 | `--tstack=400000` is set at package level and again on `Side` in the plain lakefile, per-lib in the ARM/x86 ones | Main/lakefile.toml:7,39 | Drop the `Side` duplicate |
| 2.5 | `defaultTargets` differ: `Joint` (plain, ARM) vs `X86K` (x86), so a bare `lake -f lakefile-x86.toml build` does not build the x86 headline; the header comment also says `build X86K` | Main/lakefile-x86.toml:1,6 | `defaultTargets = ["Joint"]` (roots already include `JointCloseX86`) |
| 2.6 | The `Side` lib is built by no gate (grep `Side` in Testing/scripts: no hit), so `Side/Corollaries/Joint.lean` can break silently | Main/lakefile.toml:35-41 | Add `lake build Side` to step 1 or delete the file (it is recoverable from git) |
| 2.7 | Wide `open` lists copied between files; `Bridge.ModelExists2`, `ParSpec`, `NanoMain` are probably not all needed in the 30-line x86 file (estimate; no warning is emitted for this) | Main/JointCloseX86.lean:9; Main/JointCloseDM.lean:9 | Trim when next touched |

No `set_option`, no linter switches, no deprecated-API use found by grep in Spec/ or Main/.
Unused imports: none confirmed. `Spec/ARM/*.lean` import both `Spec.Top` and `Spec.Machines` (Top already imports
Machines; harmless, Spec/ARM/DeepMind.lean:3-4).

## 3. Organization / extensibility

| # | Finding | Evidence | Kind |
|---|---|---|---|
| 3.1 | The conclusion of `CompileCorrect` is written out three times (`CompileCorrect`, `CompileCorrectLoaded`, `Finishes`) and the `CompileRuns` one twice. `Finishes` is outside Spec although every headline is stated with it. Define `Finishes` (and a `RunsReport`) once in Spec and state the four `Compile*` props with them | Spec/Alloc.lean:140-151; Spec/Loader.lean:29-39; Nano/Expr/EntrySrc.lean:12-21 | needs design (Spec change, owner; already on ROADMAP:39 "move the statement definitions into Spec/") |
| 3.2 | `CompileCorrectLoaded` duplicates `CompileCorrect` for one extra premise; every generic theorem in Joint.lean therefore exists twice (12 theorems, 6 pairs). Putting the loader premise into the machine (an extra `Machine` field, or `X = W = fun _ _ => True` for `riscv`) would halve Joint.lean and Loader.lean | Main/Joint.lean:44-192,254-337; Spec/Loader.lean:19-59 | needs design |
| 3.3 | The 9-line model clause (`∃ M …, CvalParams M ∧ (∀ d ∈ renameProg o …) ∧ ∀ compiled …`) is repeated verbatim in 7 statements. `EmittedModel` already packages it; state `nano_close*` with `EmittedModel` or one `def` for the run clause | Main/Joint.lean:49-58,100-109,120-129,140-149,161-170,181-190; Main/JointCloseDM.lean:24-34 | safe mechanical |
| 3.4 | One result, three names and two helper tiers: `nano_close_ckN` → `nano_close_ck` → `nano_close`, then `nano_correct`, then `nano_theorem`. `nano_correct` does not use `nano_close`; the `_ck/_ckN` forms have no user outside Joint.lean except through `nano_close` (grep). Move `nano_close*` (lines 42-192) to `Side/`, keep `ev_exists`, `EmittedModel`, `nano_correct*`, `nano_theorem*` (about 150 lines) | Main/Joint.lean:42-192,265-266; main_checks.sh:59; Testing/denotes_real/check_theorem.sh:4 | safe mechanical (update FINALS and check_theorem.sh default) |
| 3.5 | File and theorem names lag the headline: files `JointClose{DM,X86}.lean` and `joint_close_dm` are named after `nano_close`; the DM file has three theorems, the x86 file one; namespaces `JointCloseDM`, `JointCloseX86` vs `Joint` | Main/JointCloseDM.lean:8,21,40,56; Main/JointCloseX86.lean:8,13 | safe mechanical (rename to `Nano{DM,X86}.lean`; keep only `nano_theorem_*`) |
| 3.6 | Adding a machine touches: a Spec machine file, `Main/lakefile-<m>.toml`, `lake-packages-<m>.json`, `JointClose<M>.lean`, a `main_checks.sh` step, Main/README, README, TRUST_READ. The three lakefiles repeat the con-leche rev and the NanoSrc/BridgeSrc blocks | Main/lakefile.toml:11-28; lakefile-arm.toml:11-35; lakefile-x86.toml:10-42 | safe mechanical: a gate line asserting the three revs (and bridge's) agree; needs design: one lakefile with optional requires |
| 3.7 | Spec holds files the headline does not reach: `Tree.lean` and `Ty.lean` have no importer at all; `Code.lean`, `ArrCode.lean` are imported only by `Nano/Base/{Compiler,Riscv}` (older back end); `Implements1.lean` is imported by `RiscvMachine.lean` only to reach `Spec.Riscv` (`St`, `Cfg`). TRUST_READ reads 21 of 88 lines of Riscv.lean. A reader cannot tell headline Spec from legacy Spec | grep `^import Spec.*`; TRUST_READ.md:399 | needs design (owner): split `Spec/` into headline (`Top, Machines, Alloc, Loader, RiscvMachine, Cfg/St, ARM/DeepMind`) and `Spec/Legacy/`; make `RiscvMachine` import `Spec.Riscv` directly |
| 3.8 | Namespaces `Proven`, `Proven.Top`, `Proven.Top.Alloc` (and package name `proven`) label definitions, not proved things; `LoaderMaps` and `CompileCorrectLoaded` sit in `…Top.Alloc` though they are not about allocation | Spec/Top.lean:4; Spec/Loader.lean:6; lakefile.toml:1 | needs design (large rename; low value alone) |
| 3.9 | The proposed x86 machine file lives in `Testing/x86/Spec/X86/Kraken.lean` under the module name `Spec.X86.Kraken`, which forces the explicit Spec list in the x86 lakefile | Main/lakefile-x86.toml:19-26 | resolved by the owner's review; no action here |
| 3.10 | `RegisterMapping` uses bare register numbers; `riscvMapping.status = inputAddress = 10`, `outputLength = inputLength = 11` are intended but uncommented, and `armMapping.kept` contains 31 (sp) with a comment only on `workTop` | Spec/Machines.lean:18-39 | safe mechanical (comments; owner) |

## 4. Soundness / trust risks (with evidence only)

| # | Risk | Evidence | Assessment |
|---|---|---|---|
| 4.1 | Vacuity through `memoryNeeded`: the premise `memoryNeeded compiled inp ≤ workLength` uses a number the compiler itself supplies (`CompiledA.events`). `CompileCorrect` alone would hold for a compiler that reports an unreachable number | Spec/Alloc.lean:47-54,139; Nano/Main/Compile.lean:66 | Mitigated, not removed: `CompileRuns` (flag ⇔ `workLength < memoryNeeded`) is proved for the same `compile` on RISC-V (`C_runsO`, Nano/Main/RvTop.lean:49), ARM (ArmDMRelease.lean:12) and x86 (XRelease.lean:32), and `Msp_le` bounds it. But no `Joint` headline mentions `CompileRuns`, so the headline by itself does not show non-vacuity. Suggest citing the `C_runs*` theorem next to each instance |
| 4.2 | RISC-V headline is not one kernel-checked statement (0.2) | as 0.2 | Gap between prose and theorems. Both packages are on 4.35.0-rc3 now, so a `lakefile-rv.toml` + `JointCloseRV.lean` (3 lines, like x86) would close it; cost is building the Sail RV model in Main (estimate: large) |
| 4.3 | `PreludeOk` and `SetTheory V` are standing hypotheses (0.3, 0.4) | as above | Documented; keep them in README's first paragraph, not only in docstrings |
| 4.4 | `Spec/ARM/Sail.lean` is frozen but unbuilt (1.6); the x86 machine is outside the frozen set, and `x86K.configured := True` per TRUST_READ:89, so `StartCorrect.configured` is empty there | Spec/FROZEN.sha256:3; TRUST_READ.md:89 | x86 is declared opt-in and pending review; no further risk found in my area |
| 4.5 | ARM gate does not assert the axiom list of `nano_theorem_dm` (2.1) | main_checks.sh:97-115 | `leanchecker --fresh` replays the proof but does not reject an added `axiom`; the plain and x86 steps do assert. Small fix |
| 4.6 | `nano_correct_lean` could be read as linking to Lean's elaborator; its first conjunct only restates `FrontEndOk` for `m`, and `FrontEndOk` is never established (1.18) | Main/JointLean.lean:95-119 | No unsoundness; risk is over-reading. The header says so; Main/README.md row should too |

No unsound construct found in Spec/ or Main/: no `axiom`, `sorry`, `unsafe`, `native_decide`, `implemented_by`.
`observe` reading missing registers as 0 (Spec/RiscvMachine.lean:24-27) is harmless here because `Cfg.present`
(Spec/Riscv.lean:25-28) and `configured finishState` force the named registers to exist.
