# Nano/Run — map

* J, the abstract jump machine Gen's code runs on: `Call`, `CallA`, `Expr`, `Templates`, `Heap`, `Loop`, `NdSem`.
* Exactness (Gen's words = templates): `ExprExact`, `CallExact`, `MachExact`, `NdCG*`; encoders `Bridge`, `TmGood`.
* Safe-run layer (used by the top theorems): `JLay`, `SafeRun`, `EVS*`, `CapNode`, `CapProg`, `StartSafe`, `GenRunS`.
* Exits and bounds: `RoomRun`, `Cap*`, `SemCases`, `RunsDef`, `RunsShift`.
* Targets: `Target` (`JTarget`), RISC-V `RvTarget`/`RvEnc`/`SimW`/`SimX`/`RvStep`; ARM via rv2arm `ArmTarget`/`ArmRA*`/
  `ArmEnc*`/`A64Sem`; native ARM `A64SemN`, `NatA/`, `NatT/`, `JArm*`, `ArmNat*`, `Nat*`.
* Host contract: `Host*`. Entry points for `Nano/Main`: `GenRunS`, `Host*`, the general lift `JT.gsim` (`GTarget.lean`).
* Kind: **proof, except 13 files that a reviewer of the statement must read** (next section). The J machine,
  templates, encoders and target interfaces here are definitions FOR the proof; the running code generator is
  `Nano/Codegen/Gen.lean`. `ArmEnc` holds the rv2arm block table (tied to rv2arm's Lean model in `ArmRA*`); `A64Sem` /
  `A64SemN` are the step facts a model must prove (hypothesis structures).

| what | files | lines |
|---|--:|--:|
| all `.lean` files | 131 | 25,049 |
| of these, files with definitions in the statement's closure | 13 | 1,402 |

Measured with `find Nano/Run -name '*.lean' | wc -l` and `find Nano/Run -name '*.lean' | xargs cat | wc -l`; the second
row is `wc -l` over the 13 files listed below (whole files).

## Files inside the statement (the work bound)

The headline's out-of-memory clause speaks about `memoryNeeded` (`Spec/Alloc.lean`). For `compileC` it is
`spaceC x inp = max 16 (Msp p inp)` (`Nano/Main/Compile.lean`), and `Msp` is defined in this folder:
`Msp` → `thr` → `GoodU` (`RunsDef.lean`) → `RS` (`RunsShift.lean`) = `semAtF` (`Nano/SelfHost/Bridge/SemX.lean`) at
the position table `pcOf` (`NdTop.lean`). `semAtF` is the kinded J-level semantics of a program, built on the node
semantics of this folder. So the meaning of the bound is "the least work size with which this J-level semantics does
not run out of room" (a non-computable least-search, `lfind` under `open Classical`), not a statement about the source
language alone. A reader who wants to know what the bound is must read these definitions.

`Testing/notes/TRUST_READ.md` (appendix "compileC body", measured by `Testing/scripts/trust_closure.sh`) lists the
Run files that hold declarations of this closure. They are 13: `NdSem`, `NdProg`, `HeapEV`, `EVX`, `EVXP`, `EVXL`,
`EVXT`, `EVXC`, `EVXF`, `RunsDef`, `RunsShift`, `Call`, `NdTop`. TRUST_READ counts 276 declaration lines in them (its
table gives the per-file numbers); the rest of each file is proof. All 13 are in the import closure of `RunsDef`
(checked by following the `import` lines). Outside this folder the same closure needs `SemX.lean` and `inpW`
(`Nano/SelfHost/Bridge/MainBridge.lean`).

Not in the statement: everything else here, including the encoders, the safe-run layer and the targets. The theorems
`Msp_le` (`Msp p x ≤ R + 30` for every work size `R` that always suffices) and `lt_room` / `no_room` (`RunsDef.lean`) are proofs about the
bound, not part of its definition.

# Details

**What it does.** The bridge from Gen's emitted code to a machine run. Input: Gen's words for a parsed program
(`Nano/Codegen`; here: words = templates). Output: every safe J run of those templates is a run of the target machine
(`JT.gsim`), lifted to the host contract (`Host*`), used by `Nano/Main/TopOn.lean` (`C_correct_on`, `C_runs_on`).

**Files, by layer.**
* J and templates: `Call`, `CallA`, `Expr`, `Templates`, `Heap`, `Loop` (the IR `CallProbe.J`, Gen's templates, plain
  `Star` runs of the leaf templates); `NdSem` (a node's J template; `ldN` / `ldW` = the leaf operands that Gen pushes as one group, `Grp` = the group's template); exactness `ExprExact`, `CallExact`, `MachExact`,
  `NdCG*` (Gen's words = `template.map encG`); `Bridge`, `ExprBridge`, `TmGood` (encoders, `GoodX`).
* Safe-run layer (the one the top uses): `JLay` (`LayW`, `SafeX`, `SStarX`), `SafeRun` (leaf runs as `SStarX`),
  `EVSDefs`…`EVSLoop` (contracts `EVHwS`/`EVHtS`/`DefXS` and the success fragment rules), `EVSRun` (`RunCxS`),
  `CapNode` (outcome contracts `EVO`/`EVOt`/`DefO`, node theorem `runVO/runTO/runLO`), `CapProg` (`progRunO`),
  `StartSafe`, `StartAllS`, `GenRunS` (whole program). Releasing prims (SCALAR_FREE.md, `bsize e` / `bget e i` with a non-LOCAL
  operand restore the heap top): `Rel` (`relP`, semantics `relS`, heap image `relH`, templates `restT`), `EVSRel` (success contract
  `freeX`), `EVSRelF` (failure contract `freeCap`).
* A group of leaf operands (one room check): `GrpRun` (`grpX` success, `grpCap` failure, `svLF_ld`: same semantics as one push per word).
* Exits: `RoomRun` (out of room → stub word 1), `CapRun`, `CapNode`, `CapProg`, `CapStart` (buffer cap → stub 6),
  `SemCases`, `RunsDef`, `RunsShift` (exact work bound).
* Plain layer (`EVX*`, `HeapEV`, `ExprEV`, `NdRun`, `NdDef`, `NdProg`, `NdTop*`, `StartRun`, `GenRun`, `GenMain*`):
  semantics (`SemW`/`SemT`, `loopS`, `semAt`), side conditions (`OkV/OkT/OkL`, `DefOK`) and helpers shared by the
  safe layer. No tail/loop/node/def/program run theorem lives here any more (they were only consumed by a conjunct
  `gen_runS` discarded).
* Targets: `Target`, `RvTarget` (+ `SimW`, `SimX`, `SimXB`, `RvStep`, `RvEnc`), `ArmTarget` (+ `A64Sem`, `ArmEnc*`,
  `ArmRA*`), host lift `HostOn`, `HostGen`, `HostOk`, `HostOom`; `NoW`, `JNorm`. `Target.lean` also holds `ObsMem` / `ObsRel`, the observation fields shared by the four J ↔ machine
  relations (`JTarget.Rel`, `GTarget.Rel`, `Mid`, `NMid`: all four `extends ObsRel`; STRUCTURE_2.md, STRUCT_OBSREL.md). The x86-64 target is NOT in this folder: it is a `GTarget`
  instance in `Testing/x86/X86K/{XTarget,XLaws,XImg}.lean` (opt-in build, Testing/x86/README.md).

**Design decisions.**
* One safe-run predicate for the shared layer: `SafeX`/`SStarX` (`JLay`). The older `Safe`/`SStar` (no start-code
  instructions, beq +2 only) and their Sail lift `SimW.sim_stepW`/`sim_starW` had no users left and are deleted;
  the RV adapter uses the per-instruction `sim_*` lemmas (`rvSteps`). Rejected: keeping both predicates (every
  template proved twice).
* The tail, loop, node, def and program run theorems exist once, as safe runs. The contracts are the safe ones of
  `EVSDefs` (`EVHwS`, `EVHS`, `EVHtS`, `DefXS`). The plain-`Star` shapes with no user
  (`Templates.PV` / `EV` / `EVw`, `HeapEV.Fin1`, `Loop.lean`'s `LoopR`) were removed (Testing/notes/FIXDEAD.md).
* One node induction for all outcomes: `EVO` bundles a fragment's success contract and its failure contracts (every
  kind: cap, room) as two fields, so `runVO`/`progRunO` derive each node's side conditions once. The fragment rules
  are not merged (success in `EVS*`, failure in `CapRun`/`RoomRun`): their proofs differ after the common prefix.
  Rejected: one contract with a `match` on the semantics' result (all ~30 fragment proofs restated). See
  Testing/notes/archive/OUTCOME_CONTRACT.md.
* Known limits: J is RISC-V-shaped (immediates ±2048, jal ±2^18 J words, fixed short branch skips in `SafeX`); code
  layout of a `JTarget` is uniform (`addr base pc = base + 4·blockLen·pc`); variable-length targets use `GTarget`
  (below).

**Build/check.** `lake build Nano.Main.REVIEW`, `Testing/scripts/review_axioms.sh`; ARM: `Arm/apc` `Blocks.ArmDMTop`.


## Target interface and adapters (`Target.lean`, `GTarget.lean`, `GUniform.lean`, `RvTarget.lean`, `ArmTarget.lean`, `Host*.lean`)

What it does: states once what a machine must provide for Gen's J programs to run on it, and lifts the J-level run
theorems to any such machine. Two interfaces: the general `JT.GTarget` + `Laws` (per-program image: code bytes, byte
offset per J instruction, anchor pcs; segment law) and the uniform `JT.JTarget` + `Laws` (one fixed-size block per J
instruction; one obligation per J instruction kind). The host lift (`HostOn`, `HostGen`, `HostOk`, `HostOom`) and the
top theorems (`Nano/Main/TopOn.lean:C_correct_g`, `C_runs_g`) are proved once, over `GTarget`; a uniform target reaches
them through `GUniform.lean` (`toG`, `laws_toG`), giving `C_correct_on`, `C_runs_on` as one-line corollaries. Fed by
the J runs (`SStarX`, EVS*/Cap*).

* `JLay.lean:LayW` — the generic layout: code base, work cells, input/output bytes, entry memory. No code words.
* `Target.lean:JTarget` — machine `M`, `blockLen`, `enc` (words of one J instruction), `reg`, `scratch`,
  `lay : LayW → List J → Prop`, `m0`, `inv : LayW → List J → M.State → Prop`, `valid`, `loader`.
* `Target.lean:JTarget.Rel` — J state ↔ machine state through `observe`; `Laws` — what a target proves
  (`steps`, `addi_ok`, `ret_ok`, `lay_init`, `inv_init`, `m0_obs`, `reg_map`, `kept_map`, `ram`).
* `Target.lean:StepAt j` — the obligation for one J instruction `j`: at `C[pc]? = some j`, a `SafeX` step is a
  machine run keeping `Rel`. `StepLaws` — one field `StepAt (.k …)` per J constructor (15).
  `StepLaws.step_ok` / `Laws.step_ok` — the dispatch over `C[pc]?`, proved once. Tactic `jcase` reduces `hS`/`hs`
  to `j`'s clauses inside a field proof.
* `RvTarget.lean:rv_at`, `rvSteps` — each field is one Sail simulation lemma (`SimW`/`SimX` `sim_*`).
* `ArmTarget.lean:arm_at`, `armSteps` — each field is that kind's block run (`blk_*`).
* `RvTarget.lean:rvTarget`, `rvLaws` — RISC-V (one RV64 word per J instruction), from the Sail simulation
  (`SimW`/`SimX`/`RvStep`) through `relW_of` / `rel_of`.
* `ArmTarget.lean:armTarget`, `armLaws` — AArch64 over any `A64Sem` machine (4-word rv2arm blocks).
* `GTarget.lean:Img`, `GTarget`, `GTarget.Rel`, `GTarget.Laws` — the general target: `seg` (from an anchor, along a
  safe J run ending at an anchor, the machine reaches a later anchor of that run), `addi_ok` / `ret_ok` at anchors,
  `entry` (pc 0 is an anchor at offset 0), `off_le` / `vis_link` (return points are anchors and anchors' offsets lie in the code: return addresses do not wrap),
  `vis_ret` / `live_ret` (every `jalr x0, 0(x1)` is an anchor with every J register the return to the host reads related (kept ones, s0, a0, a1); elsewhere `Img.dead pc j`
  exempts dead temporaries from `Rel.x`), `vis_err` (the pair `addi a0, x0, imm; addi a1, x0, 0` and its
  successor are anchors). `gsim` — a safe J run between anchors is a machine run.
* `GUniform.lean:tbytes`, `JTarget.uimg`, `JTarget.toG`, `laws_toG` — a uniform target's code bytes, its image
  (uniform layout, every pc an anchor), and its general laws.
* `HostOn.lean:jOfG`, `rel_entry`, `fin_on`; `HostGen.lean:enter` — J's view of a start state (link layout = the
  image's), a `StartCorrect` state whose code is a valid image's bytes enters `Rel`, the return to the host.
* `HostOk.lean:host_ok`, `HostOom.lean:host_stop`, `host_tiny` — the three returns, for an image `I` valid for Gen's
  `Cj`. The stub's `ld ra; ld s0` goes through `gsim` (anchors before and after only), so a target may fuse it.

Design decisions:
* One host lift, over `GTarget`. Rejected: keeping the `JTarget` lift beside it (two proofs of `host_ok` / `host_tiny`
  / `host_stop` and the top theorems to keep in step).
* The image is fixed before the J program in `host_*` and `GenOKG` (`mC x ≠ [] ∧ (AST of x shorter than 2^31 →
  ∃ I, I.code = gen x ∧ ∀ Cj, … → T.valid Cj I)`; the AST bound is `src_ast_len`, a nano `gen` cannot test it):
  J's start view needs the image's link layout before `gen_mainN` yields `Cj`. Rejected: `∀ Cj, ∃ I`.
* The anchors the lift needs come from `Laws` by instruction shape (`vis_ret`, `vis_err`), not by position. Rejected:
  "stub pcs 1..10 are anchors" (the start code's size check at `S+4..S+6` is not at a fixed pc).
* The code words are target-private. `LayW` has no words field and `JTarget` no `words`: RISC-V keeps its words in
  `SimW.lean:LayRv` (`LayW` + `W`), built from the program by `RvTarget.lean:rvLay K C` (`W = C.map encJX`), so
  `rvTarget.lay K C = (rvLay K C).Ok`. Rejected: a generic `LayW.W : List Nat` with `K.W = T.words C` threaded
  through `enter`/`lay_init`/`inv_init` — it is one-word-per-instruction RV data that ARM filled with zeros and
  used only for its length.
* `inv` and `lay` take the J program `C`, so a target states code-dependent facts (ARM: `PermOK … (16 * C.length)`)
  from `C` directly instead of through a recorded word list.

* The step law is per J constructor (`StepLaws`), not one `step_ok` with a `cases` inside each target: a new J
  instruction adds one constructor clause in `step`/`SafeX`, one `StepLaws` field, one dispatch line, and one field
  proof per target; existing fields are untouched. Each field is stated uniformly through `SafeX`/`step`
  (`StepAt`) instead of restating the side condition and result per kind (rejected: 15 hand-written statements
  that must be kept in sync with `SafeX` and `step`). The former dispatchers `SimX.sim_stepX` and
  `ArmTarget.arm_step` are gone; their case bodies are the fields.

Assumes: `SafeX` J steps (ranges, work cells) from the run layer. Guarantees: `JTarget.Laws.step_ok` (from `steps`;
one safe J step = a machine run keeping `Rel`), hence `GTarget.Laws.seg` for `T.toG`; `host_ok` / `host_tiny` /
`host_stop` for any `GTarget` with `Laws` and a valid image.

Known limits: `enc : J → List (BitVec 32)` with `enc_len = blockLen` and `addr = base + 4·blockLen·pc` fix uniform
32-bit-word blocks; `SafeX` carries RV immediate/jump ranges; `Laws.ram ≤ 2^32`. These limits are `JTarget`'s only: `GTarget`
has no word size, block size or `addr` (`SafeX`'s ranges and `ram` remain).

Build / check: `lake build Nano.Run.RvTarget Nano.Run.ArmTarget
Nano.Run.HostOom`, then `Nano.Main.REVIEW` and `Testing/scripts/review_axioms.sh`.


## Shared by every translator that reads Gen's word buffer (`JBits`, `JNorm`, `GenWords`, `CjUnique`, `JView`)

Target-neutral: no target instruction set is mentioned; rv2arm, the native AArch64 translator and the x86-64 translator
(`Testing/x86/X86K`) all import these, and the x86 build contains no ARM-route module (Testing/notes/STRUCT_JBITS.md).

* `JBits.lean` — bits of the RISC-V word of a J instruction: the toolkit (`u64`, `orA`, tactics `wnorm` / `orsum`),
  Gen's encoders as sums of fields (`g1_sum` … `g5_sum`, `addi_V` … `jal_V`), `encG_lt`, the shared accessor layer
  `C.e1` … `C.e13` of `Nano/Codegen/JArm.lean` on a word (`x1` … `x13`), `le4` / `word_back`.
* `JNorm.lean` — `JOK`, `norm` (jal offsets in normal form).
* `GenWords.lean` — Gen's word buffer and its bytes: `g42_e70`, `e70_len`, `g40_le4`, `g40_first`, `e72_all`.
* `CjUnique.lean` — Gen's bytes determine the J program (`encG` injective on `JOK`), needed because the image is fixed
  before the J program.
* `JView.lean` — THE J VIEW `jk / jA / jB / jC / jop` (kind code and fields as machine words) and `JViewBits` /
  `jViewBits`: the accessor layer `C.e20` … `C.e25` reads the view on `encG j`. A new J constructor: one arm in each
  of the five functions and one case of `core0`.

## Native AArch64 target (`NatImg`, `NatEnc`, `NatTarget`, `NatSeg`, `JArm*`)

What it does: the variable-length AArch64 back end as a `GTarget`. The native code of a J program is the encoding of
its ATOMS; the generator is the nano J → AArch64 translator `Nano/Codegen/JArm.lean` (`C.e64`), run by the compiler
path `C.e71` (`Nano/Codegen/JArmTop.lean`) on Gen's word buffer. Top: `Nano/Main/NativeNano.lean` (`C_correct_nano`),
`Nano/Main/NativeRelease.lean` (no premise), `Arm/apc/Blocks/ArmDMRelease.lean` (DeepMind model).

* `NatImg.lean` — `NTm` (atom = minimal J group with an A64 boundary at both ends; `.j` its J instructions, `.a π q h`
  its words, `ok` its side conditions), `bnd` / `widx` (boundaries, word index of a J pc), `wordsOf`, `imgOf` (bytes,
  layout, anchors = boundaries), `NWf`, `NatV C I := ∃ tl, C = jOf tl ∧ I = imgOf tl ∧ NWf tl`. `NatImgLaws.lean` — the
  atom at a position, anchors, the static `GTarget` laws for `NatV`.
* `NatEnc.lean` — the encoder as a Lean SPEC over `List J`: `candC` (atom code at the head of a list; mirrors the translator's `e35` line for line), `mkAtom`,
  `atomize` (greedy parse, each atom checked against the list), `NChk` (size, `ok`, targets are boundaries),
  `natEncJ`, `natEncJ_img` (its output is an image: `NatV` by construction).
* `NatTarget.lean` / `NatSeg.lean` / `NatA/` — `natTarget M X W V`, `natLaws`; the segment law per atom (`asim_*`) and
  `natLawsOK : A64SemN M X W → NatLawsOK M X W NatV`.
* Translator proof (`e64` on Gen's words = `natEncJ`): `JArmView` (`JArmBits extends JViewBits`: bytes ↔ words, word
  encoders; instance `JArmInst.jArmBits`), `JArmCand` (accessors = the view, `e35 = candC`), `JArmStep` (`StepAt t`,
  one obligation per atom code; `JArmStepA/B/C`, `JArmStepAll.stepOK`), `JArmPass` (pass 1: trace `Tr`, boundary
  table), `JArmCore` (pass 2, `e64_core`, `e64_natEncJ`).

Design decisions:
* The generator is an encoder of Gen's J program, not a second code generator in lockstep with Gen (`Nano/Codegen/GenArm.lean`
  is a test oracle only). Rejected: proving GenArm against Gen (only the node-level invariant of Gen's proof is generic
  over the encoders; and GenArm accepts sources Gen rejects, so `gen x ≠ [] → mC x ≠ []` fails).
* The spec's atom selection is written on the view, as the translator computes it, so "translator = spec" there is a
  rewrite of the accessors; the atom itself is rebuilt from the instructions and checked against the list, so the spec
  does not depend on `candC` being right.
* Register-exact: no J register is ever unrelated at an anchor (BGET / BSET tails are `lsl; add; ldr/str`, one word
  longer than the fused form). `Img.dead`, `NAt`'s flags and `bgetI` / `bsetI` remain for a later fused form; the
  encoder never produces them.
* The compiler path checks every word of Gen's buffer below 2^32 (`e72`): the J program is identified through Gen's
  bytes, which determine the words only modulo 2^32.
* Proof hygiene: no `rfl` / `exact` whose definitional check can unfold `e71`, `e64`, `e46`, `e47`, `e72`, `g42`, `mC`
  (fuel literal 16777216 on a symbolic buffer: `whnf` timeout); unfold and rewrite, or generalize the term first.

Assumes: `A64SemN M X W` (the A64 steps of a model; proved for DeepMind's model: `a64DMN`, `Arm/apc/Blocks/A64DMN.lean`). Guarantees:
`C_correct_native_release`, `C_runs_native_release` for `compileNano`.

Known limits: one extra word per array get / set vs the fused form; `ld x n 0; ld y n 8` is always one `ldp`; li is
re-encoded from Gen's 17-word byte chain; accept set = Gen's minus the encoder's checks (2^18 A64 words).
`blt` (Gen's signed branch) is the atom `NTm.blt` (kind 15, atom code 23): `subs x16, xa, xb; b.lt`, not fused with the
`jal` after it (one word more than a fused `b.ge` would be; `A64Sem.cmpbr` has LT only). Proofs: `asim_blt`
(NatA/Bgeu.lean), `stepAt_23` (JArmStepB.lean). The x86 translator accepts `blt` too (`cmp; jl`, Testing/notes/X86_BLT.md).

Build / check: `lake build Nano.Main.NativeRelease Nano.Tests.NatEncTemplates`; `Arm/apc`: `Blocks.AxiomsDMRelease`.
