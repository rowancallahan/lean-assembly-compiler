# CONSOLIDATION — baseline and reorganization plan (CONSOL-B, 2026-12-04)

Plan and measurement only: no `.lean` file and no lakefile was changed for this note. Measured on keep_round1_cruft
@ 8726251 (= keep_round1_nocap + the cruft sweep). Owner's rules: ROADMAP.md (the CONSOLIDATION PHASE / END GOAL
sections were not on any branch this session could see; the rules used here are the ones relayed by the coordinator:
cut 30–40% now; ceiling ~100k code + ~100k proof, long-term ~50k + 50k; organizing first; keep the four top-level
folders; headline statements and their definitions unchanged; no Spec/ changes; no new features).

Method (scripts in the session scratchpad, rerunnable): every `.lean` file outside `Arm/model` and `.lake`;
**generated** = a GENERATED / "Do not edit" header in the first 5 lines, a line over 3,000 characters, or a `Data/`
folder; **tests** = under `Testing/` or `Nano/Tests/`; hand-written lines are split by the top-level declaration
they belong to: `theorem`/`lemma` = proof, `def`/`structure`/`inductive`/`instance`/… = code; comments, blank lines,
imports, `open`, `namespace`, `#eval` = other. Import closures are static (parsed `import` lines; search path `.`,
`bridge`, `Main`, `Arm/apc`, `Arm/sail`, `Arm/proofs`, `Arm/sail/src`; external packages not counted).

## §1 Baseline

### 1.1 Lines

**322,596 Lean lines in 1,286 files** outside Arm/model (593,443 lines, 35 files, frozen, not counted). Non-Lean:
123 Python files (10,268 lines), 64 shell scripts (2,099 lines), 225 Markdown files.

| folder | modules | lines | proof | code (defs) | comments/blank/other | generated | tests |
|---|--:|--:|--:|--:|--:|--:|--:|
| Nano | 717 | 144,746 | 88,702 | 16,418 | 19,284 | 19,180 | 1,162 |
| bridge | 263 | 139,443 | 38,385 | 4,634 | 10,298 | 86,126 | 0 |
| Testing | 182 | 19,992 | 0 | 0 | 0 | 0 | 19,992 |
| Arm (without model) | 106 | 16,533 | 9,421 | 1,170 | 3,231 | 2,711 | 0 |
| Spec | 14 | 1,208 | 68 | 680 | 372 | 88 | 0 |
| Main | 4 | 674 | 413 | 75 | 186 | 0 | 0 |
| **total** | 1,286 | 322,596 | 136,989 | 22,977 | 33,371 | 108,105 | 21,154 |

Second level (third level under bridge/Bridge):

| folder | modules | lines | proof | code (defs) | comments/blank/other | generated | tests |
|---|--:|--:|--:|--:|--:|--:|--:|
| bridge/Bridge/Real | 46 | 93,045 | 4,603 | 773 | 1,588 | 86,081 | 0 |
| Nano/Parser | 124 | 33,246 | 24,661 | 4,247 | 4,338 | 0 | 0 |
| Nano/SelfHost | 237 | 30,068 | 10,517 | 673 | 1,485 | 17,393 | 0 |
| Nano/Base | 111 | 28,975 | 18,844 | 4,527 | 5,410 | 194 | 0 |
| Nano/Run | 128 | 25,102 | 18,780 | 2,133 | 4,189 | 0 | 0 |
| bridge/Bridge/Close | 124 | 24,104 | 18,219 | 1,477 | 4,363 | 45 | 0 |
| bridge/Bridge/Gen | 54 | 11,704 | 8,757 | 1,008 | 1,939 | 0 | 0 |
| Testing/nano | 97 | 11,683 | 0 | 0 | 0 | 0 | 11,683 |
| bridge/Bridge/*.lean | 39 | 10,590 | 6,806 | 1,376 | 2,408 | 0 | 0 |
| Arm/proofs | 32 | 7,574 | 3,229 | 407 | 1,284 | 2,654 | 0 |
| Arm/apc | 56 | 7,282 | 5,185 | 576 | 1,464 | 57 | 0 |
| Nano/Codegen | 11 | 6,389 | 4,087 | 1,444 | 858 | 0 | 0 |
| Nano/Ownership | 37 | 6,120 | 4,443 | 797 | 880 | 0 | 0 |
| Nano/Lexer | 9 | 5,905 | 4,494 | 793 | 618 | 0 | 0 |
| Nano/Expr | 28 | 5,685 | 1,762 | 1,514 | 816 | 1,593 | 0 |
| Testing/denotes_real | 49 | 3,991 | 0 | 0 | 0 | 0 | 3,991 |
| Testing/denotes_spike | 13 | 2,409 | 0 | 0 | 0 | 0 | 2,409 |
| Nano/Main | 22 | 2,094 | 1,114 | 290 | 690 | 0 | 0 |
| Testing/notes (.lean) | 7 | 1,391 | 0 | 0 | 0 | 0 | 1,391 |
| Arm/sail | 14 | 1,386 | 981 | 74 | 331 | 0 | 0 |
| Nano/Tests | 10 | 1,162 | 0 | 0 | 0 | 0 | 1,162 |
| Spec/*.lean | 12 | 1,070 | 68 | 587 | 327 | 88 | 0 |
| Main/*.lean | 4 | 674 | 413 | 75 | 186 | 0 | 0 |
| Testing/scripts | 11 | 263 | 0 | 0 | 0 | 0 | 263 |
| Testing/riscv | 3 | 212 | 0 | 0 | 0 | 0 | 212 |
| Arm/shrink | 2 | 210 | 26 | 84 | 100 | 0 | 0 |
| Spec/ARM | 2 | 138 | 0 | 93 | 45 | 0 | 0 |
| Arm/*.lean | 1 | 45 | 0 | 29 | 16 | 0 | 0 |
| Testing/bench | 2 | 43 | 0 | 0 | 0 | 0 | 43 |
| Arm/gen | 1 | 36 | 0 | 0 | 36 | 0 | 0 |

Largest single files: bridge/Bridge/Real/Data/DsM.lean 83,183 (a `Repr` dump of a con-leche stream for the demo
`Bridge.Main.nano_tiny`), Testing/nano/v2self/boot/B1.lean 3,772 and self_S.lean 3,730 (generated copies of C),
Nano/Codegen/GenRef.lean 3,291, bridge/Bridge/Real/Data/DsTiny.lean 2,898, Arm/proofs/Arm/Words.lean 2,598 (generated).

Generated Lean, by origin: bridge Real/Data 86,081; Nano/SelfHost Cert 7,804 + SrcLink 7,929 + CertArm 1,660
(gen_cert.py, srclink/gen.lean); Arm/proofs 2,654; Nano/Expr LeanC/CData/… 1,593.

### 1.2 Headline import closures (static)

| root | modules | lines | external packages |
|---|--:|--:|---|
| Joint (Main/Joint.lean) | 482 | 115,490 | ConLeche, Std |
| JointLean | 483 | 115,611 | ConLeche, Std |
| JointCloseDM | 624 | 144,018 | Arm64, ConLeche, Std |
| JointCloseSail (frozen) | 626 | 147,477 | Armv9, ConLeche, Std |
| Nano.Main.REVIEW (RISC-V + self-host theorems) | 604 | 121,736 | LeanRV64D, Lean |
| Nano.Main.RvTop (`C_correctLO`) | 416 | 104,136 | LeanRV64D |
| Nano.SelfHost.Cert.All (`Cert.sem_C`) | 95 | 17,185 | Lean |
| Bridge.Close.Final | 126 | 32,471 | ConLeche |
| Blocks.ArmDMRelease (DM back-end proof) | 403 | 93,983 | Arm64 |

* **Union of the required headlines** (Joint, JointLean, JointCloseDM, REVIEW): 906 modules, **186,149 lines**
  (58% of the tree). With the frozen Sail one: 942 modules, 194,865 lines.
* Composition of that union (with Sail): proof 127,237, code 19,464, generated 18,919, other 29,023.
* **Outside every headline closure: 344 files, 127,731 lines** — generated 89,186 (DsM/DsTiny 86,081), tests 20,932,
  hand-written 17,613. Gates still use part of it (selfhost generators, Testing drivers, the bridge libs `Bridge`,
  `BridgeC`, `BridgeReal`).
* Joint's 8 imports (`Nano.Expr.Chk`, `EntrySrc`, `Bridge.Gen.Frag`, `Close.Final`, `ProgCkEmit`, `ProgCkSuf`,
  `FullLpMain`, `Close.Prelude`): 481 modules, 115,071 lines; Nano part ~69k (the front-end proofs behind `Expr.Chk`),
  bridge part 46,130 (Close 22,473, Gen 10,727, Real 6,714, top-level Gen*.lean 6,216). Only `Close.FullLpMain` adds
  modules no other import reaches (73 modules, 16,117 lines).
* RvTop's closure minus JointCloseDM's: 94 modules, 25,133 lines, of which Nano/Base/Riscv 11,846 and
  Nano/Base/Compiler 10,701 (compiler #1). Path: `RvTop ← Run.RvTarget ← Riscv.Back.LinkL ← Riscv.Back.Top ←
  Compiler.Front.PipeIMachine ← … ← Compiler.Opt.*`, `Riscv.Direct.SortMerge*`, `Riscv.Examples.ArrExamples`.
  `LinkL` uses from `Back.Top` only `wordBytes*`, `toNat_add_offset`, `readMemory_riscv`, `isSome_of_cfg`,
  `implements1_top` (the Implements1 → Spec/Top adapter) and the `compile` name; none needs the compiler-#1 pipeline.

### 1.3 Slowest modules

From `lake build -v Joint JointLean` in Main/ on this branch, 4 cores, clean `Main/.lake/build`, con-leche built in
the same run: see §1.5 (filled from the log). Earlier measurements: SIMPLIFY_AUDIT.md §3.2 (Joint, rc3: Bridge.GenBits
80 s, Gen.InferN.Lit 67 s, Lex2Sound 48 s, ParSpecTail 36 s, Close.NTr 36 s); archive/BUILD_PROFILE.md (Lean 4.29,
compiler-#1 era; not current). No root-package (RISC-V) timing: this container has no `../deps/sail-riscv-lean-435`.

### 1.4 Trusted base

The table of every definition the headline statements mention, with file:line and size, is in TRUST.md
("Trusted definitions the headline statements mention"); headline statements and their pins in TRUST.md
("Headline statements"). Summary: Spec/ 14 files, 1,208 lines (frozen, sha256-pinned); the non-Spec trusted
definitions are each 1–75 lines, but sit in files whose import closures are large: `NoCap` (Nano/Expr/Entry.lean,
closure ~69k lines: `pOf` + `Sem`), `Close.envClose` (bridge/Bridge/Close/Final.lean, 32k; the record generator behind
it is several hundred lines), `Ev` (Nano/Expr/Correct.lean, 1,389-line file, 45 lines of definition), `emitXs`
(Nano/Expr/ExprSpec.lean, closure 6 modules / 1,666 lines). Cert.sem_C additionally trusts the generated
`PC.all` / `Sh.mLean` (Nano/SelfHost/Cert/PC.lean, OutSpec.lean).

## §2 Plan

Ranked by lines saved per (effort × risk). "Owner" = touches a pinned statement, a headline theorem, Spec/, or a
trusted definition's location; not to be done without the owner. Lakefile edits are CONSOL-A's (gates).
Percentages are of 322,596.

| # | item | lines out | effort | risk | owner? |
|---|---|--:|---|---|---|
| P1 | Remove the generated demo stream: bridge/Bridge/Real/Data/DsM.lean (83,183), DsTiny.lean (2,898), the demos that import them (Bridge.Main 284, Bridge.Real.Main 59) and the Testing drivers that import Bridge.Main (CheckNano, CheckLam, GenE2E, CheckNanoS). Keep tinym.ndjson / tiny.ndjson (the sources). No printer is committed (CheckNano.lean only compares `preparePrelude pre (parseChunks …).decls == dsM`); if the demo is wanted later, a ~10-line `#eval` printing that value with `Repr` regenerates DsM into a build dir. BridgeReal roots drop 4 entries; accept_gen.sh (reads GenE2E output; no gate calls it) goes with GenE2E. | **86,424 (26.8%)** | 2 h | low: outside every headline closure since the `natPin` split (already in this branch); no gate script uses them | demo theorems `nano_tiny` / `nano_input` go (not headline; cited only in archived notes) |
| P2 | Frozen Sail ARM proof side to a tag at 051035f0: Arm/proofs (7,574, of which Words.lean 2,598 generated), Arm/sail (1,386), Arm/shrink (210), Main/JointCloseSail.lean, the Sail requires of Main/lakefile-arm.toml; and Arm/model (593k, not counted). | 9,230 (2.9%) + Arm/model | 1 h | low: not a required target since 2026-12-02 | **yes**: `JointCloseSail.*` is a (frozen) headline; TRUST policy text |
| P3 | Split Nano/Base/Riscv/Back/Top.lean: move `wordBytes`, `wordBytes_codeBytes`, `wordBytes_length`, `mapM_some`, `toNat_add_offset`, `readMemory_riscv`, `isSome_of_cfg`, `implements1_top` verbatim to a new Back/TopCore.lean importing Spec.RiscvMachine, Spec.Implements1 and Riscv.Steps; `LinkL` imports TopCore. Statements unchanged. | 0 from the tree; **−19,367 from RvTop's closure** (est., 416 → 345 modules), required union 186k → 168k | ½ day + a root build (slot 6) | low–medium (proof moves only) | no |
| P4 | After P3, compiler #1 (the "store"): Nano/Base/Compiler/{Opt,Front,…} and Riscv/{Direct,Examples,Back/Opt*,…} reach no headline. Move them to a tag; drop `statement_check.sh` + expected-statements.txt (69 `Proven.*` fingerprints; the script already names removed `Legacy.*` modules and cannot run). | ~20,000 (6.2%) | 2 h | low once P3 builds | **yes**: the 69 pinned `Proven.*` statements; ROADMAP 2026-11-17 calls compiler #1 "the store" |
| P5 | Generated certificates: (a) drop Nano/SelfHost/CertArm (1,660; nothing imports `CertArm.All`; only Chain434 and gen_cert.py name it) from the generator and the tree; (b) shrink gen_cert.py output with per-arity `DenT.call` lemmas or a macro (SIMPLIFY_AUDIT 3.4: 84+20+48+15 repeated lines in Specs) and SrcLink's repeated Chk shape, est. −20–30% of Cert + SrcLink; (c) optionally stop committing Cert/SrcLink and generate them in the build (gates already regenerate and diff them). | (a) 1,660; (b) est. 3,000–5,000; (c) 15,733 | (a) 1 h, (b) 1–2 days, (c) 1 day | (a) low, (b) medium (regeneration + `sem_C` axioms re-pinned unchanged), (c) medium | (c) yes (what is reviewed is no longer in-tree) |
| P6 | Bridge Mini-model spike (lib `Bridge`: EvSkeleton, Typed, EvBridge, MiniModel, EvMini, TermTyping, HeadTyping, Iota, Iota2, Call, Assembly, Add, Check, CheckExamples, Top, StoredFacts, Spike; 3,826 outside the headline closure), lib `BridgeC` if its check moves to a script, Testing/denotes_spike (2,409, the pre-rc3 spike). | ~6,200 (1.9%) | 2 h | low; `Bridge` is a bridge default target (gate list in CRUFT_SWEEP) | gate list change: CONSOL-A |
| P7 | Leaves no headline, gate or script uses: Arm/apc out-of-closure chain (Apc/{Frame,Wide,Opt,Call,Calls,Msort,Stack,WideDec,AgreeAll,Emit*}, BridgeBr/Mem/Run, Blocks/{KMem,BlockOK,Enc,Frame,ArmBlockDefs,Axioms*}; 31 files, 3,327 — check Arm/apc/check.sh, stage.sh first), Nano/Base/Riscv/Examples/MsortB (435), Nano/Expr/Dec + DecStr (447), Nano/Tests/NatEncTemplates (56). | ~4,200 (1.3%) | 2 h | low (per-file grep + root build) | no |
| P8 | Generated test inputs: Testing/nano/v2self/boot/B1.lean (3,772) and B1L.lean (1,741) are produced by build_B1.py from self_S.lean; generate them in fixpoint.sh instead of committing. Keep self_S.lean (the reviewed text of C). | 5,513 (1.7%) | ½ day | low–medium (gate script change) | no |
| P9 | Proof compression, statements unchanged (long-term, toward 50k + 50k): Nano/Parser ParInv*/ParRun* (≈20k; repeated step blocks: ParRunWFFr 40 theorems × 3 lines, 46 `kok_step` lines), Nano/SelfHost/Bridge MainConv*/MainBridge* (11.3k), bridge Close Full*/Avoid* (8.5k), Riscv Steps/Regs (31-case `Fin 32` match), repeated `GammaOk.nil` / `conv_sound` blocks in bridge Real/Nano*Den. Check whether the per-construct Real/Nano{A,C,F,L,Let,N,R,S}{,Den} (6.7k in the Joint closure) are subsumed by Gen/Close and only kept alive by `General`. | est. 10,000–15,000 | weeks | medium | no |
| P10 | `Chain434` lib (≈330 hand-listed roots, out of date) → delete or replace by the `Nano` glob; Main/lakefile-arm.toml's copied NanoSrc/BridgeSrc blocks. | lakefile lines only | 1 h | low | CONSOL-A |

**Totals.** Without owner decisions: P1 + P5(a) + P6 + P7 + P8 = ~104k (**32%**); with P5(b) ~108k (33.5%).
With the owner-gated P2 + P4: ~137k (**42%**) → ~185k Lean lines, of which ~110k hand-written proof and ~22k code.
P3 changes no line count but cuts the RISC-V headline closure by 19k and is what makes P4 possible.
The 100k + 100k ceiling is then met on proof only after part of P9; 50k + 50k needs P9 in full and is not in reach by
moving files.

### 2.1 Reorganization below the top-level folders (moves only, after P1–P8)

Goal: a reader finds (1) the statement, (2) the compiler, (3) the proofs, (4) generated material, in that order,
and each trusted definition sits in a module that imports no proof.

```
Spec/                         unchanged now (owner, later: statement definitions move here)
Main/                         Joint.lean, JointLean.lean, JointCloseDM.lean (+ lakefiles)
Nano/
  Lang/      trusted language definitions, import-minimal: Lex2Spec, DsSpec, NumSpec, ParSpec, OwnSpec, SemCore
             (Sem, κC), ExprSpec (emitXs), Eval + the `Ev` block of Expr/Correct, Entry.NoCap, EntrySrc.Finishes  [owner: F4]
  Compiler/  C's source (code only): Lexer/Lex2, Parser/Par1 + NumC, Ownership/Own, Codegen/Gen + GenArm, Main/Prelude
  Proof/     Lexer/ Parser/ (ParInv = layer 1, ParRun = layer 2, kept apart) Ownership/ Codegen/ Run/ Expr/ Main/
  Machine/   was Base/Riscv (the RV step lemmas, Halt, LinkL/TopCore) + Base/V2 (enc/sim)
  SelfHost/  Bridge/ (hand-written) and Gen/ (generated: Cert/, SrcLink/), one README naming the generator per folder
  Tests/
bridge/Bridge/
  Real/      engine, Tr, NanoDen, NatPin (no Data/)
  Gen/       top-level Gen*.lean move here (they are the first generator layer; today 39 loose files)
  Close/     checker-free close
Arm/
  apc/       DeepMind back-end proof (live); README listing what each Blocks/* file proves
  CompilerArm.lean, README.md
Testing/
  scripts/ nano/ denotes_real/ notes/ (STATUS, ROADMAP, TRUST, DESIGN, archive/)
```

Order: P1 → P3 (needs a root build) → P7/P8 → P6 (with the gate list) → moves of 2.1 one folder per commit, moves
only, import lines edited, `#print axioms` and statement hashes (Testing/scripts/stmt_hash.lean) of every headline
compared before/after → P5 → P9 per family. P2/P4 when the owner decides.

### 2.2 For the owner (statements, Spec/, trusted definitions)

| flag | item | what changes |
|---|---|---|
| F1 | P1 | demo theorems `Bridge.nano_tiny`, `nano_input` (bridge/Bridge/Main.lean) are deleted; not headline |
| F2 | P2 | `JointCloseSail.joint_close_sail` / `nano_correct_sail` / `nano_theorem_sail` and the Sail ARM model leave the main line (kept at a tag) |
| F3 | P4 | the 69 compiler-#1 `Proven.*` statements in expected-statements.txt stop being pinned / built on the main line |
| F4 | 2.1 `Nano/Lang/` | trusted definitions move (text unchanged) out of proof files; same kind of move as "statement definitions into Spec/", so do it with the owner |
| F4b | `Spec/ARM/Sail.lean` | kept; not built until Sail ARM definitions are updated (owner, 2026-12-04) |
| F5 | Joint.lean | SIMPLIFY_AUDIT 2.1: `joint_gen`, `joint_gen_loaded`, `joint_close` have no user but are named in TRUST/ROADMAP; plain theorems as corollaries of `_loaded` ones (statements unchanged) |
| F6 | Arm/apc | a second `armDM : Machine` (namespace `Proven.Apc.Blocks`, Arm/apc/Blocks/ArmDM.lean:29) next to Spec/ARM/DeepMind.lean's `Proven.Top.armDM` used by the headline; check that the DM proof goes through the Spec one only |
| F7 | P5(c) | generated certificates no longer committed |

### 1.5 Build timings (this session)

`lake build -v Joint JointLean` in Main/, keep_round1_cruft @ 8726251, Lean 4.35.0-rc3, 4 cores, 15 GB, clean
`Main/.lake/build`, con-leche (pinned 3b37939f) built in the same run: **exit 0, 1,042 modules, wall 955 s**; sum of
per-module times 3,098 s (nano + bridge 1,934 s, con-leche 1,164 s). Slowest (s, lake's per-module time):

| s | module |
|--:|---|
| 124 | Nano.Parser.ParRunSmall |
| 68 | Bridge.GenBits |
| 59 | Bridge.Gen.InferN.Lit |
| 42 | ConLeche.Verify.Cached.DiscC5 |
| 41 | Nano.Lexer.Lex2Sound |
| 37 | ConLeche.Verify.PairM |
| 35 | Nano.Codegen.GenRef |
| 35 | ConLeche.Frontend.Scan.Equiv |
| 32 | Bridge.Close.NTr |
| 30 | ConLeche.Model.InstallRun |
| 29 | ConLeche.Model.Inductives.GenRecRules |
| 29 | Bridge.Close.LoopNoCEmit |
| 28 | Nano.Parser.ParSpecTail |
| 23 | Bridge.GenIte |
| 22 | Nano.Lexer.DsSound, Bridge.Close.Prefix |
| 18 | Nano.SelfHost.Bridge.MainConvX7, Nano.Parser.ParInvDefs |
| 15 | Nano.Parser.ParRunCInv |

`Nano.Parser.ParRunSmall` (124 s) did not appear in SIMPLIFY_AUDIT's list (that build reused ~190 prebuilt Nano
modules); it is the first target for a profile (`lean -Dprofiler=true`). The JointCloseDM and root (RISC-V) builds
were not timed here (no DeepMind / Sail RV deps in this container).

## §3 Done on keep_round1_trim (2026-12-04)

Base: keep_round1_consol @ c56a679a (green + gatefix + simplify + nocap + cruft + notes). One commit per item; statements
of the headline theorems and Spec/ unchanged (Spec/FROZEN.sha256 byte-identical). Owner decisions as relayed by the
coordinator: F1, F2, F3 (P4), F5, F7 approved; F6 = remove only if a true duplicate. After the trims the owner's scope is
orientation, not further cutting (no proof golfing, no module moves; lemma organization comes later with the owner).

| commit | item | lines out | verified here |
|---|---|--:|---|
| bea547ab | P3: `Back/Top.lean` → `Back/TopCore.lean` (adapter, verbatim) + compiler-#1 rest; RvTop no longer imports compiler #1 | 0 (RvTop closure 104k → 85k) | `lake build Nano.Main.RvTop` |
| f5e06643 | P5a: CertArm certificate (PC, OutSpec, Specs, Defs0-3, All); `CertArm/Src.lean` kept (ArmRA imports it) | 1,456 | `lake build Nano.Run.ArmRA` |
| 8e6bc457 | P6: bridge Mini-model spike (libs Bridge, BridgeC) + Testing/denotes_spike | 5,577 | bridge `lake build BridgeReal NanoC` |
| bd76cc75 | P7: frontx_tests.sh (others were live tools, or compiler #1 → P4) | script | — |
| d39dadcc | P8: B1.lean / B1L.lean no longer committed (regenerated by fixpoint.sh, .gitignore) | 5,513 | fixpoint B3 = B2 = B2.bin; regenerated B1 identical |
| f1b60189 | P4 (F3): compiler #1 — 103 Lean files (Nano/Base, Arm/apc Apc chain), the 69 `Proven.*` pins and their scripts | 24,455 | root `lake build` (792 jobs), review_axioms OK |
| 168bdbb7 | F2: Sail ARM model + proofs (Arm/model, gen, proofs, sail, shrink, JointCloseSail), bigbox, release_check.sh; Arm/CompilerArm.lean | 593,443 (model) + 9,311 | root `lake build` (790), spec_check |
| 5ddf8fe0 | F5: `joint_gen`, `joint_gen_loaded`, `joint_close`, `DenotesMain`, `mainX_eq`, `encL_den_unique` → Main/Side/Corollaries/Joint.lean (lib `Side`) | 0 (moved) | Main `lake build Joint JointLean Side`, axioms |
| 511bb9fb | F7: `Testing/scripts/generated.py` + `generated.sha256` (7 groups, 208 files) + main_checks step `generated` | 0 | `--check` pass; a hand edit fails it |
| — | F6: no change. `Proven.Apc.Blocks.armDM` is the proof-side machine; `ArmDMTop.obs_spec` links it to Spec's; removing = rewriting ~150 proof uses | 0 | — |
| 2383e30c | P1 (F1): DsM (83,183) + DsTiny (2,898), `nano_tiny` and its dsM facts, Bridge.Real.Main, CheckNano.lean. Kept: `nano_input` … `nano_sub` (any accepted stream; never used the dump) | 86,315 | bridge `lake build BridgeReal NanoC` |
| 4e4fddec | moved-note pointers in 6 scripts (not in `.lean` comments: see DESIGN.md's archive rule) | 0 | generated --check |
| fe285ad5 | orientation READMEs: root (+ MAP of the headline), Main, Nano, Nano/Base(+Compiler, Riscv), Nano/Parser, Nano/Run, bridge, bridge/Bridge/{Gen,Close}, Testing, Arm, Arm/apc | 0 | — |

Recovery: ARCHIVE.md (owner: no git tags; one row per removed piece with the last commit containing it).

### 3.1 Size after the trims, in buckets (keep_round1_trim, same method as §1)

| folder | modules | lines | handwritten proof | handwritten code | comments/blank/other | generated | tests |
|---|--:|--:|--:|--:|--:|--:|--:|
| Nano | 630 | 122,192 | 74,457 | 13,523 | 15,318 | 17,732 | 1,162 |
| bridge | 243 | 50,086 | 36,558 | 4,097 | 9,386 | 45 | 0 |
| Testing | 148 | 10,411 | 0 | 0 | 0 | 0 | 10,411 |
| Arm | 40 | 4,808 | 3,441 | 340 | 970 | 57 | 0 |
| Spec | 14 | 1,208 | 68 | 680 | 372 | 88 | 0 |
| Main | 4 | 622 | 375 | 76 | 171 | 0 | 0 |
| **total** | 1,079 | **189,327** | **114,899** | **18,716** | 26,217 | **17,922** | **11,573** |

Against §1 (322,596 Lean lines + the 593,443-line Sail ARM model): −133,269 Lean lines (−41%), and the model is off the
main line. By bucket: handwritten proof 136,989 → 114,899; handwritten code 22,977 → 18,716; generated 108,105 →
17,922; tests 21,154 → 11,573. Part of the difference in Nano/Parser (+510) comes from branches merged into consol
after §1 was measured (fuzzfix). Headline closures: Joint 482 modules / 115,920 lines, JointLean 116,041, JointCloseDM
144,448, REVIEW 102,978 (was 121,736), RvTop 85,192 (was 104,136); union of the four required: 843 modules, 168,496 lines.
Proof is still above the 100k ceiling (114.9k handwritten); the owner put further proof work after the organizing pass.

## §4 Proof cleanup (keep_round1_proofclean, 2026-12-04; source: Testing/notes/PROOF_AUDIT.md on keep_round1_proofaudit)
One commit per item, from green a6ec7029. After each: root `lake build`, Main `lake build Joint JointLean` (8 finals on
`[propext, Classical.choice, Quot.sound]`), bridge `lake build BridgeReal` (+ CloseE2E 16/16 when bridge changed);
D3a also `review_axioms.sh` (OK: 8 theorems). Lines are `git diff --shortstat` deletions − insertions.

| item | commit | lines removed (net) | what | verified |
|---|---|--:|---|---|
| D1 | 01691b0 | 1,796 | the 208 dead declarations of list A1 (exact Lean declaration ranges) | yes |
| W1 | 4c68ea4 | 134 | `ks_all` for the 46 `ks_*` (ParRunWFFr) | yes |
| W2 | 3b24164 | 286 | `cx_all` / `bs_all` with `Frame.keepsCtx` / `Frame.keepsBs = true` (callers pass `rfl`) for 34 `cx_*`, 40 `bs_*` | yes |
| P4 | 950ac19 | 29 | `pLoop_noop`, `tg_lt`, `suffix_map`, `lastArg_bvarsE` one copy each; the other pairs have no common module holding what the lemma needs (or are not true copies) | yes |
| R1 | 355d3b2 | 1,015 | Regs.lean 1,352 → 337: the 31 identical `xval_insert_xk` proofs via one tactic macro. The `xr` table does not typecheck on the real model (`RegisterType` is a type family); per-case `simp` was 20–40% slower | yes (file 48–51 s → 50–52 s) |
| D3a | 82c7193 + ef46e10 | 1,878 | 197 statically dead declarations of list A4 in Nano/ (44 files); `Nano/Codegen/GenArm.lean` restored (compiler source text copied into self_A: deleting its unused constants changes GA_arm.bin). Arm/apc rows not done (DeepMind only) | yes (+ selfhost gate) |
| D3b | 1f5b106 | 1,412 | 15 gate-only bridge modules with no user (FullG1–6, FullAuxLhs, FullAuxK, FullNames, FullMono, InferN.Callees, Fold, DefShape, GenLet, DecodeL), dropped from BridgeReal's roots | yes |
| D2 | 081460b | 2,772 | bridge demo layer (owner-approved): Bridge.Main, General, Gen.General, Real.Calls, Gen.{Demo,DemoFrag,LiftRef}, Close.{Demo,LoopDemo}; demo declarations of list A3 in Real/Nano*, Nano*Den, NanoDen, NanoTiny, AddOne, EngineAdd, LamDemo, Gen/Check; their manual drivers; ARCHIVE.md row. Kept in place (general): AddOne.{teleX_tele, dspine, dden, ttransfer, den_apps}, EngineAdd.tabOk_of, NanoDen.{any_def, any_thm} | yes |
| D4 | 7caf216 | 315 | list A2 leftovers that build without; kept: EvDet `spine_*`, SemX `toO_err` (simp lemmas used implicitly), `termTyb`/`termTyu` (notation), Lang `repr_*` (derived) | yes |
| B2/B3 | — | 0 | not done: the environment pass cannot see imported theorems' proof bodies (minimal imports came out wrong); the two chains cold-build in 44 s together, so little to gain; B3 only saves header lines | — |

Total: 9,637 lines net over 199 files. BridgeReal 845 → 821 jobs. Full `ROOT=1` main_checks: all PASS except the
selfhost `arm` step before ef46e10 (fixed, gate re-run PASS); ARM (JointCloseDM) on S5.

Cold A/B (all `.lake/build` wiped, same container, sequential): root / Main (Joint, JointLean) / bridge (BridgeReal).
HEAD 1118 / 516 / 317 s = 1951 s; green a6ec7029 1150 / 499 / 314 s = 1963 s. No slower (−12 s, within noise).

**Correction (ARM).** ARM=1 on S5 failed on 537f16f. The dead-code scans for D1, D3a and D4 looked at the RISC-V roots (Joint/JointLean, REVIEW, root modules) but not at the Arm/apc closure (`Main/lakefile-arm.toml`: JointCloseDM, Apc.+, Blocks.+). Restored verbatim from a6ec7029 (D3a):
`Frame.length_le8` and `Mem.get_of_bytes` (used by Arm/apc/Apc/Mem8.lean); `SelfSrc`'s `SelfExprLoaded` / `self_expr_loaded` and what they need: `noMatch_CE`, `noNil_CE`, `len_CE`, `num_CE`, `pOf_C`, `SelfInE`, `sem_CE`, `self_computesE`, plus CExpr's `oC_nodup`, `mainC'`, `mainC` and `C_expr`. These are used by Arm/apc/Blocks/ExprDM.lean. SelfSrc's `SelfExpr` / `self_expr` stay deleted (no user).
Check: every declaration deleted since a6ec7029 in a file of the ARM import closure was matched against the identifiers of that closure (853 modules), iterating to a fixpoint. The only other hits were name collisions: `ev_ite` / `ev_call` (Expr.Correct), `lookup_rd` (NanoA/NanoS), `apps_ne_lt` (Typed), and P4's moved `suffix_map` / `lastArg_bvarsE`. No deleted module is imported by the closure.
**Rule: a dead-code scan's roots must include the Arm/apc closure (JointCloseDM + `Apc.+` + `Blocks.+`), and any deletion must pass ARM=1 before going green.**
Verified here (DeepMind b0f729a checked out, Main/lakefile-arm.toml, in-tree JArmStepA.lean unpatched):
- `build JointCloseDM`: 1383 jobs; `joint_close_dm` axioms [propext, Classical.choice, Quot.sound]; `leanchecker --fresh JointCloseDM` exit 0.
- `build ApcSrc BlocksSrc` (all of Arm/apc, ExprDM included): 820 jobs.
- root (790), Joint/JointLean (1045), BridgeReal (821), review_axioms OK.
main_checks' arm step builds only JointCloseDM, whose closure does not include Blocks.ExprDM.
