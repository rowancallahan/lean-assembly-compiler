# Cross-cutting review (crosscut)

Branch keep_round1_integ2 @ 46e2b4b7. Read-only; nothing was built. All findings come from scripts over `import`
lines and `theorem/def/...` headers (regex, no elaboration), so counts are estimates and can miss or mis-scope
declarations inside `section`/`mutual` blocks. Generated `SelfHost/{Cert,SrcLink,CertArm}` excluded.
Scope scanned: 1051 `.lean` files, 12,890 hand-written declarations in Nano/, Spec/, bridge/, Arm/apc, Main/, Testing/x86/X86K.
Module roots used: `.`, `bridge/`, `Arm/apc/`, `Testing/x86/`, `Main/` (from the five lakefiles).

Tags: **SM** = safe mechanical, **ND** = needs design.

## 1. Ranked summary

| # | finding | evidence | tag |
|--:|---|---|---|
| 1 | `nano_theorem` is instantiated for ARM and x86 but never for RISC-V. No `nano_theorem_rv` exists; the reader must combine `Joint.nano_theorem` with `C_correctLO` across two Lake packages by hand | `Main/JointCloseDM.lean:56`, `Main/JointCloseX86.lean:13`, `Nano/Main/RvTop.lean:42`; `Main/Joint.lean:7` only names it | ND (a 10-line `Main/JointCloseRV.lean` is mechanical, but it changes the main-line build closure by ~16k lines of RISC-V files) |
| 2 | Stage folders import each other in both directions; 15 folder pairs are mutual. The pipeline order is not visible in the graph | §3 | ND |
| 3 | `Nano/Codegen/JArm.lean` header says "PROTOTYPE, UNPROVEN, not part of the proven compiler"; `Nano/README.md:15` says "proved in the native ARM release theorem". One is stale | `Nano/Codegen/JArm.lean:1` | SM (fix the stale comment) |
| 4 | `namespace C` holds two unrelated programs with the same 61 names (`C.e0`…`C.e72`): the ARM translator and the Expr emitter. They can never be imported together | `Nano/Codegen/JArm.lean:17`, `Nano/Expr/Emit.lean:14`; 0 co-importers | ND (rename breaks generated strings `EmitStr`) |
| 5 | 233 path references in comments/docs point at files that do not exist (old layout or archived notes) | §6 | SM |
| 6 | ~60 lemma statements are stated twice or more under different names (UInt64/Nat conversion, `renN`, `spine`, x86 copies of `JT` lemmas) | §4 | SM for most |
| 7 | 7 same-name private duplicates inside one namespace, co-imported in `Joint` | §4 table B | SM |
| 8 | Heavy imports: a parser file imports a `Run` file for two defs; a `Codegen` file imports `Main.Compile` | §5 | ND |
| 9 | Leaf files nothing mentions (no lakefile, script or doc): candidates for deletion | §2 | SM after owner check |
| 10 | Namespaces do not match folders (`Templates`, `NanoMain`, `JT`, `Proven`, `Bridge` used inside `Nano/Run`) | §7 | ND |

## 2. Import graph: dead files and leaves

Closure sizes (hand-written + generated, lines by `wc`): `Joint` 428 files / 114,940 lines; `JointCloseDM` 571 / 142,196;
`JointCloseX86` 556 / 140,173. 92 live non-generated files are in no `Joint*` closure; most are the RISC-V line
(`Nano/Base/Riscv/*`, `RvTop`, `SelfC`, `REVIEW`), tests, or `#print axioms` files, which is intended.

Leaves (imported by nothing) with no mention in any `.toml`, script or non-archive `.md`:

| file | lines only it reaches (est.) | note | tag |
|---|--:|---|---|
| `Nano/Expr/CLeanExpr.lean` | 1,197 (3 files, incl. `CLean`; third not identified) | no lakefile, script or doc names it; `Testing/nano/expr/lean_expr.lean` mentions `CLean` | ND: confirm unused, then delete chain |
| `Arm/apc/Blocks/AxiomsDMNTop.lean` | 474 (4 files, incl. `ArmDMNTop`, `KMem`) | axioms printer for a superseded top | SM |
| `Arm/apc/Blocks/AxiomsDMETop.lean` | 26 (incl. `ArmDMETop`) | same | SM |
| `Arm/apc/Blocks/AxiomsDMN.lean`, `AxiomsDMNanoTop.lean` | 3, 6 | same | SM |
| `Nano/Expr/CExprTop.lean`, `RvExpr.lean`, `EntryC.lean` | 10, 10, 19 | tiny tops; `RvExpr` is the only Expr-on-RISC-V statement | ND |
| `Testing/x86/X86K/KProbe.lean` | 14 | probe | SM |

Leaves that are mentioned but are worth a second look:

| file | evidence | tag |
|---|---|---|
| `Nano/Lexer/LaySound.lean` (+`LaySound1..3`, 1,644 lines) | only in `lakefile.toml` Chain434 roots; no top theorem imports layout soundness. Either the lexer story does not use it or a link is missing | ND |
| `Spec/Tree.lean`, `Spec/Ty.lean` (212 lines) | built by lakefiles, imported by nothing | report only (Spec/ not to be edited) |
| `Spec/ARM/Sail.lean` | intentionally unbuilt (`lakefile.toml:8`) | none |
| `Blocks/Axioms.lean` (502 lines reached only by it) | only in `Arm/apc/Blocks/NOTES.md` | ND |

Unresolved imports (files that cannot compile as written; all under Testing/, none in the proof):
`Testing/nano/emit_lexsplit.lean:1-2` (`Nano.ElabBVSelf`, `Nano.ElabBESelf`),
`Testing/denotes_real/kdec/kc/Base.lean:2`, `.../kc/Misc.lean:2` (`Bridge.KC.*`). Tag: SM (delete or archive).

`lakefile.toml` `Chain434` is a hand-listed root set of ~600 modules for Lean 4.34; it must be regenerated on every
file add/rename and is a likely source of drift. Tag: ND (keep or drop the 4.34 target).

## 3. Near-cycles (folder level)

Lean forbids file cycles; these are folder pairs with imports in both directions (count of edges).

| pair | A→B | B→A | example of the "backward" edge | tag |
|---|--:|--:|---|---|
| Lexer/Parser/Ownership/Codegen → Main | 4,1,1,4 | 6,10,3,3 | every stage's code file imports `Nano.Main.Chain` (`Nano/Lexer/Lex2.lean:10`, `Parser/Par1.lean:7`, `Ownership/Own.lean:16`, `Codegen/Gen.lean:11`) | SM: move `Chain`/`Prelude` to `Nano/Base` |
| Codegen ↔ Main | 4 | 3 | `Nano/Codegen/DBNode.lean:3` imports `Nano.Main.Compile` | ND |
| Parser → Run | 1 | 2 | `Nano/Parser/NumPBase.lean:6` imports `Nano.Run.NdProgW` | ND (§5) |
| Run ↔ SelfHost | 10 | 7 | `Nano/Run/RunsShift.lean` imports `SelfHost.Bridge.SemX`; `SelfHost/Bridge/MainConvF` imports `Run.NdTop` | ND |
| Ownership ↔ SelfHost | 2 | 3 | `Nano/Ownership/MainKeep.lean` imports `SelfHost.Bridge.MainOk` | ND |
| Parser ↔ Ownership | 2 | 2 | `Nano/Parser/NumPBase.lean:5` imports `Ownership.OwnPBase` (for `u_*` lemmas) | SM: move shared `u` lemmas to Base |
| Base → Main | 2 | 4 | `Nano/Base/Riscv/Back/{LinkL,Halt}.lean` import `Nano.Main.HaltFrame` | SM: move `HaltFrame` down |
| Run → Main | 14 | 1 | `Nano/Run/ArmEncOK.lean` imports `Nano.Main.TopOn` (the top theorem file) | ND |
| Bridge.Gen ↔ Bridge.Close | 3 | 54 | `bridge/Bridge/Gen/{ProgCkFacts,ShapeB}.lean` import `Bridge.Close.{Gen,Rename}` | SM: move those two files or the two targets |

Files whose name says another stage than their folder: `Lexer/ParTokWF`, `Lexer/MainTokWF`, `Ownership/MainKeep`,
`Parser/MainTyP`, `Parser/SelfOKP`, `Parser/DBPar`, `Codegen/DBNode`, `Main/DBStageE`. The `Main*`/`DB*` prefixes are
historical names, not stages. Tag: ND.

## 4. Duplicate lemmas

A. Same statement, different names (61 groups found by exact text match after whitespace normalization; a sample):

| statement | copies | tag |
|---|---|---|
| `r < 2^64 → r.toUInt64.toNat = r` | 7: `Nano/Run/JArmBitsL4a.lean:10`, `ArmRA.lean:57`, `ArmRA.lean:252`, `JArmBitsL4b.lean:12`, `NdDef.lean:30`, `ExprBridge.lean:12`, `Nano/Codegen/GenRef.lean:154` | SM |
| `a.toUInt64 = b.toUInt64 → a = b` (both < 2^64) | `Nano/Run/JArmStepA.lean:9`, `JArmStepB.lean:21`, `JArmStepC.lean:40` | SM |
| `u a - u b = u (a - b)`, `u_beq`, `u_lt` | `Nano/Ownership/OwnPBase.lean:18,24,29,38`, `Nano/Parser/NumPBase.lean:264-266` | SM |
| `spine (apps (.c n ls) as) = (.c n ls, as)`, `apps_inj` | `Nano/Expr/EvDet.lean:13`, `bridge/Bridge/Typed.lean:107,110`, `bridge/Bridge/Real/NanoTiny.lean:32,36` | SM |
| `renN D n = "ite" → n = "ite"`, `renX_eq_c`, `renN_prod` | `bridge/Bridge/Close/FullLpSann.lean:148-162`, `FullLpSdd.lean:115-122`, `bridge/Bridge/Gen/AnnRen.lean:21-24` | SM |
| the 9-lemma `qE_step … q_all` block | `Nano/Ownership/OwnWF.lean:77-143`, `Nano/Parser/ParSerLen.lean:40-109` (same text; `Q*` differ per namespace) | ND: one generic induction scheme |
| `add_ofNat`, `mapM_get`, `read_some`, `read_of`, `runs_trans` | `Testing/x86/X86K/Read.lean:7-46`, `Step.lean:37` copy `Nano/Run/HostGen.lean:10-32`, `HostOk.lean:24`, `Target.lean:225` | SM if X86K may import those `Nano.Run` files (it already imports `Nano.Run.NatImg`) |
| `(UInt64.ofInt x).toNat = …`, `ofInt_bv` | `Nano/Run/ArmTarget.lean:183`, `Arm/apc/Blocks/A64DM.lean:139`; `Nano/Run/RvEnc.lean:24`, `Nano/Base/V2/Sim.lean:30` | SM |
| `noNilLet … = true` by `decide +kernel` (proved twice, costs kernel time twice) | `Nano/Main/SelfC.lean:22`, `Nano/Expr/SelfSrc.lean:18` | SM |
| `kinds_cases`/`kinds_cases'`, `stF_none`/`stF_none'` | `Nano/SelfHost/Bridge/MainBridgeNode.lean:1455`, `MainConvX.lean:1057` vs `MainShift3.lean:74,80` | SM |

A single `Nano/Base/U64.lean` for the `toUInt64`/`ofInt` facts would remove about 20 of the 61 groups (estimate).

B. Same full name in two files:

| name(s) | files | status | tag |
|---|---|---|---|
| `C.e0..e72` (61 names) | `Nano/Codegen/JArm.lean`, `JArmTop.lean` vs `Nano/Expr/Emit.lean` | different bodies; never co-imported (0 modules) | ND |
| `Bridge.Close.lastArg_apps_bvar`, `bvarsE_bvar`, `lastArg_apps_append` | `bridge/Bridge/Close/AvoidShape.lean:51-67`, `FullLpT.lean:38-54` | private copies, both in `Joint` | SM |
| `Bridge.Close.itRK_it`, `nameRoot_str`, `renN_renS`, `shOfE_trS` | `RecNodup.lean:95`/`AvoidDef.lean:57`, `FullAux`/`RecNodup`, `AvoidNames`/`FullAux`, `AvoidShape`/`Stored` | co-imported, so at least one is private | SM |
| `JT.wordBytes_len`, `JT.liT_pos`, `JT.chk_lt` | `Nano/Run/NatSim.lean:25`/`NatImgLaws.lean:113`, `NatImgLaws.lean:22`/`NatA/Li.lean:78`, `JArmBitsL4b.lean:57`/`NatT/Li.lean:81` | co-imported | SM |

## 5. Heavy imports for little use (heuristic: names from the extra closure that appear in the importer)

"Extra" = lines reachable through this import and through no other import of the same file. Short names (`k`, `ok`)
cause false matches, so "names used" is an upper bound.

| importer → imported | extra lines (est.) | names used | tag |
|---|--:|---|---|
| `Nano/Codegen/DBNode.lean:3` → `Nano.Main.Compile` | 67,857 | opens `NanoMain`; puts the whole parser+ownership proof under a Codegen file | ND |
| `Nano/Run/JArmView.lean:14` → `Nano.Run.ArmEncOK` (→ `Main.TopOn`) | 67,901 | not checked by name | ND |
| `Nano/Parser/NumPBase.lean:6` → `Nano.Run.NdProgW` | 9,213 | `NB`, `NBL` (defined `Nano/Run/NdCG.lean:225,236`) | SM: move the two defs to a small file |
| `bridge/Bridge/Close/FullWf.lean:1` → `Bridge.Close.NGood` | 11,780 | 0 found in a 51-line file | SM: check, may only need a smaller import |
| `bridge/Bridge/Real/NanoTiny.lean` → `Nano.Expr.Correct` | 10,521 | ≤3 (`spine`, `app`, `m`) | ND |
| `Nano/Run/SemCases.lean:4` → `SelfHost.Bridge.MainConvF` | 5,930 | ≤1 | SM: check |
| `Nano/Run/RunsShift.lean` → `SelfHost.Bridge.MainBridge` | 9,207 | `inpW`, `LinearK` | ND |
| `bridge/Bridge/Close/FullLpC.lean` → `Close.LoopNoCEmit` | 5,903 | 1 theorem (`emitXs_allC_nmOk`) | fine (uses the top lemma); listed as the pattern is common |

## 6. End-to-end story by file names

| step | where a reader lands | does the name say it? |
|---|---|---|
| source text → tokens | `Nano/Lexer/Lex2.lean`, `Dsg.lean`; specs `Lex2Spec`, `DsSpec`; `Lay*` is layout | partly: `Ds`, `Dsg`, `Lay` need the README; `Lex2` implies a `Lex1` that is gone |
| tokens → AST | `Nano/Parser/Par1.lean`, `ParSpec.lean` | yes; but 90 `Par*` files, and `ParInv*` (51) vs `ParRun*` (37) are not explained by name |
| ownership | `Nano/Ownership/Own.lean`, `OwnSpec.lean` | yes |
| codegen | `Nano/Codegen/Gen.lean`; `GenTop`, `GenRef` | yes; `Gen` exists 4 times (`Codegen/Gen`, `Base/V2/Gen`, `bridge/Bridge/Gen/Gen`, `bridge/Bridge/Close/Gen`) |
| J machine | `Nano/Run/` (129 files): `Target.lean` (namespace `JT`), `J*`, `Nd*`, `EVS*`, `EVX*` | **breaks here**: no file is called "J machine"; `JLay`, `JNorm`, `JArm*` mix the machine with the ARM translator; `EV*`, `Nd*`, `CallProbe`, `Templates` are opaque |
| target ISA | RISC-V: `Nano/Run/RvTarget.lean`, `Nano/Base/Riscv/`; ARM: `Nano/Run/ArmTarget.lean` + `Arm/apc/Blocks/`; x86: `Testing/x86/X86K/` | **breaks**: three ISAs in three different trees; x86 proof lives under `Testing/`; `Blocks`/`Apc` do not say "ARM" |
| per-ISA top | `Nano/Main/RvTop.lean`, `Blocks/ArmDMRelease.lean`, `X86K/XRelease.lean` | naming differs per ISA (`C_correctLO`, `C_correct_native_release_armDM`, `C_correct_release_x86K`) |
| headline | `Main/Joint.lean` → `JointCloseDM`, `JointCloseX86` | **breaks for RISC-V** (finding 1). `Main/` (top) and `Nano/Main/` (compiler driver) share a name |
| Lean-meaning side | `Nano/Expr/`, `bridge/Bridge/{Gen,Close,Real}` | `bridge/` is not in the stage list; 15 flat `bridge/Bridge/Gen*.lean` files sit beside the `Gen/` folder; `Nano/Run/Bridge.lean:8` opens `namespace Bridge` inside Nano; `Nano/SelfHost/Bridge/` is a third unrelated "bridge" |

Stale references (233 distinct missing targets; top ones):

| reference | count | example | real location | tag |
|---|--:|---|---|---|
| `Testing/notes/{REVIEW,SEPARATION,EXPR,SYNTAX_EXP,NANO_V2_*,BRANCHES}.md` | ~35 | `Main/Joint.lean:89,251,305,307` (inside the headline docstring), `Main/JointLean.lean:4`, `Nano/Lexer/DsSpec.lean:2` | `Testing/notes/archive/…`; `REVIEW.md` exists nowhere | SM |
| `Compiler/…`, `Riscv/…`, `Nano/V2/…`, `Machine/…`, `C/GenArm.lean` (pre-2026-11-20 layout) | ~30 | `Arm/apc/Apc/Mach.lean:1`, `Nano/Base/V2/Enc.lean:6`, `Arm/apc/Blocks/A64DMN.lean:1`, `Nano/Main/ArmTop.lean:2` | `Nano/Base/Compiler`, `Nano/Base/Riscv`, `Nano/Base/V2`, `Nano/Run`, `Nano/Codegen` | SM (sed) |
| `Arm/CompilerArm.lean`, `Arm/proofs/…`, `Apc/Emit*.lean` | ~20 | `Arm/apc/Apc/Mach.lean:96`, `Arm/apc/Blocks/Branch.lean:2` | removed | SM |
| `Main/JointCloseSail.lean` | 5 live | `Arm/README.md:11`, `Testing/TRUST.md:60` | removed (TRUST.md:61 says so) | none |

## 7. Naming conventions

| aspect | Nano stage code (Lexer/Parser/Ownership/Codegen/Expr) | Nano proofs (Run, SelfHost, Main) | bridge | Arm/apc, Spec | X86K |
|---|---|---|---|---|---|
| def names | opaque codes `e9`, `s10`, `y16`: 34–89% of defs (forced by the self-hosted subset) | camelCase 57–70% | camelCase 75–79% | camelCase 44–60% | codes 47%, camel 25% |
| theorem names | snake_case, median 7–8 chars | snake, median 7–8 | `camelHead_snake_tail` 59%, median 10 | snake | snake, median 7 |
| namespace | by program/role, not folder: `C`, `ParRun`, `ParInv`, `NumP`, `OwnP` | `JT`, `Templates`, `CallProbe`, `NanoMain`, `SimW` | matches folder (`Bridge.Close`, `Bridge.Gen.*`) | `Proven.*` (old package name) | `X86K` |
| duplicate suffix | `'` on 1–4% of theorems; also per-file prefixes `bTUInj`/`c_toU_inj`/`tU_inj` for the same fact | same | `'` ~2% | — | — |
| `lemma` keyword | never used anywhere (0 of 8,171) | | | | |

Specific inconsistencies:

| item | evidence | tag |
|---|---|---|
| `Templates` spans 5 folders (Run 569, SelfHost 92, Parser 28, Codegen 8, Main 8) and `NanoMain` spans 7 | `Nano/Run/NdCG.lean:8`, `Nano/Codegen/DBNode.lean:4` | ND |
| `Proven.*` is used by Spec, Nano/Base, Arm/apc and 4 decls in Nano/Main; the package is now `proven` but nothing else uses it | `Spec/Top.lean:4`, `Nano/Base/Compiler/Iface.lean:9` | ND (Spec fixed) |
| `Bridge.GenNorm` namespace is declared in three files: `bridge/Bridge/GenNorm.lean`, `GenNames.lean`, `GenScope.lean` | namespace scan | SM |
| Per-ISA theorem names follow three patterns; ARM/x86 have `nano_theorem_dm`/`_x86`, RISC-V has none | §6 | ND |
| The same basename in several folders (20 names: `Gen`×4, `Mem`×3, `Step`×3, `Prelude`, `Sem`, `Loop`, `Check`, `Stored`, …) | basename scan | ND |
| Numbered splits without meaning: `LaySound1..3`, `MainShift1..4`, `ArmRA/ArmRA2/ArmRA3`, `NdTop/NdTop2`, `FullLpAll/FullLpAll2`, `JArmBitsL2/L4a/L4b` | file list | ND |

## 8. Not covered

- No build was run; "unused import" and "dead" claims are from text only and need `lake build` to confirm.
- Duplicate detection is exact-text only; lemmas equal up to variable renaming or argument order are not found.
- `Testing/nano`, `Testing/denotes_real` (146 loose `.lean` files) were only checked for unresolved imports.
- Heavy-import table: only the largest ~30 edges were looked at, and only three were opened by hand.
- Private vs public status of duplicates in §4B was inferred from the keyword on the header line.
