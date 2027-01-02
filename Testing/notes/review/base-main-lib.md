# Review: Nano/Base, Nano/Main, Nano/Lib (area `base-main-lib`)

Branch `keep_round1_integ2` @ 46e2b4b7. Read-only review; nothing but this file changed.
Method: static reading and grep. **Nothing was built**, so every "warning" below is predicted from the source, not
observed. Rows are ranked most important first inside each table.

Not covered (time): the proof bodies of `Base/Riscv/Steps/*`, `Base/V2/{Expr,Flat,Sim}`, `Base/Compiler/*`,
`Main/{TopOn,Compile,SemSelf,SemStable,ParCapBnd}` (headers and imports only); `Lib/MathProof` body; ROADMAP and
TRUST_READ were only grepped.

## 0. The two questions asked

**Does TABLES.md match the code?** Mostly yes: every "read by" entry I checked exists with the stated namespace
(`CallProbe.aluf/binR/aluF/binG/binL/bin6`, `SimW.ropOf`, `JT.aluV`, `ArmEnc.aluC`, `ExprSpec.binX`,
`Bridge.Typed.binHead`, `NanoMain.binop`, `MainTyP.opInfo_tab`; `CmpTab.sem`/`CmpOk`/`Br.f3` readers). Mismatches are
rows 1.1 to 1.5.

**Is "a new op touches 15 files" accurate?** The number reproduces exactly: running the `touch.sh` text of
TABLES.md:57-60 today gives chains 6, bounds 15, union 15, the same 15 files TABLES.md:49-55 names. But 15 is what
that grep counts, not what a new operator edits. It misses, by construction:

| missed | evidence | why the grep misses it |
|---|---|---|
| `Nano/Codegen/GenRef.lean` | :301, :694, :703, :769, :1933 (`… - 1 < 10`) | bound is on `tg K.X (i+1)` / `b`, not on a variable named `op` |
| `Nano/Run/NdCG.lean` | :97 (`tg K.X (i + 1) - 1 < 10`) | same |
| `Nano/Codegen/Gen.lean`, `GenArm.lean`, `JArm.lean` | GenArm:100,105 (`p == 10`, `p == 9`), JArm:282 | C source uses `p ==` chains |
| `Testing/x86/X86K/{JX86,XStep,XLaws}.lean` | JX86:118,155; XStep:509,585,611; XLaws:67 (10-way `op = 1 ∨ …`) | `^Testing/` is excluded, but the x86 back end is a headline (`JointCloseX86`) |
| guard/funct7 specials | `Run/NatSim.lean:150,155`, `Run/SafeRun.lean:160`, `Run/CjUnique.lean:158` (`op = 9`, `op = 10`) | only if the new op is guarded, has no ARM word, or has funct7 = 1 |
| lexer, `ParSpec.opInfo`, `Par1`, `ExprExact` | TABLES.md:53-55 says so itself | declared "not counted" |

Estimate (mine, not measured by editing): a new one-word ALU operator edits about **15 + 5 (GenRef, NdCG, Gen,
GenArm, JArm) + 6 front end ≈ 26** hand-written files, **+3** with x86 on, plus regeneration. TABLES.md:57 gives
"≈ 18"; its checklist step 3 names `NdCGv` but not `GenRef` or `NdCG`, and no step names the x86 files.
The honest sentence is "15 files hold an `op`-named literal chain or bound; about 26 to 29 are edited".

The comparison count is stale: `Testing/scripts/touch_cmp.sh` now prints chains 10, bounds **8**, union **16**
(TABLES.md:169-172 says 7 and 15). The new file is `Nano/Parser/ParInduct.lean:75` (`if c = 23 then 1 else 2`),
added by b693607 after the measurement.

## 1. Things that do not make sense or are wrong

| # | where | what | fix |
|---|---|---|---|
| 1.1 | `Nano/Main/README.md:32-123` | Three READMEs are concatenated. Parts 2 and 3 are titled `# Proof/Main` and `# Nano/V2Self/C`, folders that do not exist. Part 3 (:112-116) lists `Base.lean`, `Lex2.lean`, `Par1.lean`, `Own.lean`, `Gen.lean` as if they were in this folder, and points to `Proof/Cert`, `Proof/SrcLink` (:121-122) | keep part 1, fold what is still true of part 2 into it, move part 3 to `Nano/README.md` or delete |
| 1.2 | `Nano/Main/README.md:11`, `:108` | Driver given as `mC x = g41 x (o41 (y16 (s10 x)))`. Code (`Nano/Main/Sem.lean:23-24`) is `if C.l10 x == 1 then C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []`: layout check, desugar and numerals are missing. Top `README.md:69` also omits the `l10` check | copy the line from Sem.lean |
| 1.3 | `Nano/Main/README.md:22`, `:28`, `:44`, `:52` | "interim abstract-step for ARM", "ARM final theorem is modulo `A64Sem` for now", "Arm/sail". Top README says ARM is proved on DeepMind's model; `Arm/sail` was removed (ARCHIVE.md). Same in `Nano/Main/ArmTop.lean:2-3` ("or the Sail ARM model", `Machine/A64Sem.lean`) and `NativeTop.lean:2-3` ("Sail: only `a64SailN` is missing") | reword to the current state |
| 1.4 | TABLES.md:13 and `README.md:74`, `Nano/Base/README.md:13` | `tag`/`prec` "read by `ParSpec.opInfo`"; README: table is "read by Sem, parser, Gen". `ParSpec.opInfo` (`Nano/Parser/ParSpec.lean:102-104`) is its own literal table; `MainTyP.opInfo_tab` (:271) only checks it agrees. C's `Gen.g31` does not read the table either | say "checked against" for parser; drop "Gen" |
| 1.5 | `Nano/Base/OpTab.lean:10` vs `:11` | Header: "Imports only the nano-v2 instruction names (`ROp`)". It imports all of `Nano.Base.V2.Gen` (329 lines, the v2 code generator) to get one enum (`V2/Gen.lean:17`) | see 3.2 |
| 1.6 | `Nano/Main/SemCore.lean:1-3` | "depends on the parser's AST (Nano.Parser.ParSpec) only". It also imports `OpTab` and `CmpTab` (:5-6), and through `OpTab` the v2 back end (`V2.Gen`, `V2.Lang`) | fix header; see 3.2 and 4.1 |
| 1.7 | `Nano/Base/Riscv/Back/Halt.lean:3` | "DRAFT: not yet checked (needs deps/sail-riscv-lean)". The file is imported by `Nano/Main/RvTop.lean` (RISC-V headline) and is in the default build | delete the sentence |
| 1.8 | `Nano/Main/Sem.lean:1-4`, `:21`, `:51` | "split out of Main.lean", "stays in Main.lean", "not in `C/Main.lean`, which holds the old chain", `BndStage` "pending". No `Main.lean` or `C/` exists; `ParCapBnd.lean:1-2` proves `BndStage` | update |
| 1.9 | `Nano/Main/SelfLink.lean:2` | "hypothesis `hsrc` until D's source link lands". `SelfC.lean` header says the link (`SrcGen.link_pc`) exists and is used | reword: `self_meaning` is the generic form, `SelfC` discharges `hsrc` |
| 1.10 | `Nano/Main/REVIEW.lean:1`, `:19`, `:30`, `:41` | Notes path `Testing/notes/NANO_V2_REVIEW.md` (file is in `Testing/notes/archive/`); `Proof/Main/…`, `Proof/Machine/RunsDef.lean` paths | fix paths. This is the file the owner is told to read first |
| 1.11 | `Nano/Base/README.md:3`, `:8-23` | Table lists `OpTab.lean` but not `CmpTab.lean` or `Enum.lean`. Totals "33 files, 4,566 lines, spec 1"; actual 34 `.lean` files, 4,698 lines, and `CmpTab` is spec like `OpTab` | add the two rows, recount |
| 1.12 | `Nano/Main/README.md:6-18` | Contents table has 12 of 22 `.lean` files. Missing: `SemCore`, `SemSelf`, `SemStable`, `NoCapCore`, `HaltFrame`, `NativeEnc`, `NativeNano`, `NativeRelease`, `NativeTop`, `REVIEW` (only under "start") | add rows |
| 1.13 | `Nano/Base/V2/README.md:4`, `:24` | "`Nano/V2Self` reuses" (no such folder); model path `../deps/sail-riscv-lean` (lakefile: `-435`) | fix |
| 1.14 | `Nano/Base/Compiler/Iface.lean:1,6`; `MOp.lean:1-4`; `Riscv/Steps/GenMul.lean:5`; `Riscv/Back/{TopCore,LinkL}.lean` headers; `Riscv/Steps/{WordsBase:2,Branch:8}` | Point at removed files: `Proven/Mach/{…,Stmt,…}`, `Compiler/BLang.lean`, `Riscv/Back/Wide.lean`, `Riscv/Back/BootReset.lean`, `Back/Top.lean`, `Riscv/Legacy/…`; "compiles under Lean 4.29.0 and 4.34.1"; "the optimiser". `Riscv/Back/` holds only `Halt`, `LinkL`, `TopCore` | reword or cite ARCHIVE.md |
| 1.15 | `Nano/Base/V2/Lang.lean:2` | "PROVISIONAL until worker 1's frozen spec (NANO_V2_SPEC.md) lands" | stale; delete |
| 1.16 | `Nano/Main/README.md:61,63,90`; `TopOn.lean:5`; `NoCapCore.lean:2`; `Prelude.lean:1`; `SemCore.lean:20` | `Machine/HostOk`, `Bridge/MainShift4`, `Machine/GUniform.lean` (now `Nano/Run`, `Nano/SelfHost/Bridge`); `CLEANUP_PLAN`, `SIMPLIFY_AUDIT`, `NANO_V2_CHECKPOINT.md`, `NANO_V2_MAIN.md` are in `Testing/notes/archive/`; TABLES.md:182 cites `STRUCTURE_SURVEY_2`, which is not in the tree | fix paths |
| 1.17 | `Nano/Main/NoCapCore.lean:5` | "Not used by any statement yet"; fine, but README MAP (`README.md:29`) reads as if `NoCap` already went through `SemCore` via this file | one clarifying clause |
| 1.18 | headers of `SelfC`, `SelfLink`, `RunsTopO`, `DBStageE`, `ParCapBnd`, `Sem.lean:38-51` | "Opus box E", "Box O", "boxes B/C", "D's …": session labels a new reader cannot resolve | replace by the module name |
| 1.19 | TABLES.md:36-39 (step 1) | Does not mention two more edits inside `OpTab.lean` for a new code: the literal lists in `row_bad` (:105-107) and `guard_iff` (:116-117) | add to step 1, or see 3.3 |
| 1.20 | `Testing/notes/TRUST.md:76` | Line numbers for `Sem`, `means`, `defMeanR`, `defMeanX`, `depthOf`, `κC` are each one too high (actual 186, 180, 160, 177, 166, 195) and `prim` one too low (44) | regenerate the row |

## 2. Build warnings and hints (static; not built)

| # | where | what | fix |
|---|---|---|---|
| 2.1 | 11 files: `Base/Riscv/Steps/{GenBranch:8, MemStep:11, GenMem:11, GenMul:18, WordsBase:8, Branch:13, Step:7, GenRegs:9, GenALU:8, GenTac:12}`, `Back/Halt:9` | file-wide `set_option maxHeartbeats 0` (no limit) and `maxRecDepth 1000000` | scope with `… in` on the theorems that need it; a file-wide 0 hides a proof that got slow. Needs a build to find which ones |
| 2.2 | 10 files in `Base/Riscv/Steps` + `Direct/MemModel:8` | file-wide `linter.unusedVariables false`; 11 files `linter.unusedSimpArgs false`; 5 macros with `linter.unnecessarySimpa false` (`Step:338`, `GenTac:300`, `GenMem:165`, `Branch:209`, `MemStep:102`) | turn the linters back on per file and delete what they report. The five macro lines are one macro copied five times (3.5) |
| 2.3 | `Nano/Main/SemSelf.lean:122-123`, `SemStable.lean:207` | `#print axioms` in ordinary proof modules: build output noise on every rebuild | move to `REVIEW.lean` or delete (`review_axioms.sh` is the pin) |
| 2.4 | `Nano/Lib/Math.lean` (8 fuel-zero arms, e.g. `| 0, b, e, r => r`) | unused pattern variables: about 16 warnings when `NanoLib` builds (estimate; pattern-variable linting is on by default) | the file is nano source and cannot hold `set_option`; set the linter option for lib `NanoLib` in `lakefile.toml`, or use `_` if the subset accepts it |
| 2.5 | `Nano/Main/SelfC.lean:16,20,24,27` | `maxRecDepth 200000 in` four times; scoped, acceptable | none |
| 2.6 | `Nano/Main/Prelude.lean:9` | `len'` is used only by `Nano/Tests/MainCert.lean:151` | keep only if the prelude text must equal `Testing/nano/v2f/Prelude.lean.txt`; say so in a comment |
| 2.7 | `Nano/Base/OpTab.lean:40`, `:19`; `CmpTab.lean:38-44`, `:51-53` | columns nothing reads: `OpTab.Row.x86` (0 readers), `Row.code` (only `row_code`), `CmpTab.Br.arm`, `Br.x86`, `Row.tag`, `Row.code`. TABLES.md says so for most | wire them (3.4) or delete; an unread column can drift from the real encoder without any proof failing |

No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `unsafe` in the area. `partial def` only in
metaprograms (`SailEval.lean:271,319,327,437`, `Enum.lean:62`), which is fine. No unused import found by grep.

## 3. Organization and extensibility

| # | what | evidence | kind |
|---|---|---|---|
| 3.1 | `Nano/Base` imports `Nano/Main`: `Base/Riscv/Back/{Halt,LinkL}.lean` import `Nano.Main.HaltFrame`, which itself imports only `Spec.Top`. The support layer depends on the top layer, and lib `NanoBase` pulls a `NanoSelf` module | import lines of the three files | safe mechanical: move `HaltFrame` to `Nano/Base/` (4 import lines) |
| 3.2 | `OpTab` imports `V2.Gen` for `ROp` only, so the statement-level `Sem` (`SemCore`) imports the v2 code generator | `OpTab.lean:11,30`; `V2/Gen.lean:17`; `SemCore.lean:5` | safe mechanical: put `ROp` in its own 15-line module imported by `V2.Gen` and `OpTab`. Alternative (needs design): drop the `rop` column, `SimW.ropOf` is its only reader (`Run/RvEnc.lean:12`) |
| 3.3 | Adding a code edits 7 places inside `OpTab.lean` (row, `row_big`, simp list :84, `OpOk` :88, `ok_cases` :92, macro :98, `row_bad` :107, `guard_iff` :116) and a similar set in `CmpTab.lean`. A list `rows : List Row` with `row op := rows.getD (op-1) bad`, `OpOk op := 1 ≤ op ∧ op ≤ rows.length`, and `enum_cases` from `Nano/Base/Enum.lean` (already in Base, built for this) would leave one edit | `OpTab.lean:48-117` | needs design: the `row.eq_k` simp behaviour (TABLES.md:27-28) must be kept, and build time re-measured (Part 2 was already +9.2%, TABLES.md:196) |
| 3.4 | Front end and C keep private copies of table data: `ParSpec.opInfo` (literal, checked), `ParSpec.pExpr` 23/20 (unchecked, `CmpTab.Row.tag` unread), `ArmEnc.compBr` and x86 `e128` (unchecked against `Br.arm`/`Br.x86`), and the x86 files keep full `op` chains | `ParSpec.lean:102`; `JX86.lean:128`; `XLaws.lean:67` | needs design. Cheapest step, safe mechanical: one `decide`/`rfl` lemma per copy stating it equals the column, as `opInfo_tab` does, so drift fails the build |
| 3.5 | `aluC` is defined twice with the same body | `Nano/Run/ArmEnc.lean:83`, `Arm/apc/Blocks/ArmBlockDefs.lean:39` | safe mechanical (one imports or restates the other with an `rfl` lemma); outside this area |
| 3.6 | `Nano/Main` holds four unrelated things: nano source (`Prelude`, `Chain`), spec (`SemCore`, `NoCapCore`, `Compile`'s `compileC`), top theorems (`TopOn`, `RvTop`, `ArmTop`, `Native*`, `Self*`), and Sem meta-theory (`SemSelf`, `SemStable`) | file list | needs design: e.g. `Nano/Sem/` for the four Sem files, `Prelude`/`Chain` next to the lexer. Many imports change |
| 3.7 | Five ARM entry files with near-identical shape and unclear status: `ArmTop` (rv2arm, `EncOK`), `NativeTop` (GenArm, premise bundle `NativeTemplatesOK` still open, `NativeTop.lean:23`), `NativeEnc`, `NativeNano`, `NativeRelease` (no premise). Only the last is the headline route | headers; `Arm/apc/Blocks/ArmDMNTop.lean:11` still takes `H : NativeTemplatesOK` | needs design: mark in the README which is live and which are superseded routes; archive the open one if it will not be closed |
| 3.8 | `lakefile.toml:33` says "all of Nano (= NanoSelf + NanoBase)" but lib `NanoSelf` (:14) has no `Nano.Expr.+` glob and `NanoLib` exists; `Chain434` (:41-45) is a hand-listed roots lib for "lean-4.34" with Legacy wording | lakefile | out of area; reported because Main/Base/Lib are configured there. Check `Nano/Expr` is reached by the default targets |
| 3.9 | `Nano/Lib` is root-namespace nano source plus a proof file nobody imports; that is the intended shape | `Lib/Math.lean:1-4` | none |
| 3.10 | The step-macro tail `(by set_option linter.unnecessarySimpa false in simpa using $hq) ?_ ?_ ?_))` appears in 5 files | 2.2 | safe mechanical, if the macros can share one helper (not checked) |

## 4. Soundness and trust

No soundness problem found. Two trust-surface points, both with evidence:

| # | what | evidence | action |
|---|---|---|---|
| 4.1 | `OpTab` and `CmpTab` are now part of the trusted statement: `Sem` evaluates `(OpTab.row op).lean` and `CmpTab.sem`, and `Sem` is a headline statement word. Neither file is named in `Testing/notes/TRUST.md`, `TRUST_READ.md` or `Testing/TRUST.md` (0 grep hits); TRUST.md:76 lists `Sem` as "~40 lines" in SemCore only | `SemCore.lean:37-38`; `CmpTab.lean:107`; grep | add `OpTab.row` (columns `lean`, and `OpOk`) and `CmpTab.row`/`sem`/`CmpOk` to the trust list. A reviewer must read the `lean` column (10 one-line entries) and three `sem` entries; the other columns are proof-side |
| 4.2 | An unknown comparison code means unsigned `<` on the machine side (`CmpTab.bad`, :63-64) while `Sem` rejects it. Safe today because every consumer takes `CmpOk` or goes through `IfHd`; it is a silent default, unlike `OpTab.bad` (zero, no encoding) | `CmpTab.lean:12`, `:63`; TABLES.md:99-100 | none needed; keep the asymmetry documented where it is |

`ArmEnc.aluC` falls back to the `eor` word for a code with no ARM word (`ArmEnc.lean:83`, `.getD 0xCA000000`).
TABLES.md:25-26 documents it as matching C's `e58`; correctness for code 10 rests on the multi-word template proofs,
which I did not read.
