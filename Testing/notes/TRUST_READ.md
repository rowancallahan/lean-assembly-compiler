# TRUST_READ: what a reader must read and trust for the headline

**Stale in places (note added 2026-12-10, not re-measured).** Since the measurement: (1) the operator and comparison
tables `Nano/Base/OpTab.lean` / `CmpTab.lean` were added and are read by `Sem` (Nano/Main/SemCore.lean `binop`, `ev`)
and by `emitXs` (Nano/Expr/ExprSpec.lean), so they belong to the statement closure but are not listed below;
(2) file lengths and line numbers have shifted (e.g. `PreOk` is at bridge/Bridge/Close/Gen.lean:152, `PreludeOk` at
Close/Final.lean:349, `gen4Stmt` at Close/Ite.lean:277; Lex2 / Dsg / Lex2Spec are 334 / 216 / 235 lines by `wc -l`,
the list below counts declaration ranges only). Regenerate with the commands under "Method" before relying on a
line number. Summary of trusted definitions with current pointers: Testing/notes/TRUST.md.

Measured on keep_round1_trim @ 81a9d816 (statements identical to green), 2026-12-04, by
`Testing/scripts/trust_closure.lean` (closure) and `Testing/scripts/trust_report.py` (buckets, lines, this list).

## Method
Roots: the TYPE of `Joint.nano_theorem` (Main/ package) and the TYPE of `NanoMain.C_correctLO : CompileCorrect riscv
compileC` (root package, the RISC-V instance). ARM: the TYPE of `JointCloseDM.nano_theorem_dm` (Main/JointCloseDM.lean,
the DeepMind instance), measured on S5 (it needs the DeepMind checkout `../deps/code-verification`); see "ARM (DeepMind)".
Closure: for every constant reached add the constants of its type; for definitions / opaques / instances also those of
the value; for inductives their constructors, recursor and mutual block (constructor types give the field types); for
theorems the TYPE only, never the proof. `Expr.proj` counts its structure. Lines are Lean's declaration ranges
(docstring included), merged per file so nested/auxiliary declarations count once.

Reproduce (from the repo root, after `cd Main && lake build Joint Nano.Main.NoCapCore` and `lake build Nano.Main.RvTop`):
```
Testing/scripts/trust_closure.sh Main "Joint" "Joint.nano_theorem" "" a_main.tsv
Testing/scripts/trust_closure.sh Main "Joint Nano.Main.NoCapCore" "Joint.nano_theorem NanoMain.NoCap'" "ExprSpec.NoCap" b_main.tsv
Testing/scripts/trust_closure.sh . "Nano.Main.RvTop" "NanoMain.C_correctLO" "" a_rv.tsv
Testing/scripts/trust_closure.sh . "Nano.Main.RvTop" "NanoMain.C_correctLO" "NanoMain.compileC" c_rv.tsv
# ARM, on S5 (ARM=1 uses lake -f lakefile-arm.toml --packages=lake-packages-arm.json):
ARM=1 Testing/scripts/trust_closure.sh Main "JointCloseDM" "JointCloseDM.nano_theorem_dm" "NanoMain.compileNano" dm.tsv
python3 Testing/scripts/trust_report.py stmt.json a_main.tsv c_rv.tsv --md stmt.md
```
Each TSV row: name, kind, module, first/last line, `t`/`v` (reached through a type / only through a definition body),
the parent it was first reached from (so `why is X here` is a parent chain).

## Totals (constants per bucket; OURS also as files / declaration lines)

| run | core (Init/Std) | con-leche | Sail RV (LeanRV64D + Sail) | DeepMind | OURS constants | OURS files | OURS lines |
|---|---:|---:|---:|---|---:|---:|---:|
| (a) nano_theorem + C_correctLO, as is | 2,151 | 2,880 | 5,171 (4,993 + 178) | — | 2,348 | 89 | 6,395 |
| (b) as (a), NoCap' for NoCap | 2,151 | 2,880 | 5,171 | — | 2,349 | 90 | 6,399 |
| (a) without compileC's body (the reading list below) | 2,149 | 2,880 | 5,171 | — | 1,529 | 65 | 2,660 |
| nano_theorem alone | 1,730 | 2,880 | 0 | — | 1,510 | 62 | 2,588 |
| C_correctLO alone | 1,939 | 0 | 5,171 | — | 1,473 | 36 | 4,803 |
| ARM: nano_theorem_dm, without compileNano's body (S5) | 1,866 | 2,880 | — | 826 | 1,522 | 67 | 2,631 |

## Findings
1. **The NoCap' swap removes nothing (b).** (b) only adds `NoCap'` (4 lines); nothing drops out. ParSpec and Sem stay:
   `NoCap'` itself names `DsSpec.LexesD`, `ParSpec.ParsesProgram`, `NumSpec.numOkP` and `Sem κC`; and the statement's
   source semantics reaches `pOf` anyway: `CompileCorrect machine compile` takes the instance `Program SrcC`
   (`NanoMain.instProgramSrcC`) whose run is `srcRun = (pOf s.text).bind (Sem κC · inp)` (Nano/Main/Compile.lean). So
   `pOf` (with `Classical.choose`), ParSpec (270 lines) and SemCore (116 lines) are the meaning of programs and stay in
   any honest statement; the swap pays off only if `srcRun` is restated through the relations as well (then `pOf` and
   `Classical.choose` leave; ParSpec/Sem do not).
2. **`compileC`'s body is in the closure** (it is a definition named by `C_correctLO`'s type): 474 declarations / 3,784
   lines, the compiler itself (Par1 1,258, NumC 710, Own 542, Gen 472, Lex2 233, Dsg 175, ...; appendix). The theorem
   says that whatever it computes is correct, so a reader need not trust it, only read `compileC`/`spaceC` (the work
   bound `memoryNeeded` uses).
3. **The prelude fact `Close.PreludeOk` / `envClose` pulls in the bridge checker:** 1,187 lines over 47 bridge files.
   `PreOk` (bridge/Bridge/Close/Gen.lean:156) is a Boolean checker over the prelude stream, and through it come the
   expected-statement tables `GenTabs.thmsAll` / `headsX` (GenBits 97, GenBuf 48, GenIte 45 lines), the name table
   `preNameRoots` (Close/PreNames.lean, generated by Testing/denotes_real/PreRoots.lean), `GenNorm` (158), `VType`
   (105) and `NanoLDen` (122, con-leche Expr builders). These are executable checkers, not specifications: the biggest
   item to shrink before the Spec/ move (characterising lemmas for envClose, per ROADMAP).
4. **`emitXs` (ExprSpec.lean, 327 lines incl. `emit` 78 lines)** is the largest single file the statement needs.
5. **No proofs leak in:** the only named theorems reached are the two roots. 144 other theorems are reached only
   through definition bodies and are auto-generated (`_proof_n` of derived `DecidableEq` instances in ParSpec etc.).
6. **con-leche (2,880 constants)** comes from `EmittedModel` / `MainDenotes` (its Expr, Env, Model, Denotes) and from
   `PreOk`'s use of its declaration format; it is external (pinned rev) and counted only.
7. **Sail RV (5,171)** comes from `Proven.Top.riscv` (Spec/RiscvMachine.lean); counted only.

## ARM (DeepMind)
Measured on S5 from the TYPE of `JointCloseDM.nano_theorem_dm` (`Joint.nano_theorem_loaded` on `Proven.Top.armDM` with
`compileNano`), without expanding `compileNano`'s body: core 1,866 | con-leche 2,880 | DeepMind 826 constants, all
`Arm64.Trusted.ISA.*` (external, counted only) | OURS 1,522 constants / 67 files / 2,631 declaration lines.
- 62 of the 65 RV statement files (the reading list below) are shared with ARM.
- RV only: Nano/Main/RvTop.lean, Spec/Riscv.lean, Spec/RiscvMachine.lean.
- ARM only: Spec/Loader.lean 31 lines, Spec/ARM/DeepMind.lean 29, Main/JointCloseDM.lean 15, Nano/Main/NativeNano.lean 2,
  Arm/apc/Blocks/ArmDMRelease.lean 2 (79 lines in all). The loader contract (`LoaderMaps`, Spec/Loader) is the extra
  thing an ARM reader must trust.
- Compiler body: Nano/Codegen/JArm.lean and JArmTop.lean are the only ARM-specific files of `compileNano`'s body; as with
  `compileC`, it is what the theorem proves correct and need not be trusted.

## x86-64 (Kraken): PENDING OWNER SPEC REVIEW

Added 2026-12-10 on green @ afd07e0a. Opt-in (`X86=1`, Main/lakefile-x86.toml). NOT measured with `trust_closure.sh`: that needs
the Kraken checkout (`../deps/kraken` @ 120924f9) and the x86 lake build, neither present where this note was written, so the
Kraken rows below carry no count; the file lines are `wc -l` of the committed files (physical lines, not the
declaration-range lines used above, so they are not comparable to the tables above).

Root: the TYPE of `JointCloseX86.nano_theorem_x86` (Main/JointCloseX86.lean, 30 lines): `Joint.nano_theorem_loaded` on
`Proven.Top.x86K` with `X86K.compileNanoX86`. Same statement shape as `nano_theorem_dm`; axioms `propext`,
`Classical.choice`, `Quot.sound`; `leanchecker --fresh JointCloseX86` exit 0 (X86_STATUS.md).

| what a reader must trust | where | wc -l | status |
|---|---|--:|---|
| **the machine** `x86K : Machine`: state = Kraken `MachineState` + code bytes + oracle; `step` = decode, Kraken `Instr.interp`, resolve effects; `observe`; `ramStart` 0x80000000, `ramEnd` 0xC0000000; `configured := True`; `mapping := x86Mapping` (`kept` = rbx, rsp) | `Testing/x86/Spec/X86/Kraken.lean` (**proposed Spec file; outside `Spec/`, pending owner review**; moving it is a pure rename) | 278 (decoder `x86Decode` L94–220, machine L221–278, register map and `X86Dec` L27–93) | proposal |
| the loader contract `LoaderMaps`, `CompileCorrectLoaded`, `StartCorrect`, `Finishes`, `memoryNeeded` | `Spec/Loader.lean`, `Spec/Top.lean`, `Spec/Alloc.lean` | shared with ARM | in `Spec/` |
| `X86Executable` / `X86Writable` (what the loader premise asks of pages) | in Kraken.lean (above) | in the 278 | proposal |
| **Kraken's x86-64 semantics**: `Kraken.X64.Semantics` and what it imports (`MachineState`, `Instr.interp`, `Effects`, `Operation`, flags, `NondetSupportingType`) | AeneasVerif/kraken @ 120924f9 (MIT, not vendored, never edited) | not measured (X86_PLAN §1: Kraken is about 20k lines in all, including AArch64, parser, printers and tests; the x86 core we import is smaller) | external |
| the statement files shared with RISC-V/ARM (`emitXs`, `NoCap`, `Sem`, `Close.PreludeOk`, con-leche side) | see "Reading list" above | same statement files as ARM (not re-measured for x86) | as above |
| the compiler body `compileNanoX86 = compileGen genNanoX86` (named by the type, **not trusted**: the theorem says what it computes is correct) | `Testing/x86/X86K/XTop.lean` L15–19; `JX86.lean` 200 + `JX86Top.lean` 14 (nano source of the J → x86-64 translator `e124` and C + translator `e126`) | 214 + 5 | proved |
| native runner (not in the theorem; links the model to a real CPU) | `Testing/nano/v2self/run/shim/shim_x86.c` | 55 | testing |

What the Spec proposal asserts, in the places where a reader should look twice:
* **The decoder is trusted, not proved.** It accepts only the 28 fixed-length forms the back end emits and returns
  `none` for anything else. It is checked against `objdump -d` and native runs (`Testing/x86/check`: `objdump_check.py 200`
  5,600 encodings, 0 mismatches, 2,520 mutants, 0 disagreements; `image_check.py` decodes the translator's and N_x86's whole
  images, 27,820 and 213,421 instructions, exactly as objdump does), never against Kraken itself or the hardware manual.
* **`undefined` values**: the oracle is universally quantified, so every resolution of Kraken's `undefined` effects is covered.
* **Access checks**: `require_read/write/exec_access` are taken as satisfied (as in Kraken's `Effects.All`); a load or store
  outside Kraken's `dmem`, any fault and any unimplemented operation have no successor. So "the run exists" does not
  claim that real hardware page permissions hold; the loader premise (`LoaderMaps`) carries that.
* **`configured := True`**, no privilege or mode state; `rsp` is a J register (J2) and is in `kept`.
* **Division** is a 150-byte shift-subtract routine (D1), stated as one block fact; `/0` = all ones, `%0` = dividend.
* Kraken pin: 120924f9; its core builds in 20–30 s cold in the repo's toolchain without edits (X86_STATUS, X86_PLAN §1).

Compare ARM: the DeepMind route adds `Spec/ARM/DeepMind.lean` (in `Spec/`, frozen) and a third-party model counted but not
read; the x86 route adds one proposed Spec file (278 lines, the decoder being the largest hand-written piece) and Kraken.
A reader of the RV headline can skip this section.

## Reading list (OUR declarations for (a) without compileC's body; files by depth from the roots, source order)
Kinds: def / induct (inductive or structure) / thm (statement only) / opaque. "lines" includes the docstring.

#### Main/Joint.lean — 49 of 339 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 26 | `Joint.DenotesMainV` | def | 4 | **`DenotesMain`, with the output's denotation stated**: `encL v` denotes `Y`, and main at the input denotes `Y… |
| 209 | `Joint.EmittedModel` | induct | 17 | **a con-leche model of the EMITTED program**: the prelude's environment extended by the program's emitted defi… |
| 227 | `Joint.EmittedModel.MainDenotes` | def | 3 | in the model, the emitted main applied to the input denotes what the byte list `v` denotes (`DenotesMainV`) |
| 297 | `Joint.nano_theorem` | thm | 25 | **THE HEADLINE THEOREM, as stated to a reader** (machine-generic; `nano_correct` restated). If the compiler ac… |

#### Nano/Main/RvTop.lean — 3 of 55 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 41 | `NanoMain.C_correctLO` | thm | 3 | **C is correct** (RISC-V): the generic `C_correct_on` for `rvTarget` |

#### Nano/Expr/Entry.lean — 2 of 78 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 24 | `ExprSpec.NoCap` | def | 2 | the meaning of `t` on `inp` does not stop at Gen's buffer capacity |

#### Nano/Expr/EntrySrc.lean — 11 of 51 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 11 | `ExprSpec.Finishes` | def | 11 | the run from `startState` ends in `finishState` as `CompileCorrect` promises, with output `v` |

#### Nano/Expr/ExprSpec.lean — 327 of 440 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 11 | `ExprSpec.X` | induct | 4 | the fragment: bvar, const (closed levels), app, lam, forallE, letE (nondep flag), nat literal |
| 26 | `ExprSpec.apps` | def | 1 |  |
| 27 | `ExprSpec.U` | def | 1 |  |
| 29 | `ExprSpec.shTy` | def | 3 |  |
| 32 | `ExprSpec.psSh` | def | 1 |  |
| 34 | `ExprSpec.lit` | def | 4 |  |
| 39 | `ExprSpec.binX` | def | 11 | `.bin` op codes 1..7 → (class op, instance) |
| 51 | `ExprSpec.X.lift` | def | 8 | shift free bvars ≥ `c` by `d` |
| 59 | `ExprSpec.X.inst` | def | 8 | substitute `v` for bvar `k` (and lower the bvars above it) |
| 67 | `ExprSpec.X.uses` | def | 8 | bvar `k` occurs |
| 75 | `ExprSpec.X.dropHead` | def | 4 | drop the LEADING `letE`s whose variable is unused (nested ones stay) |
| 80 | `ExprSpec.beqInstU` | def | 6 | the BEq instance Lean 4.35.0-rc3 elaborates for `==` on UInt64 (through `Std.LinearOrderPackage`; the instance… |
| 87 | `ExprSpec.iteX` | def | 12 | for `<`, Lean's `UInt64.decLt` instance takes the operands with their LEADING unused `have`s dropped (observed… |
| 100 | `ExprSpec.primInfo` | def | 5 | prim ids 1..9 (ParSpec.primSig): name, parameter kinds incl. the input, result |
| 106 | `ExprSpec.sideLets` | def | 6 | the side info: `let` forms (true = `let (a, b)`) and nil forms (true = `[]`), in source order |
| 112 | `ExprSpec.sideNils` | def | 5 |  |
| 119 | `ExprSpec.Na` | induct | 4 |  |
| 134 | `ExprSpec.Sd` | def | 2 | side info state: the remaining `let` and nil flags |
| 138 | `ExprSpec.annot` | def | 18 | annotate in pre-order, consuming the side flags |
| 161 | `ExprSpec.Bs` | def | 2 | binder stack (innermost first; position = de Bruijn index): slot and kind |
| 164 | `ExprSpec.findB` | def | 4 | the innermost binder satisfying q: its index |
| 169 | `ExprSpec.findSlot` | def | 5 | the innermost value binder of slot s: (index, shape) |
| 175 | `ExprSpec.inpX` | def | 1 |  |
| 177 | `ExprSpec.fresh` | def | 2 | a slot s is fresh: every binder ends at or below it |
| 180 | `ExprSpec.agree` | def | 2 | an inferred shape agrees with the claimed one (a CONTINUE has none) |
| 183 | `ExprSpec.expSplit` | def | 4 | the expected component shapes of a pair |
| 188 | `ExprSpec.Cx` | induct | 6 |  |
| 195 | `ExprSpec.natE` | def | 8 | a literal-only term of numeral class Nat: literals and Nat-bound slots under `if` branches and `let`s (a `let`… |
| 204 | `ExprSpec.natPair` | def | 4 | a tuple value with a Nat-class literal field (`let p := (1, ..)`): Lean types the field Nat; not supported |
| 209 | `ExprSpec.nameS` | def | 1 |  |
| 211 | `ExprSpec.leadInp` | def | 4 | leading input parameters: their count and the rest |
| 216 | `ExprSpec.inps` | def | 5 | the arguments of a parameter list that is all input parameters |
| 222 | `ExprSpec.isFuelAt` | def | 4 | G5: the fuel argument of a non-tail self-call is the fuel binder's slot, `LOCAL s 1` |
| 228 | `ExprSpec.emit` | def | 78 | emit `e` at expected shape `exp` (none: no expected type, as for a `let` value): the Expr and the shape of its… |
| 332 | `ExprSpec.binders` | def | 4 | parameter binders from slot `s` |
| 337 | `ExprSpec.piX` | def | 1 |  |
| 338 | `ExprSpec.lamX` | def | 1 |  |
| 340 | `ExprSpec.emitDef` | def | 16 | one def: (type, value); the body's shape must be the result shape |
| 357 | `ExprSpec.natList` | def | 5 | the def's slots of numeral class Nat: `NumSpec.slotNat ks ws da` on slots 0..nslots, the groups computed once |
| 369 | `ExprSpec.reserved` | def | 5 | names a program may not use for its defs: the fragment's fixed constants |
| 375 | `ExprSpec.emitAllL` | def | 13 | the Exprs of a parsed program (defs `ds`, bodies `as` from position `i`, side flags `st`): (name, type, value)… |
| 389 | `ExprSpec.emitAll` | def | 3 | with each def's Nat slots (`natList`, i.e. `NumSpec.slotNat`) |
| 393 | `ExprSpec.binNames` | def | 2 |  |
| 395 | `ExprSpec.primNames` | def | 1 |  |
| 396 | `ExprSpec.fragNames` | def | 3 | the constant names `Ev`'s rules read |
| 400 | `ExprSpec.namesB` | def | 2 | the decidable form of `NamesOK` |
| 403 | `ExprSpec.ddShapeB` | def | 7 | an `ite`'s decision term is the emitter's (`iteX`): `<` with the operands' leading unused `let`s dropped, or `… |
| 411 | `ExprSpec.ddAllB` | def | 8 | every `ite` node (through applications, `let` values / bodies, `λ` bodies) has the emitter's decision term |
| 420 | `ExprSpec.emitXs` | def | 15 | the Exprs of a program text |

#### Nano/Main/Compile.lean — 14 of 124 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 35 | `NanoMain.SrcC` | induct | 3 | a source text |
| 40 | `NanoMain.pOf` | def | 3 | the program a text denotes (Lex2Spec, the match desugaring DsSpec, then ParSpec; its numerals typed as in Lean… |
| 52 | `NanoMain.srcRun` | def | 3 | **the meaning of a text** on an input |
| 56 | `NanoMain.instProgramSrcC` | def | 1 |  |
| 64 | `NanoMain.compileC` | def | 4 | **C as a compiler** |

#### Spec/Alloc.lean — 48 of 153 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 20 | `Proven.Top.Alloc.MemEvent` | induct | 4 | A memory event of a program's abstract run, in cells of one fixed size. |
| 25 | `Proven.Top.Alloc.inUse` | def | 5 | Cells in use after the events: allocated and not yet freed. |
| 31 | `Proven.Top.Alloc.peak` | def | 4 | The most cells in use at any point (the events are listed newest first). |
| 46 | `Proven.Top.Alloc.CompiledA` | induct | 5 | Compiled code with the memory events of its abstract run. |
| 52 | `Proven.Top.Alloc.memoryNeeded` | def | 3 | Most work memory the run uses, in bytes, with unlimited space. |
| 56 | `Proven.Top.Alloc.oomFlag` | def | 2 | The reported out-of-memory value. |
| 107 | `Proven.Top.Alloc.KeptRegisters` | def | 3 | the callee-saved registers of the mapping, unchanged |
| 130 | `Proven.Top.Alloc.CompileCorrect` | def | 22 | `CompileCorrectWeak` plus (1) the length register, (2) kept registers, (3) configured, (4) only the result pre… |

#### Spec/RiscvMachine.lean — 33 of 45 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 8 | `Proven.Top.riscvRegister` | def | 15 | Integer register by number. |
| 24 | `Proven.Top.riscvObserve` | def | 5 | Missing values read as zero. |
| 30 | `Proven.Top.riscvStep` | def | 5 | One retired instruction, else none. |
| 36 | `Proven.Top.riscv` | def | 8 |  |

#### Spec/Top.lean — 76 of 100 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 6 | `Proven.Top.MachineState` | induct | 5 | What the caller can see. |
| 12 | `Proven.Top.Machine` | induct | 9 | A machine with its own states. |
| 22 | `Proven.Top.Runs` | induct | 5 | Zero or more successful steps. |
| 28 | `Proven.Top.Halted` | def | 2 | The machine takes no step from this state: it stopped (or faulted). |
| 31 | `Proven.Top.Program` | induct | 3 | Source programs: bytes to bytes. |
| 35 | `Proven.Top.Computes` | def | 3 |  |
| 44 | `Proven.Top.Call` | induct | 8 |  |
| 53 | `Proven.Top.readMemory` | def | 2 |  |
| 56 | `Proven.Top.Present` | def | 3 | Every byte of the block exists. |
| 60 | `Proven.Top.Apart` | def | 2 |  |
| 63 | `Proven.Top.Outside` | def | 3 | Address outside the block. |
| 67 | `Proven.Top.Call.blocks` | def | 4 | Input, output, work, code. |
| 72 | `Proven.Top.StartCorrect` | induct | 27 | The hypotheses on the start state. |

#### bridge/Bridge/Close/Final.lean — 8 of 353 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 24 | `Bridge.Close.envClose` | def | 2 | the prelude's env extended by the program's records |
| 346 | `Bridge.Close.PreludeOk` | induct | 6 | **the one prelude fact**: con-leche (`.verified`, `closePins`) accepts the prelude declaration list `pre` as `… |

#### Nano/Lexer/DsSpec.lean — 180 of 218 lines (rows from `ZERO` on edited by hand on keep_round1_feascribe, not re-run)

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 14 | `DsSpec.MU` | def | 2 | the identifier `$` (not a Lean name): the scrutinee's slot |
| 16 | `DsSpec.MATCH` | def | 2 | the identifiers `match`, `with`, `_` |
| 18 | `DsSpec.WITH` | def | 1 |  |
| 19 | `DsSpec.WILD` | def | 1 |  |
| 21 | `DsSpec.identTok` | def | 5 | the rest of an identifier token after its `14`: `(1 b)* 0` |
| 27 | `DsSpec.splitTok` | def | 7 | the first token and the rest |
| 35 | `DsSpec.Pat` | induct | 2 | an arm's pattern and the rest after its `=>` |
| 38 | `DsSpec.pat` | def | 14 |  |
| 53 | `DsSpec.armCode` | def | 6 | the code of an arm (`first`: the first arm of its match) and whether it is the catch-all arm |
| 60 | `DsSpec.cell` | def | 1 |  |
| 62 | `DsSpec.go` | def | 28 | the desugaring loop: `cs` the match cells per depth (innermost first), `sc` inside a scrutinee |
| 91 | `DsSpec.dupOk` | def | 34 | **no redundant arm**: two literal arms of one match never have the same value (Lean rejects a redundant altern… |
| 126 | `DsSpec.noMatch` | def | 7 | every token is well formed and none is `match` |
| 134 | `DsSpec.frame` | def | 18 | **the scope frame** (Testing/notes/archive/SYNTAX_EXP.md, frame rule): the lexer's scope markers (`LexSpec.scopeTok`) … |
| 153 | `DsSpec.nilAt` | def | 4 | `let x := []` or `let x := ([])` (LEAN_DIFF M17): Lean infers `[]`'s element type only from a later use and re… |
| 158 | `DsSpec.noNilLet` | def | 9 | no token `let`, name, `:= []` |
| 168 | `DsSpec.ds0` | def | 8 | the match desugaring of the framed tokens |
| 184 | `DsSpec.ZERO` | def | 2 | the numeral `0` |
| 187 | `DsSpec.ascHead` | def | 5 | a let's name and `: UInt64 :=` (`r`: the tokens after `let`): the name and the tokens after the `:=` |
| 193 | `DsSpec.asc` | def | 13 | the ascription rewrite: `let x : UInt64 := E;` becomes `let x := E \|\|\| 0;` (`st`: one flag per let whose `;` is still to come) |
| 207 | `DsSpec.ds1` | def | 3 | the ascription rewrite, then the match desugaring; fewer than 2^24 words in and out |
| 211 | `DsSpec.ds` | def | 3 | **the desugaring**: the scope frame (`frame`), then `let x : UInt64 :=` (`asc`), then no `let x := []` (`noNilLet`), fewer than 2^24 words in an… |
| 215 | `DsSpec.LexesD` | def | 2 | **the token words a text means**: it lexes (`LexSpec.Lexes`) and the lexer's words desugar (`ds`) to `ts` |

#### Nano/Main/SemCore.lean — 116 of 198 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 11 | `NanoMain.W` | induct | 4 | a slot value: a word, or a buffer (`Buf`, and `List UInt8` other than the input, as words; `put` pushes the wo… |
| 16 | `NanoMain.Stop` | induct | 4 | why evaluation stopped: a buffer reached its capacity κ (the machine reports −2), or the AST is ill-formed (ne… |
| 21 | `NanoMain.Out` | def | 2 | a node's result: a value (`inl`, flat words) or a CONTINUE payload (`inr`) |
| 24 | `NanoMain.Ctx` | induct | 5 |  |
| 30 | `NanoMain.setSlots` | def | 2 |  |
| 33 | `NanoMain.binop` | def | 5 |  |
| 39 | `NanoMain.push` | def | 2 |  |
| 42 | `NanoMain.prim` | def | 13 | prims (Gen's numbering); arguments flat, the input argument already dropped |
| 56 | `NanoMain.val` | def | 2 |  |
| 59 | `NanoMain.loopRun` | def | 8 | the fuel loop: zero arm at fuel 0, else the step arm with slot 0 = fuel − 1; a CONTINUE writes slots 1.. |
| 69 | `NanoMain.ev` | def | 29 |  |
| 103 | `NanoMain.defMean` | def | 7 | one def's meaning, given the meanings of the earlier defs |
| 158 | `NanoMain.defMeanR` | def | 7 | G5: `d`'s meaning with its own self-calls (`call ms.length …`, only in a loop's step arm, fuel = slot 0) answe… |
| 166 | `NanoMain.depthOf` | def | 4 | the depth a call needs: fuel + 1 (the fuel is the first argument word; 0 for anything else) |
| 171 | `NanoMain.depthD` | def | 5 | the depth a call of `d` needs: a fuel loop's (only a loop's step arm self-calls), 0 for any other body |
| 177 | `NanoMain.defMeanX` | def | 3 | G5: one def's meaning, self-calls included (`defMeanR` at the call's own depth) |
| 181 | `NanoMain.means` | def | 3 |  |
| 185 | `NanoMain.Sem` | def | 9 | **the meaning of a program** on input `inp`: main (the last def, no parameters) returns the output buffer; its… |
| 195 | `NanoMain.κC` | def | 2 | Gen's buffer capacity (`C.g_999`) |

#### Nano/Parser/NumSpec.lean — 158 of 257 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 26 | `NumSpec.isShift` | def | 1 |  |
| 28 | `NumSpec.setW` | def | 4 | `env` with the words `ws` stored from slot `s` on |
| 33 | `NumSpec.lw` | def | 11 | per word of the value: literal-only?  (`env`: per slot; `ws`: each def's result width) |
| 45 | `NumSpec.isL` | def | 1 |  |
| 47 | `NumSpec.spineLet` | def | 6 | a let on the result spine (if branches, let bodies): possibly a desugared `match` |
| 54 | `NumSpec.post` | def | 7 | a shift, or what Lean elaborates after one: an operator tree with such a leaf, an `if` with such a then-branch… |
| 62 | `NumSpec.mixIte` | def | 5 | an `if` Lean cannot type where no type is expected: one branch literal-only, the other waits (a let on its res… |
| 68 | `NumSpec.leaves` | def | 4 | the operands of the operator tree at `e` (non-shift operators are inner nodes) |
| 73 | `NumSpec.reach` | def | 8 | `e` holds a shift node (anywhere below, `if` conditions included): Lean postpones the shift's instance, so a l… |
| 82 | `NumSpec.shapeOk` | def | 6 | the order and spine rules for the operands `ls` of one operator tree or comparison |
| 89 | `NumSpec.G` | induct | 6 | a group: the literal-bound slots of a literal-only expression, its demand (0 none, 1 UInt64, 2 Nat), and wheth… |
| 96 | `NumSpec.R` | def | 2 | groups, and whether the shape rules hold |
| 98 | `NumSpec.R.app` | def | 1 |  |
| 99 | `NumSpec.R.ok` | def | 1 |  |
| 118 | `NumSpec.col` | def | 26 | an expression at demand `d` (`lc`: no type is expected here) |
| 172 | `NumSpec.marked` | def | 5 | the slots whose class has demand `d`: a group with demand `d` or with such a slot marks all its slots (repeate… |
| 178 | `NumSpec.nodes` | def | 6 | the nodes of `e`, pre-order |
| 185 | `NumSpec.opl` | def | 5 | the leaves of the operand tree at `e`: through non-shift operators and `if` branches |
| 190 | `NumSpec.leafW` | def | 5 | a leaf Lean has no type for yet (`lv`: the late slots): a let (possibly a desugared `match`), a late slot |
| 195 | `NumSpec.leafL` | def | 5 | a literal-only leaf (`le`: the literal-only slots) |
| 200 | `NumSpec.wt` | def | 3 | `e` waits: every leaf waits or is literal-only, and some leaf waits |
| 203 | `NumSpec.litE` | def | 2 | `e` is literal-only |
| 205 | `NumSpec.bind1` | def | 3 | bind the `w` slots from `s` to `v`: late if `v` waits, literal-only if `v` is |
| 208 | `NumSpec.bindF` | def | 4 | bind slot `s + j` to tuple field `j`, field by field |
| 212 | `NumSpec.wl` | def | 3 | `e` waits and has a literal-only leaf: as a `match` discriminant (a let, after desugaring) Lean defaults the l… |
| 215 | `NumSpec.wlF` | def | 4 | no tuple field is `wl`, field by field as `bindF` binds them |
| 219 | `NumSpec.lateStep` | def | 7 | one node, in pre-order: a let binds its slots (its value, or a tuple value's fields, not `wl`); a shift's left… |
| 226 | `NumSpec.lateOk` | def | 2 | no shift's left operand waits; no let value (or tuple field) waits with a literal-only leaf |
| 229 | `NumSpec.colD` | def | 2 | a def's slot groups and shape verdict (`ks`, `ws`: each def's kind and result width) |
| 231 | `NumSpec.markD` | def | 2 | the slots of a def's groups forced to numeral class `d` (1: UInt64, 2: Nat) |
| 234 | `NumSpec.numOkD` | def | 9 | **one def's numerals mean what Lean's mean** (`ks`, `ws`: each def's kind and result width) |
| 244 | `NumSpec.numOkP` | def | 2 | **the program's numerals mean what Lean's mean** |

#### Nano/Parser/ParSpec.lean — 270 of 594 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 27 | `ParSpec.Tok` | induct | 2 |  |
| 30 | `ParSpec.okTag` | def | 2 |  |
| 33 | `ParSpec.idn` | def | 4 |  |
| 38 | `ParSpec.bytesVal` | def | 1 |  |
| 40 | `ParSpec.detokA` | def | 9 | accumulating (reversed) so that long token streams run in constant stack |
| 50 | `ParSpec.detok` | def | 1 |  |
| 52 | `ParSpec.tokens` | def | 1 |  |
| 55 | `ParSpec.Sh` | induct | 2 | leaves: `uw` UInt64, `bf` Buf, `ls` List UInt8 (as a value), `nt` Nat (fuel only: numerals and `len'`) |
| 57 | `ParSpec.Sh.width` | def | 1 |  |
| 58 | `ParSpec.Sh.hasN` | def | 1 |  |
| 60 | `ParSpec.Ps` | induct | 2 | binding / parameter kinds |
| 62 | `ParSpec.Ps.width` | def | 1 |  |
| 64 | `ParSpec.Ty` | induct | 2 | type of an expression: a shape, a numeral (UInt64 or Nat), the input, or `bot` (a CONTINUE: never returns) |
| 66 | `ParSpec.Ty.join` | def | 6 |  |
| 72 | `ParSpec.isU` | def | 2 | a UInt64 operand |
| 74 | `ParSpec.tyShape` | def | 5 | the shape a value of this type has when stored (let / tuple); Nat is never stored |
| 80 | `ParSpec.Nd` | induct | 5 |  |
| 86 | `ParSpec.DefI` | induct | 6 |  |
| 93 | `ParSpec.Cx` | induct | 6 |  |
| 100 | `ParSpec.Res` | def | 1 |  |
| 102 | `ParSpec.opInfo` | def | 3 |  |
| 106 | `ParSpec.primSig` | def | 6 | prim signatures for tags 39..47: (prim id, parameter kinds incl. the input, result shape) |
| 113 | `ParSpec.tyMatch` | def | 7 |  |
| 121 | `ParSpec.dropInp` | def | 3 | keep the non-input arguments, in order |
| 125 | `ParSpec.mkPairFlat` | def | 1 |  |
| 127 | `ParSpec.findEnv` | def | 2 |  |
| 130 | `ParSpec.findDef` | def | 2 |  |
| 134 | `ParSpec.pExpr` | def | 35 | a full expression: `if`, `let`, or a binary expression; `tl` = tail position |
| 298 | `ParSpec.TyR` | induct | 1 |  |
| 299 | `ParSpec.trRes` | def | 1 |  |
| 310 | `ParSpec.pTy` | def | 7 |  |
| 320 | `ParSpec.DefA` | induct | 7 |  |
| 328 | `ParSpec.pBinders` | def | 17 | binder groups `(a b : T)` |
| 346 | `ParSpec.pArrows` | def | 7 | `T → T → … → R` arrow chain |
| 354 | `ParSpec.pickPs` | def | 4 | parameter kind of a typed group: the first `List UInt8` alone in its group is the input, any other one a word |
| 359 | `ParSpec.bindSlots` | def | 13 | the parameters of a binder list: (name, slot, Ps) and the parameter kinds |
| 373 | `ParSpec.stateKinds` | def | 4 | loop states: one type per state |
| 378 | `ParSpec.armPat` | def | 4 |  |
| 383 | `ParSpec.mkEnv` | def | 4 |  |
| 388 | `ParSpec.tyOk` | def | 1 |  |
| 390 | `ParSpec.pDef` | def | 61 | one def; returns the def info, its output and the rest.  WIDTH CAP (soundness fix, 2026-11-19): a def with `ns… |
| 452 | `ParSpec.pDefs` | def | 6 |  |
| 459 | `ParSpec.isMain` | def | 1 |  |
| 461 | `ParSpec.refParse` | def | 7 |  |
| 469 | `ParSpec.ParsesProgram` | def | 1 |  |
| 495 | `ParSpec.lexAcc` | def | 4 |  |
| 500 | `ParSpec.lexAll` | def | 1 |  |

#### Spec/Machines.lean — 22 of 41 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 5 | `Proven.Top.RegisterMapping` | induct | 11 | Which register carries what. |
| 17 | `Proven.Top.riscvMapping` | def | 11 | RISC-V: ra, a0–a3, sp. |

#### Spec/Riscv.lean — 21 of 88 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 7 | `Proven.St` | def | 1 |  |
| 9 | `Proven.Cfg` | induct | 20 | The control state we fix (Sail reset values): M-mode, hart active, `mstatus.MIE = 0` (no interrupts), PMP entr… |

#### Nano/Expr/MachExpr.lean — 2 of 78 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 14 | `ExprSpec.mainX` | def | 2 | `m`'s emitted Expr applied to the input |

#### bridge/Bridge/Close/Gen.lean — 93 of 205 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 23 | `Bridge.Close.inhS` | def | 7 | an inhabitant of a shape's type (the witnesses `cases_step` asks for) |
| 31 | `Bridge.Close.shOfE` | def | 5 | the shape whose type is `e` |
| 37 | `Bridge.Close.inhE` | def | 1 |  |
| 39 | `Bridge.Close.thmRK` | def | 7 | an aux equation as a record kind; `none` for the prelude's `ite` instance equations |
| 47 | `Bridge.Close.itRK` | def | 7 | an `ite` equation at a shape the prelude lacks (a pair) asks for that shape's `.it` group |
| 55 | `Bridge.Close.defRecs` | def | 17 |  |
| 76 | `Bridge.Close.dedupRK` | def | 4 | drop a kind whose records are already there (equal records, not just an equal key: a different record under th… |
| 81 | `Bridge.Close.genClose` | def | 1 |  |
| 83 | `Bridge.Close.groupsOf` | def | 1 |  |
| 112 | `Bridge.Close.preCasesB` | def | 5 | the prelude stores `Prod.casesOn` and `pcases_mk` at the types the ι-step reads |
| 118 | `Bridge.Close.preThmB` | def | 3 | the prelude stores the theorem `n` at the statement `stmt` (up to binder data) |
| 122 | `Bridge.Close.preThm0B` | def | 3 | the prelude stores the theorem `n` with no level parameters at the statement `stmt` (up to binder data) |
| 126 | `Bridge.Close.preDef0B` | def | 3 | the prelude stores the def `n` with no level parameters at the type `T` (up to binder data) |
| 130 | `Bridge.Close.preIdeqB` | def | 4 | what `DeqHead.ideq_headSem` reads from the prelude |
| 135 | `Bridge.Close.preGenB` | def | 5 | the prelude's generic `ite` equations (`Close.Ite.GenStored`) |
| 141 | `Bridge.Close.basePreEqs` | def | 2 | the prelude's own `ite` equations (the base shapes) |
| 144 | `Bridge.Close.PreOk` | def | 18 | **the prelude check** `PreOk pre`: what the theorem needs of the prelude's declaration list, beyond con-leche … |

#### bridge/Bridge/Close/Prelude.lean — 1 of 38 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 21 | `Bridge.Close.closePins` | def | 1 |  |

#### bridge/Bridge/Close/Rename.lean — 12 of 207 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 20 | `Bridge.Close.renDom` | def | 2 | the program's renamed names: its defs except the entry `m` |
| 23 | `Bridge.Close.renN` | def | 1 |  |
| 25 | `Bridge.Close.renX` | def | 7 |  |
| 33 | `Bridge.Close.renameProg` | def | 2 |  |

#### bridge/Bridge/Gen/Gen.lean — 19 of 68 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 14 | `Bridge.Gen.Defn` | induct | 5 |  |
| 20 | `Bridge.Gen.Eqn` | induct | 8 | a stored equation `∀ ctx, lhs = rhs` at result type `res`; `ctx` outermost first |
| 31 | `Bridge.Gen.lamV` | def | 3 |  |
| 64 | `Bridge.Gen.appCtx` | def | 3 | the application `n (bv (k-1)) … (bv 0)` of a def to its context |

#### bridge/Bridge/Gen/Prog.lean — 64 of 124 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 16 | `Bridge.Gen.lamTele` | def | 4 | the λ telescope of a term: (binder types outermost first, body) |
| 27 | `Bridge.Gen.isSelf` | def | 4 | a self-call head `n (bv (k+d))` at depth `d` (`self = (n, k, ih)`) |
| 32 | `Bridge.Gen.remap` | def | 11 | rename free variables `i ≥ d` (relative to depth `d`) by `f`; with `self = (n, k, ih)`, a self-call `n (bv k) … |
| 44 | `Bridge.Gen.loopShape` | def | 7 | the loop shape of a def value: (param types with fuel first, result motive, z, s) |
| 52 | `Bridge.Gen.RawEq` | def | 2 | a raw stored equation: name, ctx (outermost first), result type, lhs, rhs (may hold lets / casesOn) |
| 55 | `Bridge.Gen.natZ` | def | 1 |  |
| 56 | `Bridge.Gen.natS` | def | 1 |  |
| 58 | `Bridge.Gen.genDef` | def | 34 | one emitted def ↦ its stored def and raw equations |

#### bridge/Bridge/ModelExists2.lean — 4 of 38 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 23 | `Bridge.ModelExists2.CvalParams` | def | 4 | a model's constant valuation reads only the constant's own level parameters |

#### bridge/Bridge/Real/NanoDen.lean — 24 of 196 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 17 | `Bridge.Real.NanoDen.nm` | def | 1 |  |
| 18 | `Bridge.Real.NanoDen.nm2` | def | 1 |  |
| 19 | `Bridge.Real.NanoDen.lu` | def | 1 |  |
| 20 | `Bridge.Real.NanoDen.pu` | def | 1 |  |
| 21 | `Bridge.Real.NanoDen.L1` | def | 1 |  |
| 23 | `Bridge.Real.NanoDen.u8C` | def | 1 |  |
| 24 | `Bridge.Real.NanoDen.u64C` | def | 1 |  |
| 25 | `Bridge.Real.NanoDen.LU8c` | def | 1 |  |
| 26 | `Bridge.Real.NanoDen.nilC` | def | 1 |  |
| 27 | `Bridge.Real.NanoDen.consC` | def | 1 |  |
| 28 | `Bridge.Real.NanoDen.byteC` | def | 1 |  |
| 29 | `Bridge.Real.NanoDen.ofNatC` | def | 1 |  |
| 30 | `Bridge.Real.NanoDen.ofNatNatC` | def | 1 |  |
| 32 | `Bridge.Real.NanoDen.putC` | def | 1 |  |
| 34 | `Bridge.Real.NanoDen.encL` | def | 4 | **the encoding of a byte list**: `[b₀, b₁, …]` ↦ `List.cons UInt8 (UInt8.ofNat b₀) (…(List.nil UInt8))` |
| 41 | `Bridge.Real.NanoDen.defHeads` | def | 5 |  |
| 68 | `Bridge.Real.NanoDen.brLitN` | def | 1 |  |

#### bridge/Bridge/Real/Tr.lean — 30 of 47 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 11 | `Bridge.Real.splitDots` | def | 5 | `"A.b.c"` ↦ `A.b.c` |
| 17 | `Bridge.Real.rootStr` | def | 6 | the first component of a name (`""` for the anonymous name) |
| 24 | `Bridge.Real.trComp` | def | 6 | one name component: a component `0` under the root `_private` is numeric (`Name.num _ 0`), as in Lean's privat… |
| 31 | `Bridge.Real.trName` | def | 2 |  |
| 34 | `Bridge.Real.trLevel` | def | 3 |  |
| 38 | `Bridge.Real.tr` | def | 8 |  |

#### Nano/Lexer/Lex2Spec.lean — 158 of 195 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 18 | `LexSpec.isW` | def | 2 |  |
| 20 | `LexSpec.isD` | def | 1 |  |
| 22 | `LexSpec.opTable` | def | 6 | operators, longest first: (bytes, tag). |
| 29 | `LexSpec.kwTable` | def | 21 | keywords and prims: (ASCII bytes of def let UInt64 if then else Nat Buf List UInt8 len' rd len put bnew bsize … |
| 51 | `LexSpec.NS` | def | 2 | the scope words `namespace`, `section`, `end`, and `open` (rejected: it can change name resolution) |
| 53 | `LexSpec.SEC` | def | 1 |  |
| 54 | `LexSpec.END` | def | 1 |  |
| 55 | `LexSpec.OPEN` | def | 1 |  |
| 56 | `LexSpec.scopeKw` | def | 2 | the scope words and their `scopeLine` kind |
| 58 | `LexSpec.dropKw` | def | 2 | words that are dropped: private |
| 61 | `LexSpec.blockEnd` | def | 8 | the rest after the dash-slash closing a block comment; `d` = comments still open inside it |
| 70 | `LexSpec.docWs` | def | 15 | Lean's whitespace after a doc-comment opener (fuel `f`): spaces, newlines (CR LF too), dash-dash lines and pla… |
| 86 | `LexSpec.nsName` | def | 10 | a scope name nano accepts (Testing/notes/archive/SYNTAX_EXP.md, frame rule): one component, a capital letter, small le… |
| 97 | `LexSpec.scopeLine` | def | 9 | the rest of a `namespace` (`k = 0`: a name required), `section` (`k = 1`: no name) or `end` (`k = 2`: a name o… |
| 107 | `LexSpec.attrNames` | def | 2 | the attribute names accepted: `inline`, `reducible` |
| 110 | `LexSpec.attrEnd` | def | 13 | the contents of `@[` … `]` as Lean's grammar, names from `attrNames`: `name (, name)*`, spaces around; the res… |
| 124 | `LexSpec.startsWord` | def | 2 | `w` followed by a non-name byte (or the end) starts `l` |
| 127 | `LexSpec.DEF` | def | 2 | the words `def`, `private` |
| 129 | `LexSpec.PRIV` | def | 1 |  |
| 131 | `LexSpec.declNext` | def | 6 | what may follow a declaration modifier, after Lean's whitespace and comments (`docWs`): `@[` (`k = 2`: after a… |
| 138 | `LexSpec.cmdNext` | def | 8 | what may follow a module doc comment (slash-dash-bang), after Lean's whitespace and comments: a command (slash… |
| 147 | `LexSpec.scopeTok` | def | 4 | a scope marker: `48`/`49` (opens/closes the scope of a name) with the name's identifier token, `50`/`51` (open… |
| 152 | `LexSpec.numVal` | def | 2 | decimal value mod 2^64 |
| 154 | `LexSpec.numN` | def | 3 | the exact decimal value; a numeral of 2^64 or more is rejected (LEAN_RULES M2: Lean reads it as a Nat, e.g. as… |
| 157 | `LexSpec.le8` | def | 2 | 8 little-endian bytes |
| 160 | `LexSpec.step` | def | 29 | one lexing step: emitted words and the rest of the input |
| 190 | `LexSpec.Lexes` | induct | 3 |  |

#### bridge/Bridge/Close/DeqHead.lean — 4 of 165 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 29 | `Bridge.Close.decHead` | def | 2 | `Decidable : Prop → Type` |
| 33 | `Bridge.Close.deceqHead` | def | 2 | `DecidableEq.{u} : Sort u → Sort (max 1 u)`, as stored |

#### bridge/Bridge/Close/Ite.lean — 34 of 512 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 36 | `Bridge.Close.deqUT` | def | 3 | `Close.preludeX`'s `deq_u64_eq` / `deq_nat_eq` as engine equations |
| 39 | `Bridge.Close.deqNT` | def | 2 |  |
| 41 | `Bridge.Close.deqThms` | def | 1 |  |
| 306 | `Bridge.Close.gen4Stmt` | def | 2 | `∀ (α : Type) (a b : Nat) (t e : α), l = r` |
| 308 | `Bridge.Close.gen2Stmt` | def | 2 | `∀ (α : Type) (t e : α), l = r` |
| 312 | `Bridge.Close.iteLtL` | def | 2 |  |
| 314 | `Bridge.Close.iteLtR` | def | 2 |  |
| 316 | `Bridge.Close.iteLtNL` | def | 1 |  |
| 317 | `Bridge.Close.iteLtNR` | def | 1 |  |
| 318 | `Bridge.Close.iteBeqL` | def | 3 | `d`: the instance (`instDecidableEqBool …` in the generic, `deq.u64 …` in the stored instance) |
| 321 | `Bridge.Close.iteBeqR` | def | 2 |  |
| 323 | `Bridge.Close.iteBeqNL` | def | 1 |  |
| 324 | `Bridge.Close.iteBeqNR` | def | 1 |  |
| 325 | `Bridge.Close.condL` | def | 1 |  |
| 327 | `Bridge.Close.iteLtGen` | def | 2 | the statements of the prelude's generic theorems (`Testing/denotes_real/TinyG.lean`), binder data reset |
| 329 | `Bridge.Close.iteLtNGen` | def | 1 |  |
| 330 | `Bridge.Close.iteBeqGen` | def | 2 |  |
| 332 | `Bridge.Close.iteBeqNGen` | def | 1 |  |
| 333 | `Bridge.Close.condTGen` | def | 1 |  |
| 334 | `Bridge.Close.condFGen` | def | 1 |  |
| 496 | `Bridge.Close.iteRecs` | def | 2 | the six theorem records of `iteThms s` |

#### bridge/Bridge/Close/PreM.lean — 5 of 123 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 15 | `Bridge.Close.preDefsM` | def | 1 |  |
| 17 | `Bridge.Close.preOkM` | def | 4 |  |

#### bridge/Bridge/Close/PreNames.lean — 15 of 45 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 15 | `Bridge.Close.nameRoot` | def | 5 |  |
| 21 | `Bridge.Close.iteRoots` | def | 1 |  |
| 35 | `Bridge.Close.closeName` | def | 9 | **a name the program's records may have**: under `nanoProg` (the renamed defs, `Close.renameProg`), the entry … |

#### bridge/Bridge/Close/PreludeX.lean — 45 of 108 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 19 | `Bridge.Close.L1` | def | 1 |  |
| 20 | `Bridge.Close.T1` | def | 1 |  |
| 21 | `Bridge.Close.pi` | def | 1 |  |
| 22 | `Bridge.Close.lam` | def | 1 |  |
| 23 | `Bridge.Close.eqT` | def | 1 |  |
| 25 | `Bridge.Close.prodT` | def | 1 |  |
| 26 | `Bridge.Close.mkT` | def | 1 |  |
| 27 | `Bridge.Close.pcasesT` | def | 1 |  |
| 28 | `Bridge.Close.nrecT` | def | 1 |  |
| 29 | `Bridge.Close.zeroT` | def | 1 |  |
| 30 | `Bridge.Close.succT` | def | 1 |  |
| 32 | `Bridge.Close.pcasesTs` | def | 5 | binder types of `pcases_mk` (A, B, M, f, a, b) |
| 38 | `Bridge.Close.piD` | def | 1 |  |
| 41 | `Bridge.Close.pcasesMkStmt` | def | 4 |  |
| 49 | `Bridge.Close.nrecTs` | def | 4 | binder types of the `Nat.rec` lemmas (M, z, s) |
| 54 | `Bridge.Close.nrecZeroStmt` | def | 2 |  |
| 58 | `Bridge.Close.nrecSuccStmt` | def | 4 |  |
| 66 | `Bridge.Close.decT` | def | 2 | `deq.u64 a b = instDecidableEqBool (a == b) true` (and the `Nat` one) |
| 68 | `Bridge.Close.instDEqBoolT` | def | 1 |  |
| 75 | `Bridge.Close.deceqL` | def | 3 | `DecidableEq Bool = ∀ a b : Bool, Decidable (a = b)`: the unfolding of `DecidableEq` at `Bool`, as an equation… |
| 78 | `Bridge.Close.deceqR` | def | 2 |  |
| 80 | `Bridge.Close.deceqStmt` | def | 1 |  |
| 83 | `Bridge.Close.falseC` | def | 4 | **the separating theorem** `bool_sep : false = true → False`: the one stored fact that keeps a model from iden… |
| 87 | `Bridge.Close.boolSepStmt` | def | 1 |  |

#### bridge/Bridge/Close/RecFold.lean — 14 of 208 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 17 | `Bridge.Close.Ent` | induct | 5 | a record: a def `k : T := v`, or a theorem `n : stmt` (proof `pf`) |
| 29 | `Bridge.Close.Ent.ci` | def | 3 |  |
| 41 | `Bridge.Close.extG` | def | 3 |  |
| 49 | `Bridge.Close.extL` | def | 3 |  |

#### bridge/Bridge/Gen/Check.lean — 4 of 87 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 23 | `Bridge.Gen.hasDefn` | def | 2 |  |
| 25 | `Bridge.Gen.hasThm` | def | 2 |  |

#### bridge/Bridge/Gen/Infer.lean — 8 of 51 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 9 | `Bridge.Gen.spine` | def | 4 | head and arguments of an application spine |
| 20 | `Bridge.Gen.piTele` | def | 4 | the Π telescope of a closed non-dependent type: (domains outermost first, result) |

#### bridge/Bridge/Real/Conv.lean — 10 of 228 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 18 | `Bridge.Real.Engine.Thm` | induct | 9 | a stored equation, by its declared statement |
| 28 | `Bridge.Real.Engine.Thm.stmt` | def | 1 |  |

#### bridge/Bridge/Real/Engine.lean — 13 of 307 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 28 | `Bridge.Real.Engine.substB` | def | 5 | substitute bound variables by arguments (innermost first) |
| 36 | `Bridge.Real.Engine.apps` | def | 3 |  |
| 40 | `Bridge.Real.Engine.Head` | induct | 5 |  |

#### bridge/Bridge/Real/IndHeads.lean — 4 of 72 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 11 | `Bridge.Real.IndHeads.cvOf` | def | 1 |  |
| 51 | `Bridge.Real.IndHeads.blocksOk` | def | 3 | generic: several one-member blocks, each a former with listed constructors |

#### bridge/Bridge/Close/Kinds.lean — 26 of 197 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 19 | `Bridge.Close.RK` | induct | 8 |  |
| 28 | `Bridge.Close.csStmt` | def | 2 |  |
| 30 | `Bridge.Close.pdStmt` | def | 2 |  |
| 33 | `Bridge.Close.RK.toG` | def | 14 | the def and theorem of a pair kind (the theorem's proof term is not read: its truth is proved) |

#### bridge/Bridge/Close/PCases.lean — 13 of 277 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 14 | `Bridge.Close.pu1` | def | 1 |  |
| 15 | `Bridge.Close.pu` | def | 1 |  |
| 16 | `Bridge.Close.pv` | def | 1 |  |
| 17 | `Bridge.Close.prodE` | def | 1 |  |
| 18 | `Bridge.Close.mkE` | def | 1 |  |
| 19 | `Bridge.Close.pcKB` | def | 1 |  |
| 20 | `Bridge.Close.pcTk` | def | 1 |  |
| 21 | `Bridge.Close.pcTm` | def | 1 |  |
| 22 | `Bridge.Close.pcBody` | def | 1 |  |
| 23 | `Bridge.Close.pcasesTyD` | def | 4 | `Prod.casesOn.{u_1,u,v} : ∀ (α : Type u) (β : Type v) (motive : α × β → Sort u_1) (t : α × β) (mk : ∀ a b, mot… |

#### bridge/Bridge/Close/PairAt.lean — 4 of 133 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 15 | `Bridge.Close.zz` | def | 1 |  |
| 21 | `Bridge.Close.pcN` | def | 2 | `Prod.casesOn.{1,0,0}`'s value at `φ` |
| 23 | `Bridge.Close.pcL` | def | 1 |  |

#### bridge/Bridge/Gen/EqHead.lean — 3 of 57 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 14 | `Bridge.Gen.eqPin` | def | 2 | the stream holds a record con-leche recognises as its pinned `Eq` block |
| 37 | `Bridge.Gen.eqHead` | def | 1 |  |

#### bridge/Bridge/Gen/Frag.lean — 27 of 418 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 26 | `Bridge.Gen.bufC` | def | 1 |  |
| 39 | `Bridge.Gen.prodBlockG` | def | 1 |  |
| 40 | `Bridge.Gen.fragBlocks` | def | 1 |  |
| 41 | `Bridge.Gen.special` | def | 2 | the heads beyond `NanoLDen.tab` that are definition records (not `Eq`, the basis pin, nor the `Prod` block) |
| 43 | `Bridge.Gen.fragPreDefs` | def | 1 |  |
| 45 | `Bridge.Gen.eqHeadOk` | def | 2 | the table's `Eq` entries are con-leche's pinned `Eq` (`EqHead.eqHead`) |
| 50 | `Bridge.Gen.auxName?` | def | 3 | an aux equation's def name (`<aux>.eq` ↦ `<aux>`, for the position names `d.k.<i>`, `d.kbt.<i>`, `d.kbe.<i>`; … |
| 54 | `Bridge.Gen.lastArg` | def | 4 | the last argument of an application spine |
| 59 | `Bridge.Gen.pmkArgs?` | def | 4 | `Prod.mk.{0,0} L R x y` ↦ `(L, R)` |
| 74 | `Bridge.Gen.liftE` | def | 7 | lift the loose bvars `≥ c` by `d` |
| 100 | `Bridge.Gen.bufEqT` | def | 1 |  |

#### bridge/Bridge/GenNorm.lean — 158 of 249 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 25 | `Bridge.GenNorm.trS` | def | 2 | the type of a shape's values |
| 28 | `Bridge.GenNorm.bvarsE` | def | 4 | the env variables, outermost first: `[.bvar (n-1), …, .bvar 0]` |
| 35 | `Bridge.GenNorm.size` | def | 7 | node count (the preorder width of a term) |
| 43 | `Bridge.GenNorm.kname` | def | 2 | the aux def of the `let` / `Prod.casesOn` node at preorder index `i` of def `d` |
| 46 | `Bridge.GenNorm.kbname` | def | 2 | the aux def of an `ite` branch (`tag`: then / else) at node `i` of def `d` |
| 52 | `Bridge.GenNorm.decOf` | def | 9 | a `<` instance rebuilt on the normalized condition's operands (the emitter's instance may drop unused `have`s;… |
| 62 | `Bridge.GenNorm.N` | def | 20 | **the normalizer**, at def `d`, preorder index `i` (children: `.app f a` ↦ `f` at `i+1`, `a` at `i+1+size f`; … |
| 83 | `Bridge.GenNorm.shN` | def | 3 | the suffix of a shape's stored equations |
| 87 | `Bridge.GenNorm.pmkC` | def | 2 | the pair encoding at shapes `l`, `r` |
| 95 | `Bridge.GenNorm.iteTC` | def | 1 |  |
| 96 | `Bridge.GenNorm.condTC` | def | 1 |  |
| 97 | `Bridge.GenNorm.iteLtT` | def | 3 |  |
| 100 | `Bridge.GenNorm.condTT` | def | 2 |  |
| 102 | `Bridge.GenNorm.condFT` | def | 2 |  |
| 104 | `Bridge.GenNorm.ltNC` | def | 1 |  |
| 105 | `Bridge.GenNorm.decNC` | def | 1 |  |
| 106 | `Bridge.GenNorm.iteLtNT` | def | 3 |  |
| 109 | `Bridge.GenNorm.eqBC` | def | 1 |  |
| 110 | `Bridge.GenNorm.instBC` | def | 2 |  |
| 112 | `Bridge.GenNorm.instBU` | def | 7 | the UInt64 `BEq` instance Lean 4.35.0-rc3 elaborates (`ExprSpec.beqInstU`, through `Std.LinearOrderPackage`; t… |
| 119 | `Bridge.GenNorm.beqUC` | def | 1 |  |
| 122 | `Bridge.GenNorm.beqNatC` | def | 1 |  |
| 123 | `Bridge.GenNorm.deqUC` | def | 1 |  |
| 124 | `Bridge.GenNorm.deqNC` | def | 1 |  |
| 125 | `Bridge.GenNorm.natBeqC` | def | 1 |  |
| 126 | `Bridge.GenNorm.iteBeqT` | def | 3 |  |
| 129 | `Bridge.GenNorm.iteBeqNT` | def | 3 |  |
| 133 | `Bridge.GenNorm.iteThms` | def | 2 | the `ite` equations at a result shape |
| 137 | `Bridge.GenNorm.auxThm` | def | 4 | an equation `name_eq : ∀ Ts, name (bvars) = rhs` at result type `S` |
| 142 | `Bridge.GenNorm.bvarsE2` | def | 4 | the env variables shifted past two binders: `[.bvar (n+1), …, .bvar 2]` |
| 147 | `Bridge.GenNorm.casesThm` | def | 4 | a `Prod.casesOn` aux equation, at a constructor: `∀ env a b, name env (Prod.mk a b) = rhs` |
| 152 | `Bridge.GenNorm.casesBodyPos` | def | 3 | the preorder index of a `Prod.casesOn` node's body (node at `i`; minor `λ T1. λ T2. body`) |
| 156 | `Bridge.GenNorm.auxEqs` | def | 31 | the aux equations reachable in `e` at def `d`, index `i` (shapes by `xsh` at fuel `k`; positions as in `N`) |
| 188 | `Bridge.GenNorm.sigTy` | def | 16 | the parameter shapes and result shape of an emitted def type `∀ ps, res` |
| 205 | `Bridge.GenNorm.sigOf` | def | 3 | the program's signatures |
| 209 | `Bridge.GenNorm.loopSub` | def | 5 | substitute for the fuel loop's discriminant and binder (see `defEqs`) |

#### bridge/Bridge/GenTabs.lean — 4 of 116 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 13 | `Bridge.GenTabs.lenNHead` | def | 1 |  |
| 15 | `Bridge.GenTabs.headsX` | def | 2 | the heads beyond `NanoLDen.tab`, as a list (the export check reads it) |
| 33 | `Bridge.GenTabs.thmsAll` | def | 1 |  |

#### bridge/Bridge/Real/IndStored.lean — 12 of 340 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 287 | `Bridge.Real.Ind.blockHas` | def | 12 | the stream holds a non-pinned one-member block whose former is declared `former` (a Π-telescope ending in a so… |

#### bridge/Bridge/Real/NanoLDen.lean — 122 of 747 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 21 | `Bridge.Real.NanoLDen.litC` | def | 1 |  |
| 22 | `Bridge.Real.NanoLDen.zeroC` | def | 1 |  |
| 23 | `Bridge.Real.NanoLDen.boolTy` | def | 1 |  |
| 24 | `Bridge.Real.NanoLDen.boolC` | def | 1 |  |
| 25 | `Bridge.Real.NanoLDen.natAddC` | def | 2 |  |
| 27 | `Bridge.Real.NanoLDen.natModC` | def | 2 |  |
| 29 | `Bridge.Real.NanoLDen.u64ofC` | def | 1 |  |
| 30 | `Bridge.Real.NanoLDen.toU64C` | def | 1 |  |
| 31 | `Bridge.Real.NanoLDen.bleC` | def | 1 |  |
| 32 | `Bridge.Real.NanoLDen.condC` | def | 1 |  |
| 33 | `Bridge.Real.NanoLDen.ltC` | def | 1 |  |
| 34 | `Bridge.Real.NanoLDen.decC` | def | 1 |  |
| 35 | `Bridge.Real.NanoLDen.iteC` | def | 1 |  |
| 38 | `Bridge.Real.NanoLDen.big` | def | 1 |  |
| 42 | `Bridge.Real.NanoLDen.lw` | def | 1 |  |
| 43 | `Bridge.Real.NanoLDen.defHeadsL` | def | 38 |  |
| 82 | `Bridge.Real.NanoLDen.blocksL` | def | 8 | the inductive blocks used: List, UInt8, UInt64, Bool |
| 100 | `Bridge.Real.NanoLDen.rdNil0` | def | 1 |  |
| 101 | `Bridge.Real.NanoLDen.rdCons0` | def | 1 |  |
| 102 | `Bridge.Real.NanoLDen.u8u64` | def | 2 |  |
| 104 | `Bridge.Real.NanoLDen.lit64` | def | 2 |  |
| 106 | `Bridge.Real.NanoLDen.iteLt` | def | 3 |  |
| 109 | `Bridge.Real.NanoLDen.condT` | def | 1 |  |
| 110 | `Bridge.Real.NanoLDen.condF` | def | 1 |  |
| 111 | `Bridge.Real.NanoLDen.bleZ` | def | 1 |  |
| 112 | `Bridge.Real.NanoLDen.bleSZ` | def | 1 |  |
| 113 | `Bridge.Real.NanoLDen.bleSS` | def | 2 |  |
| 115 | `Bridge.Real.NanoLDen.zeroAdd` | def | 1 |  |
| 116 | `Bridge.Real.NanoLDen.succAdd` | def | 2 |  |
| 118 | `Bridge.Real.NanoLDen.modSmall` | def | 2 |  |
| 120 | `Bridge.Real.NanoLDen.putNil` | def | 1 |  |
| 122 | `Bridge.Real.NanoLDen.natMulC` | def | 2 |  |
| 124 | `Bridge.Real.NanoLDen.add64C` | def | 2 |  |
| 126 | `Bridge.Real.NanoLDen.mul64C` | def | 2 |  |
| 129 | `Bridge.Real.NanoLDen.brAdd64` | def | 2 |  |
| 131 | `Bridge.Real.NanoLDen.brMul64` | def | 2 |  |
| 133 | `Bridge.Real.NanoLDen.mulZero` | def | 1 |  |
| 134 | `Bridge.Real.NanoLDen.mulSucc` | def | 2 |  |
| 136 | `Bridge.Real.NanoLDen.addModRight` | def | 2 |  |
| 138 | `Bridge.Real.NanoLDen.u8Mod` | def | 1 |  |
| 140 | `Bridge.Real.NanoLDen.natSubC` | def | 1 |  |
| 141 | `Bridge.Real.NanoLDen.sub64C` | def | 2 |  |
| 143 | `Bridge.Real.NanoLDen.brSub64` | def | 3 | `UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a + (2^64 - b % 2^64))` |
| 146 | `Bridge.Real.NanoLDen.nsubN0` | def | 1 |  |
| 147 | `Bridge.Real.NanoLDen.nsubSS` | def | 2 |  |
| 149 | `Bridge.Real.NanoLDen.nsubZS` | def | 1 |  |
| 151 | `Bridge.Real.NanoLDen.lenC` | def | 1 |  |
| 152 | `Bridge.Real.NanoLDen.lenNil` | def | 1 |  |
| 153 | `Bridge.Real.NanoLDen.lenCons` | def | 1 |  |
| 154 | `Bridge.Real.NanoLDen.fEq` | def | 1 |  |
| 156 | `Bridge.Real.NanoLDen.lpC` | def | 2 | the shared prelude's equations |
| 158 | `Bridge.Real.NanoLDen.lpZero` | def | 1 |  |
| 159 | `Bridge.Real.NanoLDen.lpSucc` | def | 2 |  |
| 161 | `Bridge.Real.NanoLDen.thmsP` | def | 3 |  |

#### bridge/Bridge/Real/NanoRDen.lean — 5 of 218 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 19 | `Bridge.Real.NanoRDen.litUC` | def | 1 |  |
| 20 | `Bridge.Real.NanoRDen.rdC` | def | 1 |  |
| 25 | `Bridge.Real.NanoRDen.u8ofC` | def | 1 |  |
| 41 | `Bridge.Real.NanoRDen.opEqT` | def | 2 |  |

#### bridge/Bridge/Real/NatPin.lean — 2 of 17 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 8 | `Bridge.natPin` | def | 2 | a stream holding a record con-leche recognises as its pinned `Nat` block |

#### bridge/Bridge/Real/Tiny.lean — 2 of 131 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 18 | `Bridge.Real.Tiny.natC` | def | 1 |  |
| 19 | `Bridge.Real.Tiny.succC` | def | 1 |  |

#### bridge/Bridge/Close/CasesStep.lean — 6 of 211 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 89 | `Bridge.Close.PTe` | def | 1 |  |
| 90 | `Bridge.Close.mkTe` | def | 1 |  |
| 91 | `Bridge.Close.caseBody` | def | 4 | the body of the generator's casesOn aux value (`Gen.auxValue`) |

#### bridge/Bridge/Close/Loop.lean — 29 of 1220 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 304 | `Bridge.Close.loopHead` | def | 4 | `Nat.rec.{1} (λ _. ∀ Rs, R) (λ Rs. zb) (λ k ih Rs. sb)` |
| 308 | `Bridge.Close.loopVal` | def | 3 | `λ fuel Rs. Nat.rec … fuel Rs`: the stored value of a fuel loop |
| 690 | `Bridge.Close.zRemap` | def | 2 | the zero minor's body, as `genDef` builds it |
| 692 | `Bridge.Close.sRemap` | def | 3 | the succ minor's body, as `genDef` builds it (self-calls `n k` ↦ `ih`) |
| 695 | `Bridge.Close.loopValX` | def | 3 | the stored value of the loop def `nS` (`tr` of `genDef`'s value) |
| 883 | `Bridge.Close.loopZPos` | def | 3 | the preorder indices of a loop body's zero / succ minors (`GenNorm.defEqs`' `zP`, `sP`): the position names of… |
| 886 | `Bridge.Close.loopSPos` | def | 2 |  |
| 889 | `Bridge.Close.stmtZ` | def | 4 | `n.zero`'s statement (`GenNorm.defEqs`), zero minor at index `iz` |
| 893 | `Bridge.Close.stmtS` | def | 5 | `n.succ`'s statement (`GenNorm.defEqs`), succ minor's body at index `isu` |

#### bridge/Bridge/GenBits.lean — 97 of 812 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 25 | `Bridge.GenBits.hHead` | def | 4 | the head of a heterogeneous binary class method (`HAnd.hAnd`, ...), as `HMul.hMul` |
| 30 | `Bridge.GenBits.iHead` | def | 3 | the head of `instHAndOfAndOp` (...): `{α : Type u} → [K α] → C α α α` |
| 34 | `Bridge.GenBits.nat2` | def | 1 |  |
| 36 | `Bridge.GenBits.headsB` | def | 20 |  |
| 69 | `Bridge.GenBits.two` | def | 1 |  |
| 70 | `Bridge.GenBits.bigC` | def | 1 |  |
| 71 | `Bridge.GenBits.sucC` | def | 1 |  |
| 72 | `Bridge.GenBits.natDivC` | def | 2 |  |
| 74 | `Bridge.GenBits.landC` | def | 1 |  |
| 75 | `Bridge.GenBits.lorC` | def | 1 |  |
| 76 | `Bridge.GenBits.shlC` | def | 1 |  |
| 77 | `Bridge.GenBits.shrC` | def | 1 |  |
| 78 | `Bridge.GenBits.u64Bin` | def | 3 | `@C.f UInt64 UInt64 UInt64 (@inst UInt64 instK) a b` |
| 81 | `Bridge.GenBits.and64C` | def | 1 |  |
| 82 | `Bridge.GenBits.or64C` | def | 1 |  |
| 83 | `Bridge.GenBits.shl64C` | def | 1 |  |
| 84 | `Bridge.GenBits.shr64C` | def | 1 |  |
| 85 | `Bridge.GenBits.lxorC` | def | 1 |  |
| 86 | `Bridge.GenBits.xor64C` | def | 1 |  |
| 87 | `Bridge.GenBits.div64C` | def | 1 |  |
| 88 | `Bridge.GenBits.mod64C` | def | 1 |  |
| 91 | `Bridge.GenBits.m64` | def | 1 |  |
| 92 | `Bridge.GenBits.brAnd64` | def | 2 |  |
| 94 | `Bridge.GenBits.brOr64` | def | 2 |  |
| 96 | `Bridge.GenBits.brShl64` | def | 2 |  |
| 98 | `Bridge.GenBits.brShr64` | def | 2 |  |
| 100 | `Bridge.GenBits.shlZero` | def | 1 |  |
| 101 | `Bridge.GenBits.shlSucc` | def | 2 |  |
| 103 | `Bridge.GenBits.shrZero` | def | 1 |  |
| 104 | `Bridge.GenBits.shrSucc` | def | 2 |  |
| 106 | `Bridge.GenBits.div20` | def | 1 |  |
| 107 | `Bridge.GenBits.div21` | def | 1 |  |
| 108 | `Bridge.GenBits.div2ss` | def | 1 |  |
| 109 | `Bridge.GenBits.landZL` | def | 1 |  |
| 110 | `Bridge.GenBits.landZR` | def | 1 |  |
| 111 | `Bridge.GenBits.landSS` | def | 3 |  |
| 114 | `Bridge.GenBits.lorZL` | def | 1 |  |
| 115 | `Bridge.GenBits.lorZR` | def | 1 |  |
| 116 | `Bridge.GenBits.lorSS` | def | 3 |  |
| 120 | `Bridge.GenBits.brXor64` | def | 2 |  |
| 122 | `Bridge.GenBits.brDiv64` | def | 2 |  |
| 124 | `Bridge.GenBits.brMod64` | def | 2 |  |
| 126 | `Bridge.GenBits.lxorZL` | def | 1 |  |
| 127 | `Bridge.GenBits.lxorZR` | def | 1 |  |
| 128 | `Bridge.GenBits.lxorSS` | def | 3 |  |
| 131 | `Bridge.GenBits.divSmall` | def | 2 |  |
| 133 | `Bridge.GenBits.addDivRight` | def | 2 |  |
| 135 | `Bridge.GenBits.divZero` | def | 1 |  |
| 136 | `Bridge.GenBits.modZero` | def | 1 |  |
| 138 | `Bridge.GenBits.thmsBits` | def | 3 |  |
| 141 | `Bridge.GenBits.thmsB` | def | 1 |  |

#### bridge/Bridge/GenBuf.lean — 48 of 476 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 23 | `Bridge.GenBuf.LU64C` | def | 1 |  |
| 24 | `Bridge.GenBuf.bufC` | def | 1 |  |
| 27 | `Bridge.GenBuf.nilU` | def | 1 |  |
| 28 | `Bridge.GenBuf.consU` | def | 1 |  |
| 50 | `Bridge.GenBuf.lstU` | def | 1 |  |
| 52 | `Bridge.GenBuf.headsU` | def | 8 |  |
| 89 | `Bridge.GenBuf.lenU` | def | 1 |  |
| 90 | `Bridge.GenBuf.appU` | def | 3 |  |
| 93 | `Bridge.GenBuf.bsizeC` | def | 1 |  |
| 94 | `Bridge.GenBuf.bgetC` | def | 1 |  |
| 95 | `Bridge.GenBuf.bsetC` | def | 1 |  |
| 96 | `Bridge.GenBuf.bpushC` | def | 1 |  |
| 97 | `Bridge.GenBuf.bgetNC` | def | 1 |  |
| 98 | `Bridge.GenBuf.bsetNC` | def | 1 |  |
| 99 | `Bridge.GenBuf.sucC` | def | 1 |  |
| 101 | `Bridge.GenBuf.bnewL` | def | 1 |  |
| 102 | `Bridge.GenBuf.bsizeL` | def | 1 |  |
| 103 | `Bridge.GenBuf.bgetL` | def | 2 |  |
| 105 | `Bridge.GenBuf.bsetL` | def | 2 |  |
| 107 | `Bridge.GenBuf.bpushL` | def | 1 |  |
| 108 | `Bridge.GenBuf.lenNil64` | def | 1 |  |
| 109 | `Bridge.GenBuf.lenCons64` | def | 2 |  |
| 111 | `Bridge.GenBuf.nilApp64` | def | 1 |  |
| 112 | `Bridge.GenBuf.consApp64` | def | 2 |  |
| 114 | `Bridge.GenBuf.bgetNNil` | def | 1 |  |
| 115 | `Bridge.GenBuf.bgetNCons0` | def | 1 |  |
| 116 | `Bridge.GenBuf.bgetNConsS` | def | 2 |  |
| 118 | `Bridge.GenBuf.bsetNNil` | def | 1 |  |
| 119 | `Bridge.GenBuf.bsetNCons0` | def | 2 |  |
| 121 | `Bridge.GenBuf.bsetNConsS` | def | 2 |  |
| 124 | `Bridge.GenBuf.thmsBuf` | def | 2 |  |

#### bridge/Bridge/GenIte.lean — 45 of 1291 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 25 | `Bridge.GenIte.prodMkHead` | def | 3 | `Prod.mk.{u,v} : {α : Type u} → {β : Type v} → α → β → α × β` |
| 30 | `Bridge.GenIte.lu1` | def | 1 |  |
| 32 | `Bridge.GenIte.headsEq` | def | 20 |  |
| 53 | `Bridge.GenIte.beqZZ` | def | 1 |  |
| 54 | `Bridge.GenIte.beqZS` | def | 1 |  |
| 55 | `Bridge.GenIte.beqSZ` | def | 1 |  |
| 56 | `Bridge.GenIte.beqSS` | def | 2 |  |
| 59 | `Bridge.GenIte.prodHead` | def | 3 | `Prod.{u,v} : Type u → Type v → Sort (max (u+1) (v+1))` (the exported form) |
| 76 | `Bridge.GenIte.headsI` | def | 10 | the heads `ite` and pairs need beyond the prelude's |
| 88 | `Bridge.GenIte.thmsIte` | def | 2 | the stored equations the `==` literal conversion needs (the `ite` equations come per node from `auxEqs`) |
| 90 | `Bridge.GenIte.thmsI` | def | 1 |  |

#### bridge/Bridge/GenLenN.lean — 6 of 129 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 19 | `Bridge.GenLenN.lenNC` | def | 2 | `len' x` |
| 34 | `Bridge.GenLenN.lenNNil` | def | 1 |  |
| 35 | `Bridge.GenLenN.lenNCons` | def | 2 |  |
| 38 | `Bridge.GenLenN.thmsN` | def | 1 |  |

#### bridge/Bridge/Real/AddOne.lean — 26 of 304 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 21 | `Bridge.Real.AddOne.nm` | def | 1 |  |
| 22 | `Bridge.Real.AddOne.nm2` | def | 1 |  |
| 23 | `Bridge.Real.AddOne.lu` | def | 1 |  |
| 24 | `Bridge.Real.AddOne.lv` | def | 1 |  |
| 25 | `Bridge.Real.AddOne.lw` | def | 1 |  |
| 26 | `Bridge.Real.AddOne.li` | def | 1 |  |
| 27 | `Bridge.Real.AddOne.pu` | def | 1 |  |
| 28 | `Bridge.Real.AddOne.pi1` | def | 1 |  |
| 29 | `Bridge.Real.AddOne.pv` | def | 1 |  |
| 30 | `Bridge.Real.AddOne.pw` | def | 1 |  |
| 31 | `Bridge.Real.AddOne.L1` | def | 1 |  |
| 32 | `Bridge.Real.AddOne.L2` | def | 1 |  |
| 33 | `Bridge.Real.AddOne.L3` | def | 1 |  |
| 38 | `Bridge.Real.AddOne.apps` | def | 3 |  |
| 42 | `Bridge.Real.AddOne.hAddN` | def | 1 |  |
| 43 | `Bridge.Real.AddOne.hAddC` | def | 1 |  |
| 44 | `Bridge.Real.AddOne.instHAddN` | def | 1 |  |
| 45 | `Bridge.Real.AddOne.addC` | def | 1 |  |
| 50 | `Bridge.Real.AddOne.outParamN` | def | 1 |  |
| 53 | `Bridge.Real.AddOne.hAddTs` | def | 3 |  |
| 56 | `Bridge.Real.AddOne.instHAddTs` | def | 1 |  |
| 57 | `Bridge.Real.AddOne.instHAddB` | def | 1 |  |

#### bridge/Bridge/Real/Engine2.lean — 2 of 310 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 18 | `Bridge.Real.Engine.nev` | def | 1 |  |
| 19 | `Bridge.Real.Engine.piV` | def | 1 |  |

#### Nano/Expr/Eval.lean — 9 of 117 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 12 | `ExprSpec.spine` | def | 4 | head constant and arguments of an application spine |
| 37 | `ExprSpec.strip` | def | 5 | strip k leading λ |

#### bridge/Bridge/GenOps.lean — 3 of 247 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 36 | `Bridge.GenOps.u64Mod` | def | 2 | the stored `u64_mod : ∀ n, UInt64.ofNat n = UInt64.ofNat (n % 2^64)` (generator's prelude) |
| 39 | `Bridge.GenOps.thmsG` | def | 1 |  |

#### bridge/Bridge/GenRd.lean — 11 of 156 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 21 | `Bridge.GenRd.rdA` | def | 2 | `rd x i` |
| 24 | `Bridge.GenRd.kOne` | def | 2 | 2^64 − 1 |
| 27 | `Bridge.GenRd.rdNil` | def | 1 |  |
| 28 | `Bridge.GenRd.rdConsZ` | def | 2 |  |
| 30 | `Bridge.GenRd.rdConsS` | def | 3 |  |
| 34 | `Bridge.GenRd.thmsG3` | def | 1 |  |

#### bridge/Bridge/Transfer.lean — 6 of 197 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 126 | `Bridge.eqE` | def | 2 | The stored spelling of `@Eq.{u} S a b`. |
| 154 | `Bridge.piN` | def | 4 | A telescope of binders `∀ (x₁ : T₁) … (xₙ : Tₙ), b` (types may mention earlier binders). |

#### bridge/Bridge/Close/Extend.lean — 2 of 160 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 17 | `Bridge.Close.ext` | def | 2 | `env` with `c` pushed in front (as con-leche's fold stores it) |

#### bridge/Bridge/GenPrims.lean — 4 of 96 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 17 | `Bridge.GenPrims.putCons` | def | 3 | the stored `put_cons : ∀ a o v, put (a :: o) v = a :: put o v` (generator's prelude, by `rfl`) |
| 21 | `Bridge.GenPrims.thmsG2` | def | 1 |  |

#### bridge/Bridge/GenNames.lean — 8 of 305 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 10 | `Bridge.GenNorm.isAuxName` | def | 4 | an aux def's name (`d.k.<j>`, `d.kbt.<j>`, `d.kbe.<j>`) |
| 15 | `Bridge.GenNorm.auxNameOf?` | def | 4 | an aux equation's def name (`<aux>.eq` ↦ `<aux>`) |

#### bridge/Bridge/Real/VType.lean — 105 of 498 lines

| line | declaration | kind | lines | role (docstring) |
|---:|---|---|---:|---|
| 26 | `Bridge.Real.VType.binInst` | def | 13 | the instance (`i`, `j`) `binX` emits for each operator the general theorem covers so far |
| 43 | `Bridge.Real.VType.primSig` | def | 12 | the primitives' signatures |
| 56 | `Bridge.Real.VType.baseSh` | def | 4 | the shapes whose values the prelude types (`UInt64`, `Nat`, `List UInt8`, `Buf`) |
| 61 | `Bridge.Real.VType.flatSh` | def | 4 | the shapes the general theorem's values take: base shapes and (nested) pairs of them |
| 66 | `Bridge.Real.VType.decHead` | def | 6 | an `ite` condition the general theorem covers: UInt64 or Nat `<`, with an instance of the matching head (its o… |
| 73 | `Bridge.Real.VType.iteCond` | def | 17 |  |
| 109 | `Bridge.Real.VType.xshApp` | def | 39 | application spines: the shape of a constant-headed spine, with `rec` for the subterms |
| 149 | `Bridge.Real.VType.xsh` | def | 10 | **the shape checker** |

## Appendix: compileC body (reached only through `compileC`; need not be trusted)

| file | declarations | lines |
|---|---:|---:|
| Nano/Parser/Par1.lean | 102 | 1258 |
| Nano/Parser/NumC.lean | 70 | 710 |
| Nano/Ownership/Own.lean | 41 | 542 |
| Nano/Codegen/Gen.lean | 75 | 472 |
| Nano/Lexer/Lex2.lean | 27 | 233 |
| Nano/Lexer/Dsg.lean | 23 | 175 |
| Nano/SelfHost/Bridge/SemX.lean | 35 | 94 |
| Nano/Run/NdSem.lean | 17 | 82 |
| Nano/Run/NdProg.lean | 17 | 51 |
| Nano/Run/HeapEV.lean | 12 | 46 |
| Nano/Run/EVX.lean | 10 | 22 |
| Nano/Run/EVXP.lean | 5 | 18 |
| Nano/Run/EVXL.lean | 4 | 13 |
| Nano/Run/EVXT.lean | 6 | 11 |
| Nano/Run/RunsDef.lean | 4 | 11 |
| Nano/Main/Prelude.lean | 10 | 10 |
| Nano/Run/EVXC.lean | 3 | 7 |
| Nano/Main/Compile.lean | 1 | 6 |
| Nano/Run/Call.lean | 2 | 6 |
| Nano/Main/Chain.lean | 4 | 4 |
| Nano/Run/NdTop.lean | 1 | 3 |
| Nano/Run/EVXF.lean | 2 | 3 |
| Nano/Run/RunsShift.lean | 1 | 3 |
| Nano/SelfHost/Bridge/MainBridge.lean | 1 | 2 |
| Nano/Main/Sem.lean | 1 | 2 |
| **total** | 474 | 3784 |
