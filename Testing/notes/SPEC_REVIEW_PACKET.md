# Spec review packet (for the owner's Spec session)

Base: `keep_round1_final-green` @ b6a83f8a. Docs only: no `.lean` file and nothing under `Spec/` was changed.
Branch refs below are read with `git show origin/<branch>:<path>`; they are not merged into green.

## 0. Summary table

| # | item | where | owner decides | recommendation | read |
|--:|---|---|---|---|--:|
| 1 | x86 Spec draft `Spec/X86/Kraken.lean` | `Testing/x86/Spec/X86/Kraken.lean` (278 lines) | move into Spec/? | approve after reading the decoder (L94-217) and machine (L218-278) | 25 min |
| 2 | x86 register mapping | same file L29-50, `X86_STATUS.md` L39-45 | accept `kept=[rbx,rsp]`, xmm spill, r15 link | accept | 10 min |
| 3 | `nano_theorem` wording (CloseConcl/NanoConcl) | branch `keep_round1_structure1`, `STRUCTURE_SURVEY_1.md` S5(a) | accept new literal text? | decline unless Joint.lean size matters | 10 min |
| 4 | Kraken AArch64 Spec file (optional) | branch `keep_round1_armkraken`, `ARM_KRAKEN_PLAN.md` | want a third ARM-side target? | park; decide after item 1 | 10 min |
| 5 | Trusted but not in Spec/ (ParSpec, SemCore; SCALAR_FREE) | `TRUST_READ.md` L40-46, 241, 302; `SCALAR_FREE.md` | awareness; the Spec/ reorg | read once; move them in the Spec reorg | 15 min |
| 6 | Memory-design questions | `MEMORY_DESIGN.md` §8 (branch `keep_round1_memory-design`), `FEATURE_BLOCKERS.md` #7 | 10 questions | answer 4, 5, 9 first | 15 min |
| 7 | Spec move / organizing items | `ROADMAP.md` L36-54, L753-780; `CONSOLIDATION.md` §2.2 | order and timing | do the statement-definition move before memory work | 15 min |

Total about 1 h 40 min. Suggested order: **1 → 2 → 5 → 3 → 7 → 6 → 4.**
Reason: 1 and 2 are the only items that change Spec/ now; 5 shows what the existing Spec/ does not cover, which frames 3 and 7; 6 and 4 are decisions about future work.

Every item below has the same shape: what / read / decide / options / recommendation / if approved.

---

## 1. x86 Spec draft: `Testing/x86/Spec/X86/Kraken.lean`

**What it is.** The machine definition for the third back end (x86-64), built on Kraken (AeneasVerif/kraken @ 120924f9, MIT, cloned beside the repo, not vendored, never edited). It is a `Machine`, like `riscv` and `armDM`.

**Read.** `Testing/x86/Spec/X86/Kraken.lean`:
* L1-26 header: what is trusted, in words.
* L29-50 `x86Reg`, `x86Mapping`.
* L51-217 decoder (`x86Decode`, L94-217: 28 fixed-length forms).
* L218-278 machine: `x86Fetch`, `x86Resolve` (effect tree), `x86KStep`, `x86KObserve`, `x86K`, `X86Executable`/`X86Writable`.
Proof side (not for review): `X86_STATUS.md` M2 (`nano_theorem_x86`, `Main/JointCloseX86.lean`, 30 lines).

**What is trusted if you approve.**

| piece | trusted? | note |
|---|---|---|
| Kraken's x86-64 semantics (`Instr.interp`, flags, memory) | yes (external, pinned) | not edited, not copied |
| decoder `x86Decode`: bytes at pc → one Kraken `Instr` + length | yes (new, ~150 lines) | accepts only the forms nano emits; every memory operand is `[base+disp32]` via SIB; everything else → `none` |
| `step`: decode, run `Instr.interp`, resolve the effect tree | yes (new) | `undefined` takes an oracle value; `require_*` access checks pass; a fault, a load/store outside `dmem`, or an unimplemented operation → `none`; no code byte at pc → `none` (this is how a run halts at the return address, as for `armDM`) |
| `observe`: pc, 16 GPRs by hardware number, memory = code bytes else `dmem` | yes (new) | |
| oracle for Kraken's `undefined` values (flags after shifts, `imul`) | statement quantifies over ALL oracles | strongest reading: every resolution of the undefined values |
| `x86Mapping` | yes | item 2 |

**How the decoder is tested (not proved against the hardware).**

| check | result | where |
|---|---|---|
| objdump differential on encodings of every form | 5,600 encodings, 0 mismatches; 2,520 mutants, 0 disagreements | `Testing/x86/check/objdump_check.py 200` |
| whole-image decode vs objdump | 27,820 (translator) and 213,421 (N_x86) instructions, 0 mismatches | `image_check.py` |
| native runs | translator fixpoint; N_x86 compiles C's source to itself, byte-identical to B2's output; divu/remu differential | `Testing/nano/v2self/native_x86/test_jx86.sh` |
| proof side | decode lemmas for all 16 registers with symbolic displacements | `Testing/x86/X86K/KDec.lean` |
| axioms | `nano_theorem_x86`: propext, Classical.choice, Quot.sound; `leanchecker --fresh JointCloseX86` exit 0 | `X86_STATUS.md` |

Not covered: a decoder bug on a form the tests never emit would not be seen, and the decoder is not checked against Kraken's own parser (we do not build it).

**Owner must decide.** Whether this decoder + wrapper text is acceptable as Spec.

**Options.** (a) Move into `Spec/X86/Kraken.lean` (a rename: the module is already `Spec.X86.Kraken`). (b) Keep it outside Spec/ as a proposal; the headline for x86 then stays "as good as an unreviewed file". (c) Ask for changes first.

**Recommendation.** (a) after you have read the decoder's 28 forms against `objdump` output once. The cost is small and the test evidence is broad.

**If approved.**
1. `git mv Testing/x86/Spec/X86/Kraken.lean Spec/X86/Kraken.lean`.
2. `Testing/scripts/spec_check.sh --freeze` adds one `FROZEN.sha256` line (`Spec/X86/Kraken.lean`); `Spec/README.md` gets one line. No existing Spec/ file is edited (`RegisterMapping`, `StartCorrect`, `LoaderMaps`, `CompileCorrectLoaded` are reused).
3. `Main/lakefile-x86.toml` srcDir for `X86Spec` changes accordingly; the build stays opt-in (it needs Kraken checked out), so the main build and Joint are unaffected.
4. `nano_theorem_x86` text is unchanged.

---

## 2. x86 register-mapping decisions

**What.** nano's J code keeps 16 registers live, which uses every x86 GPR, so no scratch register is left. Resolved without changing Gen/J/GTarget.

| decision | value | consequence for callers |
|---|---|---|
| link register | J1 = **r15** (`returnAddress := 15`) | the caller puts the return address in r15; the run halts when pc reaches an address with no code byte |
| input / length | rdi / rsi (SysV arguments 1, 2) | |
| work block / output block | rdx / r8 | a 3rd and 5th argument (r8 not rcx, because rcx is a shift count) |
| work top (stack) | rsp (J2) | the callee uses rsp as nano's stack pointer inside the work block; the caller must pass a work block, not rely on its own stack |
| result | status rdi, output length rsi | not rax |
| `kept` | **[rbx, rsp]** only | `kept` is what the caller may assume preserved. rbp, r12-r14 are J registers that nano writes; SysV callee-saved status is NOT honoured, so a host trampoline must save them (`shim_x86.c` does) |
| shifts | J6 = **rcx** (`shl/shr r, cl`) | |
| scratch | **xmm1..xmm7 as spill slots** (`vmovq`, 2 decoder forms) | the host must not rely on xmm1-7 across a call. `divu`/`remu` is a 150-byte fused block using xmm1/2 for operands, xmm3-7 to spill rax rbx rcx rdx rdi |
| division | D1: `/0` = all ones, `%0` = dividend (RISC-V semantics) | |
| flags | not observable in `observe` | `cmp; jcc` and the D1 loop are stated as fused block facts (as ARM's `subs; b.cond`) |
| unused J registers | read 0, never written; the translator rejects programs that write one | |

**Read.** `Kraken.lean` L29-50 (mapping), `X86_STATUS.md` L39-45, "Findings for the owner" L92-99.

**Decide.** Accept this ABI as the contract (the `kept` list is part of the statement: `kept` registers are promised unchanged).

**Options.** (a) As is. (b) Free more registers by changing J/Gen (a codegen and proof change on all three back ends; not recommended now). (c) Add the SysV callee-saved registers to `kept` (would need Gen changes: impossible today).

**Recommendation.** (a). The weak `kept` list is honest: a smaller promise is a safer statement. Callers need the trampoline already written.

**If approved.** Nothing more than item 1. If rejected, J1/J6 and the translator `C.e124` change, and the x86 proof redoes.

---

## 3. `nano_theorem` wording (STRUCTURE_SURVEY_1 S5(a))

**What.** `Main/Joint.lean` restates the same 12-line conclusion 10 times (`nano_close_ck*`, `…_loaded_*`, `nano_correct(_loaded)`, `nano_theorem(_loaded)`). Proposal: a local `def CloseConcl …` and `def NanoConcl …` used by all of them. Estimated −100..−150 lines. Same meaning by `rfl`, but the text a reader sees in `nano_theorem` changes. (S5(b), the `armDM_lift` combinator, does not touch statements and needs no decision.)

**Read.** `Main/Joint.lean` L292-340 on green; `STRUCTURE_SURVEY_1.md` row S5 (branch `keep_round1_structure1`). No `NanoConcl` exists on that branch yet: it is a survey, not an implementation.

**Before (green, L309-321, the statement is spelled out):**

    theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
        (H : CompileCorrect machine compile)
        (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
        (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        ∃ S : EmittedModel V envPre o,
          ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
            ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
              (StartCorrect machine startState call compiled.code input) ∧
              (memoryNeeded compiled input ≤ call.workLength)) →
            ∃ out : List UInt8, (S.MainDenotes input out) ∧
              ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))

**After (illustrative; exact binders would be fixed in the implementation):**

    def NanoConcl (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
        (src : List UInt8) (o : List (String × X × X)) (envPre : Env) : Prop :=
      ∃ S : EmittedModel V envPre o,
        ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
          ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
            (StartCorrect machine startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))

    theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
        (H : CompileCorrect machine compile) (src : List UInt8) (o : List (String × X × X))
        (pre : Array Declaration) (envPre : Env)
        (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        NanoConcl V machine compile src o envPre

The reader must now follow one `def` to see the conclusion. The `_loaded`, `x86`, and `dm` variants each get a `NanoConcl` instance (the extra `LoaderMaps` premise needs a second def or a parameter).

**Decide.** Whether the headline statement should be a spelled-out theorem or a theorem over a named definition.

**Options.** (a) Do it (shorter Joint.lean, one place to read the conclusion). (b) Do not (every headline is self-contained). (c) Do it only for the 6 `nano_close_*` variants, keep `nano_theorem` spelled out.

**Recommendation.** (c) if you want any change; otherwise (b). The saving is about 100 lines of non-Spec text, and the cost is on the one statement a reviewer reads end to end. Under "structure over size" the real benefit is one place to edit when the conclusion changes (e.g. item 6's `NoCap` removal).

**If approved.** Joint.lean edited (not Spec/); headline text changes; `expected-statements.txt` pins, `review_axioms.sh`, and the `JointCloseX86/DM` statements must be regenerated; the main checks run again (`joint`, `leanchecker`: ≈ 30 min).

---

## 4. Optional Kraken AArch64 Spec file

**What.** A third ARM-side target, `Spec/ARM/Kraken.lean` (`armK`: decoder for the 23 forms of nano's AArch64 output, effect resolution, wrapper, `ArmKExecutable/Writable`). Parked on branch `keep_round1_armkraken`; the plan is only a document (no Lean). The DeepMind route stays the main ARM route.

**Read.** `ARM_KRAKEN_PLAN.md` on that branch: verdict and estimate (top), §3 (decoder, effect resolution, why the decoder is acceptable), §5 (Spec changes that need the owner), §7 (estimate). About 10 min.

**Facts.** Feasible: the J→AArch64 proof is generic over `A64SemN M X W` (23 fields); only a Kraken-backed instance + halting lemma are new. ≈ 2.8k lines, 9-11 agent-days (+1.5 for the differential check of GA_arm.bin: 152,290 words). Kraken's AArch64 semantics has no `undefined`, so the machine is deterministic. Kraken x64 and AArch64 cannot share a Lean environment (both define `MachineState`, `Effects`, … in the root namespace), so it needs its own lakefile (`lakefile-armk.toml`) like x86. Spec change: one new file, one `FROZEN` line, two README lines.

**Decide.** Whether a second independent ARM model is worth ≈ 10 agent-days and another ≈ 250 lines of trusted Spec text.

**Options.** (a) Do M1+M2 after item 1. (b) Keep parked. (c) Drop.

**Recommendation.** (b). It adds a second model for a target already covered, and the Spec text grows. Revisit after item 1 shows how the x86 file reads.

**If approved (a).** Spec/ARM/Kraken.lean (trusted) + `Main/JointCloseKraken.lean` + `nano_theorem_armk`; opt-in build; agreement `agree_dm_k` (≈ 100 lines) is optional.

---

## 5. Trusted but not in Spec/; what SCALAR_FREE changed

### 5a. Trusted files outside Spec/

The headline `nano_theorem` names definitions from outside Spec/. The ones that define what a *program means* are effectively Spec, but are not frozen.

| file | lines (trusted part) | what it defines | why trusted |
|---|--:|---|---|
| `Nano/Parser/ParSpec.lean` | 270 of 594 | tokens, `Nd`, `Ty`, `ParsesProgram` (grammar/typing of nano source) | `srcRun = (pOf s.text).bind (Sem κC · inp)`: `pOf` goes through ParSpec |
| `Nano/Main/SemCore.lean` | 116 of 198 | `W`, `Stop`, `Out`, `Ctx`, `Sem κC` (the source semantics, no heap) | the meaning of a source program |
| `DsSpec` (`ds`, `LexesD`), `LexSpec`, `NumSpec` | listed in TRUST_READ | desugaring and lexing | in the closure of `pOf` / `NoCap` |
| `emitXs`, `NoCap`, `Finishes`, `PreludeOk`/`envClose`, `EmittedModel`/`MainDenotes` | see ROADMAP L39-46 | statement definitions | named by `nano_theorem` but outside Spec/ |

`TRUST_READ.md` finding 1 (L40-46): the planned `NoCap'` swap removes nothing from the closure. `pOf` (with `Classical.choose`), ParSpec and SemCore remain the meaning of programs in any honest statement; only restating `srcRun` through relations would drop `pOf`, not ParSpec/Sem.

**Read.** `TRUST_READ.md` L36-48, L241-250 (SemCore), L302+ (ParSpec). **Decide.** Whether ParSpec/SemCore join Spec/ (item 7) and get frozen. **Recommendation.** Yes, in the reorg (`Spec/Source/`), text unchanged. **If approved.** Pure move + rename of imports; headline text unchanged; module paths change, names do not.

### 5b. SCALAR_FREE: changed vs not changed

Branch `keep_round1_scalarfree`, now on green (b6a83f8a). Source: `Testing/notes/SCALAR_FREE.md`. Taken out again on `keep_round1_memory`.

| | status |
|---|---|
| **Changed**: J-machine semantics `Nano/Run/Rel.lean`: `freeS S env sp H` runs the inner node after a checked push of the heap top, then restores the top (`relH t H'`: memory kept only below the inner result's top); `sv (.prim pn as) = relS (relP pn as) (primS K pn …)`; kinded `svF` likewise (`freeF`). A `bsize e`/`bget e i` whose buffer operand `e` is not a local variable releases what `e` allocated | proved; Gen emits the push (`g22 o 30`) and restore (`g60`, 5 words) |
| **Changed**: `memoryNeeded` gets smaller by itself, because `Msp` (exact work bound of the machine semantics `semAtF`) now sees the restored top | fresh2 and loopfree now run n = 100,000 within 49 MiB; before they failed at n = 2..16 |
| **Changed**: the generated binaries (B2.bin, GA_arm.bin, B2_arm.bin) | regenerated; B3 = B2 |
| **Not changed**: `Spec/` (spec_check: FROZEN matches), `CompiledA.events` (still one `alloc (spaceC …)` event), `memoryNeeded`'s definition | |
| **Not changed**: `Sem κC` (no heap there: buffers are values, only the capacity κ is counted) and the Lean meaning of every program | |
| **Not changed**: headline statements, Arm/ and J→ARM/x86 proofs (no new J instruction kind) | |
| **Not freed**: allocation inside a word-returning user call (`g (mk bnew)`), `bget b (g …)` with `b` a variable, BIN/IF operands, loop states, buffers that stay live (needs kinds in Gen) | listed in SCALAR_FREE; part of item 6 |

Owner-visible effect: `memoryNeeded` values are smaller than before for programs with qualifying sites; any statement using the old numbers (docs, examples) is stale. The theorem is unaffected.

---

## 6. Memory-design questions (questions only)

Sources: `MEMORY_DESIGN.md` §8 (branch `keep_round1_memory-design`, 10 decisions, with its recommendations there), `FEATURE_BLOCKERS.md` #7 (Array/ByteArray beyond `Buf`: one global κ = 2^21, ≈ 16 MiB per `bnew`, no freeing; a DP with a `bnew` per row dies at ~64 rows), `SCALAR_FREE.md` "not freed". ROADMAP: no memory work until the statement definitions are moved into Spec/ (item 7).

1. Layout of non-recursive A7 shapes (structures, Option, small sums): unboxed slots up to a width cap, or box everything?
2. Where do structure/inductive declarations come from: the program's own stream, a fixed prelude, or both in stages?
3. Projections: emit `S.f s` and extend the bridge, or rewrite to `casesOn` in the emitter?
4. How is memory freed: regions per call, ownership `drop` + verified allocator, reference counting, or never free?
5. Buffer capacity: per-buffer growable (removes the `NoCap` premise from `nano_theorem`, a Spec-visible change), smaller fixed κ per type, or the global κ?
6. Who checks proof-gated memory: the Lean kernel (a `Refines` premise) or a certificate checker inside nano? Confirm that no `implemented_by`-style unchecked path ever exists.
7. Low-level language for proof-gated memory: nano's own word subset with ownership, or a new raw load/store language with its own semantics?
8. Reference counting: never, or later for shared data?
9. Input bound (DEPFREE): keep `inputSmall ≤ 2^20`, raise to 2^24-2^26 (small Spec change, unblocks L1 at 8 MB), or streaming input in Spec (the only route for L3 at 777 MB)?
10. Stage order: shapes first (S1), or the allocator first (S2) because the 16 MiB-per-`bnew` limit already hurts (#7)?
11. (from FEATURE_BLOCKERS #7) generic `Array α`/nested arrays: does ownership extend to buffers stored in buffers (today `Buf = List UInt64`, word destinations only)?
12. (from SCALAR_FREE) extend freeing to word-returning calls by adding result kinds to Gen, or leave it?

Reading time: the questions here 5 min; the full §8 on the branch 10 min more.

---

## 7. Spec move and organizing items waiting for the owner (ROADMAP / CONSOLIDATION)

| item | where | owner part | recommendation |
|---|---|---|---|
| Move the statement definitions into Spec/ (`emitXs`, `NoCap`, `Finishes`, `PreludeOk`/`envClose`, `EmittedModel`/`MainDenotes`); the owner must be present | `ROADMAP.md` L39-46 | review each text, re-freeze | do this first; it gates memory and new features |
| `NoCap'` swap (small `NoCap'`, prove `NoCap ↔ NoCap'`, swap in during the move) | `ROADMAP.md` L46; `TRUST_READ.md` finding 1 | accept the swap | low value alone (removes nothing from the closure); decide with the previous row |
| Move trusted source-language definitions (lexer spec, grammar/`pOf`, semantics: ParSpec, SemCore, DsSpec, LexSpec, NumSpec) into `Spec/Source/`; proofs stay in Nano/Parser | `ROADMAP.md` L766-777 | scope of "trusted" | yes, with item 5 |
| Move trusted definitions out of proof files (`Nano/Lang/`), text unchanged (F4) | `CONSOLIDATION.md` §2.2 | approve | same pass as above |
| Redo Spec/ with the owner (step 5 of the consolidation plan) | `ROADMAP.md` L53 | the session itself | this session, items 1-5 |
| Pending F-items: F1 demo theorems deleted, F2 Sail ARM headline out of the main line, F3 69 compiler-#1 statements unpinned, F5 plain headline variants as corollaries of `_loaded`, F6 second `armDM` in Arm/apc vs Spec's, F7 certificates not committed | `CONSOLIDATION.md` §2.2 | per-flag yes/no | answer F5 together with item 3; F6 is cheap to check |
| Scale limits in Spec (511 defs, 16,384 nodes, input ≤ 2^20, frame ≤ 250 words) | `FEATURE_BLOCKERS.md` #26; `Spec/Top.lean:76` | raise? | tie to item 6 decision 9 |
| Target layout per target (`Spec/`, `Nano/`, `Riscv/`, `Arm/`, `X86/`), `Nano/V2Self` renamed by stage, README in every folder | `ROADMAP.md` L753-780 | approve the layout | after Spec/ is settled; module paths change, names do not |
| Per-target `gen/` recipe + `MODEL.sha256`; x86 would add Kraken's pin (120924f9) | `ROADMAP.md` L770-773 | where Kraken's pin is recorded | add Kraken to `MODEL_PROVENANCE.md` when item 1 lands |
| `Spec/` freeze procedure | `Testing/scripts/spec_check.sh --freeze` | re-freeze only after approval | one re-freeze at the end of the session, not per file |

Order for the session: (1) approve or reject x86 (items 1, 2); (2) decide the statement-definition move and ParSpec/SemCore (items 5, 7); (3) item 3 wording while the statement text is open; (4) then memory (item 6) and optional ARM-Kraken (item 4).
