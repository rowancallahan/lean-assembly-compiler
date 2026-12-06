# nano's AArch64 output on Kraken's AArch64 semantics: Phase 1 (2026-12-06)

Branch keep_round1_armkraken, from keep_round1_final-green @ 47292980. Owner request: a third ARM-side final target next
to DeepMind. The DeepMind route (`joint_close_dm`, `nano_theorem_dm`) stays; RISC-V stays on Sail.

**Verdict: feasible and cheap.** The whole J → AArch64 proof is already generic over an abstract per-instruction record
(`JT.A64SemN M X W`, 23 fields). The Kraken target only needs (1) a Kraken-backed `Machine` (new Spec file, owner
decision), (2) an instance `A64SemN armK XK WK`, (3) one halting lemma. No codegen change, no new simulation proof.
Estimate: **≈ 2.8k lines, 9–11 agent-days** for M1+M2, +1.5 days for M3.

## 1. Kraken on our toolchain

| question | finding (checked in this session) |
|---|---|
| repo / pin | github.com/AeneasVerif/kraken, main @ **120924f9** (2026-12-04), MIT. No package dependencies (empty manifest). Same pin as the x86 plan (keep_round1_x86) |
| their toolchain | `nightly-2026-09-21` (= Lean 4.36.0-nightly); con-agua uses v4.36.0 |
| **builds on 4.35.0-rc3?** | **semantic core: yes, unmodified.** `Kraken.AArch64.{Syntax, Semantics, OmniSemantics}` + `Kraken.{Mem, ToBytes, Layout, ForLean, Attribute, OmniSemantics, Tactics}` and `Kraken.AArch64.Print`. **Parser: no.** `Kraken/SyntaxAffixed.lean:97` uses `mkMarkdownDocComment` (not in rc3). With that one call replaced (scratch copy only, measurement) the WHOLE library builds on rc3: 79 jobs, 31 s wall / 4 cores. We never import the parser, so nothing of Kraken is edited |
| build time | Kraken's semantic closure as a path dependency: 9 modules, ≈ 12 s wall. The probe (§6) on top: 3.4 s |
| trust hygiene | no `sorry` / `axiom` / `native_decide` / `extern` / `implemented_by` in the 9 modules we import |
| x64 + AArch64 in one environment? | **No**: both put `MachineState`, `Effects`, `Executable`, `step1`, `ConstExpr` … in the root namespace (`environment already contains 'instHashableConstExpr.hash'`, checked). ARM-Kraken and x86-Kraken theorems live in separate Lean environments (separate lakefiles) |
| name clashes with nano | Kraken's root names (`Program`, `Mem`, `Instr`, `MachineState`, `Label`, `Nat.toBytes`, `BitVec.take`, …): nano's `Mem`/`Post`/`MachineState`/`Program` are all namespaced (`Proven.*`, `Proven.Top`); no declaration clash found in Nano/Spec/Arm/bridge/Main. con-leche not checked (its checkout is absent here); low risk, it is namespaced |

**Pinning (as the DeepMind setup):** clone to `/home/user/deps/kraken` @ 120924f9, never vendored or edited; a new
`Main/lakefile-armk.toml` with `[[require]] name = "Kraken", path = "../../deps/kraken"` (no DeepMind require) and
`Main/lake-packages-armk.json` (type `path`, like `lake-packages-arm.json`); `Main/ARM_BUILD.md` gets a Kraken section.
Lake prints "multiple toolchain candidates" (Kraken's own file says nightly) and builds with rc3; harmless.
Kraken's `lean_lib` builds only the imported modules (13 jobs for the probe), so the parser is never compiled.

## 2. Coverage: every instruction nano's ARM output uses

Source of the list: the `A64Sem` + `A64SemN` fields (Nano/Run/A64Sem.lean, A64SemN.lean), which is what the proof
needs; cross-checked against the real binary `Testing/nano/v2self/native_arm/GA_arm.bin` (152,290 words, disassembled
with llvm-mc: 0 undecodable words). Kraken constructor = `Operation` in `Kraken/AArch64/Syntax.lean`.

| nano form (A64Sem field) | encoding (ArmEnc) | in GA_arm.bin | Kraken | notes |
|---|---|--:|---|---|
| `movz xd,#i` / `movz …,lsl 16h` (movz, movzH) | 0xD2800000 | 9,537 (`mov`) | `MOVZ` | |
| `movn` | 0x92800000 | 4 | `MOVN` | |
| `movk` | 0xF2800000 | 188 | `MOVK` | |
| `add xd,xn,#i` / `sub …` (addi, subi) | 0x91…/0xD1… | 11,541 / 20,186 | `ADD_e` / `SUB_e` (`.imm`) | |
| alu op 1 `add`, 2 `sub` (reg) | 0x8B…/0xCB… | 1,870 / 276 | `ADD_s` / `SUB_s` | |
| alu 3 `madd xd,xn,xm,x17` | 0x9B004400 | 186 | `MADD` | |
| alu 4 `and`, 5 `orr`, 8 `eor` | 0x8A…/0xAA…/0xCA… | 57 / 74 / 0 | `AND_s` / `ORR_s` / `EOR_s` | |
| alu 6 `lslv`, 7 `lsrv` | 0x9AC020…/0x9AC024… | 74 / 48 | `LSLV` / `LSRV` | shift mod 64, as A64Sem's `<<<` on UInt64 |
| alu 9 `udiv` | 0x9AC00800 | 0 | `UDIV` | **x / 0 = 0** in Kraken (`if val2 == 0 then 0`), exactly `aluV 9` (UInt64 `/`) |
| `add xd,xn,xm,lsl #3` (addLsl3) | | 1,943 | `ADD_s` (`ShiftRegExpr` LSL 3) | |
| `lsl xd,xn,#sh` (lslI, = `ubfm`) | | 0 | `UBFM` (`evalUBFM`) | |
| `subs x16,xn,xm` + `b.cond` EQ/NE/HS/LO/LT (cmpbr) | 0xEB…, 0x54… | 23,670 + 23,670 | `SUBS_s` + `B_cond` | NZCV via `StatusFlags.subs`; the field reads only its own flags |
| `cbz` / `cbnz` | 0xB4… / 0xB5… | 1 / 114 | `CBZ` / `CBNZ` | |
| `b` / `bl` / `br` | 0x14…/0x94…/0xD61F… | 2,508 / 2,153 / 435 | `B` / `BL` / `BR` | `BL`: x30 := `p.upper` (= pc + 4). Offsets as `ConstExpr.int64` are pc-relative (`evalBranchTarget`: `p.lower + imm`), so **no labels are needed** |
| `ldr`/`str xt,[xn,#f]` | 0xF94…/0xF90… | 14,264 / 26,845 | `LDR` / `STR` (`AddrExpr`, `.imm`) | no alignment check unless the base is SP (nano never uses SP) |
| `ldur` / `stur` | | 3,722 / 1,698 | `LDUR` / `STUR` | |
| `ldp xt,xu,[xn]` | | 7,024 | `LDP` | lower address first, as the field |
| `ldrb wt,[xn,#f]` / `strb` | 0x394…/0x390… | 0 / 1 | `LDRB` / `STRB` | zero-extend / low byte |
| `ldrb wt,[xn,xm]` (ldrbR) | | 201 | `LDRB` (`AddrOff.reg`) | |

**All 23 forms exist in Kraken with the semantics the fields state.** System calls / exit / IO: nano's ARM code uses
none. Its contract (`armMapping`, `StartCorrect`, `Finishes`) is a call: input/output/work blocks in memory, results
in registers, return by `br x30` to an address with no code byte, where the machine halts (`HaltsAbsent`). Kraken's
`svc`-free core is therefore enough. Kraken's AArch64 `Effects.undefined` has no producer, so the machine is
deterministic (simpler than x86, which needs an oracle for undefined flags).

## 3. Assembly level vs. our binary-level Machine

Kraken runs an `Executable` (sized directives at addresses, labels resolved by layout); code is not in `dmem` and
nothing decodes bytes. Our headline is byte-level: `StartCorrect.codeLoaded` (the code bytes visible at pc), a
deterministic `step`, halting at an absent byte, `GA_arm.bin` loaded in memory.

**Chosen bridge (S1, same as the x86 plan): a decode-and-run machine `Proven.Top.armK` in a new Spec file.**

* `State` := Kraken's `MachineState` (`data : MachineData` with `regs`, `status`, `dmem`; `pc : Int64`). Code bytes
  live in `dmem` like any other byte (as in DeepMind's model, where code is in memory too).
* `step s` := fetch the 4 bytes at `pc` from `dmem` (`Mem.loadBytes`; any absent → `none`), decode them with
  `decA64 : BitVec 32 → Option Instr` (**ours, trusted, only nano's 23 forms; anything else → none**), then run
  **Kraken's own** `Instr.interp` on `[pc, pc+4)` with no labels, and resolve the effect tree: `done` → `some`,
  `require_*_access` → pass (Kraken models no permissions), everything else (`nonmem_load/store`, `unaligned_sp`,
  `unimplemented`, `undefined`) → `none`. This is `Directives.interp` on a one-directive list; a lemma will prove
  `step s = some s' → step1 ⟨pc, [⟨.instr i, 4⟩]⟩ s (· = s')`, i.e. our runs are Kraken `Eventually` runs.
* `observe`: pc as `UInt64`, `x0..x30` from `regs`, 31 = sp, memory = `dmem.get?`.
* `mapping := armMapping` (Spec/Machines.lean, unchanged), `ramStart/ramEnd` as `armDM` (0x80000000/0xC0000000).
* `ArmKExecutable s a` / `ArmKWritable s a` := byte `a` is mapped in `dmem`. Then `LoaderMaps` follows from
  `StartCorrect` (codeLoaded, inputLoaded, outputPresent, workPresent), so a corollary without it is free.

Why the decoder is acceptable: it is the only new trusted code (≈ 200 lines, 23 fixed patterns), it plays the role
DeepMind's decoder plays in `armDM`, and three checks stand behind it:
1. **proved** `decA64 (encode fields) = some (KrakenInstr fields)` for each form with symbolic fields (needed by the
   proof anyway; the probe does `add #imm` by `omega`);
2. **differential, whole binary**: decode every word of GA_arm.bin, print with **Kraken's** printer
   (`Kraken.AArch64.Print`, builds on rc3), assemble with llvm-mc, compare with the original bytes (152,290 words;
   llvm-mc is in this container). Plus random-field fuzzing per form. This is con-agua's `check-asm.sh` idea, run
   against our decoder instead of an assembler;
3. **agreement with DeepMind for free** (§4): `A64SemN armDM` and `A64SemN armK` state the same observable result for
   every nano form, so both models provably agree on every instruction nano emits.

Rejected: **S2 (con-agua style)**, a statement over a Kraken `Program` for every layout, with assembler, linker and an
`.s` parser trusted (`include_asm`). It needs a new `CompileCorrect` variant and Joint theorem, diverges from the
DeepMind/RISC-V headline shape, and `include_asm` works per concrete file, not ∀ programs.

## 4. Reuse: DeepMind ↔ Kraken agreement vs. direct simulation

What already exists (keep_round1_final-green):
* `C_correct_nano (A : A64SemN M X W) (S : StepOK) (hwin : 2^31 ≤ M.ramStart) : CompileCorrectP M (ArmLoader X W) compileNano`
  (Nano/Main/NativeNano.lean:166), proved once for ANY machine. All of JArm*, NatTarget/NatImg, ArmTarget, StepOK
  (≈ 7.7k lines) is machine-independent.
* The DeepMind-bound part is only `a64DMN : A64SemN armDM XD WD` + `armDM_halts` + `obs_spec` glue
  (Arm/apc/Blocks: A64DM, A64DMN, K*, Base/Imm/Reg/Branch/Mem/MemLem, HaltDM, ArmDM ≈ 3.2k lines).

| route | what is new | lines | agent-days |
|---|---|--:|--:|
| **R1 (chosen): instantiate `A64SemN armK XK WK` directly** | 23 field proofs on Kraken + decoder lemmas + memory relation + halting | ≈ 2.2k (proofs) | 6–8 |
| R2: per-instruction agreement DM ↔ Kraken, then transfer `a64DMN` | for each Kraken state build a related DeepMind state (permissions, status, memory with perms, sp …), the same per-form Kraken symbolic steps as R1, plus a relation preserved by each form | ≈ 3.5k | 11–14 |
| R3: direct J-machine → Kraken simulation | a second copy of the JArm*/Nat* layer on Kraken | ≈ 8k | 20+ |

R2 is never cheaper than R1: to move a DeepMind fact to Kraken one still executes each form on Kraken, and must in
addition construct and relate DeepMind states. R3 redoes what `C_correct_nano` already does generically. The
agreement R2 would give is obtained as a by-product of R1 (both machines satisfy the same `A64SemN` statements); a
one-file corollary `agree_dm_k` (per form: both machines step to equal observations) can be added in M2 at ≈ 100 lines
if the owner wants it stated, in an environment with both models (DeepMind is namespaced `Arm64`, so no clash is
expected; not yet checked).

## 5. Headline and Spec

New theorem beside the existing ones, nothing existing changes. `Main/JointCloseKraken.lean`, built by
`Main/lakefile-armk.toml`, mirroring `JointCloseDM.lean`:

    theorem nano_theorem_armk (V : Type w) [SetTheory V]
        (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
        (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        ∃ S : EmittedModel V envPre o,
          ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armK.State) (call : Call),
            ((compileNano (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
              (StartCorrect Proven.Top.armK startState call compiled.code input) ∧
              (LoaderMaps Proven.Top.ArmKExecutable Proven.Top.ArmKWritable startState call compiled.code) ∧
              (memoryNeeded compiled input ≤ call.workLength)) →
            ∃ out : List UInt8, (S.MainDenotes input out) ∧
              ((out.length ≤ call.outputLength) →
                (∃ finishState, Finishes Proven.Top.armK startState call out finishState)) :=
      nano_theorem_loaded V Proven.Top.armK Proven.Top.ArmKExecutable Proven.Top.ArmKWritable compileNano
        C_correct_native_release_armK src o pre envPre h

plus `joint_close_armk` / `nano_correct_armk` like the DM file, and `#print axioms` = the standard three. The same
`compileNano`, the same bytes (GA_arm.bin) as the DeepMind theorem: one compiler, two independent ARM models.

**Spec changes that need the owner (none made here):**
1. new file `Spec/ARM/Kraken.lean`: `decA64`, the effect resolution, `armK : Machine`, `ArmKExecutable`, `ArmKWritable`
   (imports Kraken's `Kraken.AArch64.Semantics` only; built by lakefile-armk, like `Spec/ARM/DeepMind.lean` by lakefile-arm);
2. its `Spec/FROZEN.sha256` line, and one line each in `Spec/README.md` and `Spec/ARM/README.md`;
3. no existing Spec file is edited (`armMapping`, `StartCorrect`, `LoaderMaps`, `CompileCorrectLoaded` reused).

Until approved, M1 keeps the draft at `Testing/kraken/` (outside every root/Main/bridge glob).

## 6. What this commit contains

* this plan;
* `Testing/kraken/{lakefile.toml, lean-toolchain, lake-manifest.json, KProbe.lean}`: a standalone package on rc3 with
  Kraken @ 120924f9 as a path dependency. `KProbe`: the decoder fragment for `add xd, xn, #i` (nano's commonest ALU
  word), `dec_addi` (decodes `ArmEnc.addi d n i` for symbolic d, n < 31, i < 4096; omega), `step_addi` (Kraken's own
  `Instr.interp`, resolved by `run1`: x[d] := x[n] + i, pc + 4, closed by one `simp`), `word_addi` (both).
  Axioms: [propext, Classical.choice, Quot.sound]. Build: `cd Testing/kraken && lake build` (13 jobs, ≈ 16 s cold).
* not touched: Spec/, any headline, any existing file, the Kraken/DeepMind/Sail models. No sorry/admit/native_decide/axiom.
* not run: main_checks (no Sail RV checkout in this container; nothing on the main build path changed).

## 7. Estimate

| part | lines | agent-days |
|---|--:|--:|
| `Spec/ARM/Kraken.lean` draft (decoder 23 forms, resolve, `armK`, X/W) — owner review | 250 | 1 |
| decoder lemmas `decA64 (ArmEnc.* fields) = some …` (23; signed branch offsets `mo f 19/26` need Int care) | 450 | 1.5 |
| Kraken per-form step lemmas (`run1` on each decoded instr; ALU/branch by `simp`, as the probe) | 500 | 1.5 |
| memory relation: `Mem.loadInt`/`storeInt` ↔ observed bytes, `cbyte`/`wbyte` little-endian, mapped-ness kept (Kraken's `get?_At`, Std `getElem?_union`) | 500 | 2 |
| machine glue: `observe` ↔ `getXReg (xr d)` (31 cases), pc Int64 ↔ UInt64, `GoesK` from one step, the 23 `A64SemN` fields | 700 | 2 |
| `armK_halts : HaltsAbsent armK`, `step`↔`step1` bridge lemma | 100 | 0.5 |
| `C_correct_native_release_armK`, `Main/JointCloseKraken.lean`, lakefile-armk + packages json, ARM_BUILD.md, axioms files, main_checks step `armk` (opt-in) | 300 | 1.5 |
| **M1 + M2 total** | **≈ 2.8k** | **9–11** |
| M3: decoder differential check over GA_arm.bin (Lean exe: decode → Kraken printer; llvm-mc compare), per-form fuzz, small programs run on an `armK` evaluator vs qemu | 300 | 1.5 |

## 8. Milestones

* **M1: one tiny program proved on Kraken AArch64.** Draft `armK` (in Testing/kraken), decoder + lemmas + step
  lemmas for ≈ 6 forms (movz, add/sub imm, ldr, str, br), and a hand-written 5-word program (copy one input cell to
  the output, set the length, `br x30`) with `CompileCorrect`-shaped conclusions on `armK` (Runs to the return address,
  output bytes, kept registers, halt). Seed done: `KProbe.word_addi`. ≈ 3 days.
* **M2: full theorem.** All 23 fields → `a64KN : A64SemN armK XK WK`; `C_correct_nano a64KN JT.stepOK (by decide)` +
  `halted_of armK_halts` → `C_correct_native_release_armK`; `JointCloseKraken` (`joint_close_armk`,
  `nano_theorem_armk`), standard axioms; after the owner approves `Spec/ARM/Kraken.lean`. ≈ 6–8 days more.
* **M3: self-host fixpoint check on the Kraken target.** The binary is unchanged (same `compileNano`), so the existing
  native_arm fixpoint (`test_jarm.sh`, B2 byte-identical) already covers it; M3 adds: every word of GA_arm.bin decodes
  under `decA64` and round-trips through Kraken's printer + llvm-mc to the same bytes; small compiled programs run on
  the `armK` evaluator (Lean `#eval`, ExtHashMap memory) give the same output as qemu-aarch64. Running the whole
  self-host (≈ 10^9 steps) on a Lean evaluator is not planned (too slow).

## 9. Shared work with the x86 backend (keep_round1_x86)

* **Same Kraken pin** (120924f9) and clone location, same "semantic core only, never the parser" rule; one ARM_BUILD
  section can describe both.
* **Same Spec shape** (S1): decoder + effect resolution + `Machine` wrapper in a new Spec file; the owner reviews both
  together. Differences: ARM needs no oracle (no `undefined` producers), fixed 4-byte words, and reuses `armMapping`.
* **Not one environment**: Kraken's x64 and AArch64 cannot be imported together (root-namespace clash, §1), so the
  wrappers are two files and two lakefiles (`lakefile-armk.toml`, `lakefile-x86.toml`). Shareable code must be
  Kraken-free: e.g. a generic "deterministic runs from per-step facts" lemma, the `HaltsAbsent` pattern, and the
  differential-check scripts (decode → Kraken printer → llvm-mc/objdump → compare).
* The ARM route is much smaller than x86 because the translator and its 7.7k-line proof already exist and are
  generic; x86's estimate (23–28 days) is dominated by its new translator proof.

## 10. Risks

1. **Kraken drift / toolchain.** Main moves daily and targets 4.36 nightlies; the next pin may stop building on rc3
   (the parser already does). Mitigation: pin 120924f9, import only the 9 core modules; re-pin with the repo's toolchain.
2. **Trusted decoder** (new TCB, owner review). Mitigation: 23 fixed patterns, proved encode/decode lemmas, whole-binary
   + fuzz differential check against Kraken's printer and llvm-mc, agreement with DeepMind on every form.
3. **Memory-relation proofs** (ExtHashMap `union`/`ofList`, `Int.ofBytes`, signed `BitVec.ofInt` addressing with
   `.signed` base). The likeliest place for the estimate to slip (+1–2 days). Kraken's `Mem.get?_At*` lemmas help.
4. **`Int64` pc** (Kraken) vs `UInt64` observation and 64-bit wrap in branch targets: routine but fiddly.
5. **Proof time.** `simp` over `Operation.interp` (a 450-line match) took < 1 s for one form in the probe; symbolic
   decoding of all 23 forms with `omega` should stay small (no `decide` over register fields).
6. **con-leche name clash** with Kraken's root names: not checked here (con-leche absent); check at the first
   lakefile-armk build of `Joint` + Kraken.
