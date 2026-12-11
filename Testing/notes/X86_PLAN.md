# x86-64 as a third final backend, proved against Kraken: feasibility and design (Phase 1, 2026-12-06)

**Phase-1 plan, kept as written. As built (translator `e124`/`e126`, all 16 GPRs, J2 = rsp, xmm scratch): see
Testing/notes/X86_STATUS.md.**

Branch keep_round1_x86, from keep_round1_final-green @ ab8cad7b. **Verdict: feasible.** Two decisions belong to the owner
first: a new Spec file (§5), and how division is done (§3).

## 1. Kraken: facts checked in this session

| question | finding |
|---|---|
| repos | AeneasVerif/kraken (main, 120924f9, 2026-12-04) and sgraf812/kraken (05cad40, 2026-08). They share history; AeneasVerif is the live one. con-agua pins sgraf812 @ ba128349 (2026-10-20), on Lean v4.36.0 |
| license | MIT (© 2026 AeneasVerif). Compatible with ours; keep the notice if we copy anything (we plan not to copy) |
| dependencies | **none**: empty `lake-manifest.json`, core and Std only. There is no Mathlib or Aeneas, so it is lighter than the Sail RV model |
| size | about 20k lines in `Kraken/` at 120924f9, including AArch64, parser, printers and tests. The x86 core we import is far smaller |
| their toolchain | `nightly-2026-09-21` (AeneasVerif main); `nightly-2026-10-20` (con-agua's pin) |
| **builds on 4.35.0-rc3?** | **120924f9: yes for the semantic core, unchanged** (only `lean-toolchain` swapped in a scratch copy). `Kraken.X64.{Semantics, OmniSemantics, WP, Stack, SysV, Sep, ProcSpec, Monotonicity}` and `Kraken.Tactics` build. Only the `.s` parser fails, in `Kraken/SyntaxAffixed.lean:97`: ``Unknown identifier `mkMarkdownDocComment` ``. **con-agua's pin ba128349: no.** 59 errors in `Kraken.X64.WP.{Frame,Instance}`, from Std.WP API drift. We therefore pin 120924f9 and never import the parser |
| build time | Kraken's whole library: about 20–30 s wall on 4 cores. The probe below: 18 s, 16 jobs |
| module system | Kraken files are `module`s. A plain (non-module) file of ours imports them (only a warning) and its proofs use Kraken's `kprologue`/`kstep` tactics |
| trust hygiene | Kraken's library has no `axiom` and no `native_decide`. One `sorry` is in `Kraken/X64/Examples/IncrementDMA.lean`, which we never import. `#print axioms` of `eventually_of_interp` is the standard three |
| `div`/`idiv` | **absent** (not in `Operation`, Syntax.lean) |
| shifts | `shl`/`shr`/`sar` by `imm8` or by `cl`. Nano's numeral shifts map to `imm8` directly |
| multiply | `imul` (two- and three-operand forms), `mul`, `mulx` |
| other ops we need | `mov` (r/m/imm), `movzx` (byte load), byte `mov` store, `add`/`sub`/`and`/`or`/`xor`/`cmp`/`test`, `lea`, `setcc`, `cmovcc`, `jcc label`, `jmp rel/reg/mem`, `call`, `ret`: all present |
| semantics shape | **Assembly level, not bytes.** An `Executable` is a list of directives, each with an abstract `size` from a `Layout`. Code is not in data memory, and nothing decodes bytes. `step1 e s post` := every resolution of the step's effect tree satisfies `post`, where nondeterminism comes from `Effects.undefined`, e.g. flags after shifts. `Eventually` is an inductive "every run reaches post", so it is total correctness. A load or store outside `dmem` is `False`, a fault. `require_*_access` checks always pass: Kraken does not model permissions |

## 2. How nano's ARM route is built, and what x86 reuses

(Mapped from source. File references are in the session log; the summary follows.)

* **J** (`Nano/Run/Call.lean:11`) is Gen's RISC-V-shaped IR:
  * `addi`; `ld`/`sd` (64-bit) and `lbu`/`sb` (byte);
  * `jal`/`jalr` (call `jal 1`, return `jalr 0 1`);
  * branches `bgeu`/`beq`/`bltu`/`bne`/`blt`;
  * `alu op` with op 1 add, 2 sub, 3 mul, 4 and, 5 or, 6 sll, 7 srl, 8 xor, **9 divu, 10 remu**;
  * `slli`/`srli` by immediate.
* **ARM final route.** `compileNano = compileGen genNano` (`Nano/Main/NativeNano.lean:26`). `genNano` runs Gen, giving a J word buffer, then the J→A64 translator `e64` (`Nano/Codegen/JArm.lean`, 383 lines of nano source). The translator groups J into "atoms", fusing `bgeu;jal` and `ld;ld`, and outputs native bytes or rejects. `C_correct_native_release_armDM` is about exactly this function.
* **Generic proof interface.** `JT.GTarget` + `GTarget.Laws` (`Nano/Run/GTarget.lean:51,97`), whose header already says *"variable-length code … later x86-64"*. Its fields are `reg`, `scratch`, `lay`, `m0`, `inv`, `valid`, `loader`, and an image `Img` (bytes, layout, anchor pcs, dead registers). The laws cover the register map, `ram`, the segment law `seg` between anchors, `addi_ok` and `ret_ok`. The top theorem `TopOn.C_correct_g` and the host lift are proved once over `GTarget`.
* **ARM-specific layers.**
  * Machine-independent: `ArmEnc`, `A64Sem`/`A64SemN` (an abstract record of per-instruction step facts, "any machine `M` with `A64SemN M X W`"), `NatTarget`/`NatImg`/`NatImgLaws`, `NatA/*`, `NatT/*`, `JArm*`. About 7.7k lines.
  * Model-bound (`Arm/apc/Blocks`): `a64DMN : A64SemN armDM XD WD`, `K*`, `HaltDM`, tops. About 3.5k lines.

**Route chosen: (a), translate per J instruction / atom, exactly like ARM's native route.** Deliverables:

* a translator `e64x` in nano source, `Nano/Codegen/JX86.lean` (as built: `Testing/x86/X86K/JX86.lean`, kept outside the root build);
* `X86Enc`;
* an abstract record `X86Sem M X W` (per-form step facts, as `A64SemN`);
* `x86Target : GTarget` with `Laws` from `X86Sem` + image facts (as `natTarget`/`natLaws`);
* one model-bound file proving `X86Sem x86K …` on Kraken.

Gen, J, the front end, `C_correct_g` and `Joint` are reused unchanged.

* (b) A new direct backend from Gen's IR repeats what J already gives. ARM's direct `GenArm` is still "PROTOTYPE, UNPROVEN" for this reason. Rejected.
* (c) Emitting con-agua's L is rejected:
  * L is a structured first-order language, while J is flat, RISC-V-shaped and below Gen. We would need a J→L decompiler (unstructured jumps, so no), or a second front end Src→L with its own proof. That re-does Gen and its proofs.
  * con-agua's `compile_correct` is stated on its own ABI and memory model (L stack, region descriptors). It does not meet `CompileCorrectLoaded` or the byte-level `StartCorrect`.
  * It pulls in con-ron/con-leche/Aeneas/Mathlib transitively on v4.36.0, not our toolchain.
  * **What we do reuse are ideas:** a step lemma per instruction form on Kraken's `Eventually` (CPS); a trampoline for the ABI; a differential check of encodings against a real assembler (their `check-asm.sh`).

## 3. Instruction selection on Kraken (J → x86-64)

* **Registers.** J x-regs map to 13 of the 16 GPRs.
  * `rsp` is never a J register.
  * Two scratch registers are reserved, e.g. `r10`/`r11`, as ARM reserves x16/x17.
  * The mapping fixes `returnAddress`, `input`, `length`, `work`, `workTop`, `output`, `status`, `outLen` and the kept set.
* **Fixed-length forms only:** REX.W + opcode + ModRM + disp32/imm32. Each J form then has one byte length, which keeps `X86Enc` and the decoder small and the image layout arithmetic linear.

| J | x86 |
|---|---|
| `addi` | `lea` or `mov r, imm32` + `add` |
| `ld`/`sd` | `mov r64, [r+disp32]` / `mov [r+disp32], r64` |
| `lbu`/`sb` | `movzx r64, byte [..]` / `mov byte [..], r8` |
| `alu 1–5,8` | `mov t, a; op t, b; mov d, t` (two-address), or shorter when `d = a` |
| `alu 6,7` (register shifts) | through `cl`: `rcx` is then a reserved scratch, or saved and restored |
| `slli`/`srli` | `shl`/`shr imm8` |
| branches | `cmp` + `jcc rel32` |
| `jal` | `call`-free: `lea r_link, [rip+k]` + `jmp rel32` (the link register stays a GPR, as `armMapping`'s x30) |
| `jalr 0 1` | `jmp r_link` |

* **Division (J ops 9/10).** Kraken has no `div`, and we may not edit the model. Two options; **this choice is for the owner:**
  * **D1 (recommended): a software unsigned-division block.** Shift-subtract over 64 iterations, about 12 instructions, emitted once as an internal subroutine in the image. Its correctness is one loop-invariant proof on Kraken (`reg_dec_loop`-style). Cost: about 64×4 cycles per division. Nano only divides in number printing/parsing and the math library, so this is acceptable. This is also con-agua's route ("no div").
  * **D2: ask Kraken upstream for `div`/`idiv`.** They must model #DE on zero/overflow. We would wait on a third party and re-pin.

  Gen already guards division by zero, and `binR` defines /0 = all-ones; D1 must reproduce that guard.
* `blt` (signed) was rejected by the ARM translator when this was written; it accepts it since ARM_BLT.md (kind 15). x86 still
  rejects kind 15 (`xok_blt`); `jl` would be the x86 form.

## 4. Running on x86-64 Linux, and self-hosting

* **No ELF and no assembler in the trusted path.** As on RISC-V/ARM, nano's output is flat code bytes. A C shim `Testing/nano/v2self/run/shim/shim_x86.c`, modeled on `shim_arm.c`:
  * `mmap`s the code RWX at a fixed address in `[0x80000000, 0xC0000000)` (`C_correct_g` needs `2^31 ≤ ramStart`, `ramEnd ≤ 2^32`), plus input/work/output;
  * sets the mapped registers;
  * enters through a small trampoline that loads the return address into the link register and saves callee-saved registers;
  * reads status/outLen.

  This container is x86-64, so binaries run **natively**; `qemu-x86_64` is available as a second check.
* **Bootstrapping.**
  * The translator `e64x` is nano source.
  * `self_X` = C + JX86 (as `build_jarm.py`, driver `e71x`) gives N_rv → N_x86.
  * Then N_x86 compiles C's source; it must reproduce N_x86 (fixpoint), and B2 must come out byte-identical, as `native_arm/test_jarm.sh` does for ARM.
  * This adds `Testing/nano/v2self/native_x86/` and a main_checks step `x86` (opt-in, X86=1, as ARM=1).
* **Encoding check** (testing only, not trusted): every emitted form is disassembled with `objdump -d` and compared with what the Spec decoder (§5) says it is. This is the same role as con-agua's `check-asm.sh`.

## 5. The headline theorem for x86, and the Spec change it needs (owner)

Kraken is assembly-level, but our `Machine`/`StartCorrect` are byte-level: `codeLoaded`, a deterministic `step`, and `Halted` at the return address. Two ways to bridge:

* **S1 (recommended): `Spec/X86/Kraken.lean`, a new file, nothing existing edited.** It defines `Proven.Top.x86K : Machine`:
  * `State` := a Kraken `MachineState`, plus the code bytes, plus a choice oracle (`Nat → UInt64` and a counter).
  * `step` decodes one instruction at `pc` from the code bytes with a **Spec decoder for our fixed-length subset** (about 300 lines). It yields a Kraken `Instr`, with `jcc`/`jmp` targets as absolute addresses through a `Labels` instance, and the decoded length as the directive size. It then runs Kraken's `Instr.interp` and resolves the effect tree:
    * `undefined` takes the next oracle value;
    * `require_*` passes, as in Kraken's `All`;
    * a fault, unimplemented op, or undecodable byte gives `none`;
    * no code byte at `pc` gives `none`, which is how the run halts at the return address, as in `armDM`.
  * `observe` shows `pc`, the 16 GPRs by number, and `dmem` bytes ∪ code bytes.
  * `mapping := x86Mapping`; `ramStart`/`ramEnd` as ARM; `X86Executable`/`X86Writable` for `LoaderMaps`.

  Because the start state's oracle is universally quantified, `∃ finishState, Runs …` for every start state covers every resolution of the undefined flags. This is the content of Kraken's `All`, so no strength is lost. A generic lemma (ours, not Spec) turns Kraken's `Eventually (step1 …)` into such runs.

  The trusted additions are the decoder, the `x86Mapping` and the wrapper. These are what `Spec/ARM/DeepMind.lean` + `armMapping` are for ARM, and the decoder plays the role DeepMind's own decoder plays there.
  * Plus: there is no assembler, linker or `.s` parser in the trusted base. Joint is reused unchanged.
  * Minus: a decoder we write is trusted. It is differentially tested against `objdump` and native execution.
* **S2 (con-agua style).** A new top statement over a Kraken `Program` for all `WellFormedLayout`s, with the assembler, linker, printer/parser and harness trusted. This needs a new `CompileCorrect` variant and a new Joint theorem, and it diverges from the RISC-V/ARM headline shape. Not recommended.

**New theorem (S1), alongside the existing ones; nothing existing changes.** It goes in `Main/JointCloseX86.lean`, built by `Main/lakefile-x86.toml`:

    theorem nano_theorem_x86 (V : Type w) [SetTheory V] (src : List UInt8) (o : List (String × X × X))
        (pre : Array Declaration) (envPre : Env) (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        ∃ S : EmittedModel V envPre o, ∀ (compiled : CompiledA) (input : List UInt8)
          (startState : Proven.Top.x86K.State) (call : Call),
          ((compileNanoX86 (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
            (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
            (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes Proven.Top.x86K startState call out finishState)) :=
      nano_theorem_loaded V Proven.Top.x86K Proven.Top.X86Executable Proven.Top.X86Writable compileNanoX86
        C_correct_release_x86K src o pre envPre h

where `C_correct_release_x86K : CompileCorrectLoaded x86K X86Executable X86Writable compileNanoX86`.

**Spec changes the owner must approve:**

1. The new file `Spec/X86/Kraken.lean`: machine, decoder, wrapper, `X86Executable`/`X86Writable`.
2. `x86Mapping` in `Spec/Machines.lean`, or inside the new file (preferred, so that no frozen file is edited).
3. A `Spec/FROZEN.sha256` entry, and the Spec README line.

`StartCorrect`'s 4-alignment of pc and return address is met by loader choice; it needs no change.

## 6. Estimate, milestones, risks

| part | lines (est.) | agent-days |
|---|--:|--:|
| Spec/X86/Kraken.lean (decoder, wrapper, mapping), for owner review | 500 | 1.5 |
| `Eventually`→`Runs` bridge, oracle lemmas, halting lemma | 400 | 1 |
| `X86Enc` + decode∘encode proofs per form | 1,200 | 2 |
| `X86Sem` record + its instance on Kraken (per-form `kstep` lemmas, memory relation between `dmem` and the observed bytes) | 2,500 | 4 |
| software udiv/urem block + loop proof (D1) | 600 | 1.5 |
| translator `JX86.lean` (nano source) | 450 | 1 |
| translator proofs (the analogue of `JArm*`, `Nat*`, `NatA/*`, `NatT/*`: 7.7k on ARM) | 6,000–8,000 | 8–12 |
| `x86Target` laws, `C_correct_release_x86K`, `JointCloseX86`, lakefile-x86, axioms | 800 | 2 |
| shim_x86.c, build_jx86, fixpoint/self-host scripts, main_checks step | 400 | 1.5 |
| **total** | **13k–15k** | **23–28** |

The translator-proof row dominates. Its ARM counterpart was written once and is fairly generic (atoms, image layout, `StepOK`), so part of it may be shared through a target-generic "atom image" layer. That could save 20–30%; it is not counted above.

**Milestones**

* **M1: one tiny program end-to-end proved on Kraken.**
  * Seed (done, this commit): `Testing/x86/X86Probe.lean`, a standalone package. A 2-instruction AST, `tiny_correct` for every well-formed layout, `#guard_msgs` on the standard three axioms, 18 s build.
  * Remaining for M1:
    * Spec draft of `x86K` (in Testing/, not in Spec/, until the owner approves);
    * decoder + encoder for about 6 forms;
    * the `Eventually`→`Runs` bridge;
    * one hand-written flat program (e.g. copy input to output and return through the link register) with `CompileCorrect`-shaped conclusions on `x86K`;
    * run natively by shim_x86.
* **M2: `nano_theorem_x86`.** Everything in §6, with `C_correct_release_x86K` plugged into `nano_theorem_loaded` and axioms = standard three.
* **M3: self-host fixpoint on x86.** N_x86 compiles C's source to itself, B2 byte-identical, run natively, plus the main_checks `x86` step.

**Risks**

1. **Kraken drift.** Main moves daily, and the next bump may need a newer Lean than 4.35.0-rc3 (con-agua's pin already fails on it). Mitigation: pin 120924f9 and import only the semantic core. Re-pinning goes with the repo's toolchain moves.
2. **The trusted decoder** is new trusted code. It is a review burden for the owner. Mitigations: keep the subset small and fixed-length; objdump differential tests; native-execution fuzz against the Kraken wrapper, as Kraken's own fuzzer does.
3. **No hardware division.** D1 is slow and adds a loop proof. D2 depends on upstream.
4. **Two-address ISA.** Some J ALU forms need 3 instructions and a scratch register. This makes the image larger (about 2–3× ARM bytes, still well under the 2^18-word bound) and adds atom kinds in the proofs.
5. **Proof time.** Kraken's `kstep`/`grind` per form is fast in the probe. Large symbolic blocks, such as the division loop, may be slow; this must be checked under the build-speed rule (ROADMAP).
6. **Root-namespace names.** Kraken puts `Program`, `MachineState`, `Executable`, `Labels` in the root namespace. Ours live in `Proven.Top`. Expect `_root_.` qualifiers; no conflict was found so far.
7. **Observation vs. Kraken memory.** Kraken's `dmem` is a partial map that excludes code. The wrapper must show code bytes too, and the proofs must show that stores never hit code. This is the same obligation ARM has, discharged there with `LoaderMaps` + disjointness.

## 7. What this commit contains / does not

* Contains: this plan; `Testing/x86/{lakefile.toml, lean-toolchain, lake-manifest.json, X86Probe.lean}`. It is a standalone package outside every glob of the root, Main and bridge lakefiles, so the main build is untouched.
* Kraken is cloned at `/home/user/deps/kraken` @ 120924f9: not vendored, not edited, as the DeepMind model is.
* Not touched: Spec/, any headline, any existing file. There is no sorry/admit/native_decide/axiom.
* main_checks was **not run** in this session: this container has no `../deps/sail-riscv-lean-435`, which the root build needs. Nothing on the main build's path changed.
