# x86-64 back end on Kraken: status (2026-12-07)

Plan: Testing/notes/X86_PLAN.md. Owner decisions 2026-12-06/07: route (a), Kraken @ 120924f9, division D1, Spec route S1
with the Spec file kept as a PROPOSAL outside Spec/ (Testing/x86/Spec/X86/Kraken.lean), opt-in build Main/lakefile-x86.toml.
Coordinator decisions: J6 (t1) → rcx (shifts are `shl/shr r, cl`); xmm1..xmm7 as spill slots (`vmovq`); `cmp; jcc` and
the D1 routine stated as fused block facts in `X86Sem`.

## M2: `nano_theorem_x86` — DONE

    theorem JointCloseX86.nano_theorem_x86 (V : Type w) [SetTheory V]
        (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
        (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
        ∃ S : EmittedModel V envPre o,
          ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
            ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
              (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
              (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
              (memoryNeeded compiled input ≤ call.workLength)) →
            ∃ out : List UInt8, (S.MainDenotes input out) ∧
              ((out.length ≤ call.outputLength) →
                (∃ finishState, Finishes Proven.Top.x86K startState call out finishState))

`nano_theorem_loaded` (Joint, unchanged) applied to `X86K.C_correct_release_x86K : CompileCorrectLoaded x86K
X86Executable X86Writable compileNanoX86`. Axioms: propext, Classical.choice, Quot.sound. `leanchecker --fresh
JointCloseX86`: exit 0. No sorry/admit/native_decide/axiom in Testing/x86 or Main/JointCloseX86.lean.
`x86K` is the PROPOSED machine (Testing/x86/Spec/X86/Kraken.lean, not under Spec/): the theorem is only as good as that
file (decoder + wrapper) once the owner moves it into Spec/.

### What the proof is made of (Testing/x86/X86K, lines)

| layer | files | lines |
|---|---|--:|
| translator in nano source: `C.e124` (J words → x86-64 bytes, one block per J instruction), `C.e126` (C + translator) | JX86, JX86Top | 214 |
| machine-independent: `X86Sem` (20 abstract block facts + `map`, `ram`), image/offsets, `x86Target : GTarget`, per-kind J steps, `xLaws : Laws`, translator proof `e124_img`, `C_correct_nanoX86`, the D1 loop's arithmetic (`dloop_div`) | XSem, XImg, XTarget, XStep, XLaws, XTrans, XTop, KDivM | 1917 |
| Kraken-bound: decode lemmas (all 16 registers, symbolic displacements), instruction lemmas, block lemmas, D1 division block (`kDiv`), `x86Sem : X86Sem x86K …`, `C_correct_release_x86K` | KDec, KBase, KBlk1, KInst, KMem, KInstM, KBlk, KBlkM, KDiv, KSem, XRelease | 1689 |
| headline | Main/JointCloseX86.lean | 30 |
| proposed Spec file (28 decoder forms: + `vmovq` in/out, `mov qword [b+d], imm32`; `kept` = rbx, rsp) | Testing/x86/Spec/X86/Kraken.lean | 278 |

Register map (`xReg`): J1 r15, J2 rsp, J5 rax, J6 rcx, J7 rbp, J8 rbx, J10 rdi, J11 rsi, J12 rdx, J13 r8, J14 r9,
J15 r10, J28 r11, J29 r12, J30 r13, J31 r14; every other J register → "16" (reads 0, never written; the translator
rejects programs that write one). `x86Mapping.kept` is now [rbx, rsp]: 16 live J registers use every GPR.
D1: `divu`/`remu` are a 150-byte block (operands → xmm1/xmm2, rax rbx rcx rdx rdi spilled to xmm3..7, 64-iteration
shift-subtract loop, result via xmm1); /0 = all ones, %0 = dividend (RISC-V).

### Build times (this container, 4 cores)

* `lake -f lakefile-x86.toml --packages=lake-packages-x86.json build JointCloseX86` after touching 15 of the X86K
  files (XSem, KDec, … : nearly all of X86K rebuilt): 55 s wall. KDec's decode lemmas ≈ 30 s; every other file < 10 s.
  Kraken's core cold: 20–30 s (X86_PLAN §1).
* Joint + Nano cold for the x86 lakefile: ≈ 25 min (once; same modules as Main's lakefile).
* `build JointCloseX86` on top: ≈ 4 s. `leanchecker --fresh JointCloseX86`: 12m21s wall (11m40s user).

Since X86_BLT.md (2026-12-11) the translator also accepts J's signed branch `blt` (kind 15: `cmp; jl`); `condX 12` in
`X86Sem.br` / `br0`. The line counts and times in this file are from before that change.

## M3: native x86-64 self-host — DONE (testing side; not a theorem)

`Testing/nano/v2self/native_x86/test_jx86.sh` (main_checks step `x86`, X86=1): translator examples and edge cases run
natively, the translator compiled by itself is a fixpoint, N_x86 (C with the x86 back end, native) compiles C's own
source to itself (fixpoint) and its output for C's source is byte-identical to B2's, divu/remu differential test.
`Testing/x86/check/image_check.py`: the proposed decoder reads the translator's and N_x86's whole images (27820 and
213421 instructions) exactly as objdump does. `objdump_check.py 200`: 5600 encodings, 0 mismatches; 2520 mutants,
0 disagreements.

## main_checks

Step `x86` (opt-in, X86=1): build X86K, `build JointCloseX86` + axioms check + `leanchecker --fresh JointCloseX86`,
objdump_check, m1_native, test_jx86.sh, image_check. Results: see table below.

Full run `ROOT=1 X86=1 Testing/scripts/main_checks.sh` at fb454f0 (2026-12-07, branch keep_round1_x86-build; this container, 4 cores; 84m11s wall; needs
../deps/sail-riscv-lean-435 = worktree of keep_round1_deps-rv-regen435 @ dc3e7a5e, and qemu-user-static,
gcc-aarch64-linux-gnu, gcc-riscv64-linux-gnu installed):

| step | result | time | note |
|---|---|--:|---|
| generated | PASS | 0 s | 221 inputs/outputs as recorded |
| joint | PASS | 2 s | 8 finals: propext, Classical.choice, Quot.sound |
| leanchecker | PASS | 1143 s | Joint, JointLean exit 0 |
| nocap | PASS | 1 s | |
| bridge | PASS | 1 s | BridgeReal |
| close_e2e | PASS | 31 s | 16/16 |
| arm | SKIP | | ARM=1 not set (S5) |
| x86 | PASS | 808 s | nano_theorem_x86 std axioms, leanchecker --fresh JointCloseX86 exit 0, test_jx86, image_check 0 mismatches |
| root | PASS | 2481 s | 8 theorems, axioms as pinned |
| selfhost | PASS | 133 s | |
| fuzz_lean | PASS | 189 s | 25 probes, 0 FAIL |
| fuzz_qemu | PASS | 52 s | OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | 35 s | |
| mathlib | PASS | 159 s | 728 cases |
| leanc | PASS | 15 s | |
| nk_lean | SKIP | | not in this tree |

Result: "MAIN CHECKS: no FAIL".

## Findings for the owner

* Gen keeps 16 J registers live; on x86-64 that leaves no scratch GPR. Resolved without changing Gen/J/GTarget: xmm
  spill slots (2 decoder forms) and J6 → rcx; `kept` reduced to rbx, rsp in the proposed mapping.
* Flags are not observable in `x86K.observe`: compare-and-branch and D1 are fused block facts (as ARM's `subs; b.cond`).
* nano/B2: in pass 1 of the translator, `e121 c n bnew bnew i` failed under B2 but not under Lean evaluation; emitting
  into a scratch buffer avoids it. Resolved (Testing/notes/ALIAS_BUG.md): it was not aliasing (these are two separate
  buffers). Each `bnew` takes 16 MiB of heap, and the run ended out of work memory (status −1), which is outside the
  headline's `memoryNeeded` premise.
* The work block needs > 256 MiB for N_x86 compiling C (shim_x86.c layout enlarged).

## Earlier: M1 (one program end to end on Kraken through S1) — DONE

`X86K.copy_correct : CompileCorrectLoaded x86K X86Executable X86Writable compileCopy` (X86K/M1Top.lean), the 68-byte
copy loop; native run 0 B … 1 MiB via shim_x86.c.
