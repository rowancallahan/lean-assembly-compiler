# x86-64 back end on Kraken: status (branch keep_round1_x86-build)

Plan: Testing/notes/X86_PLAN.md. Owner decisions 2026-12-06/07: route (a), Kraken @ 120924f9, division D1, Spec route S1
with the Spec file kept as a PROPOSAL outside Spec/ (Testing/x86/Spec/X86/Kraken.lean), opt-in build Main/lakefile-x86.toml.

## M1: one small program end to end on Kraken through S1 — DONE

* `Testing/x86/Spec/X86/Kraken.lean` (PROPOSED Spec file, 232 lines): `x86K : Machine` (Kraken `MachineState` + code
  bytes + oracle for `undefined`), the fixed-length decoder `x86Decode` (25 forms: mov imm32, mov imm64, cmp imm32, neg, lea/mov/movzx/byte-store
  with `[base+disp32]` via SIB, add/or/and/sub/xor/cmp/mov reg-reg, imul, shl/shr imm8 and cl, jcc rel32, jmp rel32,
  jmp reg, lea rip+disp32), `x86Mapping` (link r15, input rdi/rsi, work rdx, work top rsp, output r8; status rdi,
  length rsi; kept rbx rsp rbp r12 r13 r14), `X86Executable` / `X86Writable`.
* `X86K.copy_correct : CompileCorrectLoaded x86K X86Executable X86Writable compileCopy` (Testing/x86/X86K/M1Top.lean):
  the 68-byte copy loop `X86K.m1` is a correct compilation of the identity on bytes, in the repo's own statement.
  Axioms: propext, Classical.choice, Quot.sound (`#guard_msgs` in the file). No sorry/admit/native_decide/axiom.
* Tests: `Testing/x86/check/objdump_check.py 200`: 5000 encodings (25 forms × 200, all 16 registers, random
  displacements/immediates/targets) decode exactly as `objdump -M intel` does, and 2250 one-bit mutants: every one the
  decoder accepts (860) is what objdump reads, with the same length. `m1_native.sh`: the proved bytes run natively via
  `shim_x86.c` and copy 0 B … 1 MiB inputs exactly.
* Build: `lake -f lakefile-x86.toml --packages=lake-packages-x86.json build X86K`: X86K + Spec draft ≈ 10 s warm
  (Kraken core ≈ 20–30 s cold, once). The root, Main, Main-arm and bridge builds are untouched (no file they glob changed).


## M2 (`nano_theorem_x86`): NOT done. Findings that change the plan

1. **Register pressure (the plan's "13 of 16 GPRs + 2 scratch" does not hold).** Gen keeps 16 J registers live:
   1, 2, 5–8, 10–15, 28–31 (rv2arm's `mapped` list, Nano/Codegen/JArm.lean; 28/29 hold the input address/length for the
   whole run, read by the RD/LEN prims, Nano/Codegen/Gen.lean `g32`/`g35`). x86-64 has 16 GPRs, rsp included, so a
   bijective map leaves **no** scratch GPR, and `GTarget.Rel` needs every related J register in a machine register.
   What needs scratch: register shifts (count must be in cl), `sub d a b` with d = b ≠ a (can use `neg d; add d, a`),
   and the D1 division routine (2 scratch registers, or 1 if unrolled).
   **Proposed resolution (no change to Gen, J, GTarget or the Spec mapping): XMM registers as spill slots.** Kraken's
   state has the vector registers; `x86K.observe` shows only the 16 GPRs, and `KeptRegisters` only checks GPRs, so
   `vmovq xmm_k, r64` / `vmovq r64, xmm_k` (Kraken `AvxOperation.vmovIn` / `vmovOut`, VEX-encoded) save and restore a GPR
   with no memory traffic and nothing for the J relation to track. Cost: 2 more decoder forms (trusted, objdump-tested
   like the others) and a target-private invariant-free argument (xmm values are never read across atoms).
   Cheaper still for shifts: Gen's register shifts are `t0 := t0 op t1` (J 5 := 5 op 6, `g1 0 1 5 5 6` / `g1 0 5 5 5 6`),
   so mapping J 6 (t1) to rcx makes them `shl/shr r_t0, cl` with no scratch at all; the translator rejects other shapes.
2. **Flags are not observable** in `x86K.observe`, so the abstract record `X86Sem` (as `A64SemN`) must state
   `cmp; jcc` (and the D1 routine) as fused facts, as ARM does for `subs; b.cond`.
3. Decoder forms the translator will need are in (cmp r64,imm32 for x0 compares, neg, mov r64,imm64 for `li`); the
   two vmovq forms above are not yet.
4. Remaining work is the plan's §6 table minus M1 (~11–13k lines): X86Enc + decode∘encode per form (the M1 step
   lemmas in X86K/M1.lean are the concrete-register prototypes: each needs generalizing over 16 registers and
   displacements, by case split + `rfl` decode as in M1), `X86Sem` + its Kraken instance, the D1 loop proof, the
   translator `e64x` (nano source) and its proofs (the `JArm*`/`Nat*` analogue), `x86Target : GTarget` + `Laws`,
   `C_correct_release_x86K`, `Main/JointCloseX86.lean`.

## M3 (native self-host): NOT done. It needs the translator `e64x` (M2 item); shim_x86.c (done) is its runner.

## ROOT=1 main_checks on keep_round1_x86-build (bbb3666)

Cold root `lake build`: 812 jobs, 33m56s (no same-machine baseline; no root-build file changed by this branch).
All steps PASS except SKIP arm (S5, needs ARM=1) and SKIP nk_lean (not in tree). `MAIN CHECKS: no FAIL`.
