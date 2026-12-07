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

## M2 / M3: not done in this session — see the end of this file for what remains.
