# Arm/apc — map (2026-12-04; the detailed notes below predate consolidation: compiler #1's `apc` instance, `check.sh`,
`stage.sh`, `Apc/{Wide,Opt,Calls,…}`, the Sail bridges and `test/` were removed; recovery: Testing/notes/ARCHIVE.md)

DeepMind's AArch64 model (google-deepmind/code-verification @ b0f729a, not vendored; lakefile `arm64` require).
* `Blocks/`: per-instruction-form step lemmas (`Base`, `Imm`, `Reg`, `Branch`, `Mem`, `MemLem`, `K*`), the rv2arm block
  proofs (`Block`, `BlockOK`, `A64DM`), the native A64 back end (`A64DMN`, `A64Inst`), halting (`HaltDM`) and the tops:
  `ArmDMTop` (`C_correct_armDM`, rv2arm), `ArmDMNTop`/`ArmDMNanoTop`/`ArmDMETop` (native variants),
  **`ArmDMRelease` (`C_correct_native_release_armDM`, plugged into the headline by `Main/JointCloseDM.lean`)**,
  `ExprDM` (`entry_armDM`); `Axioms*.lean` print the axioms of each top.
* `Apc/`: the middle-layer files `Blocks` imports (`Small`, `Flags`, `Sym`, `Mach`, `Mem8`, `Agree`).
* Two machines (F6, checked 2026-12-04): `Blocks/ArmDM.lean` defines a proof-side `Proven.Apc.Blocks.armDM` (observation
  through `abs`); `ArmDMTop.obs_spec` proves its observation equal to `Spec/ARM/DeepMind.lean`'s, and every top theorem
  is stated on Spec's `Proven.Top.armDM`. Kept: removing it would mean rewriting ~150 proof uses.
* Kind: proof throughout (`Blocks/ArmBlockDefs.lean`, `Blocks/Enc.lean`, `Apc/Small.lean` hold the encodings / small
  machine the proofs read; no running code).
* Built through `Main/lakefile-arm.toml` (main_checks step `arm`, ARM=1); standalone: `lake build Blocks` here.

---

# `Arm/apc`: the middle layer on DeepMind's AArch64 semantics, and a bridge to the Sail ARM model

Lean 4.34.1. Check everything: `Arm/apc/check.sh` (prints the axioms below). `NOTES.md` is the record of the
work on branch `apc` (paths there say `apc/`; this directory is that one, moved).

## Dependency (not in this repo)

`github.com/google-deepmind/code-verification` (Apache-2.0) at commit `b0f729a`, package `arm64`
(`arm64-semantics/Arm64/lakefile.toml`: `Arm64.lean`, `Arm64/Trusted`, `Arm64/Legacy`; no dependencies). Referenced
by path from `lakefile.toml` (`/home/user/deps/code-verification`), never copied. Set-up:

    cd /home/user/deps && git clone --filter=blob:none --no-checkout --sparse https://github.com/google-deepmind/code-verification.git
    cd code-verification && git sparse-checkout set arm64-semantics/Arm64 arm64-semantics/ProofLib && git checkout b0f729a

Their toolchain file says 4.34.0; `check.sh` builds `arm64` with Lean 4.34.1 (`lake` of 4.34.1 called directly,
nothing of theirs edited): 192 jobs, 162 s here. `ProofLib` (their program logic) is checked out but neither
built nor used.

## Files (ours)

| file | what |
|---|---|
| `Apc/Mach.lean` | `apc (L : Lay) : Machine`: all 9 laws of `Nano/Base/Compiler/Iface.lean` on their `Arm64.Step` (`runsTo` = `Steps` to a state; `ok` = Running + code range executable + data range readable/writable; `writable` = data range; `keep` = sp and every register outside the abstract ones x0..x7, x9..x15, i.e. x8, x16..x30). `li` = `movz` (+ 3 `movk`), `bz` = `cbz` (`n < 2^18`), `jmp` = `b` (`0 < n ≤ 2^25`) |
| `Apc/Sym.lean` | symbolic-immediate decoding: a template word (literal opcode bits ++ symbolic fields) is decoded by `simp`, each opcode test decided from the known bits (`tst_false`/`tst_true`/`tst_eq`); `movz`/`movk` (any chunk), `b`/`bl` (26-bit), `cbz`/`b.cond` (19-bit); `li4` (`movz`+3 `movk` = the constant), `off_fwd`/`off_back` |
| `Apc/Mem8.lean` | 8-byte memory: `read64`/`write64` against our byte view (`Mem.wr`, `le8`), `Pres` (stores keep permissions), stores never touch executable bytes (`w64_code`) |
| `Apc/Frame.lean` | `apcF L : MachineF` (frame register x28; `enter n` = `sub x9, sp, #8(n+1); str x28, [x9]; mov x28, x9; str xzr, [x28, #8(j+1)]…`, `leave` = `ldr x28, [x28]`, slots `[x28, #8(j+1)]`, `ld`/`sd` = `ldr`/`str [xa]`; frame `[sp - 8(n+1), sp)`, `enterOK`: n ≤ 16, sp 8-aligned, frame in the data range) |
| `Apc/Msort.lean` | `msort_apc`: the branchy merge sort `msortProgB` (`Nano/Base/Riscv/Examples/MsortB.lean`, source proof staged unchanged) = `List.mergeSort`, through `MachineF.compBF_ok` |
| `Apc/Call.lean`, `Apc/Calls.lean` | `apcC L : MachineC` (`call` = `bl` (±2^25 words), link x30; `enterC` = `sub x28, x28, #8(n+1); str x30, [x28]`; `leaveC` = `ldr x30, [x28]; add x28, …`; `stA` = `stur [x28, #-8m]`); `ImplementsA` (the ARM analogue of `ImplementsW`), `callsCode_implements_apc`, `sumTo_apc`, `fib_apc`, `isEven_apc`, `treeEval_apc` (source proofs of `Riscv/Examples/{CallExamples,TreeEval}.lean` staged unchanged; `wf_apc` checks well-formedness by evaluation) |
| `Apc/WideDec.lean`, `Apc/Wide.lean` | `apcw L : Wide`, `apcwF L : WideF`: every wide operation with ARBITRARY registers (register fields decoded by enumeration, `decide +kernel`, ≈ 5 min; branch offsets symbolic). `immOK = false` (immediates go through the scratch register), `offOK off := off = 0` (the only offset the selection emits), `br` = `cmp; b.cond` (fwd `1 ≤ n ≤ 2^18`, back `n < 2^18`), `jmp` = `b` |
| `Apc/Opt.lean` | `compBFOA L N bv wv p` = the optimised words (`WideF.optB` over `apcwF`, register assignment by the untrusted search of `Nano/Base/Riscv/Back/OptB.lean`, staged) or the `compBF` words; `compBFOA_ok` (conclusion of `compBF_ok`); `optB_L` (optimised words independent of the layout); `msortO_apc`; CRC-32: `crc_apc_of`, `crc_apc` (unoptimised), `crcO_apc` (optimised; source proof `crcP_exec` staged) |
| `cut.py` | stage helper: drops the RISC-V-only `_wf`/`_implements` theorems of an example file |
| `Apc/Stack.lean` | `compile_apc` (expressions), `gcd_apc` (loop), `sort_apc` (insertion sort = `List.mergeSort`, region form) from `Machine.compile_ok` / `compF_ok` / `compAF_ok` |
| `Apc/Flags.lean`, `Apc/Agree.lean`, `Apc/AgreeAll.lean` | `agree_emitted`: on each of the 216 words of `emitted`, their `evalInst` = our small machine `armStep` (x0..x30, NZCV), PC + 4, mem/sp/status unchanged. NZCV identities by hand (no `bv_decide`) |
| `Apc/Small.lean` | verbatim copy of `AState`/`armStep`/`emitted` (`Arm/proofs/Arm/Small.lean`, `Words.lean`) so the lake package needs no Sail model; the bridge does NOT use it |
| `Bridge.lean` | `ArmProof.apc_eq_sail` (below); checked by `check.sh` in one environment with the Sail model |
| `BridgeBr.lean` | `Rel`/`WordAt`/`Bridged`; bridge lemmas `br_b`, `br_bl`, `br_cbz`, `br_bc`, `br_ret`, `br_movz`, `br_movk`, `br_addi`, `br_subi`, `br_mov`, `br_emitted`; `brW` (the bridged words, decidable), `bridge_step`; `step_det`, `CodeOK`, **`sim`** (runs) |
| `BridgeRun.lean` | `codeOK_of`, **`gcd_sail`**: `gcd_apc` on Sail, end to end |
| `BridgeMem.lean` | `MemRel` (memory relation), `br_ldrb`, `br_strb`, `brM`, `bridgeM_step`, **`simM`** (runs with memory), **`sort_sail`**: `sort_apc` on Sail, end to end |
| `stage.sh` | stages model-free source facts from `Riscv/` into `Apc/Src/` (not committed): gcd/sort `Exec` lemmas, `BStmt` + both merge sorts, `toMS`, `Computes` + call examples, `Implements1Ex`/`Crc` heads, the OptB search (over `apcwF L0`); one-line `simp`/`show` edits for 4.34 (listed in the script) |
| `Apc/Emit.lean`, `test/{loop,sort}_test.py` | emitted words and the QEMU / Sail-runner tests of branch `apc` (not re-run here) |
| `Apc/Emit2.lean`, `test/words2.txt`, `test/ext_test.py` | words of the new examples (`lake env lean Apc/Emit2.lean > test/words2.txt`) and their QEMU test |

`lakefile.toml` takes `Spec/{Code,ArrCode,Encode,Tree}.lean` and the middle layer `Compiler/{Iface,Logic,Exp,Stmt,Mem,
Arr,BLang,CLang,Frame,BExp,BStmt,Call,CStmt,CProg,Wide}.lean`, `Compiler/Opt/*` from the repo root unchanged (since
2026-11-15 no patched copies: the `writable` change below is upstream).

## What is proved, on which model (checked here, 2026-11-14; re-checked 2026-11-15)

| theorem | model | axioms |
|---|---|---|
| `Proven.Apc.apc` (9 laws) | DeepMind `Arm64.Step` | propext, Classical.choice, Quot.sound |
| `Proven.Apc.compile_apc`, `gcd_apc`, `sort_apc` | DeepMind `Arm64.Steps` | same three |
| `Proven.Apc.agree_emitted` | DeepMind `evalInst` vs our `armStep` (in the bridge: `armStep`/`emitted` of `Arm/proofs`) | same three |
| `ArmProof.apc_eq_sail` | DeepMind `Arm64.Step` and Sail ARMv9 `stepModel` (`/home/user/armv9-lean`, `Reduce__1` partial) | same three |
| `ArmProof.bridge_step`, `br_*`, `sim`, `simM` | both (one step / runs) | same three |
| `ArmProof.gcd_sail`, `sort_sail` | Sail ARMv9 `stepModel` runs (from the DeepMind proofs) | same three |

`apc_eq_sail`: for each `w ∈ emitted`, from a Sail state `s` with `ArmFull s` and a DeepMind state `t` agreeing on
x0..x30, NZCV and PC (PC 4-aligned, `< 2^29`), both holding `w` at the PC (`MemWord`; `canExec` + `read32`), `t`
Running: one full Sail step and one DeepMind step succeed and end in states that again agree on x0..x30, NZCV and PC,
`ArmFull` holds again, and both memories are unchanged. Composition of `full_word` (`Arm/proofs/Arm/Full.lean`) and
`agree_emitted`.

**Scope of the bridge (2026-11-15, branch `br`).** One Sail full step (`stepModel` under `ArmFull`) and one DeepMind
`Arm64.Step` from related states (`Rel`: x0..x30, NZCV, PC, `ArmFull`, DeepMind `Running`; `WordAt`: the word at the
4-aligned PC below `2^29` on both sides) end in related states. Fields are symbolic (Sail decode from the opcode
bits alone: `Arm/proofs/Arm/SymDec.lean`; DeepMind decode: `Apc/Sym.lean` method).

| words | Sail full step (`Arm/proofs`) | bridged (`Arm/apc`) | memories |
|---|---|---|---|
| the 216 expression words (`emitted`) | `full_word` | `apc_eq_sail`, `br_emitted` | unchanged |
| `ret` | `full_ret` | `br_ret` | unchanged |
| `b`, `bl` (any 26-bit offset; `bl` sets x30) | `full_b`, `full_bl` | `br_b`, `br_bl` | unchanged |
| `cbz xt` / `cbnz xt` (any 19-bit offset, `t < 31`) | `full_cbz`, `full_cbnz` | `br_cbz` (DeepMind emits no `cbnz`) | unchanged |
| `b.cond` (any cond on Sail; EQ/NE/CS/CC/GE/LT bridged), taken / not taken | `full_bc` | `br_bc` (`cond_agree`: Sail `ConditionHolds` = theirs, all 16 codes) | unchanged |
| `movz`/`movk xd, #imm16, lsl 16hw` | `full_movz`, `full_movk` | `br_movz`, `br_movk` | unchanged |
| `add`/`sub xd, xn, #imm12` (`d n < 31`) | `full_addi`, `full_subi` | `br_addi`, `br_subi` | unchanged |
| `mov xd, xm` (`orr xd, xzr, xm`) | `full_mov` | `br_mov` | unchanged |
| `ldrb`/`strb wt, [xn, #imm12]` (`t n < 31`) | `full_ldrb`, `full_strb` (`Arm/Mem.lean`) | `br_ldrb`, `br_strb` | `MemRel` kept |
| `ldr`/`str xt, [xn, #8·imm12]` (8-aligned), `stur xt, [xn, #simm9]` (8-aligned) | `full_ldr`, `full_str`, `full_stur` | **not bridged** | — |

`MemRel s t`: every DeepMind byte that is readable or writable lies below `2^29` and the Sail memory holds the same byte
at the same address. Sail data accesses go through the MMU-off EL3 path (`Mem_read`/`Mem_set`, translation, debug
check, `PhysMemRead/Write`): `memreadG1/8`, `memsetG1/8` (8-byte accesses need 8-alignment: the Sail model faults on
unaligned accesses with the MMU off; byte accesses need none).

**Runs.** `sim` (no stores) and `simM` (with `ldrb`/`strb`): a DeepMind run `Arm64.Steps Pg t t'` ending `Running`,
from `Rel s t` (and `MemRel s t`) with `CodeOK`/`CodeOKP brM` (every executable aligned DeepMind word is mirrored in Sail
memory below `2^29` and is bridged), gives `ArmSteps n s s'` with `Rel s' t'` (and `MemRel s' t'`). A DeepMind step that
faults (permission) cannot be followed by a `Running` end state, so faulting steps need no Sail counterpart.
Instances: **`gcd_sail`** (33 words) and **`sort_sail`** (92 words, `ldrb`/`strb`): under the hypotheses of `gcd_apc` /
`sort_apc`, with the code also in Sail memory and no other executable DeepMind memory, full Sail steps reach
`PC = x30` with `x0 = gcdSub x0 x1` / the sorted bytes in the Sail memory at `outb`. Not instantiated: `msort*`,
`crc*`, calls (they need `ldr`/`str`/`stur` and `sub x9, sp, #k`/`str xzr` in the bridge).

## Frames, calls, the optimising back end (2026-11-15)

| theorem | what | axioms |
|---|---|---|
| `Proven.Apc.apcF` | `MachineF` (frames, spill slots, 8-byte `ld`/`sd`) | propext, Classical.choice, Quot.sound |
| `Proven.Apc.msort_apc` | branchy merge sort `msortProgB` = `List.mergeSort` (region form, as `sort_apc`) | same three |
| `Proven.Apc.apcC` | `MachineC` (calls) | same three |
| `Proven.Apc.callsCode_implements_apc` | every well-formed program with calls whose source run computes `f` within `need n` stack bytes implements `f` (`ImplementsA`, `space n = need n + 16`) | same three |
| `Proven.Apc.sumTo_apc`, `fib_apc`, `isEven_apc`, `treeEval_apc` | the call clients (recursion, mutual recursion, recursive-descent tree evaluator) | same three |
| `Proven.Apc.apcw`, `apcwF` | `Wide`, `WideF` (any registers) | same three |
| `Proven.Apc.compBFOA_ok` | the optimising spill-slot compiler (search + `optB`, fallback `compBF`) | same three |
| `Proven.Apc.msortO_apc` | optimised branchy merge sort = `List.mergeSort` | same three |
| `Proven.Apc.crc_apc_of`, `crc_apc`, `crcO_apc` | CRC-32 (`crc32` of `Nano/Base/Riscv/Examples/Crc.lean`), unoptimised and optimised words | same three |

**The interface change (upstream since 2026-11-15; was `mid.patch`).** DeepMind's memory refuses stores to bytes that are not `w ∧ ¬x`
(`Memory.canWrite`), so code bytes are never writable. The store laws of `MachineF` (`law_stS`, `law_sd`), `MachineC`
(`law_enterC`, `law_stA`) and `Wide` (`w_stS`, `w_sd`) assume only "in RAM", and RAM must contain the code
(`codeOK`); a store into the code would fault, so these laws cannot be proved on this model as stated (`law_sb` /
`w_sb` already take `writable`). The change adds `(∀ i < 8, writable s (addr + i))` to those six laws, writability
of the frame to `enterOK_frame` (as `WideF.enterOK_frame` already has) and to `Frm`, of word blocks to `Lay`/`PLay`/
`Ctx` (`wwr`), of the stack area to `PLay`/`Ctx` (`stw`), and threads them through the proofs (≈ 40 changed lines). It is the "to do: give them `writable` too" of `Testing/notes/archive/MACH.md`; RISC-V
satisfies the new hypotheses trivially (its laws ignore them; writable = in RAM). Also a 4.34 `simpa` fix in
`Opt/Lower.lean`.

Code and layout: the theorems quantify over the layout `L` and state the code as `(apcF L).codeF …` /
`callsCode L …` / `compBFOA L …`; the words do not depend on `L` (the encodings ignore it; `optB_L` proves it for the
optimised words), and `Apc/Emit2.lean` prints them for `L0`.

**Tests** (`python3 test/ext_test.py KIND DIR 300`, qemu-system-aarch64 virt / cortex-a72; output, input unchanged,
guard bytes, sp and x28 restored): msort (507 words), msortO (244), crc (218), crcO (173; 170 before the strength-reduction pass), sumTo (59), fib (76),
isEven (77), tree (100): 300 inputs each, 0 mismatches (a mutated word gives 40/50 mismatches).
`test/sort_test.py` re-run with the new `li` (`test/words.txt` re-emitted): 300/300; `loop_test.py` (needs the
Sail runner of branch `arm-exe`) not re-run.

Remaining deviations: register fields of the wide operations are decoded by enumeration (`Apc/WideDec.lean`,
≈ 5 min); `immOK = false`; `offOK off := off = 0`; `sort_apc` / `msort*_apc` / `crc*` are in region form (no
`ImplementsMapped` / `Implements1` wrapper on this model); `stS`/`ldS` slots `< 16`.

## Times (this box, 4 cores, one process)

2026-11-15 (branch `br`, after the merge of the upstreamed `writable` change): `Arm/proofs/check.sh` 1016 s (`Arm/Words`
637 s, `Arm/SymDec` 40 s, `Arm/BrFull` 35 s, `Arm/Mem` 17 s); `SKIP_ARM=1 Arm/apc/check.sh` 665 s — Apc lake build 434 s
(Compiler files rebuilt from the root) · bridge 229 s (`Br/AgreeAll` 204 s, `Br/BridgeBr` 3 s, `Br/BridgeRun` 3 s,
`Br/BridgeMem` 4 s).

2026-11-15, `SKIP_ARM=1 ./check.sh` with the `Apc`/`Compiler` oleans removed: 620 s — `arm64` 0 s (built) · Apc lake
build 414 s (`Apc.WideDec` ≈ 345 s of it: the register enumerations) · bridge 205 s (`Br/AgreeAll` 190 s).
Earlier (2026-11-14, total 1366 s): `arm64` 162 s on a first build, `Arm/proofs/check.sh` 938 s (`Arm/Words` 646 s;
skip with `SKIP_ARM=1` when `Arm/proofs/build` is current).

## What remains for ARM

- Symbolic decoding of the register fields (the `Apc/Sym.lean` method applies; would remove the 5-minute
  enumeration), immediate forms for `bini`, nonzero load/store offsets.
- Bridge for `ldr`/`str`/`stur` (Sail full steps exist, 8-aligned): DeepMind `read64`/`write64` against `MemRel`
  (8 bytes), alignment as a hypothesis of the run (DeepMind does not need it); `str xzr` (t = 31) and the SP forms
  (`sub x9, sp, #k`: Sail `SP_EL3` vs DeepMind `sp`) of the frame code; then `msort`/`crc`/call examples on Sail.
- `ImplementsMapped` / `Implements1` statement forms on this model.
