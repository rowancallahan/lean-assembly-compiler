# ALIAS_BUG: `e121 c n bnew bnew i` under B2 (x86 translator, pass 1)

**Classification: (c).** The theorem allows this behaviour. It is not aliasing and not a wrong result. Each `bnew`
reserves 8(κ+2) bytes (κ = 2^21, so 16 MiB + 16 bytes) of bump heap that is never reclaimed. The old pass 1 allocated
two of them per J instruction. Its run therefore ended with status −1 (out of work memory, empty output). That is the
outcome `CompileRuns` specifies when `memoryNeeded > workLength`, and `Joint.nano_theorem` assumes
`memoryNeeded ≤ workLength`. The translator's use of `bnew` was the problem. Neither the front end nor the codegen was
at fault. No proof gap, so nothing needed fixing on the proof side.

Base: `keep_round1_x86-build` @ f41d3a1. Report: Testing/notes/X86_STATUS.md "Findings" (the old pass 1 is
`019e29e^:Testing/x86/X86K/JX86.lean`, line `e122 … (bpush z (bget z i + bsize (e121 c n bnew bnew i)))`).

## Repro

`Testing/nano/v2self/fuzz/alias/fresh2.lean` (the pattern, minimal):

    def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
    def h : Nat → UInt64 → UInt64
      | 0, a => a
      | k + 1, a => h k (a + bsize (f bnew bnew))
    def m (x : List UInt8) : List UInt8 := put [] (h (len' x) 0)

| n input bytes | Lean `#eval` | B2 code, nanorun 512 MiB | B2, qemu-riscv64 + shim_rv (1 GiB) | ARM: rv2arm / GA_arm, qemu-aarch64 |
|---|---|---|---|---|
| 9 | `[18]` | status 0, `18` | status 0, `18` | status 0, `18` / status 0, `18` |
| 15 | `[30]` | status 0, `30` | status 0, `30` | not run |
| 16 | `[32]` | **status −1**, no output | status 0, `32` | not run |
| 31 | `[62]` | −1 | status 0, `62` | not run |
| 32 | `[64]` | −1 | **status −1** | not run |
| 52 | `[104]` | −1 | −1 | −1 / −1 |

The threshold is exact: n steps need 2n · 8(2^21+2) bytes of buffers plus a little stack. At 512 MiB, n = 15 is the
last n that fits. At 1 GiB it is n = 31. RISC-V, rv2arm-ARM and native ARM agree.

The real case: the old translator, compiled by B2, run on `examples/count.lean`'s RISC-V code (492 bytes, 123 J
instructions, ≈ 3.9 GiB of buffers): nanorun gives **a0 = −1 (out of work memory)** at 80, 200 and 1000 MiB, and
nanorun cannot give more (the RAM must lie below 4 GiB). test_jx86.sh's `NR` discarded the status line, so the empty
output looked like "the translator rejects". The current pass 1 (one output buffer threaded through, 019e29e) gives
status 0 and 921 bytes.

## Is it aliasing?

* **Semantics:** `Buf := List UInt64` and `bnew := []` (Nano/Main/Prelude.lean). A buffer is a value with no identity,
  so `f bnew bnew` is `f [] []`.
* **Codegen:** each `bnew` occurrence is its own BNEW (Nano/Run/Heap.lean `bnewT`). It sets `t0 := t5` and bumps the
  heap top by 8(κ+2), so the two arguments are disjoint blocks. `Sem κC` (Nano/Main/SemCore.lean, `κC = 2097152`)
  and the room bound `Msp` (Nano/Run/RunsDef.lean) model the same thing.
* **Real aliasing** (one buffer passed to two buffer parameters) is rejected by the ownership stage when at least
  one of the two parameters is owned (the callee mutates or returns it). When both parameters are read-only the call
  is accepted (`OwnSpec.ok1`, `finC`, `finB`); that is harmless, since neither side mutates. The regression tests cover
  only the owned + read-only case (`f` pushes to `o` and reads `z`):
  `alias/same_var.lean` (`let b := bnew; … f b b`) and `alias/same_param.lean` (`def g (b : Buf) : Buf := f b b`).
  `emitXs` accepts both. A B2-compiled probe of the stages (`u10 ∘ y16 ∘ t10 ∘ s10`, then `o41`) shows that the parser
  accepts all three programs and `o41` rejects exactly these two. B2 gives empty code for them, so `compile = none`
  and the headline says nothing about them. Classification (a) does not apply.

## Hypotheses of `Joint.nano_theorem` for fresh2

| premise | holds? | evidence |
|---|---|---|
| `emitXs src = .ok o` | yes | `#eval emitXs` = ok, 3 defs. Built from Nano/Expr/ExprSpec.lean and its 6 imports, no Sail. The old translator text `jx86_input.txt` also gives ok, 115 defs |
| `Close.PreludeOk` | yes | a single fact about the prelude, not checked per program |
| `compile src = some _` | yes | B2 emits 1360 bytes (o41 accepts) |
| `NoCap src input` | yes | every buffer has size ≤ 2 < κ |
| `StartCorrect …` | assumed | it is about the runner |
| `memoryNeeded compiled input ≤ workLength` | **no** for n ≥ 16 at 512 MiB | `memoryNeeded` = `spaceC` = `Msp p inp` (Nano/Main/TopOn.lean `compileGen`, Nano/Main/Compile.lean). `Msp` is the exact work bound: "out of memory iff the work length is below it" (RunsDef.lean). Status −1 matches `CompileRuns`: `oomFlag` holds exactly when `OutOfMemory` |

So in every observed run the output is either Lean's value or the out-of-memory flag with no output. No run produced
a wrong value.

## Fix

No compiler or proof change is needed. The translator side was already fixed in 019e29e (pass 1 emits into one
threaded buffer). Changes on `keep_round1_aliasfix`:
* `Testing/nano/v2self/fuzz/alias_regress.sh` + `fuzz/alias/{fresh2,same_var,same_param}.lean`. It checks that o41
  rejects the two aliasing programs, that fresh2 outputs 2n for n ≤ 15 at 512 MiB, and that n = 16 gives status −1
  with no output. (Since SCALAR_FREE.md the script expects status 0 and output 2n for every n it tries, up to 1000:
  `bsize (f bnew bnew)` releases both buffers.)
* `native_x86/test_jx86.sh`: the "rejects" failures now print nanorun's status line, so an out-of-memory run is no
  longer read as a rejection.

## Side notes

* The docstring of `g41` in Nano/Codegen/Gen.lean says "default buffer capacity κ = 2^19 words", but `g_999` and `κC`
  are 2^21. The comment is stale. It is left unchanged because Gen.lean is hash-pinned compiler source.
* nano code should not call `bnew` in a loop body: each call costs 16 MiB for the rest of the run.
