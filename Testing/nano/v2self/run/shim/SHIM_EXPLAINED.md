# shim_rv.c explained (for a reader who knows C but not RISC-V)

## 1. Why a shim: the compiled code is a bare function
The compiler's output is a block of machine instructions and nothing else. It has no `main`, makes no system calls,
opens no files and never calls `malloc`. It is one function: "given these bytes and this scratch memory, write the
result there and return". Something has to load it, hand it memory, call it and deal with files. That host is the shim.

## 2. The registers involved
A RISC-V processor has 32 registers, each a 64-bit variable. By convention some have roles:

| register | role here |
|---|---|
| `a0` | in: address of the input bytes. out: the status code |
| `a1` | in: number of input bytes. out: number of output bytes |
| `a2` | address of the start of the work block (scratch memory) |
| `a3` | address where the output bytes must be written |
| `sp` | stack pointer. On entry it must be the END of the work block |
| `ra` | return address: where the code jumps when it is done |
| `s1` | a "saved" register; the shim borrows it to remember its own stack pointer |

## 3. The assembly line, token by token
```c
__asm__ volatile("mv s1, sp\n mv sp, %[top]\n jalr ra, %[code], 0\n mv sp, s1"
    : "+r"(a0), "+r"(a1), "+r"(a2), "+r"(a3) : [top] "r"(top), [code] "r"(code)
    : "ra", "s1", "t0", …, "a7", "memory");
```
- `mv s1, sp` — copy `sp` into `s1`. (`mv dst, src`.) The C program's own stack pointer is now parked in `s1`.
- `mv sp, %[top]` — set `sp` to the end of the work block. `%[top]` is a placeholder: the C compiler puts the C variable
  `top` in some register and substitutes that register's name.
- `jalr ra, %[code], 0` — "jump and link": store the address of the next instruction in `ra`, then jump to the address
  in the register holding `code` (plus 0). This is the call. The code ends with a jump to `ra`, so it comes back here.
- `mv sp, s1` — put the C program's stack pointer back.
- After the first `:` come values the assembly both reads and writes. `"+r"(a0)` means: the C variable `a0` is in a
  register (`r`), is an input, and is changed (`+`). Because `a0` was declared `register long a0 __asm__("a0")`, that
  register is exactly `a0`. Same for `a1`, `a2`, `a3`. This is how the arguments go in and the results come out.
- After the second `:` come read-only inputs: `[top] "r"(top)` gives the C value `top` the name `%[top]`; same for `code`.
- After the third `:` is the clobber list: registers the C compiler must assume are destroyed. `ra` is overwritten by
  `jalr`. `s1` is overwritten by our first `mv` (so the C compiler saves and restores it around this function).
  `t0..t6` and `a4..a7` are scratch registers the called code is free to use. `"memory"` says the call reads and writes
  memory (the buffers), so the C compiler must not keep stale copies of them in registers.
- `volatile` tells the C compiler not to delete or move the statement.

## 4. Why `sp` = work top, and why `s1` is safe
The code keeps everything in the work block: its buffers grow upward from the base (`a2`), its stack grows downward
from the top (`sp`). If they meet, it returns status −1. So `sp` must point at the top of the work block, not at the C
program's stack. During the call the C stack pointer must survive somewhere; a register the code promises not to change
is the simplest place. `s1` is such a register: the code leaves `sp`, `gp`, `tp` and `s0..s11` as it found them. This
is part of what is proved about it (`KeptRegisters` in the correctness statement), so `mv sp, s1` restores the right value.

## 5. `mmap` with `PROT_EXEC`, and `clear_cache`
Ordinary memory (`malloc`, arrays) may be read and written but not executed. `mmap(… PROT_READ | PROT_WRITE |
PROT_EXEC …)` asks the system for memory that may also be executed; the code file is read into it.
`__builtin___clear_cache` tells the processor that these bytes are now instructions: processors keep a separate cache
for instructions, and it may still hold what was there before.

## 6. Status codes (the value of `a0` on return)
`0` success. `1` success with empty output. `−1` the work block was too small. `−2` a buffer inside the program reached
its fixed capacity. For 0 and 1 the shim writes `a1` bytes to stdout and exits 0; otherwise it exits 1.
Before the call the shim itself exits with 2 if the code file is over 4 MiB, empty, or not a whole number of 32-bit
words, if reading the code file or stdin fails (a closed or unreadable stdin is an error, not an empty input), if the input is over 2^20 bytes (exactly 2^20
is accepted, as in nanorun and the contract), or if the system refuses executable memory. After the call it exits with 3
if writing the output fails (e.g. a full disk or `/dev/full`), so lost output is never reported as success.

## 7. Two steps: compile, then run
The compiler is itself such a code file (`B2.bin`), so the same shim runs both steps:
```
./shim_rv B2.bin   < prog.lean > prog.bin     # the compiler reads source text, writes machine code
./shim_rv prog.bin < input.bin > out.bin      # the compiled program reads input, writes output
```
On a machine that is not RISC-V, put `qemu-riscv64-static` in front of each command.

## 8. What changes on ARM (`shim_arm.c`; tested under qemu-aarch64 with `arm/test_arm.sh`)
Same idea, other names: arguments in `x0..x3` instead of `a0..a3`, plus the work top in `x4` (the back end
`Testing/nano/v2self/arm/rv2arm` maps RISC-V's `sp` to `x4` and never uses the ARM `sp`; the shim still sets `sp` too); the return address lives in `x30`; the call is
`blr reg` (branch with link to register) instead of `jalr`, and a plain jump is `br`; the saved register used to park
`sp` is `x19`. On Apple Silicon, executable memory must be requested with `MAP_JIT`, writing to it is switched on and
off with `pthread_jit_write_protect_np`, and the cache call is `sys_icache_invalidate`.

## 9. What the shim does vs what the theorem assumes (`StartCorrect`, `Spec/Top.lean`)
The shim is UNPROVEN glue. The theorem (`CompileCorrect`/`CompileRuns`, `Spec/Alloc.lean`) is about a machine model whose
start state satisfies `StartCorrect` and whose run ends at the return address. A real process under Linux or QEMU user mode is
not that machine. Field by field (RV; ARM is the same with the registers of `armMapping`):

| `StartCorrect` field | in the shim |
|---|---|
| `codeLoaded`, `inputLoaded`, `inputLength`, `inputSmall` | yes: code read into an `mmap` block, input into `in[]`, length in `a1`; > 2^20 bytes refused (exit 2) |
| `returnRegister`, `inputRegister`, `lengthRegister`, `workRegister`, `workTopRegister`, `outputRegister` | yes: `ra`, `a0`, `a1`, `a2`, `sp` (RV) / `x4` (ARM; `sp` is set too), `a3` hold the call; work length is exactly 2^30 |
| `codeAligned` | yes: `mmap` is page-aligned |
| `workAligned` (8) | yes: `work` is 16-aligned (also what AArch64 `sp` needs) |
| `returnAligned` (4) | yes, by construction since this fix: the asm block is assembled with `.option norvc` and `.balign 4`, so the instruction after `jalr` is 4-aligned. Before it, `ra` was 4-aligned only by luck of the compiler's layout: with RVC the instruction after the call could sit at an address = 2 mod 4. (ARM instructions are always 4-aligned.) |
| `returnOutsideCode` | yes: `ra` lies in the shim's text, apart from the `mmap` block of the code |
| `outputPresent`, `workPresent` | yes: static zero-filled arrays (`out` is 2 MiB = the contract's output limit 2^21, `work` 1 GiB). The output block length is a fixed 2^21, so the premise `output length <= call.outputLength` rests on the claim that no accepted program emits more than 2^21 bytes (the program reports -2 instead); exactly 2^21 is tested |
| `disjoint` | yes: `in`, `out`, `work` are separate arrays, the code is a separate mapping |
| `inRam` (`ramStart <= block`, `block + len <= ramEnd`) | **not literally**: the blocks sit at the addresses the loader gives them, not in the model's RAM range (RISC-V RAM starts at `0x80000000`). The fuzzing agrees with it (nanorun places the blocks at `0x80000000`+ and QEMU elsewhere, with identical results), but nothing here proves the code is independent of the addresses |
| `configured` | **not checked, not modelled**: the process runs in user mode under the OS (or under QEMU's user-mode emulation); the model's configuration (machine mode, no traps, ...) is not what executes |
| **`returnInRam`** (new) | **not satisfied**: `ra` is an address inside the shim's own text, not an address in the model's RAM range |
| **`returnAbsent`** (new: the memory at `ra` holds no byte, so the machine cannot fetch there and halts) | **not satisfied, by design of the glue**: the instruction at `ra` is `mv sp, s1` (and the shim's code follows). The byte at `ra` is loaded; the machine does not halt, it keeps executing the shim. |

Consequences of the last two rows. The theorem's finish state is `pc = ra` and `Halted`. On the real machine the code jumps to
`ra` and the shim continues with `mv sp, s1`, then reads `a0` (status) and `a1` (length) and writes the output block. The statements
the shim relies on are those about the state at the moment `pc = ra` (output bytes, `a1`, `a0`, `KeptRegisters`, memory outside the output prefix and work block
unchanged), and they do not mention what happens after. What is NOT covered: (1) that execution stops at `ra` (`Halted`); the
shim has no guard, the continuation is just more shim code, and the theorem says nothing about it; (2) any proof that the
shim's own state (its stack frame, stdio buffers) survives: it does survive only because the code writes only into the output
prefix and the work block (the memory clause) and the callee-saved registers are kept (`KeptRegisters`: `s1` holds the shim's `sp`,
`gp` and `tp` are the C runtime's); (3) the model's `Halted` at `ra`. A variant with a return address nobody has a byte at (e.g. a `PROT_NONE` page) was not tried: it would need a signal handler to resume, i.e. more unproven glue.
nanorun is closer to the model here: its return address is a sentinel word that is never executed (reaching it ends the run), though it
too is a host program.

Other differences, none contradicting a field: the code receives the status as `a0` = 0 (output), 1 (empty output), -1 (the contract's
`oomFlag` = 2^64-1, out of work memory), -2 (a program buffer reached its capacity); the Spec constrains only `status != oomFlag`, so 0, 1, -2 are not told apart by the theorem.
The shim exits 1 for -1, -2 and any other value, and 3 if the output write fails.

## 10. Testing the shims (`fuzz/shim_robust.py`, `fuzz/shim_edge.py`, `fuzz/armfuzz.py`)
Results: `Testing/notes/SHIM_FUZZ.md`.
