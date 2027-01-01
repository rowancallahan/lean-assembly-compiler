# A first box, running in QEMU (`qemu-system-riscv64 -M virt -bios none`)

`./run.sh`: builds and runs two programs and looks at the disk afterwards. `./planted.sh`: the
same test must fail with four wrong decisions. Both are TESTS.

| file | what | proved? |
|---|---|---|
| `../Box/Interface.lean` | the interface and the promise | to be read |
| `../Box/Program.lean` | the decision, compiled by nano | yes (`Box/Nano.lean`); nano's code for it: assumed |
| `../box.S` | into the box and back | yes (`Restricted/`) |
| `kernel.S` | start, the loop, copy, carrying out (`fence.i` before each entry) | NOT YET |
| `drivers.S` | serial line, virtio disk | trusted |
| `link.ld` | where things lie | read by hand |

Limits of this version:
* Each request starts a new time slice: a program that keeps asking runs for ever.
* A write copies into the system's buffer and then asks the disk. If it fails, what is in that
  block is not known; only a block that the program may write can be that block.

NanoDoes (the one link to nano, `../Restricted/Kernel.lean`) is an assumption. It is believed
because of `nano_theorem` and nano's certificate for the compiled text, and because 400 cases give
the same bytes (a test). Between them and `NanoDoes` still lie: one memory region from 0x80000000
instead of from 0; `returnAbsent` (the repaired `RunsTo` removes it); the certificate for this
program. It also asks that nano's code can always step, whatever the two arguments of the model's
`try_step` are; nano's theorem speaks of one choice of them only.

How a run ends is the exit status of QEMU: the code of the program, 100 + the cause if it was
stopped (107: it stored outside its window), 99 if the code of the system gave up.

The number of ranges (one to read, one to write) is fixed when the system is built.

## Proved: `Restricted.Kernel.safety` (`../Restricted/KernelSafe.lean`)
For the linked system, whatever the program in the window does, in every reachable state:
no block outside its write rights is changed; the kernel never reaches `panic`; in Machine mode
there is a next step. A start exists.

Assumed:
* `NanoDoes`: what nano's compiled `decide` does, and that it can always step.
* The three drivers keep their contracts (`Step` in `../Restricted/Kernel.lean`). They are not
  proved, and neither is the block device.
* The four classes about the model's unknown external functions (`../README.md`).
* `Boot`: also the bits of mstatus that nothing can write are as after a reset.
* The QEMU machine is the Sail model. One hart. Nothing is said about time or about what leaks.

`one_round` (`../Restricted/KernelOneRound.lean`): from the moment the program gives the processor
back, every run reaches the next turn of the loop or the end, and the world has changed as
`Box.perform` says.

Not proved: that the whole run is the abstract box's (`Alike`), and that the program ever gives the
processor back.

`../planted_safety.sh` plants two one-register mistakes in the kernel; the proof then fails to
build. That shows the proof reads those instructions, not that the claim is false for them.

In our own code the clock stands still in the statement; why that loses nothing: see
`../READ_ME_FIRST.md`; argued, not proved.

That the timer stops a program: `timer_fires` and `tick_alarm` (`../Restricted/KernelTimer.lean`).
Not proved about the timer:
- a program in `wrs` wait;
- that user instructions leave `mtime` alone (so no bound in ticks);
- `killed` itself (the kernel's half is `one_round`'s non-call-8 branch).

Before every run of the program `minstret`, `mcause` and `mtval` are set to fixed values
(`predown` in `kernel.S`), so that the program gets nothing of what ran before it.
