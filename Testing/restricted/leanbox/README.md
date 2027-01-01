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
