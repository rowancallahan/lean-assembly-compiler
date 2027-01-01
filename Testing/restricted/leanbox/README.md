# A first box, running in QEMU (`qemu-system-riscv64 -M virt -bios none`)

`./run.sh`: builds and runs two programs and looks at the disk afterwards. `./planted.sh`: the
same test must fail with four wrong decisions. Both are TESTS.

| file | what | proved? |
|---|---|---|
| `../Box/Interface.lean` | the interface and the promise | to be read |
| `../Box/Program.lean` | the decision, compiled by nano | yes (`Box/Nano.lean`); nano's code for it: assumed |
| `../box.S` | into the box and back | yes (`Restricted/`) |
| `kernel.S` | start, the loop, copy, carrying out | NOT YET |
| `drivers.S` | serial line, virtio disk | trusted |
| `link.ld` | where things lie | read by hand |
