# Nano/Base/Compiler — machine interface and model-free middle-layer lemmas

What remains of compiler #1's middle layer (the rest is at git tag `compiler1-final`): the parts `Nano/Run` and
`Arm/apc/Blocks` build on. No Sail model imported; namespaces `Proven.Mach`, `Proven`.

| file | contents |
|---|---|
| `Iface.lean` | the machine interface a target provides (`Core` laws) |
| `Logic.lean` | reasoning rules over the interface (`runsTo` sequencing, loops) from the `Core` laws |
| `Mem.lean` | memory regions, reading `n` bytes, single-byte writes, separation facts |
| `Exp.lean`, `Arr.lean` | expression and byte-array lemmas over the interface |
| `Frame.lean` | stack frames with 8-byte slots (`MachineF`) |
| `MOp.lean` | multiply / divide operations |
| `AllocSpec.lean` | theorems about the allocator specification `Spec/Alloc.lean` |
