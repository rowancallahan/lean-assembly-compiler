# Plan: the first small LeanBox on RISC-V (no code yet)

Target: `qemu-system-riscv64 -M virt -bios none`, one hart. One program, loaded with the system,
runs in User mode in a window. It may ask for disk blocks. A list of rights decides. Serial prints.

## 1. Three layers
* **Shared** (no processor in it): the interface, the requests, the decision, the theorem.
* **Adapter** (one per instruction set): enter and leave the box, copy, start-up. Proved.
* **Drivers** (one per machine): disk and serial. Trusted at first.

## 2. The interface in Lean
An abstract machine with: `window : List UInt8` (the program's bytes), `regs`, `disk : Nat → Block`
(512 bytes), `out : List UInt8` (serial), and the system's own memory, which the program never
sees. Each operation is a relation; its contract says what it changes, and that NOTHING else does.

| operation | contract | from | x86 | ARM |
|---|---|---|---|---|
| `enter` | runs the program from `regs`, `window` until a reason (call, timer, fault); changes only `window`, `regs`; what it does depends only on them and on the timing | `box_trip`, `box_stay` | `iretq`, ring 3, page tables, IDT (`level/`) | `eret` to EL0, stage 1 tables, VBAR |
| `leave` (end of `enter`) | gives reason, registers, resume address | `box_trip` | vector number, error code | `ESR_EL1`, `ELR_EL1` |
| `copyIn`, `copyOut` | 512 bytes between window and system buffer, inside the window | proved loop | same | same |
| `readBlock n`, `writeBlock n` | buffer := disk n, or disk n := buffer, or an error; no other block | ASSUMED | virtio-pci or AHCI (LeanBox now uses UEFI) | virtio-mmio |
| `print bytes` | appends to `out` | ASSUMED | 16550 by port | PL011 |

x86 and ARM protect whole 4 KiB pages; PMP protects 4-byte ranges. So the shared part says:
window start and length are multiples of 4096.

`box_trip` gives `enter`/`leave` but for one thing: it does not yet say that two runs which agree
on the window and registers give the same answer (needed for "learns nothing"). `box_stay` says it
for User steps; it has to be carried through the trip.

## 3. Requests
`ecall`, number in `a7`, arguments `a0..a2`, answer in `a0`, errors negative as on Linux.
The program goes on after the `ecall`.

| a7 | request | answer |
|---|---|---|
| 93 | exit(code) | none; the system stops |
| 64 | write(1, address, length ≤ 512) | length |
| 0x100 | block_read(block, address) | 0 |
| 0x101 | block_write(block, address) | 0 |

Errors: -13 EACCES (block not in the rights), -9 EBADF (write to another file than 1), -14 EFAULT (buffer not wholly in the window),
-22 EINVAL (bad argument, block beyond the disk), -5 EIO (device), -38 ENOSYS (unknown number).
A fault or the timer ends the program in this first version.

## 4. The shared part in nano
One pure function: input = rights (two lists of block ranges), window bounds, `a7,a0,a1,a2` as
bytes; output = one record: {print, read, write, stop, answer only}, answer, block, window offset,
length. Assembly carries the record out. It does no checking of its own.

Calling it in Machine mode: our code puts the input and output addresses and a work area in the
registers of nano's call, and jumps to it. Three things are NOT ready, found by reading nano:
1. nano's start condition `Cfg` wants `mstatus = 0xA00000000`, all PMP zero, ONE memory region from
   `0x80000000`. We can set the first two. A real machine also lists its devices as regions: a
   transfer lemma is needed, or a change in nano's `Spec/` (owner's decision).
2. `StartCorrect.returnAbsent`: no byte at the return address. We return into our code. Needs a
   lemma that the run is the same with that byte there.
3. `nano_theorem` gives the meaning as `Denotes` in a set-theoretic model, not as an equality with
   the Lean function. Proposed: a certificate `Sem program input = the Lean function` as nano has
   for itself (`Nano/SelfHost/Cert`). Not checked yet that its generator takes another program.

## 5. The one theorem
> Whatever the program is, and however often it is stopped and asks: a block that its rights do not
> let it write holds at the end what it held at the start; two disks that agree on the blocks that
> it may read give it the same answers and the same output; and it changes no memory but its window.

Shared proof: over any machine that meets the contracts. RISC-V: the adapter meets them.

**Assumed:** Lean and its three axioms; the Sail model is the processor; `QuietHooks`,
`QuietMemory`, `QuietDevices`, `LocalHooks`, `SilentCancel`; QEMU's start state is the one the start
code needs; the disk and serial drivers do their contracts (so: the device writes only the buffers
named to it. `virt` has NO IOMMU by default, a wrong descriptor reaches all memory); nano's link
until section 4 is closed. Not covered: time, whether the timer ever fires, a trap in our own code.

## 6. Disk and serial
virtio-blk over MMIO, modern (`-global virtio-mmio.force-legacy=false`), one queue, polling, one
request at a time, three descriptors. All device addresses are constants; data goes through one
system buffer, never directly into the window. No model of the device in the first version: the
contract above is the whole of it. Assembly, because nano has no volatile access: about 100
instructions. Serial: 16550 at `0x10000000`, about 10.

## 7. Size and time (my hours; guesses)
| part | by hand to check | hours |
|---|---|---|
| A. interface and shared theorem | the interface and theorem, about 80 lines of Lean | 2-3 |
| B. decision in nano, its Lean proofs | the request table, about 40 lines | 2-4 |
| C. start code, acting on the record, copy; adapter proof | start state; about 100 instructions, proved | 6-10 |
| D. drivers and QEMU tests with planted mistakes | about 110 instructions, TRUSTED | 3-5 |
| E. nano's code joined (the three points of 4) | nothing new if it goes through | 8-20, the risk |

**Smallest first version:** A, B, C, D, with "the compiled function does what the Lean function
does" as a named assumption, tested in QEMU. Then E removes it. "Fully checkable" is reached only
after E.

## 8. From LeanBox's x86 work, and the licence
Take: `spec/Sandbox.lean` (rights, `serve`, `Claim`) and `proofs/Confined.lean` (`never_written`,
`nothing_leaks`), under 200 lines, cut to one program. Later: `level/` as the x86 adapter.
Not: `sys.lean`, `base.lean`, `ring.S` (firmware, processes, files).

LeanBox is GPL-2.0-only; this work imports Apache-2.0 proofs. As far as I know the two cannot be
combined in one distributed work. **Proposed:** the box stays Apache-2.0, and the owner, who per
`CREDITS.md` holds both, releases those two files under Apache-2.0 too. If not, I write them anew.
This is not legal advice.

## To decide
1. Request numbers as above? 2. Licence as proposed? 3. Is the first version with the nano link
assumed acceptable? 4. If section 4.1 needs it, may `Spec/` change, or only lemmas beside it?
