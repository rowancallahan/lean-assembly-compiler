<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A hypervisor for LeanBox: notes, nothing tried
Marks: [n] a source below; (m) from memory, mostly Intel's SDM volume 3, chapters "VMX" and "EPT", not checked.

## What VT-x with EPT gives
The guest has its own rings, page tables, FS base and `syscall`. EPT says which of our memory the guest's memory is (m).
* **(a) One Linux program, no kernel in the guest.** All four obstacles of `ADAPTER.md` go away. `syscall` does **not** exit by itself (m): either it is off in the guest and the #UD exits, or a few lines in the guest leave with an instruction that exits (TinyKVM does this with `out` [1]). `cpuid` always exits (m). The adapter gives the guest its page tables and loads the ELF.
* **(b) A whole small Linux,** whose disk is only the blocks it was given. Sway, Thunar, Ghostty run as on any Linux; Ghostty with OpenGL in software, slowly.

## What our kernel would need
**Shape (recommended): the kernel runs a guest inside the caller's own memory, and every exit returns to the calling process.** Then the guest's devices (virtio-blk over the allowed blocks, console, framebuffer, keyboard, timer, interrupt controller) are ordinary untrusted code, and disk rights stay as they are. This is how KVM is used (m).
* Kernel: look at CPU and firmware (MSR 0x3A), `VMXON`, fill a VMCS, build EPT over the caller's memory, enter, save and restore registers, put an interrupt into the guest, return the exit.
* Exits (m), for (a): exception, `cpuid`, EPT violation, external interrupt, triple fault, `vmcall`. For (b) also: I/O, MSR, control register, `hlt`, `xsetbv`, interrupt window, preemption timer. Any other: stop the guest.
* (b) also needs what LeanBox does not have: hundreds of MB (64 MiB today), no 10 s limit, a way to show pixels.

**How large others are** (lines of source and headers, with comments, counted by me [2]). Most sit on Linux's KVM, so their number is only the half outside the kernel.

| | lines | note | licence |
|---|---|---|---|
| seL4, VT-x part (`vcpu.c`, `ept.c`, `vcpu.h`) | 3,100 | kernel; the closest to our shape | GPL-2.0-only: may be ported |
| Linux KVM, x86 / its `vmx/` | 104,000 / 28,000 | kernel | GPL-2.0-only |
| bhyve: kernel `vmm` / its `intel/` / user part | 32,000 / 7,900 / 68,000 | | BSD-2-Clause (`vmx.c`) |
| kvmtool (all processors) | 50,000 | user part; boots Linux | GPL-2.0 |
| TinyKVM `lib/` | 23,000 | runs one program, no guest kernel: (a) | GPL-3.0: may **not** come in |
| Firecracker `src/` | 144,000 | user part | Apache-2.0: may not |
| Hyperlight `src/` | 114,000 | small guests without an OS | Apache-2.0: may not |

My guess for our kernel part: 1,000–2,000 lines.

**The T480.** Intel's page for the i5-8250U, a Kaby Lake R, lists VT-x with EPT and VT-d [3]; which processor yours has I do not know. The BIOS has a switch "Intel Virtualization Technology" (the T470 manual [4]); its default on the T480 is not known. The kernel must read MSR 0x3A and stop if the firmware left VMX off (m).

## Trust and proof
* **The theorem keeps its form.** A guest run is more "any code": assumed, as `Keeps` in `code/Any.lean`, that it changes only bytes that EPT lets it write, and learns only from what EPT lets it read and from outside. `boxtables` gets a sister that makes EPT tables, with its theorem. With devices in the process, `spec/Sandbox.lean` stays.
* **New and unproved:** the VMCS (each control bit), entry and exit code, many more than `ring.S`.
* **Models.** sail-x86 has no VMX (only the bit CR4.VMXE) [5]; Kraken has none [6]. `rattle`'s model has VMX, SVM and EPT, **but says itself that it does not support proofs that a host confines an untrusted guest**, since a guest can always leave the model; no IOMMU and no device memory [7] (Apache-2.0).
* **New leaks** (m): L1TF from a guest (empty the first cache before entry; think about hyperthreads), MDS (`verw`, as today), branch predictor. 
* **DMA and interrupts stay with us:** the guest gets no device, so needs no IOMMU; the firmware's drivers and interrupts remain ours.
* RISC-V: the H extension translates twice and traps the guest to the kernel (m). ARM: EL2 with a second translation table (m).

## Which first
I agree with your guess. **K1–K3 first** for simple static tools: native speed, three small changes, one of them to a proved table. The hypervisor is the only one of the two ways to (b), and much more to trust. (a) alone is not worth building: if VMX is there, do it as the first step of (b). K1–K3 would then stay as the cheaper, smaller way for tools.

## Testing here
No `vmx` flag and no `/dev/kvm` in this container. QEMU 8.2.2 without KVM refuses VMX and accepts SVM with nested paging [8]. So a first trial here would be AMD's SVM, which the T480 does not have; VMX needs a machine with KVM and nesting, or real hardware.

## Sources
1. `varnish/tinykvm` 510b2c5, `lib/tinykvm/amd64/builtin/interrupts.asm` line 79; `vcpu.cpp` 249 (LSTAR).
2. `find DIR -name '*.[chS]' -o -name '*.rs' -o -name '*.cpp' -o -name '*.hpp' | xargs cat | wc -l`, without `test*`; seL4 8ba0f98, linux 4282ca8, freebsd-src 35eae7c, kvmtool eb915c7, tinykvm 510b2c5, firecracker 4c43556, hyperlight 9c7ab79. Licences: the `LICENSE`/`COPYING` files and SPDX lines there.
3. <https://www.intel.com/content/www/us/en/products/sku/124967/specifications.html> (seen through a web search only).
4. <https://www.manualslib.com/manual/2715242/Thinkpad-T470.html?page=96> (the same).
5. `grep -rniw "vmx\|vmlaunch\|vmcs\|vmxe\|ept" --include=*.sail` in `rems-project/sail-x86-from-acl2` 0c6c023.
6. The same search in `AeneasVerif/kraken` 0ed346c (`--include=*.lean`): nothing.
7. `anthropics/rattle`, `x86-model/x86/docs/GUESTS.md` lines 5 and 7.
8. `echo quit | qemu-system-x86_64 -accel tcg -cpu max,+vmx -display none -monitor stdio -S` warns "TCG doesn't support requested feature ... vmx"; with `max,+svm,+npt` no warning. Accepting is not the same as working: not tried.
