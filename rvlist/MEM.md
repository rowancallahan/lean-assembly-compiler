<!-- SPDX-License-Identifier: Apache-2.0 -->
# (a) part 2: misaligned loads/stores, and lr/sc/amo on a forbidden address

Same `down()`-per-probe technique as `CSR.md`, `gen_mem.py`/`probe_kernel32.S` (32-byte slots,
since these probes need more than 16 bytes: `li t1, addr` needs four instructions here, not one
- see the fix below). `results/mem.json`, probe bytes named in `mem_names.txt`.

**A bug in this harness, not in the box, caught and fixed before trusting any result:** the first
pass's `li_t1(addr)` built `lui t1,hi; addi t1,t1,lo` by hand. `lui` sign-extends its 32-bit
result to 64 bits from bit 31 - and every address here (`>= 0x80000000`) has bit 31 set, so the
raw `lui`+`addi` pair left `t1 = 0xffffffff_80402000` instead of `0x00000000_80402000`: a real but
wrong 64-bit address, landing outside the PMP's granted range by construction, regardless of what
the probe actually was. Every case, including the "control" one that should just succeed, came
back as an access fault. Fixed by adding `slli t1,t1,32; srli t1,t1,32` after the `addi`, to clear
the sign-extended top half. Said here because it is exactly the kind of bug - right shape, wrong
conclusion - that a test like this exists to avoid causing, not catch.

## Results

- **Control** (`control_lw_ok`, `control_amow_ok`: aligned, inside the window): `ecall` reached
  (`mcause=8`) - the harness itself is sound.
- **Forbidden address** (aligned, outside `[WINDOW, WINDOW+WINSIZE)`, above and below):
  `lw`/`sw`/`lr.w`/`amoswap.w` all give `mcause=5` (load) or `7` (store/AMO) - access fault, via
  the PMP, exactly as `box.S`'s own proof claims for any address outside the window. No surprises.
- **Misaligned, ordinary load/store** (`lw`/`ld`/`sw`/`sd` at +1..+7 inside the window): **every
  one reaches `ecall` (`mcause=8`) - no misalignment fault at all.** This is not a bug: RV64I does
  not require natural alignment for plain loads and stores (unlike AMO/LR/SC below), and QEMU's
  TCG backend executes a misaligned `lw`/`sd`/etc directly rather than trapping, which real RISC-V
  silicon is also free to do. Worth keeping in mind for the box's own threat model: a program that
  can misalign addresses gets no extra power from that alone - it never leaves the PMP's reach.
- **Misaligned `lr.w`/`amoswap.w`** (which do require alignment): `mcause=4` (load address
  misaligned) for both - a real fault, as the manual requires for AMO/LR/SC. Note it came back as
  `4` (load-misaligned) rather than `6` (store/AMO-misaligned) for `amoswap.w` too: plausible
  (an AMO does a load then a store; QEMU is free to pick one cause). Checked against Sail
  (`SAIL.md`): Sail gives `mcause=5` (access fault) for the same misaligned `lr.w`, not `4` - both
  legal (Sail's own config sets every region's AMO misalignment to `AccessFault` explicitly, where
  the manual permits either code), so this is the two simulators making opposite legal choices,
  not a finding.
- **Misaligned `sc.w`, with no matching `lr.w` reservation** (`misalign_scw+2`): **`mcause=8` -
  no fault.** QEMU checks the (absent) reservation before it checks alignment, and fails the `sc`
  there, without ever raising either exception code the manual allows for misaligned AMO/LR/SC.
  Confirmed against the Sail reference simulator (`SAIL.md`): Sail gives `mcause=7` (access fault,
  one of the two legal codes) for the identical probe. Nothing is stored either way, so this is
  **QEMU is laxer, no more** - not a hole in the box.

## This also answers part (b)'s own question

"a trap ends a program in this version, so either one per run, or a patched kernel...: say
which" - **neither is needed.** `down()`/`up()`, completely unmodified, already return to Machine
mode on *any* trap from the program, by design (`box.S`'s own comment: "every trap comes to up").
One QEMU boot already runs thousands of probes, each its own `down()` call, each ending in its own
trap (or its own `ecall`, which is also just a trap) - exactly the mechanism this file and
`CSR.md` both already use. The 200,000-random-word pass (part (b)) should use the same loop, no
patch to `kernel.S`/`box.S` at all - only a bigger generator and, since 200,000 slots do not fit
in one 64 KiB window, either several boots or (for this ad hoc test only, not the proven system)
a wider window than the proof's own 64 KiB bound.
