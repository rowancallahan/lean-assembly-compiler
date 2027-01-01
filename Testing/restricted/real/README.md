# The driver contracts on real runs (TEST, not proof of the drivers)

`InitDoes`, `IoGives`, `PutDoes` (`Restricted/Kernel.lean`) are assumed. Here the linked system runs
in QEMU, stops at entry and return of every driver call, and each line of each contract is computed
on the two dumps.

    lake -f lakefile-link.toml build Claim2 check
    python3 -I real/run.py OUT        # OUT must not exist; QEMU 8.2, riscv64-linux-gnu-gcc

## Result (QEMU 8.2.2, 2027-01-01)

**Every contract is false of every real call, in one clause: `csr`.** It says that all non-x
registers but pc, nextPC, minstret, minstret_increment are unchanged. `mcycle` and `mtime` move
during a driver call (every call of every run). `mip` did not change in these runs.

All other lines are true: ordinary runs, a disk that fails every read, one that fails every write,
the last block of the disk, a print of 512 bytes. Five planted drivers (a changed saved register, a
byte beside the buffer, a wrong block, a byte too few on the serial line, a wrong disk size) each
fail in the expected line.

So the contracts as written hold in the model (whose `try_step` never moves the clock) and not on the
machine. What the runs support is each contract with `mtime`, `mcycle`, `mip` left out of `csr`.
`Safety` is not proved from that weaker form.

`Claim2.lean` states that weaker form (`InitDoes2`, `IoGives2`, `PutDoes2`, copies made here; the
definitions in `Restricted/` are not changed) and proves from the same lines that it holds between
the two states as dumped, with no clock set back: `init_all`, `io_all`, `put_all`. So on the runs
above, where every line held (the moving clocks are counted apart), the weaker contracts hold of
every call.

## What is proved and what is only computed

`Claim.lean`: `init_is`, `io_is`, `put_is`: if the lines (`Lines.lean`) hold of two dumps, then the
contract holds between the two model states made from them, with the clock of the second set back
(`still`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Not proved: that the lines are true on the dumps (the compiled `check` computes that), and that the
dumps are the machine (`dump.py`, QEMU's debug stub).

Limits:
* The model states hold memory 0x80000000..0x82000000, x0..x31, pc and 14 other registers. Of the
  other registers that QEMU's stub shows, the lines ask that all but clocks and counters are
  unchanged. Sail registers that the stub does not show are not observed.
* `io_is` gives a good driver for the one call, not one driver for all calls of a run.
* QEMU is not the hardware.

# `Boot` on the real start

    lake -f lakefile-link.toml build Boot
    python3 -I real/boot.py OUT       # OUT must not exist

`Boot.lean`: every clause of `Boot` as a line over a dump at the first instruction (`bootLines`),
and `boot_is`: the lines give `Boot image kernelSetup` of the model state made from the dump.

## Result (QEMU 8.2.2, 2027-01-01): `Boot` is false of the real start

| line | QEMU default CPU | `-cpu rv64,h=false,svadu=false` |
|---|---|---|
| `misa = 0x800000000014112F` | false: `0x80000000001411AD` (H on, no B) | false: `0x800000000014112D` (no B) |
| `menvcfg` has no unnamed bit | true (only bit 61, ADUE) | true |

QEMU 8.2 has no B bit in `misa`, so no run of it meets `Boot`. The start code writes
`menvcfg = 0` (`kernel.S`), so `Boot` takes the firmware's value. The other 17 lines are true. With `misa` forced in the dump of the pinned CPU all lines
are true, so nothing else stands between that start and `Boot`.

`TwoStarts` asks that all registers be equal in the two starts: `mcycle`, `minstret`, `cycle`,
`time`, `instret` differ between two runs. Every other register that the stub shows, and the 32 MiB
of memory, were the same.

`Fits` is about the rights, not the machine; `boot_witness` proves it for `kernelSetup`, and the
line `input` checks that the system holds the input for those rights.

Not observed (given the demanded values in the model state): `hart_state`, `minstretcfg`, `mseccfg`,
`sig_meip`, `sig_seip`, `elp`, `htif_tohost_base`, `pma_regions`, `tlb`, `mtimecmp`, and `pmpcfg` of
entries 16..63.
