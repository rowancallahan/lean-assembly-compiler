<!-- SPDX-License-Identifier: Apache-2.0 -->
# (a) part 1: every CSR number, read and write, from the box

`down.S` (copied here, Apache-2.0 is one of box.S's own two licenses) enters the program exactly
as `box.S`'s `down` does, with `mcounteren=0` and no F/D/V extension turned on; `probe_kernel.S`
puts one short program per 16-byte slot of the 64 KiB window (`gen_csr.py`/`gen_csr_rw.py`) and
calls `down` once per slot, reading back `mcause`/`mtval` after each - so one boot covers all 4096
CSR numbers.

- **Read** (`csrrs t0, N, x0`, `gen_csr.py`, `results/csr_read.json`): **all 4096 gave `mcause=2`
  (illegal instruction)** - no exception, no variation. Expected: a CSR that exists but needs a
  higher privilege, and one that does not exist at all, are indistinguishable from User mode -
  both are "illegal instruction". The few CSRs a User program would otherwise be allowed to read
  (`cycle`/`time`/`instret`, 0xC00-0xC02) are also blocked here, because `down` sets
  `mcounteren=0` on purpose ("no clocks for the program") - confirmed directly: 0xC00/0xC01/0xC02
  are in the same all-`2` result as everything else.
- **Write** (`csrrw t0, N, t1` with `t1=0`, `gen_csr_rw.py`, `results/csr_write.json`): **also all
  4096 gave `mcause=2`**, `mtval` holding the faulting instruction's own 32 bits each time (not a
  fixed value - it differs per CSR number, as the encoding does; not itself a finding).

No CSR number, read or write, gets anywhere past "illegal instruction" from inside the box. Not
yet covered here: the immediate forms (`csrrwi`/`csrrsi`/`csrrci`, 5-bit zimm instead of a
register) - same encoding family, expected the same result, not run separately since nothing in
the encoding distinguishes privilege by the immediate-vs-register choice.
