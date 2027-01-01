# box.S on QEMU

`box.S` (branch keep_round1_restricted, Testing/restricted) run on `qemu-system-riscv64 -M virt`:
`cp` it here, then `sh run.sh`; the last line must be PASS. Ten programs that try to get out or
to read what they must not (store, load, jump outside, CSRs, mret, the clock, the timer, an access
across the edge), the registers after an `ecall`, the timer, about 300 resumes at 2 mod 4, slice 0.
Not shown here: anything about real hardware; QEMU takes timer interrupts between blocks only.
Tried and caught: the box opened too wide; the box not closed on the way up.
