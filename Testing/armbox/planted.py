#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""planted.py : mistakes put into a copy of the adapter; test.py must fail with each, on an assertion
(the system was built and ran). TEST, not proof."""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
P = [  # (what, text in adapter.S, put in its place, a test that must catch it)
 ("one 2 MiB of ours open to EL0", "0x80200000 + NORMAL + XN0 + XN1", "0x80200000 + NORMAL + 0x40 + XN0 + XN1", "read_kernel_data"),
 ("our code executable by EL0", "0x80000000 + NORMAL + 0x80 + XN0 ", "0x80000000 + NORMAL + 0x80 ", "jump_kernel"),
 ("devices open to EL0", "0 + DEVICE + XN0 + XN1", "0 + DEVICE + 0x40 + XN0 + XN1", "write_uart"),
 ("one page too many in the window", ".fill 512 - WINSIZE / 4096, 8, 0", ".quad a + NORMAL + 2 + 0x40 + XN1\n    .fill 511 - WINSIZE / 4096, 8, 0", "read_past_window"),
 ("timer not armed", "msr cntv_ctl_el0, x2", "msr cntv_ctl_el0, xzr", "loop"),
 ("registers not cleared", "str xzr, [x1, x2]", "nop", "dirty_exit"),
 ("thread register not cleared", "msr tpidr_el0, xzr", "nop", "dirty_exit"),
 ("window not wiped", "stp xzr, xzr, [x1], #16", "add x1, x1, #16", "dirty_exit"),
 ("clock left readable", "msr cntkctl_el1, xzr", "mov x0, #3\n    msr cntkctl_el1, x0", "off_mrs_x2_cntvct_el0"),
 ("timers left writable", "msr cntkctl_el1, xzr", "mov x0, #0x300\n    msr cntkctl_el1, x0", "off_msr_cntv_ctl_el0_xzr"),
 ("vector registers left on", "msr cpacr_el1, xzr", "mov x0, #(3 << 20)\n    msr cpacr_el1, x0", "fp_vector_fill"),
 ("cache instructions left on", "#define SCTLR 0x30d0181d", "#define SCTLR 0x34d0181d", "off_dc_civac_x1"),
 ("interrupt mask left to EL0", "#define SCTLR 0x30d0181d", "#define SCTLR 0x30d01a1d", "off_msr_daifset_3"),
 ("debug channel left on", "#define MDSCR 0x1000", "#define MDSCR 0", "off_mrs_x2_mdccsr_el0"),
 ("counters left on", "msr pmuserenr_el0, xzr", "mov x0, #0xf\n    msr pmuserenr_el0, x0", "off_mrs_x2_pmccntr_el0"),
 ("table padded with nop words (the bug once made)", ".fill 512 - WINSIZE / 4096, 8, 0\n    .if . - table1 != 3 * 4096\n    .error \"a page table does not have 512 entries\"\n    .endif", ".balign 4096", "read_past_window"),
 ("the same, seen in the image", ".fill 512 - WINSIZE / 4096, 8, 0\n    .if . - table1 != 3 * 4096\n    .error \"a page table does not have 512 entries\"\n    .endif", ".balign 4096", "tables"),
 ("time limit not set", "msr cntv_tval_el0, x2", "nop", "timer_sweep"),
]
for what, old, new, name in P:
    with tempfile.TemporaryDirectory() as w:
        for f in ["adapter.S", "kernel.S", "drivers.S", "box.h", "link.ld"]:
            shutil.copy(f"{HERE}/{f}", w)
        s = open(f"{w}/adapter.S").read()
        assert s.count(old) == 1, f"nothing planted: {what}"
        open(f"{w}/adapter.S", "w").write(s.replace(old, new))
        r = subprocess.run([sys.executable, f"{HERE}/test.py", w, name], capture_output=True, text=True)
        last = r.stderr.strip().split("\n")[-1]
        assert r.returncode != 0, f"NOT CAUGHT: {what}"
        assert last.startswith("AssertionError: "), f"{what}: did not run: {r.stderr}"
        print(f"caught: {what}\n    {last[16:200]}")
print(f"PASS: {len(P)} planted mistakes caught")
