#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""check_tables.py SYSTEM.elf : reads the page tables out of the BUILT image and compares all of their
3 * 512 entries with the list of what is meant to be mapped. Every other entry must be zero."""
import subprocess, sys, tempfile

def check(elf):
    syms = {l.split()[2]: int(l.split()[0], 16) for l in
            subprocess.run(["aarch64-linux-gnu-nm", elf], capture_output=True, text=True, check=True).stdout.splitlines()}
    with tempfile.TemporaryDirectory() as w:
        subprocess.run(["aarch64-linux-gnu-objcopy", "-O", "binary", "-j", ".text", elf, f"{w}/t"], check=True)
        text = open(f"{w}/t", "rb").read()
    t1 = syms["table1"]
    t2, t3 = t1 + 4096, t1 + 8192
    assert t1 % 4096 == 0
    XN1, XN0 = 1 << 53, 1 << 54
    meant = {
        # table, index: entry
        (t1, 0): 0x0 | 0x401 | XN0 | XN1,                     # devices, EL1 only
        (t1, 2): t2 | 3,
        (t2, 0): 0x80000000 | 0x785 | XN0,                    # our code: EL1 read and execute
        (t2, 1): 0x80200000 | 0x705 | XN0 | XN1,              # our data: EL1 read and write
        (t2, 2): t3 | 3,
        **{(t2, 8 + i): (0x81000000 + i * 0x200000) | 0x705 | XN0 | XN1 for i in range(8)},      # nano's work
        **{(t3, i): (0x80400000 + i * 4096) | 0x747 | XN1 for i in range(16)},                   # the window: EL0
    }
    for t in (t1, t2, t3):
        for i in range(512):
            at = t - 0x80000000 + 8 * i
            got = int.from_bytes(text[at:at + 8], "little")
            want = meant.get((t, i), 0)
            assert got == want, f"table{(t - t1) // 4096 + 1}[{i}] = {got:#018x}, meant {want:#018x}"

if __name__ == "__main__":
    check(sys.argv[1])
    print("PASS: page tables of the image as meant")
