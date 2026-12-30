#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""memory.py OUTDIR LEANDIR COMMANDS [SEED] [NANO]: qemu.py's small machine again with 2 GiB, 2700 MiB and 6 GiB, on both of QEMU's boards. With more than 2 GiB the firmware has its own things (stack, GDT, IDT, handlers) in 0x80000000 .. 0xBFFFFFFF, where our tables show the window.
At the end it says where they lie, and whether interrupts were ever on under our tables, or the stack pointer outside of the window. UNPROVEN test glue."""
import os, re, subprocess, sys
import qemu
from vm import VM
real = subprocess.Popen; LOOK = {}
class Machine(VM):
    board = mem = None
    def __init__(self, out, extra=()):
        def popen(a, **k): return real([self.board if x == "q35" else x for x in a], **k)
        subprocess.Popen = popen
        try: super().__init__(out, extra, self.mem)
        finally: subprocess.Popen = real
    def pixels(self):      # with each picture a look at the registers, at whatever place the machine is
        t = self.do("human-monitor-command", **{"command-line": "info registers"}); g = lambda r: int(re.search(r"\b" + r + r"\s*=\s*(\w+)", t)[1], 16)
        if "RIP" not in t: return super().pixels()      # still in the first moments of the firmware
        w = 0x80000000 <= g("RIP") < 0x84000000; LOOK.setdefault("ours" if w else "firmware", []).append((g("RIP"), g("RSP"), g("GDT"), g("IDT"), g("CR3"), g("RFL") >> 9 & 1, g("CR4"))); return super().pixels()
if __name__ == "__main__":
    qemu.build(); bad = 0; qemu.VM = Machine
    for Machine.board in os.environ.get("BOARDS", "q35 pc").split():
        for Machine.mem in ("2G", "2700M", "6G"):
            LOOK.clear(); r = qemu.machine("small"); bad += r[0] == "B"; print(f"{Machine.board} {Machine.mem}: {r}", flush=True)
            for k, l in LOOK.items(): print(f"     {k}: {len(l)} looks;", "; ".join(f"{n} {' '.join(sorted({hex(x[i]) for x in l})[:4])}" for i, n in enumerate(("rip", "rsp", "gdt", "idt", "cr3", "if", "cr4")) if n != "rip"))
    sys.exit(bad)
