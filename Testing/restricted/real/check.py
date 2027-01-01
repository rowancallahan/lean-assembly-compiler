#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""check.py WORK CASE: every driver call dumped in WORK/CASE, line by line (real/Check.lean), with
the addresses of WORK/k.elf. Build first: lake -f lakefile-link.toml build check"""
import os, re, struct, subprocess, sys

H = os.path.dirname(os.path.abspath(__file__))
W, case = os.path.abspath(sys.argv[1]), sys.argv[2]
nm = subprocess.run(["riscv64-linux-gnu-nm", W + "/k.elf"], check=True, capture_output=True, text=True).stdout
syms = {n: int(a, 16) for a, _, n in (l.split() for l in nm.splitlines())}
places = [str(syms[s]) for s in ("blk_init", "blk_io", "putn", "desc", "after", "blockbuf")]
# are the addresses and the code in memory those of the Lean image? (run.py asks this of every system
# that has no planted mistake)
image = open(H + "/../Restricted/KernelImage.lean").read()
at = [int(re.search(rf"def at_{s} : BitVec 64 := (0x[0-9a-f]+)", image)[1], 16)
      for s in ("blkInit", "blkIo", "putn", "queue", "queueEnd", "blockbuf")]
same = [str(a) for a in at] == places
text = image[image.index("def kernelText"):image.index("def kernelData")]
words = [int(w, 16) for w in re.findall(r"0x([0-9a-f]{8})#32", text)]
ram = open(f"{W}/{case}/0/ram0", "rb").read(4 * len(words))
same = same and ram == struct.pack(f"<{len(words)}I", *words)
print("system:", "that of KernelImage.lean" if same else "DIFFERS from KernelImage.lean", flush=True)
sys.exit(subprocess.run([H + "/../.lake/build/bin/check", f"{W}/{case}"] + places).returncode)
