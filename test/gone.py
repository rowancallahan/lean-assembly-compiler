#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""gone.py OUTDIR LEANDIR 1 1 NANO: after nano/next/build.sh. A disk is taken out in the middle of a command: at the first question about it, at the second one, .. at each up to the last (GONE of firm.c), or another one stands there. The screen shows all of the output, as if nothing had happened, or none of it and one sentence. UNPROVEN test glue."""
import os, subprocess
from concurrent.futures import ThreadPoolExecutor
import qemu as Q
O = Q.O; img = f"{O}/gone.img"; COLS, ROWS = 90, 40; SAYS = "this disk was taken out or changed; restart to read it"
Q.disk(img, 70, {"a.txt": b"first of a\n" + b"a" * 4000 + b"\nlast of a\n", "b.txt": b"one of b\ntwo of b\n", "sub/c.txt": b"one of c\n"}, None)
def last(c, gone=None):      # the last picture, as text; `gone`: when the disk goes
    r = subprocess.run([f"{O}/host", f"{O}/w", img, str(COLS), str(ROWS)], input=c.encode() + b"\r", capture_output=True, env={**os.environ, **({} if gone is None else {"GONE": str(gone)})}, timeout=60); assert r.returncode == 0, (c, gone, r.stderr[-300:])
    z = 2 * ROWS * (COLS + 2); b = r.stdout[-z:]; n = 2 * (COLS + 2); return "\n".join("".join(chr(x) if x else " " for x in b[i:i + n:2]).strip() for i in range(0, z, n)).strip()
def one(c):
    whole = last(c); typed = c; k = 1; assert SAYS not in whole      # question 0 is the one of the start
    while (s := last(c, k)) != whole:      # as many questions as the command has
        l = s.split("\n"); assert l[0] == typed and l[1].startswith(typed) and "status 2" in l[1] and len(l) == 4 and l[2].endswith(SAYS) and l[3] == "_", f"BAD  {c}, taken out at question {k}:\n{s}"; k += 1; assert k < 3000
    assert k > 1 and SAYS in last(c, -2), (c, k); return f"ok   {c}: {k - 1} times taken out, never a part of the output"
if __name__ == "__main__":
    with ThreadPoolExecutor(os.cpu_count()) as p:
        for r in p.map(one, ["cat A.TXT", "cat A.TXT B.TXT", "grep of A.TXT B.TXT SUB/C.TXT", "wc A.TXT B.TXT", "head -n 1 A.TXT B.TXT", "ls", "ls / SUB", "find", "du", "sort -u < A.TXT", "cat A.TXT | wc -l", "cmp A.TXT B.TXT", "diff A.TXT B.TXT", "cat NIX A.TXT", "find | wc -l"]): print(r, flush=True)
