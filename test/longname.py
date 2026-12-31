#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""longname.py OUTDIR LEANDIR 1 1 NANO: after nano/next/build.sh. File names and directories for `*` of up to 40,000 bytes: they are not there, and the commands behind them still find the disk. (Once `call` copied such a name over the list of the volumes: no disk was found any more until the next start.)"""
import subprocess
import qemu as Q
O = Q.O; img = f"{O}/longname.img"; C, R = 90, 40; Q.disk(img, 70, {"a.txt": b"a\n" * 2011}, None)
for n in (100, 250, 4000, 8000, 8200, 12000, 20000, 40000):
    for c in ('wc < "$x"', 'ls $x', 'cat "$x" A.TXT', 'echo $x/*'):
        long = ["x=" + "a" * 50, f'x="{"$x" * 2}"'] if n == 100 else ["x=" + "a" * 50, f'x="{"$x" * 5}"', f'x="{"$x" * min(80, n // 250)}"'] + ['x="' + "$x" * (n // 20000) + '"'] * (n > 20000)
        r = subprocess.run([f"{O}/host", f"{O}/w", img, str(C), str(R)], input="".join(l + "\r" for l in long + [c, "clear=1", "cat A.TXT | wc -c", "ls 1:/"]).encode(), capture_output=True, timeout=100); assert r.returncode == 0, r.stderr[-300:]
        z = 2 * R * (C + 2); b = r.stdout[-z:]; k = 2 * (C + 2); s = [bytes(b[i:i + k:2]).replace(b"\0", b" ").decode("latin1").strip() for i in range(0, z, k)]
        assert "4022" in s and "4022 A.TXT" in s, (n, c, "\n".join(s))
    print(f"ok   a name of {n} bytes is not there, and the disk still is", flush=True)
