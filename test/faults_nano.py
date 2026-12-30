#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults_nano.py CHECKED OUT NANO: mistakes planted in files/nano/write.lean, one at a time; crash.py must notice (with a number: with this kind of damage, `harm` there) that its orders are not those of files/Change.lean any more. After files_host.sh and files/nano/build.sh. UNPROVEN test glue."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C, O = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]) + "/f"; V = os.path.abspath(sys.argv[3]) + "/Testing/nano/v2self"; text = open(H + "/../files/nano/write.lean").read()
faults = {
  "a cluster of a file twice": ("&& bget b (64 + c) == 0 then file", "then file", 15),
  "a directory twice": ("bget b (64 + c) == 0 then (if", "true then (if", 15),
  "the end of a chain not looked at": ("(if c < 0x0FFFFFF8 then bad b else b)", "b", 2),
  "a directory goes on behind its end": ("then bset b 13 1 else ents", "then b else ents", 4),
  "the next directory begins as ended": ("if 0x7FFFFFFF < v then bset b 13 0 else b", "b"),
  "directories with a small number forgotten": ("(if c < bget b 43 then bset (bset b (64 + c) 2) 43 c else bset b (64 + c) 2)", "(bset b (64 + c) 2)"),
  "`..` is looked at": ("else if dot x p == 1 then b else", "else"),
  "a name twice": ("if 1 < k then stop 2 else", "if 9 < k then stop 2 else", 3),
  "a small letter": ("(a < 97 || 122 < a)", "true"),
  "a long name that waits": ("bget c 24 == 0 && h == 0", "bget c 24 == 0", 16),
  "the end mark in the next sector": ("&& g x 36 != 0 then 1", "&& g x 36 == 0 then 1", 4),
  "the end mark in this sector": ("then 32 * g x 35 else 999", "then 999 else 999", 4),
  "one cluster less for a longer directory": ("+ g x 17) (zeros", "+ 0) (zeros"),
  "high bits lost": ("then h + (m >>> 3)", "then (m >>> 3)", 6),
  "a third table": ("2 < k || l4", "3 < k || l4", 7),
  "a table of length 0": ("|| e == 0 then", "then", 10),
  "the old size": ("(bget e 46) (g x 2) (if", "(bget e 46) (g x 22) (if"),
  "the old chain stays": ("t == 4 && w == 2", "t == 4 && w == 3"),
}
def one(a):
    i, (n, (x, y, *harm)) = a; p = f"{O}/fault{i}"; assert text.count(x) == 1, (n, text.count(x)); open(p + ".lean", "w").write(text.replace(x, y))
    for q in [O + "/nanorun", V + "/B2.bin", p + ".lean", p + ".rv", "1024"], [O + "/nanorun", O + "/jx86.bin", p + ".rv", p + ".x86", "1024"]: subprocess.run(q, capture_output=True); assert os.path.getsize(q[3]), ("nano refuses", n)
    r = subprocess.run([H + "/crash.py", C + "/files_run", "1500", "1"], capture_output=True, text=True, env=os.environ | {"JOBS": "1", "ONLY": "1", "NANO": f"{O}/host {p}.x86"} | ({"HARM": str(harm[0])} if harm else {})); w = [l for l in r.stdout.splitlines() if l.startswith("FAIL")] or r.stderr.splitlines()[-1:]; return n, r.returncode, w[0][:110] if w else ""
rs = []
with ThreadPoolExecutor(4) as x:
    for n, c, w in x.map(one, enumerate(faults.items())): rs.append(c); print("noticed " if c else "MISSED  ", n, "|", w, flush=True)
assert all(rs); print(len(rs), "planted mistakes noticed")
