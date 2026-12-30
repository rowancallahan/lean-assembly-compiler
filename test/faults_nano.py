#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults_nano.py CHECKED OUT NANO [WORD ..]: mistakes (only those with one of the words in their name) planted in files/nano/change.lean, one at a time; crash.py must notice (with a number: with this kind of damage, `harm` there; with a third text: only with these operations) that its orders are not those of files/Change.lean any more. After files_host.sh and files/nano/build.sh. UNPROVEN test glue."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C, O = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]) + "/f"; V = os.path.abspath(sys.argv[3]) + "/Testing/nano/v2self"; text = open(H + "/../files/nano/change.lean").read()
faults = {
  "nothing": ("-- stdin: yes", "-- stdin: yes"),
  "a cluster of a file twice": ("&& bget b (64 + c) == 0 then file", "then file", 15),
  "a directory twice": ("bget b (64 + c) == 0 then (if", "true then (if", 15),
  "the end of a chain not looked at": ("(if c < 0x0FFFFFF8 then bad b else b)", "b", 2),
  "a directory goes on behind its end": ("then bset b 13 1 else ents", "then b else ents", 4),
  "the next directory begins as ended": ("if 0x7FFFFFFF < v then bset b 13 0 else b", "b"),
  "directories with a small number forgotten": ("(if c < bget b 43 then bset (bset b (64 + c) 2) 43 c else bset b (64 + c) 2)", "(bset b (64 + c) 2)"),
  "`..` is looked at": ("else if dot x p == 1 then b else", "else"),
  "a name twice": ("if 1 < k then stop 2 else", "if 9 < k then stop 2 else", 3),
  "a small letter": (" || (97 ≤ a && a ≤ 122)", ""),
  "a `/` in a name": (" || a == 47", ""),
  "a `|` in a name": (" || a == 124", ""),
  "a long name that waits": ("bget c 24 == 0 && h == 0", "bget c 24 == 0", 16),
  "the end mark in the next sector": ("&& g x 36 != 0 then 1", "&& g x 36 == 0 then 1", 4),
  "the end mark in this sector": ("then 32 * g x 35 else 999", "then 999 else 999", 4),
  "one cluster less for a longer directory": ("+ g x 17) (zeros", "+ 0) (zeros"),
  "high bits lost": ("then h + (m >>> 3)", "then (m >>> 3)", 6),
  "a third table": ("2 < k || l4", "3 < k || l4", 7),
  "a table of length 0": ("|| e == 0 then", "then", 10),
  "the old size": ("(bget e 46) (g x 2 + (if", "(bget e 46) (g x 22 + (if"),
  "the old chain stays": ("t == 4 && w == 2", "t == 4 && w == 3"),
  "a long name in two sectors before": ("if 16 < j then j - 16 else 0", "j - j", "delete rename"),
  "a long name that begins in the middle of the sector before": ("(if j < 16 then 16 - j else 0)", "0", "delete rename"),
  "more than 20 pieces": ("let h := if 20 < g x 49 then 20 else g x 49", "let h := g x 49", "delete"),
  "a long name with a gap": ("bget y 48 + 1 else 0", "bget y 48 + 1 else bget y 48", "delete"),
  "rmdir: not empty": ("else bset b 56 1)", "else b)", "rmdir"),
  "rmdir: behind the end": ("(if rd x p == 0 then bset b 13 1 else if rd x p == 0xE5 ||", "(if rd x p == 0 || rd x p == 0xE5 ||", "rmdir", 4),
  "rename: the name is there": ("bget b 55 == 1 ||", "false ||", "rename"),
  "rename: the name is there twice": ("if 1 < bget b 55 then stop 2", "if 9 < bget b 55 then stop 2", "rename", 3),
  "append: the next old cluster": ("then nx x f h else h", "then h + 1 else h", "append"),
  "read: a sector too few": ("0 ((g x 22 + 511) / 512) (w4 [] 0)", "0 (g x 22 / 512) (w4 [] 0)", "write"),
  "read: always the same cluster": ("gets n x f (nx x f c) 0 (k - 1) p", "gets n x f c 0 (k - 1) p", "write"),
  "read: whole sectors": ("8 (g x 22) 0", "8 ((g x 22 + 511) / 512 * 512) 0", "write"),
  "append of nothing makes no file": ("else if w == 1 && bget b 2 == 0 then", "else if w == 9 then", "append"),
  "append makes a file for each content": ("else if w == 1 && bget b 2 == 0 then", "else if w == 1 then", "append"),
  "append of nothing goes on as append": ("(bset (bset b 47 0) 54 0)", "(bset b 54 0)", "append"),
  "append: the last old sector": ("(if c < 512 then c else 512)", "512", "append"),
  "append: the last cluster of the old file": ("if nx x f c < 0x0FFFFFF8 then end' n x f (nx x f c) else c", "c", "append"),
  "mkdir: the directory above": ("(if c == g x 10 then 0 else c)", "c", "mkdir"),
  "mkdir: its date": ("j == 16 || j == 18 || j == 24", "j == 16 || j == 18", "mkdir"),
}
def one(a):
    i, (n, (x, y, *more)) = a; harm = [k for k in more if isinstance(k, int)]; ops = [k for k in more if isinstance(k, str)]; p = f"{O}/fault{i}"; assert text.count(x) == 1, (n, text.count(x)); open(p + ".change", "w").write(text.replace(x, y)); open(p + ".lean", "wb").write(subprocess.run([H + "/../files/nano/text.sh", p + ".change"], capture_output=True, check=True).stdout)
    for q in [O + "/nanorun", V + "/B2.bin", p + ".lean", p + ".rv", "1024"], [O + "/nanorun", O + "/jx86.bin", p + ".rv", p + ".x86", "1024"]: subprocess.run(q, capture_output=True); assert os.path.getsize(q[3]), ("nano refuses", n)
    proc = {}
    if n.startswith("read"): subprocess.run([H + "/../files/process/build.sh", O[:-2], H + "/../files/process/run.S", f"r{i}"], check=True, capture_output=True, env=os.environ | {"CHANGE": p + ".x86"}); proc = {"PROC": f"{O[:-2]}/p/host {O[:-2]}/r{i}"}      # only `cp` reads; OUT/p/host as for faults_process.py
    r = subprocess.run([H + "/crash.py", C + "/files_run", "1500", "1"], capture_output=True, text=True, env=os.environ | {"JOBS": "1", "ONLY": "1", "NANO": f"{O}/host {p}.x86"} | proc | ({"HARM": str(harm[0])} if harm else {}) | ({"OPS": ops[0]} if ops else {})); w = [l for l in r.stdout.splitlines() if l.startswith("FAIL")] or r.stderr.splitlines()[-1:]; return n, r.returncode, w[0][:110] if w else ""
faults = {n: f for n, f in faults.items() if not sys.argv[4:] or n == "nothing" or any(w in n for w in sys.argv[4:])}
rs = []; assert all(text.count(f[0]) == 1 for f in faults.values()), [(n, text.count(f[0])) for n, f in faults.items() if text.count(f[0]) != 1]
with ThreadPoolExecutor(4) as x:
    for n, c, w in x.map(one, enumerate(faults.items())): rs.append(bool(c) != (n == "nothing")); print("noticed " if c else "passes  " if n == "nothing" else "MISSED  ", n, "|", w, flush=True)
assert all(rs); print(len(rs) - 1, "planted mistakes noticed")
