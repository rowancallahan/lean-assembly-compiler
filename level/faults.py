#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults.py OUTDIR: after run.py OUTDIR: mistakes planted in Level.lean; the comparison with what QEMU has done must notice each. TEST."""
import os, shutil, subprocess, sys
O = os.path.abspath(sys.argv[1]); W = O + "/faults"; os.makedirs(W, exist_ok=True); good = open(os.path.dirname(os.path.abspath(__file__)) + "/Level.lean").read()
plants = [("iretq: the ring of the code segment is not looked at", "else if (if conforming c then new < ringOf c else ringOf c ≠ new) then .fault 13 (about f.cs)\n", "else if false then .fault 13 (about f.cs)\n"),
    ("iretq: nor that of the stack segment", "∨ ringOf d ≠ new then", "then"), ("iretq: a stack that cannot be written", "f.ss % 4 ≠ new ∨ !isData d", "f.ss % 4 ≠ new"), ("iretq: no stack segment for ring 3", "if new = 3 then .fault 13 0", "if new = 4 then .fault 13 0"),
    ("iretq: NT does not count", "bit 14 s.at'.flags", "false"), ("iretq: the end of the table, by one", "!bit 2 sel ∧ sel / 8 * 8 + 7 ≤ s.rights.gdtLast", "!bit 2 sel ∧ sel / 8 * 8 + 7 ≤ s.rights.gdtLast + 8"), ("iretq: IOPL is not loaded", "0x3D7FD5", "0x3D4FD5"),
    ("trap: `int n` through any gate", "why = .asked ∧ g.ring < s.ring", "false"), ("trap: interrupts stay on", "0x3CBCFF", "0x3CBEFF"), ("trap: NT stays", "0x3CBCFF", "0x3CFCFF"), ("trap: the stack is not rounded", "/ 16 * 16", "/ 8 * 8"),
    ("trap: the stack of ring 1", "then 4 else 28", "then 12 else 28"), ("trap: its own stack is not taken", "g.ist = 0 then", "g.ist < 8 then"), ("trap: the end of the table of gates", "s.rights.idtLast < 16 * n + 15", "s.rights.idtLast + 16 < 16 * n + 15"),
    ("trap: rip and cs change places", "s.at'.cs, rip]", "rip, s.at'.cs]"), ("trap: the stack segment stays", "if s.ring = 0 then s.at'.ss else 0", "s.at'.ss"), ("trap: a gate that is not there", "!g.present then .fault 11", "!g.present then .fault 13"), ("trap: the code does not name a gate", "why = .asked ∧ g.ring < s.ring then .fault 13 (8 * n + 2)", "why = .asked ∧ g.ring < s.ring then .fault 13 (8 * n)"), ("trap: EXT is never set", "if why = .asked then 0 else 1", "0"), ("trap: EXT is set for `int n`, too", "if why = .asked then 0 else 1", "1"),
    ("mov to a segment: any ring", "(ringOf d < s.ring ∨ ringOf d < sel % 4)", "(ringOf d < sel % 4)"), ("mov to a segment: code that cannot be read", "(isCode d ∧ !bit 41 d) then", "false then"), ("mov to a segment: one that is not there", "else if !present d then .fault 11 (about sel)\n  else if !marked d then .unsaid\n  else .goes { s with segs", "else if !present d then .fault 13 (about sel)\n  else if !marked d then .unsaid\n  else .goes { s with segs"),
    ("pages: ring 0 cannot see its own", "if !bit 0 e then none", "if !bit 0 e ∨ !bit 2 e then none")]
missed = 0; [shutil.copy(O + f, W) for f in ("/compare.lean", "/user.bin")]
for name, a, b in plants:
    assert good.count(a) == 1, (name, good.count(a)); open(W + "/Level.lean", "w").write(good.replace(a, b)); env = {**os.environ, "LEAN_PATH": W}
    for c in (["lean", "-o", "Level.olean", "-c", "Level.c", "Level.lean"], ["lean", "-c", "compare.c", "compare.lean"], ["leanc", "-O2", "-o", "compare", "Level.c", "compare.c"]): subprocess.run(c, check=True, cwd=W, env=env, stdout=subprocess.DEVNULL)
    r = subprocess.run(["./compare", "../memory", "../cases.bin", "../results"], cwd=W, capture_output=True, text=True); last = r.stdout.strip().split("\n")[-1]; assert " cases: " in last, r.stderr
    ok = r.returncode == 1; missed += not ok; print("ok  " if ok else "MISSED", name, "|", last.split(";")[0], flush=True)
print(f"{len(plants) - missed} of {len(plants)} noticed"); sys.exit(missed > 0)
