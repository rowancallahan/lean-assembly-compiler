#!/usr/bin/env python3
"""plant.py OUT [NAME ..]: a compiler with one mistake in the room check; test.py must find it.  B2 and SRC as there.  UNPROVEN test glue."""
import os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../v2self"; O = os.path.abspath(sys.argv[1]); os.makedirs(O, exist_ok=True); B2 = os.environ.get("B2", V + "/B2.bin"); SRC = open(os.environ.get("SRC", V + "/self_S_input.txt")).read()
P = {"start": ("(g10 5 30 2000)", "(g10 5 30 0)"),   # no gap asked for at the start of a def
 "list": (["(g10 6 6 2016)", "(g10 30 6 (g_0 - 2000))"], ["(g10 6 6 16)", "(g10 30 6 0)"]),   # nor where a list takes memory: the first version of the plan
 "less": (["(g10 6 6 2016)", "(g10 30 6 (g_0 - 2000))"], ["(g10 6 6 2008)", "(g10 30 6 (g_0 - 1992))"]), "lessdef": ("(g10 5 30 2000)", "(g10 5 30 1992)"),
 "limit": ("if 250 < m then", "if 251 < m then"), "second": ("(if r == 3 then g_1 else g_0)", "(if r == 3 then g_0 else g_0)"), "row": ("(g85 m (b + d))", "(g85 m d)"),
 "result": ("g49 s1 w (g85 m w)", "g49 s1 w m"), "leaf": ("(d, g49 (bset s 0 (i + 3)) p p)", "(d, g49 (bset s 0 (i + 3)) p 1)")
 # not here: the question before the push in the routine that takes a block (takeT).  A def of the compiler never gets "no" there, the 2,000 bytes asked for at its start are enough; only a
 # routine written by hand, which has no such start, needs it (`takeF`, ByHandRules).  With the question switched off test.py finds nothing.
}
subprocess.run(["cc", "-O2", V + "/run/nanorun.c", "-o", O + "/nanorun"], check=True); bad = 0; names = sys.argv[2:] or list(P)
for n in names:
    a, b = P[n]; t = SRC
    for x, y in zip(a, b) if isinstance(a, list) else [(a, b)]: assert t.count(x) == 1, (n, x, t.count(x)); t = t.replace(x, y)
    open(f"{O}/{n}.txt", "w").write(t); subprocess.run([O + "/nanorun", B2, f"{O}/{n}.txt", f"{O}/{n}.bin", "896"], capture_output=True); assert os.path.getsize(f"{O}/{n}.bin") > 500000
    q = subprocess.run([sys.executable, H + "/test.py", f"{O}/w_{n}"], env={**os.environ, "B2": f"{O}/{n}.bin", "QUICK": "1", **({"TREE": O + "/tree.bin"} if os.path.exists(O + "/tree.bin") else {}), "N": os.environ.get("N", "0"), "T": os.environ.get("T", "x86")}, capture_output=True, text=True)
    if not os.path.exists(O + "/tree.bin"): os.link(f"{O}/w_{n}/tree.bin", O + "/tree.bin")
    r = q.stdout.strip().splitlines()[-1:] or [q.stderr[-300:]]; f = q.returncode == 1 and "BAD" in r[0]; bad += not f; print(f"plant {n}: {'found: ' if f else 'NOT FOUND: '}{r[0]}", flush=True)
print(f"plant: {len(names)} planted mistakes, {bad} not found"); sys.exit(bool(bad))
