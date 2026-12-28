#!/usr/bin/env python3
"""faults.py OUTDIR [--vm]: plants a mistake in a copy of a nano program; prove.sh must refuse it and fuzz.py must find it, and with --vm test.py must find it in QEMU too. OUTDIR as made by image.sh. UNPROVEN test glue."""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); VM = "--vm" in sys.argv
F = [("screen", "i - s == c then", "i - s == c + 1 then"),                         # a row one letter too long
     ("screen", "bsize b - rd x 1 else", "bsize b - rd x 1 - 1 else"),             # scrolls one row too few
     ("keys", "if i == 2 then 0x6975797472657771", "if i == 2 then 0x6975747972657771"),   # t and y changed places
     ("keys", "(if s &&& 32 == 0 then (s ^^^ 16) ||| 32 else s)", "((s ^^^ 16) ||| 32)")]      # caps lock switches again and again while it is held
MACHINE = {"screen": "commands", "keys": "keyboard"}
def fault(k):
    name, a, b = F[k]; d = f"{O}/fault{k}"; shutil.rmtree(d, ignore_errors=True); shutil.copytree(H + "/nano", d + "/nano"); s = open(f"{d}/nano/{name}.lean").read(); assert s.count(a) == 1, (name, a)
    open(f"{d}/nano/{name}.lean", "w").write(s.replace(a, b)); sh = lambda *c: subprocess.run(c, capture_output=True, text=True, cwd=H)
    p = sh("./prove.sh", d + "/nano", name); os.symlink(O + "/box", d + "/box"); i = sh("./image.sh" if VM else "./build.sh", d, d + "/nano"); assert i.returncode == 0, i.stdout + i.stderr
    r = {"proof": p.returncode != 0 and f"FAIL {name}" in p.stdout and "sorry" not in p.stdout.split("FAIL")[1], "fuzz": "BAD" in sh("./fuzz.py", d, "100", name).stdout}
    if VM: r["QEMU"] = "BAD" in sh("env", "ONLY=" + MACHINE[name], "./test.py", d).stdout
    return f"{name}: `{a}` -> `{b}`: " + ", ".join(f"{k} {'catches it' if x else 'MISSES IT'}" for k, x in r.items()), all(r.values())
with ThreadPoolExecutor(4) as e: res = list(e.map(fault, range(len(F))))
print("\n".join(t for t, _ in res)); sys.exit(not all(g for _, g in res))
