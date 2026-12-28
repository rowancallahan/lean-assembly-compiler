#!/usr/bin/env python3
"""faults.py OUTDIR [--vm]: plants a mistake in a copy of a nano program; prove.sh must refuse it and fuzz.py must find it, and with --vm test.py must find it in QEMU too. OUTDIR as made by image.sh. UNPROVEN test glue."""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); VM = "--vm" in sys.argv
F = [("screen", "else if l == c then", "else if l == c + 1 then"),                         # a row one letter too long
     ("screen", "bsize b - rd x 1 else", "bsize b - rd x 1 - 1 else"),             # scrolls one row too few
     ("screen", "* 32897) >>> 23", "* 32896) >>> 23"),                                    # some mixed colours a little too dark
     ("keys", "if i == 2 then 0x6975797472657771", "if i == 2 then 0x6975747972657771"),   # t and y changed places
     ("keys", "(if s &&& 32 == 0 then (s ^^^ 16) ||| 32 else s)", "((s ^^^ 16) ||| 32)"),      # caps lock switches again and again while it is held
     ("fat", "eq 11 x q p == 1", "eq 10 x q p == 1"),                                   # the last letter of a name does not count
     ("fat", "(l4 x (p + c % 128 * 4) &&& 0x0FFFFFFF) * 4", "(c + 1) * 4"),             # a file lies in one piece
     ("fat", "if a < l4 x (b + 36) * 128 then a else l4 x (b + 36) * 128", "a + 1"),    # one cluster behind the end
     ("fat", "if c < 0x0FFFFFF8 then put [] 0 else o", "o"),      # a circle is not noticed
     ("mem", "l4 x p == 7", "l4 x p == 4"),                                            # another type of entry
     ("mem", "go n x d b b (out x o s c)", "go n x d c b (out x o s c)"),                # a used piece counts as free
     ("boxtables", ("at' x 0 + 12288 + 3", "at' x 1 + 131"), ("at' x 0 + 12288 + 7", "at' x 1 + 135")),      # ring 3 may use the supervisor's page; the bit counts only if it is in both tables
     ("boxtables", "(i - 16) * 2097152 + 9223372036854775943", "(i - 16) * 2097152 + 135"),      # output is executable
     ("boxtables", "at' x 3 + 9223372036854775941", "at' x 3 + 9223372036854775943"),            # input is writable
     ("boxend", "at' x 4 <= at' x 5 &&", "at' x 4 <= at' x 5 + 1 &&"),                          # one byte too many
     ("boxgates", "else 0x8E)", "else 0xEE)"),                # ring 3 may call every gate, also the timer's
     ("boxgates", "29273397577908224", "0")]                  # a list of ports inside the task state
F += [("keys", "def m ", "def m "), ("fat", "def m ", "def m "), ("mem", "def m ", "def m "), ("boxtables", "def m ", "def m "), ("boxend", "def m ", "def m "), ("boxgates", "def m ", "def m ")]      # no mistake: nothing may complain, or "catches it" means nothing
MACHINE = {"screen": "commands", "keys": "keyboard", "fat": "commands", "mem": "nvme", "boxtables": "box0", "boxend": "box0", "boxgates": "box0"}
def fault(k):
    name, a, b = F[k]; d = f"{O}/fault{k}"; shutil.rmtree(d, ignore_errors=True); shutil.copytree(H + "/nano", d + "/nano"); s = open(f"{d}/nano/{name}.lean").read()
    for x, y in [(a, b)] if type(a) is str else zip(a, b): assert s.count(x) == 1, (name, x); s = s.replace(x, y)
    open(f"{d}/nano/{name}.lean", "w").write(s); sh = lambda *c: subprocess.run(c, capture_output=True, text=True, cwd=H); os.makedirs(d + "/w"); shutil.copy(O + "/w/jx86.bin", d + "/w")
    p = sh("./prove.sh", d + "/nano", name); os.symlink(O + "/box", d + "/box"); i = sh("./image.sh" if VM else "./build.sh", d, d + "/nano"); assert i.returncode == 0, i.stdout + i.stderr
    r = {"proof": p.returncode != 0 and f"FAIL {name}" in p.stdout and "sorry" not in p.stdout.split("FAIL")[1], "fuzz": f"BAD {name}" in sh("./fuzz.py", d, "40", name).stdout}
    if VM: r["QEMU"] = "BAD" in sh("env", "PATIENCE=10", "FEW=BOSS|w81000000|x82000000|toolong|copy|int32|^in$", "ONLY=" + MACHINE[name], "./test.py", d).stdout
    shutil.rmtree(d); good = not any(r.values()) if a == b else all(r.values())
    return (f"{name}: no mistake: " + ("nothing complains" if good else f"COMPLAINTS: {r}") if a == b else f"{name}: `{a}` -> `{b}`: " + ", ".join(f"{k} {'catches it' if x else 'MISSES IT'}" for k, x in r.items())), good
with ThreadPoolExecutor(4) as e: res = list(e.map(fault, range(len(F))))
print("\n".join(t for t, _ in res)); sys.exit(not all(g for _, g in res))
