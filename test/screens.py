#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""screens.py OUTDIR LEANDIR N [SEED]: after nano/next/build.sh and operands.py, with OUTDIR/operands from there. Random sessions with the shell: the compiled programs under Linux (firm.c, with the base of the firmware) against spec/Prompt.lean, run by Lean: every picture, before the first key and after each. Two of three are hostile: files, directories and keys as an attacker would choose them. UNPROVEN test glue"""
import collections, os, pickle, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import fuzz, prompt
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1
H = os.path.dirname(os.path.abspath(__file__)); SLOW = int(os.environ.get("SLOW", 100)); NAMES = ["A.TXT", "B.TXT", "C", "D.C", "E.TXT"]
BAD = ["$x", "$(", "`", "\\", "&", ">", "2>", "<<", "(", "{", "!", "#", "~", '"$1"', ";;", "||", "|", "&&", "if", "fi", "then", "else", "do", "done", "for", "in", "'", '"', "=", "*", "?", "/", "-", "--", " ", "$?", '"$?"', '"$x"', "x=", "nix", "<", ";"]
def more(R):      # tools with several files, and those that are new
    f = lambda: R.choice(NAMES + ["NIX", "nix", "*.TXT", "?", "*", "-", "-n", "d/*"]); fs = lambda k: " ".join(f() for _ in range(R.choice(k)))
    return R.choice([lambda: f"grep {R.choice(['a', '-n b', '-q a', '-l a', '-c a', '-e a -e b', '-v a', '-H a', '-Z a', ''])} {fs([0, 1, 2, 3])}", lambda: f"sed {R.choice(['-n 2p', 's/a/X/g', 'x', '-e 1d -e 2d'])} {fs([0, 1, 2])}", lambda: f"diff {R.choice(['', '-u', '-q', '-Z', '-U 1'])} {fs([1, 2, 2, 2, 3])}",
        lambda: f"comm {R.choice(['', '-12', '-4'])} {fs([2, 2, 1])}", lambda: f"join {R.choice(['', '-t a', '-v 2', '-a'])} {fs([2, 2, 1])}", lambda: f"paste {R.choice(['', '-d :', '-s'])} {fs([2, 2, 3])}", lambda: f"cmp {fs([0, 1, 2, 2, 3])}", lambda: f"diff -u A.TXT C | patch -o - {fs([0, 1, 1, 1, 2])}", lambda: f"patch -o - A.TXT",
        lambda: f"{R.choice(['cat', 'cat -x', 'wc', 'wc -l', 'wc -lw', 'wc -mc', 'wc -Z', 'head -n 2', 'tail -c 9', 'head -n', 'sort', 'sort -u', 'nl', 'cksum', 'sha256sum', 'hex', 'od -c', 'fold -w 5', 'expand', 'uniq', 'uniq -c', 'cut -b 1-3', 'cut', 'strings', 'asa', 'unexpand -a', 'iconv -f LATIN1 -t UTF-8'])} {fs([0, 1, 1, 2, 3])}",
        lambda: f"uuencode {R.choice(['', '-m '])}{R.choice(['x', 'A.TXT x', 'A.TXT', 'NIX x', 'A.TXT C x', ''])}", lambda: f"tr {R.choice(['a-z A-Z', '-d a', '-s a', 'a', '', 'a b c'])}", lambda: "printf " + R.choice(["'%s-%d\\n' a 5 b 6", "a", "", "%d x", "'%s\\n' " + "ab " * 400, "x " * 260]), lambda: "echo A.TXT B.TXT B.TXT C | tsort", lambda: "tsort A.TXT",
        lambda: f"{R.choice(['ls', 'find', 'du'])} {R.choice(['', '/', 'd', 'd/', 'd NIX', '/ d', 'd//'])}", lambda: "find | du", lambda: "echo 5 x | du", lambda: "help", lambda: "help | grep cat", lambda: "help x", lambda: R.choice(["cat", "grep -c x", "wc"]) + " " + "A.TXT " * R.choice([10, 30]), lambda: f"echo {'a ' * R.choice([249, 250, 251])}", lambda: "true " + "x " * 251])()
def line(R, vs):
    k = R.random()
    if k < .3: return prompt.script(R, vs)
    if k < .55: return " | ".join(more(R) for _ in range(R.choice([1, 1, 1, 2, 3])))
    if k < .7: return fuzz.command(R, NAMES)
    if k < .8: vs += ["x"]; return R.choice([f"x={R.choice(['a', '', 'A.TXT', chr(39) + 'a  b' + chr(39), chr(34) + '$x$x' + chr(34)])}", 'for x in a "$?" *; do echo "$x"; done', 'for x in 1 2 3; do for y in a b; do echo "$x$y"; done; done', 'echo "$x" "$?"', "if false; then echo 1; elif true; then echo 2; else echo 3; fi", "true && false || echo no"])
    if k < .88: return R.choice(["for f in *", "do", 'cat "$f"', "done", "if true", "then", "fi", "echo 'a", "b'", "echo a |", "true &&", "", " "])
    return prompt.script(R, vs)
def listing(R, names): return "".join(R.choice([lambda n=n: f"{R.randrange(999)} {n}\n"] * 9 + [lambda n=n: f"dir {n}/\n", lambda n=n: f"{R.randrange(99)} {n[:6]}\\x9a~1 long 'a b'\n"])() for n in names).encode()
def case(i):
    R = random.Random(f"{SEED}/{i}"); bad = i % 3 > 0; cols, rows = R.randrange(47, 100), R.randrange(16, 50); k = b""; vs = []
    fs = {n: (fuzz.hostile(R, cols, NAMES) if bad and R.random() < .6 else fuzz.text(R) if R.random() < .5 else "".join(R.choice(["a", "b", "ab", " ", "x", "\n", "\n", "bx a\n"]) for _ in range(R.choice([0, 3, 20]))).encode()) for n in NAMES + ["d/A", "d/B"] if R.random() < .85}
    for d in "/", "d/": n = [f[len(d) * (d != "/"):] for f in fs if ("/" in f) == (d != "/")]; fs[d] = listing(R, n + (R.sample(["-F", "-n", "a", "x.txt", "B.TXT", ".h", "\\x2e", "9~", "*", "if"], 2) if bad and R.random() < .3 else [])) if R.random() < .8 else fuzz.hostile(R, cols, NAMES)
    for d in "//", "d//": fs[d] = fuzz.listing(R) if R.random() < .8 else fuzz.hostile(R, cols, NAMES)
    for _ in range(R.randrange(1, 7)):
        c = line(R, vs)
        if bad and R.random() < .5:
            for _ in range(R.choice([1, 1, 2])): a = R.randrange(len(c) + 1); b = min(len(c), a + R.randrange(1, 9)); c = R.choice([c[:a] + R.choice(BAD) + c[a:], c[:a] + " " + R.choice(BAD) + " " + c[a:], c[:a] + c[b:], c[:b] + c[a:], c[:a]])
        for b in c.encode("latin1", "replace").replace(b"\n", b"\r"): k += bytes([R.choice([8, 65, 1, 9, 27, 200, 127, 0, 10, 3]), 8]) * (R.random() < .01) + bytes([b])
        k += b"\r"
        if R.random() < .3: k += b"".join(R.choice([b"\6", b"\6", b"\2", b"x\b", b"\6" * 4, b"\2" * 4]) for _ in range(R.randrange(8 if max(map(len, fs.values())) < 6000 else 2)))
        if R.random() < .3: k += b"\3"
    return cols, rows, fs, k
def fixed():      # each limit, and one more
    sh = lambda *l: "\r".join(l).encode() + b"\r"; F = {"A.TXT": b"ab\n", "B.TXT": b"", "/": b"3 A.TXT\n0 B.TXT\n"}; ln = lambda n: (b"a line of some letters\n" * 40000)[:n]; T = lambda *l: (90, 40, F, sh(*l))
    yield T("for a in 0 1 2 3 4 5 6 7 8 9; do for b in 0 1 2 3 4 5 6 7 8 9; do for c in 0 1 2 3 4 5 6 7 8 9; do true; done; done; done; echo no", 'echo "$?"')      # 1000 tools, and the next one
    yield T("x=0123456789", 'for y in 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5; do x="$x$x"; done', 'echo "$x" | wc -c', 'echo "$?"'); yield T("x=" + "a" * 190, 'x="$x$x$x$x$x$x$x$x$x$x"', 'y="$x$x$x$x$x$x$x$x$x$x"', 'echo "$y$y$y$x" | wc -c', 'echo "$y$y$y$y" | wc -c', "for z in 1 2 3; do echo \"$y\" \"$y\" | wc; done")
    yield T("for a in 1 2 3 4 5 6 7 8 9; do for b in 1 2 3 4 5 6 7 8 9; do for c in 1 2 3 4 5 6 7 8 9; do for d in 1 2 3 4 5 6 7 8 9; do for e in 1 2 3 4 5 6 7 8 9; do x=1; done; done; done; done; done", 'echo "$?" "$a$b$c$d$e"')
    big = lambda v, n: [f"{v}=" + '"' + "$x" * 80 + '"', f"{v}=" + '"' + "b" * (n % 190) + f"${v}" + "$x" * (n // 190 - 80) + '"']      # a value of n letters
    yield T("x=" + "a" * 190, *big("y", 19997), 'echo "$y$y$y"cc', 'echo "$?"', 'echo "$y$y$y"ccc', 'echo "$?"', *big("z", 19981), 'for f in a "$y" "$y"; do for g in b "$z"; do echo "$g" | wc -c; done; done', 'for f in a "$y" "$y"; do for g in b "$z"a; do echo "$g" | wc -c; done; done', 'false; for g in; do true; done; echo "$?"')
    yield T("x=" + "a" * 190, *big("y", 29000), *big("z", 29000), *big("w", 1797), 'v="$w"a', 'echo "$v" | wc -c')      # the variables: 2 bytes more for each
    one = [chr(c) for c in range(65, 91)] + [str(i) for i in range(10)]
    yield 45, 16, {**F, "/": b"".join(b"0 %s\n" % n.encode() for n in one)}, sh("echo" + " *" * 95, "true" + " *" * 95)      # thousands of words of one letter: the line that says what ran has more words than its loop had rounds
    for n in (249, 250, 251): yield 90, 40, {**F, "/": b"".join(b"0 F%d\n" % i for i in range(n))}, sh("echo * | wc", 'echo "$?"', "printf a * | wc", 'echo "$?"', 'grep x *; echo "$?"', 'cmp *', 'cat * | wc -c', 'grep -e a nix -n B.TXT; echo "$?"', 'sed -e p nix -n B.TXT', 'cat -- -n', 'cat /-n')      # so many words
    yield T("if false; then if true; then echo a; else echo b; fi; echo c; else if false; then echo d; else echo e; fi; fi", "true || if true; then echo f; else echo g; fi; echo h", 'x="' + "ab" * 50 + '"', *[f'printf "%s." "$x$x$x$x$x$x$x$x$x"{"c" * n} | wc -c' for n in (95, 96)])
    yield 60, 20, {**F, "A.TXT": ln(900000), "B.TXT": ln(9)}, sh(*[f"cat {w}; echo \"$?\"" for w in ("nix A.TXT B.TXT", "nix A.TXT", "A.TXT B.TXT")])
    yield T("for a in 1 2 3 4 5 6 7 8 9; do for b in 1 2 3 4 5 6 7 8 9; do for c in 1 2 3 4 5 6 7 8 9; do for d in * *; do x=$a$b$c; done; done; done; done".replace("$a$b$c", '"$a$b$c"'), 'echo "$x"')      # how much a directory counts
    yield 60, 20, {**F, "A.TXT": ln(900000), "B.TXT": ln(9)}, sh("cat A.TXT A.TXT", "cat A.TXT | wc", "cat A.TXT B.TXT | wc", "wc A.TXT B.TXT", "grep -c line A.TXT B.TXT", "grep line A.TXT | wc -c", "cat A.TXT | head -n 1", "hex A.TXT B.TXT", "sort A.TXT | uniq", "for x in 1 2 3 4 5 6 7 8 9; do cat A.TXT | wc; done", "cat A.TXT") + b"\6\6\2\2"
    yield 60, 20, {**F, "A.TXT": ln(900001)}, sh("cat A.TXT", "wc < A.TXT", "wc B.TXT A.TXT", "cat *"); yield 60, 20, {**F, "/": ln(900001)}, sh("ls", "echo *", "echo A"); yield 60, 20, {**F, "/": b"1 " + b"\n1 ".join(b"F%05d.TXT" % i for i in range(6000)) + b"\n"}, sh("echo * | wc", "echo F000* | wc", "echo F00* | wc", "ls | wc")
    for c, r in (253, 117), (115, 255), (47, 255): yield c, r, {**F, "A.TXT": ln(900000), "B.TXT": (b"\x01" * 700 + b"\n") * 1283}, sh("cat A.TXT") + b"\6\2" + sh("cat A.TXT" + " nix" * 45, "cat B.TXT") + b"\6"
    yield 80, 24, F, b"echo 'a\rb\r'\recho 'a\r\3echo b\rfor x in 1\r\3\3x\3" + b"a" * 210 + b"\r" + b"'\r" + b"a" * 199 + b"\r'\r"
def ours(c):
    cols, rows, fs, k = c
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        for n, b in fs.items(): os.makedirs(os.path.dirname(f"{d}/{n}"), exist_ok=True); open(f"{d}/{n[:-1]}.find" if n[-2:] == "//" else f"{d}/{n}" + ".ls" * n.endswith("/"), "wb").write(b)
        z = 2 * rows * (cols + 2); r = subprocess.run([O + "/host", O + "/w", d, str(cols), str(rows)], input=k, capture_output=True, timeout=300); return fuzz.numbers([r.stdout[i:i + z] for i in range(0, len(r.stdout), z)]), r.returncode, r.stderr.decode()[-200:]
def spec(c):
    cols, rows, fs, k = c; h = lambda b: (b.encode("latin1") if isinstance(b, str) else b).hex()
    try: r = subprocess.run([O + "/operands/screens"], input="\n".join([bytes([cols, rows, len(fs)]).hex()] + [h(x) for n, b in fs.items() for x in (n, b)] + [k.hex(), "", ""]), capture_output=True, text=True, timeout=SLOW)
    except subprocess.TimeoutExpired: return None
    assert r.returncode == 0, r.stderr[-300:]; return list(map(int, r.stdout.split()))
def kept(C):      # KEEP=FILE: what the specification says is written there, or read: for planted mistakes in the programs
    f = os.environ.get("KEEP"); h = hash(tuple((c[0], c[1], c[3], *c[2].items()) for c in C))
    if f and os.path.exists(f): l = pickle.load(open(f, "rb")); assert l[0] == h, "KEEP is for other sessions"; return l[1]
    build()
    with ThreadPoolExecutor(os.cpu_count()) as p: l = list(p.map(spec, C))
    if f: pickle.dump((h, l), open(f, "wb"))
    return l
def build():
    D = O + "/operands"; E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True)
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip()))
    for m, s in {"Shell": H + "/../spec", "Operands": H + "/../spec", "Prompt": H + "/../spec", "Screens": H}.items(): run("lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-o", f"{D}/{m}.olean", "-c", f"{D}/{m}.c", f"{m}.lean", c=s); run(lean + "/leanc", "-O1", "-c", "-o", f"{D}/{m}.o", f"{D}/{m}.c")
    run(lean + "/leanc", "-o", D + "/screens", *(f"{D}/{f}" for f in sorted(os.listdir(D)) if f[-2:] == ".o" and f not in ("Operand.o", "Glob.o", "Globs.o", "Prompts.o")))
if __name__ == "__main__":
    C = (list(fixed()) if "ONLY" not in os.environ and "QUICK" not in os.environ else []) + [case(i) for i in range(N)]; C = C if "ONLY" not in os.environ else [C[int(os.environ["ONLY"])]]; bad = slow = 0
    with ThreadPoolExecutor(os.cpu_count()) as p:
        for i, (c, (a, code, err), b) in enumerate(zip(C, p.map(ours, C), kept(C))):
            if b is None: slow += 1; print(f"     case {i}: the specification takes more than {SLOW} s, not compared; the programs end with {code}", flush=True); assert code == 0, err; continue
            if code == 0 and a == b: continue
            if "KEEP" in os.environ: print("noticed, case", i); sys.exit(1)
            j = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b))); bad += 1
            if bad < 8: print(f"BAD  case {i}, picture {j} of {len(b)}: {c[0]}x{c[1]}, exit {code} {err!r}, keys {c[3][:j]!r}, files { {n: (f[:60], len(f)) for n, f in c[2].items()} }", flush=True)
    print("BAD " if bad else "ok  ", f"{len(C)} sessions, {sum(len(c[3]) + 1 for c in C)} pictures, {bad} not as the specification, {slow} not compared"); assert slow * 20 < len(C); sys.exit(bad > 0)
