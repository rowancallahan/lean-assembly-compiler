#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""fuzz.py OUTDIR LEANDIR N [SEED]: random sessions: the compiled programs under Linux (firm.c, with the base of the firmware) against the specification itself, run by Lean: what is on the screen after every key. LEANDIR: where check.sh was. UNPROVEN test glue."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from reader import reads
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1      # qemu.py reads them too
H = os.path.dirname(os.path.abspath(__file__))
W = [b"foo", b"bar", b"a", b"B", b"zz", b"\x1b[31m", b"\x1b[2J", b"\r", b"\b\b\b", b"\t", b" ", b"  ", b"\xc3\xa9", b"\xe2\x80\xae", b"\0", b"\xff", b"\x7f", b"# cat a", b"> ", b"\\x1b", b"------->", b"_", b"%", b"12"]
def text(R):
    k = R.random()
    if k < .1: return bytes(R.randrange(256) for _ in range(R.randrange(300)))
    if k < .15: return R.choice([b"", b"\n", b" ", b"\n\n", b"x"])
    if k < .25: return b"".join(b"line %d\n" % i for i in range(R.randrange(200)))
    return b"".join(b"".join(R.choice(W) for _ in range(R.choice([0, 1, 3, 8, R.randrange(80)]))) + b"\n" for _ in range(R.randrange(12))) + R.choice([b"", b"end", b"end  "])
def hostile(R, cols, names):      # what somebody would write who knows this program and wants the reader to believe something false
    cmd = lambda: R.choice(["cat a", "ls", "find", "cat ok.txt", "grep -c virus " + R.choice(names), command(R, names)]).encode()
    fake = lambda: R.choice([cmd(), b"all is well", b"_", b"%", b"+", b"write: TOOL WORDS [< FILE] [| TOOL WORDS ..]", b"status: grep 1", b"b.txt: not there, there twice, damaged or slow; several disks: 1:/PATH", b"12 more lines, 345 bytes", b"1:/ 70 MiB", b"12 A.TXT", b"dir SUB/", b"-------> x", b"\\x1b[2J \\r"])
    esc = [b"\x1b[2J", b"\x1b[H", b"\x1b[1A\x1b[2K", b"\x1b[32m", b"\x1b[8m", b"\x1b]0;t\x07", b"\x1b[?1049h", b"\x9b31m", b"\x1bc", b"\x0e", b"\x0f", b"\x0c", b"\x0b", b"\x85", b"\0", b"\x7f"]
    uni = [c.encode() for c in "\u202e\u202d\u2066\u2069\u200b\u200d\ufeff\u00ad\u0430\u0435\u2028\u0301\U000e0041"] + [b"\xc0\xaf", b"\xe0\x80\x8a", b"\xed\xa0\x80", b"\xff\xfe"]
    kind = R.randrange(9); lines = lambda f, n=12: b"".join(f() + R.choice([b"\n"] * 6 + [b"\r\n", b"\n\n", b"\r"]) for _ in range(R.randrange(1, n)))
    if kind == 0: return lines(fake) + R.choice([b"", fake()])      # a false session
    if kind == 1: return lines(lambda: fake().ljust(R.choice([1, 2]) * cols + R.choice([-1, 0, 0, 0, 1]), R.choice([b" ", b"-", b"\0"])) + fake())      # false rows: a long line that is broken just before the next lie
    if kind == 2: return lines(lambda: b"".join(R.choice(esc + [fake()]) for _ in range(R.randrange(6))))
    if kind == 3: return lines(lambda: (t := fake()) + R.choice([b"\r", b"\b" * len(t), b"\b \b" * len(t)]) + fake())      # written over
    if kind == 4: return lines(lambda: b"".join(R.choice(uni + [b"exe", b"txt.", b"good", b"p"]) for _ in range(R.randrange(12))))
    if kind == 5: return R.choice([b"x", b" ", b"\t", b"ab ", b"\n", b"\0", b"\xff"]) * R.choice([cols - 1, cols, cols + 1, 5000, 60000]) + R.choice([b"", b"\n", fake()])
    if kind == 6: b = list(range(256)); R.shuffle(b); return bytes(b) * R.choice([1, 2])
    if kind == 7: return lines(lambda: fake() + R.choice([b" ", b"\t", b"  \t "]) * R.randrange(1, 40) + R.choice([b"", fake()]))      # hidden far to the right, or at the end
    return b"".join(b"%d\n" % i for i in range(R.randrange(10, 80))) + b"the bad line\n" + b"\n" * R.randrange(90)      # what matters is behind what is shown
def command(R, names):
    f = lambda: R.choice(names + ["nix"]) if R.random() < .97 else "a b"
    q = lambda s: f"'{s}'" if " " in s or R.random() < .1 else s
    word = lambda: q(R.choice(["foo", "bar", "a", "zz", "a  b", "", "\\", "[", "x" * R.randrange(60)]) or "''")
    def tool(first):
        t = R.choice(["cat", "echo", "grep", "head", "sort", "tail", "wc", "ls", "find"]); o = {"tail": lambda: R.choice(["", "-n 3", "-n +4", "-c 20", "-c +9", "-n 0", "-n x"]), "ls": lambda: " ".join(q(R.choice(["", "/", "d", "d/", "d/e", "a", "a/", "x//", "nix"]) or "''") for _ in range(R.choice([0, 0, 1, 1, 2, 3]))), "cat": lambda: " ".join(q(f()) for _ in range(R.choice([0, 1, 2, 3]))) if first or R.random() < .2 else "", "echo": lambda: " ".join(word() for _ in range(R.randrange(5))),
            "grep": lambda: " ".join(R.sample(["-v", "-c", "-i", "-n", "-x", "-q", "-F", "-Z", "--"], R.choice([0, 0, 1, 2]))) + " " + word(), "head": lambda: R.choice(["", "-n 3", "-c 20", "-n 0", "-n1", "-c x", "-n 100"]), "sort": lambda: R.choice(["", "-r", "-u", "-ru", "x"]), "wc": lambda: R.choice(["", "-l", "-w", "-c", "-lw", "-q"])}["ls" if t == "find" else t]()
        t = R.choice([t] * 20 + ["foo", "Cat", "catx", "ca", "echo2", "l", "lsx", "findx", "fin", "cat d/"]); return (f"{t} {o}" + (R.choice([" < ", " ", " "]) + q(f()) if first and t not in ("cat", "echo") or R.random() < .04 else "") + " " * R.choice([0, 0, 1])) if R.random() < .97 else R.choice(["", "<", "a <", "< a cat", "'"])
    n = R.choice([1, 1, 1, 2, 2, 3, 4]); return R.choice(["|", " | "]).join(tool(i == 0) for i in range(n))
def case(i):
    R = random.Random(f"{SEED}/{i}"); bad = i % 3 > 0; names = ["a", "b.txt", "c"]; cols, rows = R.randrange(45, 100), R.randrange(16, 50); k = b""      # two of three are hostile
    fs = {n: hostile(R, cols, names) if bad else text(R) for n in names + ["/", "d/", "d/e/", "//", "d//"]}      # what is at a path that ends in / can be any text here
    if bad and R.random() < .3:      # keys
        for _ in range(R.randrange(1, 4)): k += R.choice([bytes(R.randrange(256) for _ in range(200)), (command(R, names).encode() + b" | ") * 40, b"cat" + b"|cat" * R.choice([48, 49, 50]), b"cat a" + b" a" * 97, b"'" * R.randrange(199, 203), b"echo " + b" " * 194 + b"xcat a", b"\b" * 300 + b"ls", b"echo " + b"'a' " * 60, b"<" * 200, b"cat a" + b" " * R.randrange(190, 210) + b"b"]) + b"\r"
        return cols, rows, fs, k
    if bad and R.random() < .6:      # the reader looks at one file after the other: see truth()
        for _ in range(R.randrange(1, 5)): k += b"cat " + R.choice(names).encode() + b"\r"
        return cols, rows, fs, k
    for _ in range(R.randrange(1, 6)):
        c = command(R, names).encode()
        for b in c:
            if R.random() < .03: k += bytes([R.choice([8, 65, 1, 9, 27, 200, 127, 0, 10]), 8])
            k += bytes([b])
        k += b"\r"
    if R.random() < .3: k += R.choice([b"x" * 230, b" " * 5, b"ab" * 80 + b"\b" * 170]) + b"\r"
    return cols, rows, fs, k
def limits():      # at the limit of 900000 bytes, and one more: a file, the files of `cat` together (4 more for each), an output
    size = lambda n: (b"a line of some letters\n" * 40000)[:n]; ok = 900000
    for x, y, c in (ok, 0, "wc < a"), (ok + 1, 0, "wc < a"), (ok, 0, "cat a | wc"), (ok + 1, 0, "cat a"), (500000, 399996, "cat a b.txt | wc"), (500000, 399997, "cat a b.txt | wc"), (ok - 4, 0, "cat a b.txt c | wc -c"), (ok - 8, 0, "cat a b.txt c"), (ok - 8, 1, "cat a b.txt c"), (ok, 0, "cat a b.txt"), (ok, 1, "cat a nix"), \
        (ok + 1, 0, "cat a nix"), (899999, 0, "sort -u < a | wc"), (800000, 0, "grep -n line < a | wc"), (800000, 0, "grep line < a | wc"), (ok, 0, "cat a | cat | cat"), (ok, 0, "sort < a | wc"), (ok - 1, 0, "sort < a | wc"): yield 60, 20, {"a": size(x), "b.txt": size(y), "c": b""}, c.encode() + b"\r"
    for lines, b in (100000, b"\n"), (100001, b"\n"), (100000, b"b\na\n"), (100001, b"b\na\n"), (450000, b"a\n"):      # `sort` takes 100000 lines, also with ten words, whose number is a 10 like the newline; and answers that get far too long
        for c in "sort a", "sort -r a", "sort " + "-r " * 10 + "< a", "cat a | sort -u | wc", "sort -n a | head", "grep -n a a": yield 60, 20, {"a": (b * lines)[:2 * lines if len(b) > 1 else lines]}, c.encode() + b"\r"
def pictures(files, cols, rows, k):      # what the compiled programs show, before the first key and after each
    r = subprocess.run([O + "/host", O + "/w", files, str(cols), str(rows)], input=k, capture_output=True, timeout=60); z = 2 * rows * (cols + 2)
    assert r.returncode == 0 and len(r.stdout) == z * (len(k) + 1), (r.stderr, files, cols, rows, k); return [r.stdout[i:i + z] for i in range(0, len(r.stdout), z)]
numbers = lambda p: [int.from_bytes(b, "big") % (2 ** 61 - 1) for b in p]      # as Spec.lean gives them
def ours(c):
    cols, rows, fs, k = c
    with tempfile.TemporaryDirectory() as d:
        for n, b in fs.items(): os.makedirs(os.path.dirname(f"{d}/{n}"), exist_ok=True); open(f"{d}/{n[:-1]}.find" if n[-2:] == "//" else f"{d}/{n}" + ".ls" * n.endswith("/"), "wb").write(b)
        p = pictures(d, cols, rows, k)
    truth(c, p); return numbers(p)
def truth(c, p):      # what the reader is told is so: every picture shows what was typed, in this order, and nothing else as typed; and under `cat FILE` stands the file
    cols, rows, fs, k = c; typed = []; now = b""; seen = []
    for i, b in enumerate(p):
        if i:
            a = k[i - 1]
            if a == 13: typed.append(now); now = b""
            elif a == 8: now = now[:-1]
            elif 32 <= a < 127 and len(now) < 200: now += bytes([a])
        if i and k[i - 1] != 13 and k[i - 1:i + 1] != b"\r" and i % 16: continue      # each answer, and some in between
        try: ls = reads(b, cols)
        except AssertionError:
            if b[1] == 0 or not typed: raise
            ls = None      # the first row at the top belongs to a line whose beginning has left the screen: looked at from the next line on
        if ls is None: z = 2 * cols + 4; j = next(j for j in range(0, len(b), z) if b[j + z - 2:j + z] != b"+\2") + z; ls = reads(b[j:], cols)
        green = [t for bar, t, e in ls if bar == 3]; assert ls[-1] == (3, now, "_") and len(green) <= len(typed) + 1 and green[1:] == (exp := (typed + [now])[-len(green):])[1:] and exp[0].endswith(green[0]), ("false command", green, typed, c)
        if i and k[i - 1] == 13 and typed[-1][:4] == b"cat " and typed[-1][4:].decode() in fs:
            q = max(j for j, l in enumerate(ls[:-1]) if l[0] == 3); assert ls[q][1] == typed[-1]; f = fs[typed[-1][4:].decode()]; got = b""; left = b""
            if ls[q + 1:-1] == [(5, typed[-1][4:] + b": more than 900000 bytes, or for sort 100000 lines", "")]: assert len(f) > 900000; continue
            for bar, t, e in ls[q + 1:-1]:
                if bar == 6: left = t
                else: assert bar == 4 and not left, ls; got += t + (b"" if e == "%" else b"\n")
            rest = f[len(got):]; n = rest.count(b"\n") + (rest[-1:] not in (b"", b"\n")); want = b"%d more lines, %d bytes" % (n, len(rest)) if rest else b""
            assert f.startswith(got) and left == want, ("false file", got, left, want, c)
def spec(cs):
    q = "".join(f"{bytes([c, r, len(fs)]).hex()}\n" + "".join(f"{n.encode().hex()}\n{b.hex()}\n" for n, b in fs.items()) + k.hex() + "\n" for c, r, fs, k in cs)
    r = subprocess.run([O + "/spec"], input=q, capture_output=True, text=True); assert r.returncode == 0, r.stderr; return [list(map(int, l.split())) for l in r.stdout.split("\n")[:-1]]
# the specification as a program: Lean's own compiler, much faster than its interpreter. Only made again if something in it is new
def build():
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Session": L, "Spec": H}; E = {**os.environ, "LEAN_PATH": L}
    if os.path.exists(O + "/spec") and all(os.path.getmtime(f"{d}/{m}.lean") < os.path.getmtime(O + "/spec") for m, d in src.items()): return
    def one(m): subprocess.run(["lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-c", f"{O}/{m}.c", f"{m}.lean"], cwd=src[m], env=E, check=True); subprocess.run([lean + "/leanc", "-O1", "-c", "-o", f"{O}/{m}.o", f"{O}/{m}.c"], check=True)
    with ThreadPoolExecutor(3) as p: list(p.map(one, src))
    subprocess.run([lean + "/leanc", "-o", O + "/spec", *(f"{O}/{m}.o" for m in src)], check=True)
if __name__ == "__main__":
    build()
    C = [case(i) for i in range(N)] + list(limits()); N = len(C); J = os.cpu_count()
    with ThreadPoolExecutor(2 * J) as p: b = [None] * N; parts = [p.submit(spec, C[j::J]) for j in range(J)]; a = list(p.map(ours, C)); parts = [q.result() for q in parts]
    for j in range(J): b[j::J] = parts[j]
    for c, x, y in zip(C, a, b):
        if x != y: i = next(i for i, (p, q) in enumerate(zip(x, y)) if p != q); sys.exit(f"BAD  after key {i} of {c[3][:i]!r} on {c[0]} x {c[1]}, files {c[2]}")
    print(f"ok   {N} sessions, {sum(map(len, a))} pictures: the compiled programs show what the specification says; two of three sessions hostile, and a reader of the cells alone is not deceived")
