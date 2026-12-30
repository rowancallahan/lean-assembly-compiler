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
MORE = {"asa": "||x", "cksum": "||x", "cut": "-b 1-3|-b 2,4-|-c -5|-f 2 -d a|-f 1,3 -d ' ' -s|-f 0|-b 3-1|-f|", "dd": "bs=3|bs=7 skip=2 count=3|conv=ucase|skip=9999|bs=0|count=x|", "expand": "|-t 3|-t 0|-t x", "fold": "|-w 7|-s -w 20|-bs -w 9|-w 0|-b",
    "iconv": "-f LATIN1 -t UTF-8|-f UTF-8 -t LATIN1|", "nl": "|-b a|-b t -w 3|-s : -v 7 -i 5|-b x|-w 0", "od": "|-t x1|-A n -t u1|-c|-b|-v -t o2|-t x3|-A x -t x2", "unexpand": "|-a|-t 3|-a -t 0", "uniq": "|-c|-d|-u|-cd|-x", "uuencode": "a|-m b|a b|",
    "basename": "a/b.txt .txt|/|a//|a b c|", "cal": "12 2026|9 1752|2 1900|13 1|1 0|12|x y|", "dirname": "a/b|/|a|/a|a b|", "expr": "3 + 4|7 / 0|a = a|2 - 5|3 '*' 4|1 '<' 2|( 5 )|5|+|", "false": "|a", "test": "a|''|a = b|3 -lt 4|! a|-n ''|-z ''|x -eq 1|( a )|a b|", "true": "|x"}
def each():      # each of these tools with each of its options, once
    R = random.Random(f"each {SEED}"); alone = ("basename", "cal", "dirname", "expr", "false", "test", "true")
    for t, l in MORE.items():
        l = l.split("|"); yield 90, 40, {"a": b"a b\tc\n\n1x\n1x\n\t  aab a \n" + text(R)[:300], "b.txt": b"", "c": b"c"}, b"\r".join(f"{t} {o}{'' if t in alone else ' < a'}".encode() for o in l)
def command(R, names):
    f = lambda: R.choice(names + ["nix"]) if R.random() < .97 else "a b"
    q = lambda s: f"'{s}'" if " " in s or R.random() < .1 else s
    word = lambda: q(R.choice(["foo", "bar", "a", "zz", "a  b", "", "\\", "[", "x" * R.randrange(60)]) or "''")
    def tool(first):
        t = R.choice(["cat", "echo", "grep", "head", "sort", "tail", "wc", "ls", "find", "hex", "sha256sum", "strings", "cmp", "cmp", "du", "du", "help"] + sorted(MORE)); o = {t: lambda: R.choice(MORE[t].split("|")), "strings": lambda: R.choice(["", "", "-a", "-n 2", "-n 1", "-n 0", "-n x", "x"]), "cmp": lambda: " ".join(q(f()) for _ in range(R.choice([0, 1] + [2] * 8 + [3]))), "du": lambda: R.choice(["", "", "/", "d/", "d", "a", "/ d/", "nix"]), "help": lambda: R.choice(["", "", "x"]), "hex": lambda: R.choice([""] * 9 + ["x"]), "sha256sum": lambda: R.choice([""] * 9 + ["-c", "a b"]), "tail": lambda: R.choice(["", "-n 3", "-n +4", "-c 20", "-c +9", "-n 0", "-n x"]), "ls": lambda: " ".join(q(R.choice(["", "/", "d", "d/", "d/e", "a", "a/", "x//", "nix"]) or "''") for _ in range(R.choice([0, 0, 1, 1, 2, 3]))), "cat": lambda: " ".join(q(f()) for _ in range(R.choice([0, 1, 2, 3]))) if first or R.random() < .2 else "", "echo": lambda: " ".join(word() for _ in range(R.randrange(5))),
            "grep": lambda: " ".join(R.sample(["-v", "-c", "-i", "-n", "-x", "-q", "-F", "-Z", "--"], R.choice([0, 0, 1, 2]))) + " " + word(), "head": lambda: R.choice(["", "-n 3", "-c 20", "-n 0", "-n1", "-c x", "-n 100"]), "sort": lambda: R.choice(["", "-r", "-u", "-ru", "x"]), "wc": lambda: R.choice(["", "-l", "-w", "-c", "-lw", "-q"])}["ls" if t == "find" else t]()
        t = R.choice([t] * 99 + ["foo", "Cat", "catx", "ca", "echo2", "l", "lsx", "findx", "fin", "cat d/", "he", "hexx", "sha256su", "sha256sums", "sha256", "ha256sum", "tha256sum", "string", "stringss", "cm", "cmpp", "d", "dut", "helq", "helpp", "hel", *[n + "x" for n in MORE], *[n[:-1] for n in MORE]]); return (f"{t} {o}" + (R.choice([" < ", " ", " "]) + q(f()) if first and t not in ("cat", "echo") or R.random() < .04 else "") + " " * R.choice([0, 0, 1])) if R.random() < .97 else R.choice(["", "<", "a <", "< a cat", "'"])
    n = R.choice([1, 1, 1, 2, 2, 3, 4]); return R.choice(["|", " | "]).join(tool(i == 0) for i in range(n))
def listing(R):      # what `du` reads: lines of `find`, and lines that are nearly so
    end = lambda: R.choice([" not looked into", "/\\x2e/ not looked into", "/\\x2e\\x2e/ not looked into", "\\x2e/ not looked into", "/\\x2f/ not looked into", "/", " into", "into", ""]); num = lambda: str(R.choice([0, 7, 4294967295, 4294967296, 9999999999, 10000000000, 99999999999, R.randrange(10 ** R.randrange(1, 11))]))
    return "".join(R.choice([lambda: num() + " d/f" + end(), lambda: num() + " f", lambda: "dir d" + end(), lambda: "dir" + end(), lambda: "d/" + end(), lambda: num(), lambda: num() + "x", lambda: " " + num() + " f", lambda: "", lambda: "/\\x2e/ not looked into"[R.randrange(3):], lambda: "0" * R.randrange(12) + " f"])() + "\n" for _ in range(R.randrange(40))).encode()[: R.choice([None, None, -1])]
def case(i):
    R = random.Random(f"{SEED}/{i}"); bad = i % 3 > 0; names = ["a", "b.txt", "c"]; cols, rows = R.randrange(45, 100), R.randrange(16, 50); k = b""      # two of three are hostile
    fs = {n: hostile(R, cols, names) if bad else text(R) for n in names + ["/", "d/", "d/e/", "//", "d//"]}      # what is at a path that ends in / can be any text here
    if R.random() < .4: fs.update({n: listing(R) for n in R.sample(sorted(fs), 4)})
    if R.random() < .4: b = fs["a"]; j = R.randrange(len(b) + 1); fs["c"] = R.choice([b, b[:j], b[:j] + b"\n" + b[j:], b[:j] + bytes([R.randrange(256)]) + b[j + 1:], b + b"\0"])      # for `cmp`
    if bad and R.random() < .3:      # keys
        for _ in range(R.randrange(1, 4)): k += R.choice([bytes(R.randrange(256) for _ in range(200)), (command(R, names).encode() + b" | ") * 40, b"cat" + b"|cat" * R.choice([48, 49, 50]), b"cat a" + b" a" * 97, b"'" * R.randrange(199, 203), b"echo " + b" " * 194 + b"xcat a", b"\b" * 300 + b"ls", b"echo " + b"'a' " * 60, b"<" * 200, b"cat a" + b" " * R.randrange(190, 210) + b"b"]) + b"\r"
        return cols, rows, fs, k
    if bad and R.random() < .6:      # the reader looks at one file after the other: see truth()
        for _ in range(R.randrange(1, 5)): k += b"cat " + R.choice(names).encode() + b"\r" + R.choice([b"", b"\6" * 40 + b"\2" * R.randrange(40)] if max(map(len, fs.values())) < 6000 else [b"", b"\6\6\2"])
        return cols, rows, fs, k
    for _ in range(R.randrange(1, 6)):
        c = command(R, names).encode()
        for b in c:
            if R.random() < .03: k += bytes([R.choice([8, 65, 1, 9, 27, 200, 127, 0, 10]), 8])
            k += bytes([b])
        k += b"\r"
        if R.random() < .4: k += b"".join(R.choice([b"\6", b"\6", b"\6", b"\2", b"x\b", b"\6" * 9, b"\2" * 4]) for _ in range(R.randrange(8 if max(map(len, fs.values())) < 6000 else 2)))      # pages. The specification, run on a long line, is slow
    if R.random() < .3: k += R.choice([b"x" * 230, b" " * 5, b"ab" * 80 + b"\b" * 170]) + b"\r"
    return cols, rows, fs, k
def limits():      # at the limit of 900000 bytes, and one more: a file, the files of `cat` together (4 more for each), an output
    size = lambda n: (b"a line of some letters\n" * 40000)[:n]; ok = 900000
    for x, y, c in (ok, 0, "wc < a"), (ok + 1, 0, "wc < a"), (ok, 0, "cat a | wc"), (ok + 1, 0, "cat a"), (500000, 399996, "cat a b.txt | wc"), (500000, 399997, "cat a b.txt | wc"), (ok - 4, 0, "cat a b.txt c | wc -c"), (ok - 8, 0, "cat a b.txt c"), (ok - 8, 1, "cat a b.txt c"), (ok, 0, "cat a b.txt"), (ok, 1, "cat a nix"), \
        (ok + 1, 0, "cat a nix"), (899999, 0, "sort -u < a | wc"), (800000, 0, "grep -n line < a | wc"), (800000, 0, "grep line < a | wc"), (ok, 0, "cat a | cat | cat"), (ok, 0, "sort < a | wc"), (ok - 1, 0, "sort < a | wc"): yield 60, 20, {"a": size(x), "b.txt": size(y), "c": b""}, c.encode() + b"\r"
    for lines, b in (100000, b"\n"), (100001, b"\n"), (100000, b"b\na\n"), (100001, b"b\na\n"), (450000, b"a\n"):      # `sort` takes 100000 lines, also with ten words, whose number is a 10 like the newline; and answers that get far too long
        for c in "sort a", "sort -r a", "sort " + "-r " * 10 + "< a", "cat a | sort -u | wc", "sort -n a | head", "grep -n a a": yield 60, 20, {"a": (b * lines)[:2 * lines if len(b) > 1 else lines]}, c.encode() + b"\r"
def large():      # the largest screens that `drive` takes, 60000 bytes of rows, with the longest outputs, messages and lines: there the state of `step` is nearest to the 1 MiB that a program may get
    for cols, rows in (253, 117), (115, 255), (45, 255):
        for b in b"a line of some letters\n", b"\x01" * 700 + b"\n": yield cols, rows, {"a": (b * 900000)[:900000], "b.txt": b""}, b"cat a\r\6\6\2cat a" + b" b.txt" * 30 + b"\rcat a | grep zz" + b" | cat" * 20 + b"\r\6" + b"y" * 200 + b"\r"
def bytes_():      # `hex` and `sha256sum` for every length around a line and a block, each byte, and what is too long; `cmp` and `du` at the limit
    R = random.Random(f"bytes {SEED}")
    for n in [*range(20), *range(50, 70), *range(115, 132), 191, 192, 193, 255, 256, 257, 4095, 4096, 65535, 65536, 65537]: yield 80, 40, {"a": R.randbytes(n)}, b"sha256sum a\rhex a | tail -n 9\r"
    yield 80, 40, {"a": bytes(range(256))}, b"hex a\rhex a | sha256sum\rcat a | hex | grep '^000[01f]0'\r"
    for a, b in (0, 0), (0, 1), (1, 0), (65536, 65536), (65536, 65537), (450000, 449996), (450000, 449997), (899996, 0), (899996, 1): yield 60, 20, {"a": b"x\n" * (a // 2) + b"x" * (a % 2), "b.txt": b"x\n" * (b // 2) + b"x" * (b % 2)}, b"cmp a b.txt\rcmp b.txt a\rcmp a a\r"      # 4 bytes more for each file
    for f in b"1 f\n" * 225000, b"9999999999 f\n" * 69230, b"\n" * 900000, b"dir d/\n" * 128571, b"x\n" * 450000: yield 60, 20, {"a": f, "//": f}, b"du < a\rcat a | du\rdu\rdu /\r"
    for n in 192000, 192001, 900000, 900001: yield 80, 20, {"a": b"\xff" * n}, b"hex a | wc\rhex a | tail -n 2\rsha256sum a\r"
def pictures(files, cols, rows, k):      # what the compiled programs show, before the first key and after each
    r = subprocess.run([O + "/host", O + "/w", files, str(cols), str(rows)], input=k, capture_output=True, timeout=60); z = 2 * rows * (cols + 2)
    assert r.returncode == 0 and len(r.stdout) == z * (len(k) + 1), (r.stderr, files, cols, rows, k); return [r.stdout[i:i + z] for i in range(0, len(r.stdout), z)]
numbers = lambda p: [int.from_bytes(b, "big") % (2 ** 61 - 1) for b in p]      # as Spec.lean gives them
def tall():      # lines about as high as a page, or higher, and pages of one byte
    for n in range(24):
        R = random.Random(f"tall {SEED}/{n}"); line = lambda: b"x" * (45 * R.choice([12, 13, 14, 16]) - R.choice([0, 1])); f = b"\n".join(R.choice([line, line, lambda: b"", lambda: b"a"])() for _ in range(9)) + R.choice([b"", b"\n"])
        yield 45, 16, {"a": f, "b.txt": b"1\n" * n}, R.choice([b"cat a", b"cat a", b"cat b.txt a", b"grep -v 1 a | grep x"]) + b"\r" + b"\6" * 14 + b"\2" * R.randrange(14) + b"\6\2\2"
def beside():      # lines that say where they stand, so that the picture alone shows which are neighbours: pages forward and back, messages in between
    for m in range(1, 60): yield 45, 16, {"a": b"".join(b"a %d of %d\n" % (i, m) for i in range(m))}, b"cat a\r\6\6\2\2\6\6\6\6\6\2cat nix\r\2cat a\r"
    for n in range(60):
        R = random.Random(f"beside {SEED}/{n}"); fs = {f: b"".join(b"%s %d of %d" % (f.encode(), i, m) + b"x" * (0 if R.random() < .8 else R.choice([40, 100, 45 * 20])) + b"\n" for i in range(m)) for f in ("a", "b.txt", "c") for m in [R.choice([1, 3, 14, 20, 24, 28, 32, 90])]}; k = b""
        for _ in range(R.randrange(2, 9)):
            f = R.choice(sorted(fs)); k += R.choice([f"cat {f}", f"cat {f}", f"head -n {R.randrange(1, 60)} {f}", f"tail -n {R.randrange(1, 60)} {f}", f"cat {f} | tail -n +{R.randrange(1, 30)}", f"grep x {f} | cat | grep -c q", "cat nix", "foo", "", "echo", "'", f"cat {f} nix", f"cat {f} | grep of | head -n x"]).encode() + b"\r" + b"".join(R.choice([b"\6", b"\6", b"\2", b"\2\2", b"q\b"]) for _ in range(R.randrange(7)))
        yield R.randrange(45, 70), R.randrange(16, 26), fs, k
def neighbours(c, p):      # what `reads` sees: two lines of a tool with nothing in between are neighbours in one file
    for b in p:
        ls = reads(b, c[0])
        for (x, s, _), (y, t, _) in zip(ls, ls[1:]):
            if x == y == 4 and b" of " in s and b" of " in t: u, v = s.split(), t.split(); assert u[0] == v[0] and int(u[1]) + 1 == int(v[1]), ("no neighbours", s[:30], t[:30], c[3])
def ours(c):
    cols, rows, fs, k = c
    with tempfile.TemporaryDirectory() as d:
        for n, b in fs.items(): os.makedirs(os.path.dirname(f"{d}/{n}"), exist_ok=True); open(f"{d}/{n[:-1]}.find" if n[-2:] == "//" else f"{d}/{n}" + ".ls" * n.endswith("/"), "wb").write(b)
        p = pictures(d, cols, rows, k)
    truth(c, p); c[2].get("a", b"")[:5] == b"a 0 o" and neighbours(c, p); return numbers(p)
def truth(c, p):      # what the reader is told is so: every picture shows what was typed, in this order, and nothing else as typed; and under `cat FILE` stands the file
    cols, rows, fs, k = c; typed = []; now = b""; page = None      # page: how much of the file is before the one shown last, and what it shows
    lines = lambda t: t.count(b"\n") + (t[-1:] not in (b"", b"\n"))
    for i, b in enumerate(p):
        if i:
            a = k[i - 1]
            if a == 13: typed.append(now); now = b""
            elif a == 8: now = now[:-1]
            elif 32 <= a < 127 and len(now) < 200: now += bytes([a])
        if i and k[i - 1] not in (2, 6, 13) and k[i - 1:i + 1] != b"\r" and i % 16: continue      # each answer, and some in between
        try: ls = reads(b, cols)
        except AssertionError:
            if b[1] == 0 or not typed: raise
            ls = None      # the first row at the top belongs to a line whose beginning has left the screen: looked at from the next line on
        if ls is None: z = 2 * cols + 4; j = next(j for j in range(0, len(b), z) if b[j + z - 2:j + z] != b"+\2") + z; ls = reads(b[j:], cols)
        green = [t for bar, t, e in ls if bar == 3]; assert ls[-1] == (3, now, "_") and len(green) <= len(typed) + 1 and green[1:] == (exp := (typed + [now])[-len(green):])[1:] and exp[0].endswith(green[0]), ("false command", green, typed, c)
        if i and k[i - 1] == 13: page = None
        if i and k[i - 1] in (2, 6, 13) and typed and typed[-1][:4] == b"cat " and typed[-1][4:].decode() in fs:
            f = fs[typed[-1][4:].decode()]; at = 0; got = b""; left = b""
            if k[i - 1] == 13:
                q = max(j for j, l in enumerate(ls[:-1]) if l[0] == 3); assert ls[q][1] == typed[-1]
                if ls[q + 1:-1] == [(5, typed[-1][4:] + b": more than 900000 bytes, or for sort 100000 lines", "")]: assert len(f) > 900000; continue
            elif page is None: continue
            else:      # another page, if there is one: it says itself how much is before it
                q = [j for j, l in enumerate(ls) if j > max([-1] + [i for i, l in enumerate(ls[:-1]) if l[0] == 3]) and l[0] == 6 and l[1].endswith(b" bytes: Ctrl-B")]
                if not q: assert not page[0]; continue      # there was no other page
                q = q[-1]; at = int(ls[q][1].split()[3]); assert ls[q][1] == b"%d lines before, %d bytes: Ctrl-B" % (lines(f[:at]), at), ("false page", ls[q], c)
            for bar, t, e in ls[q + 1:-1]:
                assert not left, ("nothing between two pages", c)
                if bar == 6: left = t
                else: assert bar == 4, ls; got += t + (b"" if e == "%" else b"\n")
            rest = f[at + len(got):]; want = b"%d more lines, %d bytes: Ctrl-F" % (lines(rest), len(rest)) if rest else b""; assert f[at:].startswith(got) and left == want, ("false file", at, got, left, want, c)
            if k[i - 1] == 6: assert at in (page[0], page[0] + len(page[1]) or f.index(b"\n") + 1, page[0] + f[page[0]:].find(b"\n") + 1) and (at > page[0] or not f[page[0] + len(page[1]):].partition(b"\n")[2] or page[1]), ("a page left out", page, at, c)      # nothing is left out but a line that is higher than a page
            page = at, got
def spec(cs):
    q = "".join(f"{bytes([c, r, len(fs)]).hex()}\n" + "".join(f"{n.encode().hex()}\n{b.hex()}\n" for n, b in fs.items()) + k.hex() + "\n" for c, r, fs, k in cs)
    r = subprocess.run([O + "/spec"], input=q, capture_output=True, text=True); assert r.returncode == 0, r.stderr; return [list(map(int, l.split())) for l in r.stdout.split("\n")[:-1]]
# the specification as a program: Lean's own compiler, much faster than its interpreter. Only made again if something in it is new
def build():
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Hex": L, "Sha256": L, "Cmp": L, "Du": L, "Session": O, "Spec": H}; E = {**os.environ, "LEAN_PATH": L}
    s = open(L + "/Session.lean").read(); at = "def Line.size : "; assert s.count(at) == 1; s = s.replace(at, open(H + "/quick.lean").read() + at)
    if not os.path.exists(O + "/Session.lean") or open(O + "/Session.lean").read() != s: open(O + "/Session.lean", "w").write(s)
    if os.path.exists(O + "/spec") and all(os.path.getmtime(f"{d}/{m}.lean") < os.path.getmtime(O + "/spec") for m, d in src.items()): return
    def one(m): subprocess.run(["lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-c", f"{O}/{m}.c", f"{m}.lean"], cwd=src[m], env=E, check=True); subprocess.run([lean + "/leanc", "-O1", "-c", "-o", f"{O}/{m}.o", f"{O}/{m}.c"], check=True)
    with ThreadPoolExecutor(3) as p: list(p.map(one, src))
    subprocess.run([lean + "/leanc", "-o", O + "/spec", *(f"{O}/{m}.o" for m in src)], check=True)
if __name__ == "__main__":
    build()
    C = [case(i) for i in range(N)] + list(limits()) + list(large()) + list(tall()) + list(beside()) + list(each()) + list(bytes_()); N = len(C); J = os.cpu_count()
    with ThreadPoolExecutor(2 * J) as p: b = [None] * N; parts = [p.submit(spec, C[j::J]) for j in range(J)]; a = list(p.map(ours, C)); parts = [q.result() for q in parts]
    for j in range(J): b[j::J] = parts[j]
    for c, x, y in zip(C, a, b):
        if x != y: i = next(i for i, (p, q) in enumerate(zip(x, y)) if p != q); sys.exit(f"BAD  after key {i} of {c[3][:i]!r} on {c[0]} x {c[1]}, files {c[2]}")
    print(f"ok   {N} sessions, {sum(map(len, a))} pictures: the compiled programs show what the specification says; two of three sessions hostile, and a reader of the cells alone is not deceived")
