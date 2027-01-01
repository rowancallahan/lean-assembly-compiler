#!/usr/bin/env python3
"""test.py OUT [DIR ..]: builds `why` for x86-64 in OUT and tests it (x86-64 only).  UNPROVEN test glue.
1. On every program of accept_pool, of Testing/programs and of the DIRs: `accepted` exactly when B2.bin gives code; else `line N: ..` with a line of the program.
2. One mistake planted in a program that B2.bin accepts: the line is in the declaration with the mistake; and how often it is exactly the line (`first`: the first line that Lean would name).
3. cases.txt: `=== TEXT`, then a program for which `why` must write exactly TEXT.
4. why.sh: the texts for a program that is accepted, one that is refused, 60 of each kind of declaration, too large ones, and when the work memory runs out (a small program with a list that grows until the memory is full stands in for `why`: since lists are freed no short program is known that takes `why` there).
PLANT=line|owner|places|open: a wrong `why` that this test must find.  N: number of planted mistakes (2000), SEED"""
import collections, os, random, re, subprocess, sys
from multiprocessing import Pool
from pathlib import Path
H = Path(__file__).resolve().parent; V = H / "../v2self"; sys.path.insert(0, str(H / "../../scripts"))
from accept_cmp import collect
O = Path(sys.argv[1]).resolve(); O.mkdir(parents=True, exist_ok=True); D = sys.argv[2:]
KINDS = collections.Counter()

def native(code, data):
    env = {k: x for k, x in os.environ.items() if code == "B2.x86" or k != "NANO_ACCEPTED"}      # only the compiler accepts programs: `why` has an output for the refused ones
    p = subprocess.run([O / "sx", O / code, str(len(data) + 1)], input=data, capture_output=True, timeout=600, env=env)
    if p.returncode == 4: assert (code, p.stderr, p.stdout) == ("B2.x86", b"nano: program refused\n", b""), (code, p.stderr[-200:]); return 0, b""      # only the compiler refuses
    m = re.search(rb"status (-?\d+), (\d+) output", p.stderr); assert m, (code, p.stderr[-200:])
    return int(m[1]), p.stdout

def build():
    sh = lambda *a: subprocess.run(a, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    sh("cc", "-O2", V / "run/nanorun.c", "-o", O / "nanorun"); sh("cc", "-O2", V / "run/shim/shim_x86.c", "-o", O / "sx")
    sh("python3", V / "native_x86/build_jx86.py"); sh("python3", H / "build.py", O)
    sh(O / "nanorun", V / "B2.bin", V / "native_x86/jx86_input.txt", O / "jx.bin", "1024")
    for a in ("jx.bin", "../B2"):
        src = V / "B2.bin" if a == "../B2" else O / a
        sh(O / "nanorun", O / "jx.bin", src, O / ("B2.x86" if a == "../B2" else "jx.x86"), "1024")
    t = (O / "why.lean").read_text(); pl = os.environ.get("PLANT")
    if pl:
        a, b = {"line": ("e14 (x : List UInt8) (j : UInt64) : UInt64 := e13 1073741824 x 0 j 1", "e14 (x : List UInt8) (j : UInt64) : UInt64 := e13 1073741824 x 0 j 9"),
                "places": ("let q := if 250 < p then", "let q := if 251 < p then"), "open": ("if e105 o == 0 then 0 else 23", "0"), "owner": ("if bsize o == 0 then 22 else", "if bsize o == 0 then 0 else")}[pl]
        assert t.count(a) == 1, pl; t = t.replace(a, b)
    s, c = native("B2.x86", t.encode()); assert c, "nano refuses why.lean"
    (O / "why.bin").write_bytes(c); (O / "why.x86").write_bytes(native("jx.x86", c)[1])
    print(f"why.bin: {len(c)} bytes, the compiler: {(V / 'B2.bin').stat().st_size}")

def verdict(b):
    s, c = native("B2.x86", b); r, w = native("why.x86", b)
    return s, bool(c), r, w.decode(errors="replace")
def one(f): return verdict(Path(f).read_bytes())
def lineno(w):
    m = re.fullmatch(r"line (\d+): [^\n]+", w); return int(m[1]) if m else None

START = re.compile(r"^(def|structure|inductive)\b", re.M)
def plant(a):
    "one mistake in the text t: (kind, text, line of the mistake, first and last line of its declaration)"
    f, seed = a; r = random.Random(seed); t = Path(f).read_text()
    ds = [m.start() for m in START.finditer(t)] + [len(t)]; k = r.randrange(len(ds) - 1)
    a, b = ds[k], ds[k + 1]; d = t[a:b]; h = re.search(r":=|\n *\|", d); h = h.end() if h else 0
    noc = re.sub(r"--[^\n]*|/-.*?-/", lambda m: re.sub(r"[^\n]", "\x01", m[0]), d, flags=re.S)
    def spots(p): return [m for m in re.finditer(p, noc) if m.start() >= h]
    word = r"(?<![\w.«'])[a-z][\w']*(?![\w'])"; kw = "if then else let have match with fun rd len put bnew bsize bget bset bpush true false some none"
    ks = {"name": lambda: (spots(word), lambda m: "zqx" if m[0] not in kw.split() else None),
          "sign": lambda: (spots(r"[-+*]"), lambda m: r.choice(['"', "?", "\\", "~"])),
          "drop": lambda: (spots(r"[()]|" + word + r"|\d+"), lambda m: ""),
          "double": lambda: (spots(word + r"|\d+"), lambda m: m[0] + " " + m[0]),
          "swap": lambda: (spots(word), lambda m: r.choice([w for w in re.findall(word, d) if w not in ("def", "structure", "inductive")] or ["x"])),
          "number": lambda: (spots(r": UInt64 :="), lambda m: ":="),
          "big": lambda: (spots(r"\b\d+\b"), lambda m: "18446744073709551616"),
          "column": lambda: (spots(r"\n +"), lambda m: r.choice([m[0] + " ", m[0][:-1]])),
          "again": lambda: (spots(r"(?<=then )(?=[^\n]*\bo\b)"), lambda m: "let zq := put o 1; "),
          "percent": lambda: (spots(word), lambda m: m[0] + "%3")}
    n = r.choice(list(ks)); ms, new = ks[n]()
    if not ms: return None
    m = r.choice(ms); w = new(m)
    if w is None or w == m[0]: return None
    p = a + m.start(); u = t[:p] + w + t[a + m.end():]; s, c, q, o = verdict(u.encode())
    ln = lambda i: t.count("\n", 0, i) + 1
    return n, u, ln(p + (n == "column")), ln(a), ln(b - 1), s, c, q, o

if __name__ == "__main__":
    build(); C = [c.split("\n", 1) for c in (H / "cases.txt").read_text().split("=== ")[1:]]; assert len(C) > 20
    wrong = [(w, g) for w, p in C if (g := verdict(p.encode())[3]) != w]
    for w, g in wrong: print(f"  CASE {w}\n   now {g}")
    m = "def m (x : List UInt8) : List UInt8 := put [] (len x)\n"
    for k, w, p in [("accepted", "accepted", m), ("refused", "line 1: `y` is not known here", m.replace("len x", "y")),
                    ("matches", "accepted", "".join(f"def f{i} (a : UInt64) : UInt64 := match a with | 3 => 1 | _ => 7\n" for i in range(60)) + m),
                    ("enums", "accepted", "".join(f"inductive C{i} where\n  | a{i} | b{i}\nderiving DecidableEq\n" for i in range(60)) + m),
                    ("structures and Option", "accepted", "".join(f"structure S{i} where\n  a : UInt64\n  b : UInt64\n" for i in range(60)) + "def g (a : UInt64) : UInt64 := let q : Option UInt64 := some a; match q with | none => 1 | some b => b\n" + m)]:
        (O / "sh.lean").write_text(p); g = subprocess.run([H / "why.sh", O, O / "sh.lean"], capture_output=True, text=True).stdout
        if not g.startswith(w): wrong.append((w, g)); print(f"  why.sh, {k}: {g!r}")
    # too large: more than 250 places in one def, too much text, too much code.  The program with one line less is accepted, so the border is nano's
    lets = lambda n, f="f": f"def {f} (x0 : UInt64) : UInt64 :=\n" + "".join(f"  let x{i} : UInt64 := x{i - 1} + 1\n" for i in range(1, n + 1)) + f"  x{n}\n"; mf = "def m (x : List UInt8) : List UInt8 := put [] (f 1)\n"
    st = "structure P where\n" + "".join(f"  {c} : UInt64\n" for c in "abcde") + "def g (x : UInt64) : P := { a := x, b := x, c := x, d := x, e := x }\n"; sl = lambda n: st + "def f (x : UInt64) : UInt64 :=\n  let p := g x\n" + "  let p := g p.a\n" * n + "  p.a\n" + mf
    tx = 'def t (o : Bytes) : List UInt8 := puts o "abc"\ninductive C where\n  | r | b\n'; tt = lambda n: f'def m (x : List UInt8) : List UInt8 :=\n  puts [] "{"a" * n}"\n'; w = lambda l, f, n: f"line {l}: `{f}` needs {n} places for its variables, "
    deep = lambda n, f="f": f"def {f} (a : UInt64) : UInt64 := " + "(a + " * (n - 1) + "a" + ")" * (n - 1) + "\n"
    long = lambda n: "".join(f"def f{i} (a : UInt64) : UInt64 := " + "+".join(["a"] * 800) + "\n" for i in range(n)) + "def f (a : UInt64) : UInt64 := a\n" + mf
    for k, w, p in [("249 lets", "accepted", lets(249) + mf), ("250 lets", w(1, "f", 251), lets(250) + mf), ("12 structures", "accepted", sl(12)), ("13 structures", w(8, "f", 267), sl(13)), ("texts in front", w(11, "f", 267), tx + sl(13)),
                    ("scopes", w(6, "f", 251), "namespace A1\n" + tx + "\n" + lets(250) + mf + "end A1\n"), ("the second def", w(252, "k", 301), lets(249) + lets(300, "k") + mf), ("text", "accepted", tt(7600)), ("too much text", "line 2: the constant texts of this program are too long", tt(8000)),
                    ("250 values at once", "accepted", deep(250) + mf), ("251 values at once", "line 1: `f` holds 251 values at once in one expression, ", deep(251) + mf), ("251 at once in the third def", "line 5: `k` holds 251 values at once in one expression, ", mf.replace("def m", "def m0").replace("(f 1)", "1") + lets(1) + deep(251, "k") + mf),
                    ("1 MiB", "accepted", m + "\n" * (2**20 - len(m))), ("1 MiB and a byte", "the text is too long: 1 MiB (1048576 bytes) is the most", m + "\n" * (2**20 + 1 - len(m))), ("code", "accepted", long(20)), ("too much code", "the code of this program is longer than 262,143 instructions", long(200))]:
        (O / "sh.lean").write_text(p); g = subprocess.run([H / "why.sh", O, O / "sh.lean"], capture_output=True, text=True); y = verdict(p.encode())
        if not g.stdout.startswith(w) or (k != "too much code" and y[1] != (y[3] == "accepted")): wrong.append((w, g)); print(f"  why.sh, {k}: {g}")
    f = O / "full"; f.mkdir(exist_ok=True); (f / "sx").write_bytes((O / "sx").read_bytes()); (f / "sx").chmod(0o755)
    s, c = native("B2.x86", ("def g : Nat → UInt64 → Buf → Buf\n  | 0, a, o => o\n  | n + 1, a, o => g n a (bpush o a)\ndef m (x : List UInt8) : List UInt8 := put [] (bsize (g 4294967296 1 bnew))\n").encode()); assert c, "the list that fills the memory"
    (f / "why.x86").write_bytes(native("jx.x86", c)[1]); g = subprocess.run([H / "why.sh", f, O / "sh.lean"], capture_output=True, text=True); w = "nano ran out of work memory, "
    if not (g.returncode == 1 and g.stdout.startswith(w)): wrong.append((w, g.stdout)); print(f"  why.sh, out of memory: {g}")
    P = [str(H / "../../programs")] + D
    L = collect([str(H / "../../scripts/accept_pool")] + P); bad = []; J = int(os.environ.get("J", 4)); kinds = collections.Counter(); good = []
    with Pool(J) as p:
        for f, (s, c, r, w) in zip(L, p.imap(one, L, chunksize=8)):
            n = lineno(w); lines = open(f, "rb").read().count(b"\n") + 1
            if (w == "accepted") != c or (not c and not (n and 1 <= n <= lines)): bad.append((f, s, c, r, w))
            kinds[re.sub(r"line \d+|`[^`]*`", "..", w)] += 1
            if c: good.append(f)
        print(f"{len(L)} programs, {len(good)} accepted; `why` says otherwise or gives no line: {len(bad)}")
        for x in bad[:20]: print("  BAD", x)
        for k, v in kinds.most_common(40): print(f"  {v:6} {k}")
        good = [f for f in good if len(START.findall(open(f, encoding='utf-8', errors='replace').read())) > 1]
        r = random.Random(int(os.environ.get("SEED", 1))); T = collections.defaultdict(collections.Counter); out = []
        for i, x in enumerate(p.imap(plant, [(r.choice(good), r.random()) for _ in range(int(os.environ.get("N", 2000)))], chunksize=8)):
            if not x: continue
            n, u, l, a, b, s, c, q, w = x; T[n]["all"] += 1
            if c or w == "accepted":
                T[n]["still accepted"] += 1
                if c != (w == "accepted"): out.append((i, "verdict", x[2:]))
            else:
                g = lineno(w); T[n]["refused"] += 1; T[n]["line"] += g == l; ok = g is not None and a <= g <= b; T[n]["declaration"] += ok
                if not ok: out.append((i, n, x[2:]))
                elif g != l and os.environ.get("SHOW") == n: print(f"  planted in line {l}: {u.splitlines()[l - 1].strip()[:110]}\n     {w}\n     its line: {u.splitlines()[g - 1].strip()[:110]}")
            if out and out[-1][0] == i: (O / f"out{i}.lean").write_text(u)
    print("planted    refused  right line  right declaration")
    for n, c in sorted(T.items()): print(f"  {n:8} {c['refused']:6} {c['line']:8} {c['declaration']:8}")
    for x in out[:25]: print("  OUT", x)
    print(f"test.py: {len(wrong)} of {len(C)} cases changed, {len(bad)} wrong verdicts, {len(out)} planted mistakes not in their declaration"); sys.exit(1 if wrong or bad or out else 0)
