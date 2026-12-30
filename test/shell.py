#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""shell.py OUTDIR LEANDIR N [SEED]: the draft spec/Shell.lean against the real bash: random scripts, two of three hostile. LEANDIR: where check.sh was.
What the draft accepts must do the same in bash: the same tools with the same words and the same input, in the same order, and the same status in the end. If it wants another line, bash must be at the end of the file too early as well. What it refuses is only counted. A directory after `<` is opened by bash, and then the tool fails; the stubs do it too. UNPROVEN test glue."""
import collections, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1
H = os.path.dirname(os.path.abspath(__file__)); SPEC = os.environ.get("SHELL_SPEC", H + "/../spec/Shell.lean")
STUB = "".join("p%d() { [ -d /dev/stdin ] && return 1; local w r=; for w; do r+=\"${#w}:$w,\"; done; IFS= read -r -d '' w; printf '%d[%%s]%%s:%%s,\\n' \"$r\" \"${#w}\" \"$w\"; return %d; }\n" % (k, k, k) for k in (0, 1, 2, 7))
NAMES = [b"a.txt", b"b.txt", b"B.TXT", b".c.txt", b"a b.txt", b"*.txt", b"*", b"?", b"-n", b"-F", b"-N5", b"--", b"d/-F", b"'", b'"', b"$x", b"\\x", b"a\nb", b"\xff.txt", b"\xc3\xa9.txt", b"if", b"done", b";", b"~", b"#a", b"[ab]", b"{a,b}", b"d/e.txt", b"d/a b", b"d/.h", b"d/*", b"d/f/g.txt"]
def word(R, vs, deep=0):
    q = lambda: "".join(R.choice(["a", "b", " ", "  ", "*", "?", ";", "|", "&", "<", "'" , "#", "~", "[", "]", "{", "}", "(", ")", "\n", "x=1", "if", "-n", "=", "/", ".txt", ">", ","]) for _ in range(R.randrange(5)))
    f = [lambda: R.choice(["a", "b", "ab", "a.txt", "-n", "x=1", "=", "d/e.txt", "/", ".", "..", "a,b", "%1", "+", "@", "^", ":", "12", "2", "if", "then", "fi", "done", "do", "in", "nix"]),
         lambda: R.choice(["*", "?", "*.txt", "?.txt", "*a*", "d/*", ".*", "??*", "*.TXT", "a*b*", "nix*", "-*", "d/.*", "**", "./*", "*b"]), lambda: "'" + q().replace("'", "") + "'", lambda: '"' + q().replace('"', "") + '"',
         lambda: '"' + "".join(R.choice(([f"${v}", f"${{{v}}}"] if vs else []) + ["$?", "a", " ", "*", "/"]) for v in R.choices(vs or ["?"], k=R.randrange(1, 4))) + '"']
    if R.random() < .2: return "".join(R.choice([f[0], f[2]] + [lambda: f'"${R.choice(vs)}"'] * 2 * bool(vs))() for _ in range(R.choice([0, 0, 1]))) + f[1]() + R.choice(["", "", "'b'", "b", "?", "*", "' '*"])      # with a star
    return "".join(R.choice(f if R.random() < .05 else [f[0], *f[2:]])() for _ in range(R.choice([1, 1, 1, 1, 2, 3])))
def simple(R, vs): return " ".join([R.choice(["p0", "p0", "p1", "p2", "p7"])] + [word(R, vs) for _ in range(R.choice([0, 1, 1, 2, 3]))] + ([R.choice(["< ", "<"]) + R.choice(["a.txt", "b.txt", "'a b.txt'", "nix", '"$x"' if "x" in vs else "a.txt", "d/e.txt", "d"])] if R.random() < .2 else []))
def script(R, vs, deep=0):
    sep = lambda: R.choice(["; ", ";", "\n", " ; ", "\n\n", ";\n"]); nl = lambda: R.choice([" ", " ", "\n", " \n\n"])
    def one():
        k = R.random()
        if k < .55 or deep > 1: return R.choice([" | ", "|", " |\n"]).join(simple(R, vs) for _ in range(R.choice([1, 1, 1, 2, 3])))
        if k < .65: v = R.choice(["x", "y", "x1", "a_b"]); s = f"{v}={word(R, vs)}"; vs.append(v); return s
        if k < .85: s = f"if{nl()}{script(R, vs, deep + 1)}{sep()}then{nl()}{script(R, vs, deep + 1)}"; s += "".join(f"{sep()}elif {script(R, vs, deep + 1)}{sep()}then {script(R, vs, deep + 1)}" for _ in range(R.choice([0, 0, 1]))); return s + (f"{sep()}else{nl()}{script(R, vs, deep + 1)}" if R.random() < .5 else "") + sep() + "fi"
        v = R.choice(["x", "y", "f"]); w = " ".join(word(R, vs) for _ in range(R.choice([0, 1, 2, 3]))); vs.append(v); return f"for {v} in {w}{sep()}do{nl()}{script(R, vs, deep + 1)}{sep()}done"
    return sep().join("".join((R.choice([" && ", " || ", "&&", " ||\n"]) if j else "") + one() for j in range(R.choice([1, 1, 1, 2, 3]))) for _ in range(R.choice([1, 1, 2, 3]) if deep < 1 else R.choice([1, 1, 2])))
BAD = ["$x", "$(p0)", "`p0`", "\\", "&", ">", ">>", "2>", "2<", "<<", "<<<", "<(", "(", ")", "{", "}", "[", "[[", "!", "#", "~", "$'a'", "$1", "$", '"$1"', '"$(p0)"', '"\\a"', '"`"', '"${x:-a}"', '"${#x}"', '"$X"', '"$_"', ";;", "|&", "&&&", "|||", "if", "then", "elif", "else", "fi", "for", "do", "done", "in", "while", "until", "case", "esac", "select", "function", "time", "eval", "source", ".", "exec", "exit", "cd", "x=", "X=1", "x+=1", "x=1 p0", "PATH=", "IFS=", "'", '"', "|", "||", "&&", ";", "\n", "<", " ", "''", '""', '"p0"', "p0x", "p", "= ", "\t", "\r"]
# each of these means something in bash that we do not want, or not yet: refused, never run in another way
REFUSED = ["p0 ~", "x=~", "x=a:~", "p0 a=~", "p0 a:~/b", "p0 $x", "x=1; p0 $x", "p0 $(p1)", "p0 \"$(p1)\"", "p0 `p1`", "p0 \"`p1`\"", "p0 $((1+1))", "p0 \\a", "p0 \"\\\"\"", "p0 > a.txt", "p0 >> a.txt", "p0 2> a.txt", "p0 &> a.txt", "p0 &", "p0 |& p1", "p0 << a", "p0 <<< a", "p0 0< a.txt", "p0 < a.txt < b.txt", "p0 < *.txt", "p0 <(p1)", "(p0)", "{ p0; }", "! p0", "p0 # a", "p0 ~", "p0 ~/a", "x=~", "p0 [ab]", "p0 {a,b}", "p0 $'a'", "p0 \"$1\"", "p0 \"$HOME\"", "p0 \"$x\"", "p0 \"${x:-a}\"", "p0 \"a$\"", "p0 \"a!\"",
    "while p0; do p1; done", "until p0; do p1; done", "case a in a) p0;; esac", "select x in a; do p0; done", "function f { p0; }", "f() { p0; }", "time p0", "x=1 p0", "x+=1", "X=1", "PATH=", "IFS=a", "x=1 | p0", "for X in a; do p0; done", "for x; do p0; done", "for x in a; do p0; done | p1", "if p0; then p1; fi < a.txt", "eval p0", "source a.txt", ". a.txt", "exec p0", "exit", "cd d", "./a.txt", "a.txt", "d/e.txt", "x=p0; \"$x\"", "*", "p? a", "'p0 a'", "if p0; then p1; fi p0", "p0;; p1", "; p0", "| p0", "&& p0", "p0; fi", "if; then p0; fi", "for x in a; do done", "p0 */a", "p0 *\"$?\"", "break", "export x=1", "alias p0=p1", "coproc p0", "'if' p0; then p0; fi", '"if" p0; then p0; fi', "x''=a", "for x in'' a; do p0; done", "for 'x' in a; do p0; done", "p0 | x=1", "p0\t1", "p0 \xc3\xa9"]
WANTS = ["p0 |", "p0 &&", "p0 ||\n", "if p0", "if", "if p0;", "if p0; then", "if p0; then p1", "if p0; then p1; else", "if p0; then p1; elif p2", "for x in a b", "for x in a; do", "for x in a; do p0", "p0 'a", "p0 \"a", "p0 'a\n\n", "for x in a; do if p0; then p1; fi", "p0 | p1 |", "if p0; then p0; 'fi'"]      # a line more is wanted
GOES = ["", "\n \n", "p0 \"$?\"", "x=\"$?\"; p0 \"$x$?\"", "p0 | p0 \"$?\"", "for x in \"$?\"; do p0 \"$x\"; done", "p0", "p0 a*", "for f in d/*; do p0 \"$f\" a; done", "p0 ./*", "\n\np0\n", "'p0' a", "x=1", "x=", "p0;", "if p0; then p1; fi", "for x in; do p0; done", "for x in a b; do p0 \"$x\"; done; p1 \"$x\"", "p0 if then fi", "p1 && p0 || p2; p0 \"$?\"", "p0 a.t* d/*", "if p1; then p0; elif p0; then p2; else p7; fi", "p0 | p1 < a.txt | p2 '$x' \"'\""]      # and these go: too much refused is a mistake too
# each of these goes on in bash; here a limit stops it, and what it did before is the same
MANY = " ".join(str(i) for i in range(32))
STOPS = ["p0 *", "p1; p0 a | p0 -*", "for f in *; do p0 \"$f\"; done", "p0 a; p0 ?F", "p0;" * 1001, "p0; " * 999 + "p0 | p0", f"for x in {MANY}; do for y in {MANY}; do p0 \"$x$y\"; done; done", "x=abcdefghij; p0; for y in " + "a " * 16 + "; do x=\"$x$x\"; done; p1",
    "x=" + "a" * 700 + "; p0; for y in " + "a " * 9 + "; do p0 " + "\"$x\" " * 100 + "; done", f"p0; for x in {MANY}; do for y in {MANY}; do for z in {MANY}; do for a in {MANY}; do b=1; done; done; done; done; p1", "p0 | p0;" * 500 + "p0", "p0; for y in a; do " + "; ".join("b" * 5900 + "cdefg"[i] + "=\"$y$y\"" for i in range(5)) + "; x=" + "a" * 14 + "; for y in " + "a " * 12 + "; do x=\"$x$x\"; done; done; p1"]      # a name -F is there
WHY = ["begins with -"] * 4 + ["1000 tools"] * 3 + ["variables", "too many words", "too much work", "1000 tools", "variables"]; assert len(WHY) == len(STOPS)
FIXED = [(t, "no") for t in REFUSED] + [(t, "more") for t in WANTS] + [(t, "ok") for t in GOES + ["az=a; for zz9_ in z Z 0 9; do p0 \"$az${zz9_}\"; done", "p0;" * 900, "p0; " * 998 + "p0 | p0", "if p0; then " * 300 + "p1" + "; fi" * 300]] + [("p0;" * 4100, "no"), ("p0 '" + "a" * 60000 + "'", "no"), ("p0 '" + "a" * 59994 + "'", "ok")] + [(t, "stop") for t in STOPS]
def case(i):
    R = random.Random(f"{SEED}/{i}"); s = script(R, []); k = i % 3
    if k:      # hostile: something else at any place, a piece cut out or doubled, or the end cut off
        for _ in range(R.choice([1, 1, 2, 3])):
            a = R.randrange(len(s) + 1); b = min(len(s), a + R.randrange(1, 9)); s = R.choice([s[:a] + R.choice(BAD) + s[a:], s[:a] + " " + R.choice(BAD) + " " + s[a:], s[:a] + s[b:], s[:b] + s[a:], s[:a], s[:a].rstrip()])
    minus = R.random() < .3; fs = {n: R.choice([b"", b"x\n", b"$x `a`", b"a\nb", b"  "]) for n in NAMES if R.random() < .6 and (minus or n[:1] != b"-")}; return s.encode() + b"\n", fs
def paths(fs):      # all that is there: / as it is, and p/w for the directory in which bash runs
    a = {b"/" + os.fsencode(n) + b"/": b"" for n in os.listdir("/")}; f = {b"p/w/" + n: b for n, b in fs.items()}
    return {**a, b"p/": b"", b"p/w/": b"", **f, **{b"/".join(n.split(b"/")[:k]) + b"/": b"" for n in f for k in range(2, n.count(b"/") + 1)}}
def bash(c, go=True):
    s, fs = c
    with tempfile.TemporaryDirectory() as d:
        d += "/w"; os.mkdir(d)
        for n, b in fs.items(): p = d.encode() + b"/" + n; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "wb").write(b)
        x = lambda t, *o: subprocess.run([b"/bin/bash", b"--norc", b"--noprofile", *o, b"-c", t], cwd=d, env={"LC_ALL": "C"}, stdin=subprocess.DEVNULL, capture_output=True, timeout=20)
        check = x(s, b"-n"); r = x(STUB.encode() + b"\n(exit 3)\n" + s) if go and check.returncode == 0 else None      # -n: only read, nothing runs
        return (r.returncode, r.stdout) if r else None, check.stderr, check.returncode
def build():
    D = O + "/shell"; os.makedirs(D, exist_ok=True); lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Hex": L, "Sha256": L, "Cmp": L, "Du": L, "Session": L, "Shell": D, "ShellTape": H + "/../spec", "Shells": H}
    t = open(SPEC).read(); f = os.environ.get("FAULT", " ==> ").split(" ==> "); assert not f[0] or t.count(f[0]) == 1, (f[0], t.count(f[0])); t = t.replace(*f) if f[0] else t; open(D + "/Shell.lean", "w").write(t)
    E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True)
    run("lean", "-Dlinter.all=false", "-o", D + "/Shell.olean", "Shell.lean", c=D)
    def one(m):
        if m[:5] != "Shell" and os.path.exists(f"{D}/{m}.o") and os.path.getmtime(f"{D}/{m}.o") > os.path.getmtime(f"{L}/{m}.lean"): return
        run("lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-c", f"{D}/{m}.c", f"{m}.lean", c=src[m]); run(lean + "/leanc", "-O1", "-c", "-o", f"{D}/{m}.o", f"{D}/{m}.c")
    with ThreadPoolExecutor(4) as p: list(p.map(one, src))
    run(lean + "/leanc", "-o", D + "/spec", *(f"{D}/{m}.o" for m in src)); return D + "/spec"
if __name__ == "__main__":
    exe = build(); N += len(FIXED); C = [(t.encode("latin1") + b"\n", {b"a.txt": b"p7\n", b"-F": b"", b"d/e.txt": b""}) for t, _ in FIXED] + [case(i) for i in range(N - len(FIXED))]
    r = subprocess.run([exe], input="".join(s.hex() + "\n" + "".join(f"{n.hex()}\n{b.hex()}\n" for n, b in paths(fs).items()) + "\n" for s, fs in C), capture_output=True, text=True); assert r.returncode == 0, r.stderr[-500:]
    A = [l.split(" ") for l in r.stdout.split("\n")[:-1]]; T = [a[:2] for a in A]; A = [a[2:] for a in A]; assert len(A) == N, (len(A), N); seen = collections.Counter(); why = collections.Counter()
    for (s, w), a in zip(FIXED, A): assert a[0] == w, ("not as wanted", s, w, a)
    for s, w in zip(STOPS, WHY): a = A[FIXED.index((s, "stop"))]; assert w.encode() in bytes.fromhex(a[3]), ("not as wanted", s[:80], w, bytes.fromhex(a[3]))
    with ThreadPoolExecutor(8) as p: B = list(p.map(lambda c, a: bash(c, a[0] in ("ok", "stop")), C, A))      # what is refused is only read by bash, it does not run
    for c, a, (b, err, bad) in zip(C, A, B):
        seen[a[0]] += 1
        if a[0] == "ok": want = (int(a[1]), bytes.fromhex(a[2][:-1])); assert b == want, ("not as bash", c, "bash", b, err, "ours", want)
        elif a[0] == "stop": o = bytes.fromhex(a[2][:-1]); w = bytes.fromhex(a[3]).decode(); assert not bad and b[1].startswith(o) and int(a[1]) == 2 and ("begins with -" not in w or any(n[:1] == b"-" for n in c[1])), ("not as bash before it stopped", c, b, a); why["stopped: " + w] += 1
        elif a[0] == "more": assert bad, ("bash does not want more", c, b, err); seen["more, bash sees a mistake already"] += not (b"unexpected end of file" in err or b"looking for matching" in err)
        else:
            if bad: assert int(a[1]) == bad or bad == 127 and (b"(" in c[0]), ("not the status that bash has after a line that it cannot read", c, a, bad); seen["no, and bash cannot read it either"] += 1
            why[bytes.fromhex(a[2]).decode("latin1")] += 1
    for l in ("fi", "p0 a )", "p0 | | p1", "if p0; fi", "; p0", "p0 <(else", "p0 $(fi)"):      # and at the prompt of bash: the status that the next line sees. (A mistake inside of <(..) gives 127 with -c, but 2 here)
        x = subprocess.run(["/bin/bash", "--norc", "--noprofile", "-i"], input=f'{l}\necho "=$?"\n'.encode(), env={"LC_ALL": "C"}, capture_output=True, timeout=20); assert b"=2\n" in x.stdout, (l, x)
    assert sum(w[:7] == "stopped" for w in why) == 5, why      # each limit was reached
    assert seen["ok"] > N / 4 and seen["more"] > N / 100, seen
    def compiled(i):      # nano/parse.lean, compiled, on the same texts: with no variable set, and with x and y1
        for old, want in zip((b"\0", b"x\0y1\0\0"), T[i]):
            with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
                open(d + "/i", "wb").write(b"p0\0p1\0p2\0p7\0\0" + old + C[i][0]); p = subprocess.run([O + "/w/nanorun", O + "/w/parse.rv", d + "/i", d + "/o", "1024"], capture_output=True, timeout=60)
                assert p.returncode == 0 and open(d + "/o", "rb").read().hex() == want, ("parse is not as the specification", C[i], old, p.stderr, want)
    if "FAULT" not in os.environ:      # a mistake planted in the specification is for bash to find
        with ThreadPoolExecutor(8) as p: list(p.map(compiled, range(N)))
    print(f"ok   {N} scripts, nano's parse answers as the specification, {dict(seen)}: what is accepted does the same in bash; refused: {dict(why.most_common(12))}; stopped: { {w: n for w, n in why.items() if w[:7] == "stopped"} }")
