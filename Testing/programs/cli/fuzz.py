#!/usr/bin/env python3
"""fuzz.py BINDIR [N] [SEED]: every tool built by build.sh against the GNU program it copies, on N random inputs each (bytes, exit status). Exit 1 at the first difference, with the input.
Inputs: random bytes, text over few letters (many matches), lines without a last newline, empty, up to 200 KB; words of 0 to 6 characters. Not tried: words that start with `-`. UNPROVEN test glue."""
import multiprocessing, os, random, re, subprocess, sys
D = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 500; SEED = sys.argv[3] if len(sys.argv) > 3 else "1"; R = random.Random()
E = dict(os.environ, LC_ALL="C")
def sh(a, i): p = subprocess.run(a, input=i, capture_output=True, env=E); return p.stdout, p.returncode
def data():
    k = R.choice([0, 1, 2, 5, 30, 200, 2000]) if R.random() < .97 else R.choice([20000, 200000])
    a = R.choice([bytes(range(256)), b"ab\n", b"abc \n", b"aAzZmMnN09\n\0", b"foo bar\n", b"\n", b"a\n"])
    return bytes(R.choices(a, k=k))
def word(): return "".join(R.choices(R.choice(["ab", "abc fo", "azAZ09 ."]), k=R.randint(0, 6))) 
one = lambda: R.choice("abcmzAZ09 .")
T = {"cat": (lambda: [], lambda a: ["cat"]), "echo": (lambda: [word() for _ in range(R.randint(0, 6))], lambda a: ["/bin/echo"] + a),
     "upper": (lambda: [], lambda a: ["tr", "a-z", "A-Z"]), "rot13": (lambda: [], lambda a: ["tr", "A-Za-z", "N-ZA-Mn-za-m"]),
     "tr1": (lambda: [one(), one()], lambda a: ["tr"] + a), "lines": (lambda: [], lambda a: ["wc", "-l"]), "head1": (lambda: [], lambda a: ["head", "-n", "1"]),
     "bytesrev": (lambda: [], None), "grep": (lambda: [word()], lambda a: ["grep", "-aF", "-e"] + a),
     "glob": (lambda: [word()], lambda a: ["grep", "-ae", re.sub(r"[][\\.^$]", r"\\\g<0>", a[0]).replace("*", ".*").replace("?", ".")]),
     "headn": (lambda: [str(R.choice([0, 1, 2, 3, 10, 100, 10**6])).zfill(R.randint(1, 3))], lambda a: ["head", "-n", a[0]]), "uniq": (lambda: [], lambda a: ["uniq"])}
have = sorted(f[:-5] for f in os.listdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tools")))
assert have == sorted(T), (have, sorted(T))
def cut(i):  # a word for grep: half the time a piece of the text
    p = R.randrange(len(i) + 1); w = i[p:p + R.randint(1, 5)]
    return w.decode() if R.random() < .5 and w.isascii() and not set(w) & {0, 10} and w[:1] != b"-" else word()
def one_tool(t):
    args, gnu = T[t]; full = 0; R.seed(SEED + t)
    for k in range(N):
        i = b"" if t == "echo" else data(); a = [cut(i)] if t in ("grep", "glob") else args(); a = ["".join(R.choices([c, "*", "?", c + "*"], [6, 1, 2, 1])[0] for c in a[0])] if t == "glob" else a; me = sh([f"{D}/{t}"] + a, i); ref = sh(gnu(a), i) if gnu else (i[::-1], 0); full += len(ref[0]) > 0
        assert me == ref, f"{t} {a} on {i[:300]!r}: {me[0][:200]!r} {me[1]}, GNU: {ref[0][:200]!r} {ref[1]}"
    assert full > N // 4, (t, full); return f"{t}: {N} runs equal, {full} with output"
if __name__ == "__main__":
    with multiprocessing.Pool(os.cpu_count()) as p:
        for r in p.imap(one_tool, T): print(r, flush=True)
