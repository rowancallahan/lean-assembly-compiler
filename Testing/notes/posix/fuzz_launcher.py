#!/usr/bin/env python3
"""fuzz_launcher.py OUT [N] [SEED]: what the launcher adds (file operands for stdin-only tools, `--`, files that cannot be
read) against the real tool. Two of three cases have something hostile: a missing file, a directory, `-` twice, a file
without a last newline, an empty one, a name that looks like an option behind `--`. Compared: stdout, and the status
(exactly for grep and cmp, else only zero or not), and that a failing run of ours says something on stderr."""
import os, random, shutil, subprocess, sys, tempfile

out = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
R = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
ENV = {"LC_ALL": "C", "POSIXLY_CORRECT": "1", "PATH": "/usr/bin:/bin"}
# tool: option lists it may get, and the most files it takes here
TOOLS = {"cut": ([["-b", "1-2"], ["-c2"], ["-f", "1", "-d", "a"], ["-f2", "-s"]], 3), "expand": ([[], ["-t4"]], 3),
         "fold": ([[], ["-w", "3"], ["-b", "-s", "-w2"]], 3), "head": ([[], ["-n", "2"], ["-c3"]], 3), "nl": ([[], ["-ba"]], 3),
         "od": ([[], ["-An", "-tx1"], ["-c"]], 3), "sort": ([[], ["-r"], ["-u"]], 3), "strings": ([[], ["-n", "2"]], 1),
         "tail": ([[], ["-n", "2"], ["-c3"], ["-n", "+2"]], 1), "unexpand": ([["-a"], []], 1), "uniq": ([[], ["-c"], ["-d"], ["-u"]], 1),
         "cat": ([[]], 3), "wc": ([[], ["-l"], ["-c"]], 3), "cksum": ([[]], 3), "grep": ([["a"], ["-c", "a"], ["-q", "a"], ["-s", "a"], ["-l", "a"], ["-v", "-n", "b"], ["-h", "a"]], 3)}
EXACT = {"grep", "cmp"}

def data(text=False):
    a = R.choice([b"ab\n", b"aaa b\t\n", b"abc\n\n", b"a"] + ([] if text else [bytes(range(256))]))
    return bytes(R.choices(a, k=R.choice([0, 1, 2, 5, 30, 200])))

bad = shown = 0
for k in range(N):
    tool = R.choice(list(TOOLS)); opts, most = TOOLS[tool]; opts = R.choice(opts)
    hostile = k % 3 != 0
    d = tempfile.mkdtemp(); os.mkdir(d + "/d")
    # text only: grep says "binary file matches" otherwise, and GNU wc counts only words with a visible character
    files = {n: data(tool in ("grep", "wc")) for n in ("x", "y", "-z")}
    for n, b in files.items():
        open(os.path.join(d, n), "wb").write(b)
    pool = ["x", "y"] + (["nofile", "d", "-", "-z"] if hostile else [])
    ops = [R.choice(pool) for _ in range(R.randint(0, most))]
    dashes = ["--"] if hostile and R.random() < .3 else []
    if "-z" in ops and not dashes:
        dashes = ["--"]
    if tool == "strings":
        ops = [o for o in ops if o != "-"]      # GNU reads `-` as the option -a here; POSIX leaves it open
    if ops.count("-") > 1:
        ops = ["-"]
    args = opts + dashes + ops
    i = data(tool in ("grep", "wc"))
    res = [subprocess.run([p] + args, input=i, capture_output=True, cwd=d, env=ENV, timeout=20)
           for p in (os.path.join(out, tool), shutil.which(tool, path=ENV["PATH"]))]
    shutil.rmtree(d)
    a, b = res
    # known differences, not ours to copy: after an operand that cannot be read GNU od repeats bytes of its buffer; GNU grep
    # counts a directory as a file with 0 lines
    if (tool == "od" and {"nofile", "d"} & set(ops)) or (tool == "grep" and "d" in ops):
        b = subprocess.CompletedProcess(b.args, b.returncode, a.stdout, b.stderr)
    # wc pads to 7 places when an operand is not a regular file; we only know that it could not be read
    if tool == "wc" and "d" in ops and a.stdout.split() == b.stdout.split():
        b = subprocess.CompletedProcess(b.args, b.returncode, a.stdout, b.stderr)
    # nl: before a line without number GNU writes blanks of the width of number and separator; the standard writes none
    if tool == "nl":
        b = subprocess.CompletedProcess(b.args, b.returncode, b"".join(b"\n" if l == b" " * 7 + b"\n" else l for l in b.stdout.splitlines(True)), b.stderr)
    status = a.returncode == b.returncode if tool in EXACT else (a.returncode == 0) == (b.returncode == 0)
    silent = a.returncode > (1 if tool in EXACT else 0) and not a.stderr and not (tool == "grep" and "-s" in opts)
    if a.stdout != b.stdout or not status or silent:
        bad += 1
        if shown < 12:
            shown += 1
            at = next((j for j in range(min(len(a.stdout), len(b.stdout))) if a.stdout[j] != b.stdout[j]), min(len(a.stdout), len(b.stdout)))
            print(tool, args, "stdin", i[:30], {n: files[n][:30] for n in ops if n in files}, "\n  ours", a.returncode, a.stdout[at:at + 60], a.stderr[:80], "\n  real", b.returncode, b.stdout[at:at + 60])
print(f"{N} runs, {bad} differ")
sys.exit(bad > 0)
