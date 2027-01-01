#!/usr/bin/env python3
"""patchtree.py OUT [N] [SEED]: `patch` on a text for several files (the launcher's part of patch, not proved), on random trees:
`diff -ruN` and `git diff` texts. The tree after ours is the tree after GNU patch; with one file spoilt, ours changes nothing."""
import os, random, shutil, subprocess, sys, tempfile
P = os.path.abspath(sys.argv[1]) + "/patch"; N = int(sys.argv[2]) if len(sys.argv) > 2 else 500; R = random.Random(sys.argv[3] if len(sys.argv) > 3 else "1")
E = {**os.environ, "LC_ALL": "C", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null"}
LINES = [b"a\n", b"b\n", b"c\n", b"x y\n", b"-- minus\n", b"++ plus\n", b"@@ -1 +1 @@\n", b"\n", b"--- z\n", b"+++ z\n"]
def content():
    t = b"".join(R.choice(LINES) for _ in range(R.choice([1, 2, 3, 8, 20])))
    return t[:-1] if R.random() < .15 and len(t) > 1 else t
def changed(t):
    l = t.splitlines(True)
    for _ in range(R.choice([1, 1, 2, 4])):
        k = R.randrange(len(l) + 1); l[k:k + R.randrange(3)] = [R.choice(LINES) for _ in range(R.randrange(3))]
    return b"".join(x if x.endswith(b"\n") or k == len(l) - 1 else x + b"\n" for k, x in enumerate(l)) or b"q\n"
def write(root, tree):
    os.makedirs(root, exist_ok=True)
    for n, t in tree.items():
        os.makedirs(os.path.dirname(os.path.join(root, n)) or root, exist_ok=True); open(os.path.join(root, n), "wb").write(t)
def read(root):
    return {os.path.relpath(os.path.join(d, f), root): open(os.path.join(d, f), "rb").read() for d, _, fs in os.walk(root) for f in fs}
def sh(a, cwd, i=b""): return subprocess.run(a, cwd=cwd, input=i, capture_output=True, env=E, timeout=20)
counts = {"applied": 0, "spoilt, nothing changed": 0, "-R": 0}
for case in range(N):
    flat = R.random() < .2  # without -p only the last part of a name counts
    names = R.sample(["x", "y", "z", "w"] if flat else ["x", "y", "d/x", "d/e/f", "g/h", "d/z"], R.choice([1, 2, 3, 4]))
    a, b = {}, {}
    for n in names:
        k = R.random()
        if k < .15: b[n] = content()            # new
        elif k < .3: a[n] = content()           # removed
        else:
            a[n] = content(); b[n] = changed(a[n]) if R.random() < .9 else a[n]
    if a == b: continue
    with tempfile.TemporaryDirectory() as d:
        git = R.random() < .5; ctx = R.choice(["-U3", "-U3", "-U1"])
        if git:
            g = os.path.join(d, "g"); write(g, a)
            for c in (["init", "-q"], ["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "a"]): assert sh(["git"] + c, g).returncode == 0
            for n in a: os.remove(os.path.join(g, n))
            write(g, b); assert sh(["git", "add", "-A"], g).returncode == 0
            text = sh(["git", "diff", "--cached", "--no-renames", "--no-prefix" if flat else "--default-prefix", ctx], g).stdout
        else:
            write(os.path.join(d, "a"), a); write(os.path.join(d, "b"), b); text = sh(["diff", "-ruN", ctx, "a", "b"], d).stdout
        back = R.random() < .3
        start, goal = (b, a) if back else (a, b)
        opts = ([] if flat else ["-p1"]) + (["-R"] if back else []) + (["-s"] if R.random() < .3 else [])
        if R.random() < .25 and (old := [n for n in start if n in goal and start[n] != goal[n]]):
            spoilt = {**start, R.choice(old): b"nothing of it\n"}
            write(os.path.join(d, "s"), spoilt); r = sh([P] + opts, os.path.join(d, "s"), text)
            assert r.returncode == 1 and read(os.path.join(d, "s")) == spoilt and r.stderr.count(b"\n") == 1, (case, opts, text, r)
            counts["spoilt, nothing changed"] += 1; continue
        write(os.path.join(d, "ours"), start); write(os.path.join(d, "gnu"), start)
        if R.random() < .5: open(os.path.join(d, "p"), "wb").write(text); me = sh([P] + opts + ["-i", "../p"], os.path.join(d, "ours"))
        else: me = sh([P] + opts, os.path.join(d, "ours"), text)
        ref = sh(["patch", "-F0", "-f", "--binary", "--no-backup-if-mismatch"] + opts, os.path.join(d, "gnu"), text)
        assert ref.returncode == 0, (case, opts, text, ref)
        assert me.returncode == 0 and me.stderr == b"" and read(os.path.join(d, "ours")) == read(os.path.join(d, "gnu")) == goal, (case, opts, git, text, me, read(os.path.join(d, "ours")), goal)
        counts["applied"] += 1; counts["-R"] += back
# refused with status 2, one line, nothing changed
H = "--- x\n+++ x\n@@ -1 +1 @@\n-a\n+b\n"
for opts, text in [([], "1c1\n< a\n---\n> b\n"), ([], H + H), ([], "diff --git a/x b/y\nsimilarity index 100%\nrename from x\nrename to y\n"),
        ([], H + "diff --git a/w b/w\nold mode 100644\nnew mode 100755\n"), (["-p0"], H.replace(" x\n", " ../x\n")), ([], H + "Binary files a/w and b/w differ\n"),
        ([], H[:-3]), ([], H + "--- nothere\n+++ nothere\n@@ -1 +1 @@\n-a\n+b\n"), ([], H + "@@ junk\n"), (["-n"], H), ([], "")]:
    with tempfile.TemporaryDirectory() as d:
        write(os.path.join(d, "t"), {"x": b"a\n"}); r = sh([P] + opts, os.path.join(d, "t"), text.encode())
        assert r.returncode == 2 and r.stderr.count(b"\n") == 1 and read(os.path.join(d, "t")) == {"x": b"a\n"}, (opts, text, r)
        counts["refused"] = counts.get("refused", 0) + 1
# `patch FILE < p`, in place, normal and unified
for case in range(N // 2):
    a = content(); b = changed(a); form = R.choice([[], ["-U3"], ["-U1"]]); back = R.random() < .3; opts = (["-R"] if back else []) + (["-s"] if R.random() < .3 else [])
    with tempfile.TemporaryDirectory() as d:
        write(d, {"a": a, "b": b}); text = sh(["diff"] + form + ["a", "b"], d).stdout
        if not text: continue
        start, goal = (b, a) if back else (a, b)
        for w in ("ours", "gnu"): write(os.path.join(d, w), {"f": start}); os.chmod(os.path.join(d, w, "f"), 0o750)
        me = sh([P] + opts + ["f"], os.path.join(d, "ours"), text)
        ref = sh(["patch", "-F0", "-f", "--binary", "--no-backup-if-mismatch"] + opts + ["f"], os.path.join(d, "gnu"), text)
        assert ref.returncode == 0 and me.returncode == 0 and me.stderr == b"" and read(os.path.join(d, "ours")) == read(os.path.join(d, "gnu")) == {"f": goal}, (case, opts, form, text, me, ref)
        assert os.stat(os.path.join(d, "ours", "f")).st_mode & 0o7777 == 0o750
        counts["in place"] = counts.get("in place", 0) + 1
# names from a stranger: refused, and nothing is written inside the folder or outside it, although the first file of the text fits
def state(root):
    return sorted((os.path.relpath(os.path.join(d, f), root), os.path.islink(os.path.join(d, f)), None if os.path.islink(os.path.join(d, f)) else open(os.path.join(d, f), "rb").read()) for d, ds, fs in os.walk(root) for f in fs + [x for x in ds if os.path.islink(os.path.join(d, x))])
def edit_of(n): return f"--- {n}\n+++ {n}\n@@ -1 +1 @@\n-a\n+b\n"
def new_of(n): return f"--- /dev/null\n+++ {n}\n@@ -0,0 +1 @@\n+b\n"
for k, bad in enumerate([edit_of("../out/x"), new_of("../out/new"), edit_of("OUT/x"), new_of("OUT/new"), edit_of("d/../../out/x"), edit_of("l/x"), new_of("l/new"), new_of("l/sub/new"),
        edit_of("fl"), new_of("dang"), edit_of("d"), new_of("y/z"), new_of("n") + new_of("n/m"), edit_of("y") + edit_of("./y"), new_of("ro/new")]):
    for opts in (["-p0"], []) if k >= 8 else (["-p0"],):
        with tempfile.TemporaryDirectory() as d:
            write(os.path.join(d, "out"), {"x": b"a\n"}); write(os.path.join(d, "in"), {"y": b"a\n", "d/e": b"a\n"}); os.mkdir(os.path.join(d, "in/ro"), 0o555)
            for to, name in (("../out", "l"), ("../out/x", "fl"), ("../out/new", "dang")): os.symlink(to, os.path.join(d, "in", name))
            text = (edit_of("y") if not bad.startswith("--- y") else "") + bad.replace("OUT", os.path.join(d, "out")); before = state(d)
            r = sh([P] + opts, os.path.join(d, "in"), text.encode())
            if "ro/" in bad and os.geteuid() == 0: continue  # root may write everywhere
            if not opts and k >= 8 and r.returncode == 0: assert state(os.path.join(d, "out")) == [("x", False, b"a\n")], (text, r); continue  # without -p the last part of the name is another file
            assert r.returncode == 2 and r.stderr.count(b"\n") == 1 and state(d) == before, (opts, text, r, state(d))
            counts["unsafe, refused"] = counts.get("unsafe, refused", 0) + 1
with tempfile.TemporaryDirectory() as d:  # a hard link to a file outside is not written through
    write(d, {"out": b"a\n"}); os.mkdir(os.path.join(d, "in")); os.link(os.path.join(d, "out"), os.path.join(d, "in", "x"))
    assert sh([P], os.path.join(d, "in"), edit_of("x").encode()).returncode == 0 and read(d) == {"out": b"a\n", "in/x": b"b\n"}
# a piece of a context patch whose two blocks disagree: status 2, the file stays
for new in ("  a\n! X\n  d\n", "  a\n  c\n! X\n", "  a\n+ X\n  c\n", "  a\n  b\n  c\n"):
    with tempfile.TemporaryDirectory() as d:
        write(d, {"f": b"a\nb\nc\nd\n"}); r = sh([P, "f"], d, ("***************\n*** 1,3 ****\n  a\n! b\n  c\n--- 1,3 ----\n" + new).encode())
        assert r.returncode == 2 and read(d) == {"f": b"a\nb\nc\nd\n"}, (new, r)
        counts["blocks disagree, refused"] = counts.get("blocks disagree, refused", 0) + 1
print(counts)
