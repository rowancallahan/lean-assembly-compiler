#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""suite.py OUT DIR: the public test suites, after sandbox/build.sh OUT ../nano and gnu/build.sh DIR.
busybox's own testsuite/ (same version): what each `testing` call asks is written down on Linux (testing.sh); a call that is one plain command runs in the sandbox and on Linux. One that needs a shell (pipes, redirections, several commands) or processes counts as "needs the OS".
The One True AWK: its bugs-fixed/*.awk with the outputs it ships, and testdir/t.* and p.* (there Linux says what is right). Its T.* files are shell scripts: not run.
Right = the screen shows what the suite (or, for t.* and p.*, Linux) says. The result: DIR/suite.json and a table. UNPROVEN test glue."""
import collections, glob, json, os, re, shlex, shutil, subprocess, sys, tempfile, time
import run
O, D = map(os.path.abspath, sys.argv[1:3]); H = os.path.dirname(os.path.abspath(__file__))
TS = D + "/src/busybox/testsuite"; NAWK = D + "/src/nawk"

def plain(cmd):
    """-> (words, stdin redirected from `input`) of one plain command, or None"""
    cmd = cmd.strip(); redirect = False
    cmd = re.sub(r"\s+2>&1$", "", cmd)
    if m := re.search(r"\s*<\s*input$", cmd): cmd, redirect = cmd[:m.start()], True
    bare = re.sub(r"'[^']*'", "Q", cmd); bare = re.sub(r'"(\\.|[^"\\$`])*"', "Q", bare); bare = re.sub(r"\\.", "Q", bare)
    if re.search(r"[|;&<>()$`\n*?\[\]{}~'\"]", bare.removeprefix("[ ").removesuffix(" ]")): return None
    return shlex.split(cmd), redirect

def collect(t, applets):
    """the calls of `testing` in busybox's suites for the applets that are there"""
    log = t + "/log"; os.mkdir(log); os.chmod(log, 0o777); links = t + "/links"; os.mkdir(links)
    for a in applets | {"busybox"}: os.symlink(t + "/busybox", f"{links}/{a}")
    flags = ":" + ":".join(re.findall(r"^CONFIG_(\w+)=", open(D + "/src/obj-linux/.config").read(), re.M)) + ":"
    for f in sorted(glob.glob(TS + "/*.tests")):
        a = os.path.basename(f)[:-6]
        if a not in applets: continue
        w = t + "/run." + a; shutil.copytree(TS, w); shutil.copy(H + "/testing.sh", w + "/testing.sh")
        subprocess.run(["chown", "-R", "nobody", w], check=True)
        subprocess.run(["bash", f"./{a}.tests"], cwd=w, env={"PATH": links + ":/usr/bin:/bin", "LOG": log, "APPLET": a, "OPTIONFLAGS": flags, "bindir": D + "/src/obj-linux", "tsdir": w},
                       user="nobody", stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)      # its status counts failed tests: none ran
    return sorted(glob.glob(log + "/c.*"), key=lambda d: (open(d + "/suite").read(), os.stat(d + "/name").st_mtime_ns))

def busybox_cases(t, applets):
    cases, other = [], collections.Counter()
    for d in collect(t, applets):
        suite, name, cmd = (open(f"{d}/{x}").read() for x in ("suite", "name", "cmd")); get = lambda x: open(f"{d}/{x}", "rb").read()
        if os.path.exists(d + "/skip"): other[suite, "switched off in the config"] += 1; continue
        p = plain(cmd)
        if p and p[0][:1] == ["busybox"]: p = (p[0][1:], p[1])
        if not p or not p[0] or p[0][0] not in applets: other[suite, "needs the OS: a shell"] += 1; continue
        words, redirect = p
        files = {os.path.basename(f): open(f, "rb").read() for f in glob.glob(d + "/files/*")}; files["input"] = get("input")
        stdin = files["input"] if redirect else get("stdin")
        if 0 in stdin: other[suite, "needs a 0 byte on standard input"] += 1; continue
        cases.append({"suite": suite, "tool": words[0], "label": f"{suite}: {name}", "prog": "busybox", "words": words, "files": files, "stdin": stdin, "expect": get("want")})
    for f in sorted(glob.glob(TS + "/bc_*.bc")):      # the suite runs these through `diff` and a shell; here directly, with the same files
        r = f[:-3] + "_results.txt"; n = os.path.basename(f)
        if os.path.exists(r) and "bc" in applets: cases.append({"suite": "bc", "tool": "bc", "label": "bc: " + n, "prog": "busybox", "words": ["bc", "-lq", n], "files": {n: open(f, "rb").read()}, "stdin": b"", "expect": open(r, "rb").read()})
    return cases, other

def nawk_cases():
    cases = []; base = {"suite": "nawk", "tool": "nawk", "prog": "nawk", "stdin": b""}
    for f in sorted(glob.glob(NAWK + "/bugs-fixed/*.awk")):
        s = f[:-4]; n = os.path.basename(s); assert os.path.exists(s + ".ok"), n
        files = {"p.awk": open(f, "rb").read()}; words = ["-f", "p.awk"]
        if os.path.exists(s + ".in"): files["p.in"] = open(s + ".in", "rb").read(); words.append("p.in")
        cases.append({**base, "label": "nawk: " + n, "words": words, "files": files, "expect": open(s + ".ok", "rb").read()})
    data = {k: open(f"{NAWK}/testdir/test.{k}", "rb").read() for k in ("data", "countries")}
    for f in sorted(glob.glob(NAWK + "/testdir/[tp].*")):
        n = os.path.basename(f); k = "data" if n[0] == "t" else "countries"
        cases.append({**base, "label": "nawk: " + n, "words": ["-f", "p.awk"] + [f"test.{k}"] * (1 if n[0] == "t" else 2), "files": {"p.awk": open(f, "rb").read(), f"test.{k}": data[k]}, "expect": None})
    return cases

def w0_cases():
    """both awks write into a space of w:"""
    t = {"t": b"pear 3\napple 10\n"}
    for tool, head, prog, exe in (("awk", ["awk"], "busybox", "busybox"), ("nawk", [], "nawk", "nawk")):
        for n, p in enumerate((b'BEGIN{print "to w0" > "/w0"; print "to the screen"}', b'{print toupper($1), $2*2 > "/w0"}', b'{print > "/w0"} END{close("/w0"); print NR}')):
            yield {"suite": tool + " to /w0", "tool": tool, "label": f"{tool} to /w0, {n}", "prog": prog, "words": head + ["-f", "p.awk", "t"], "files": {"p.awk": p, **t}, "stdin": b"", "expect": None}

t0 = time.time()
with tempfile.TemporaryDirectory() as t:
    os.chmod(t, 0o755); exe = {"busybox": shutil.copy(D + "/linux/busybox", t + "/busybox"), "nawk": shutil.copy(D + "/linux/nawk", t + "/nawk")}
    applets = set(subprocess.run([exe["busybox"], "--list"], capture_output=True, text=True, check=True).stdout.split())
    cases, other = busybox_cases(t, applets); cases += nawk_cases() + list(w0_cases())
    for c in cases: c["exe"] = exe[c["prog"]]
    programs = {"BUSYBOX": open(D + "/test/busybox", "rb").read(), "NAWK": open(D + "/box/nawk", "rb").read()}
    got = run.box(O, programs, cases); R = []
    for c, (g, w) in zip(cases, got):
        linux, lw = run.on_linux(t, c); g = g.replace(run.CLOCK, "")
        right = linux if c["expect"] is None else run.screen(c["expect"])
        cut = (lambda s: re.sub(r"status \d+\n$", "", s).rstrip("\n")) if c["expect"] is not None else (lambda s: s.rstrip("\n"))
        needs = bool(re.search(r"table: unknown call (22|57|59|293)\b|clock_gettime\(MONOTONIC\) failed", g))
        R.append({"suite": c["suite"], "label": c["label"], "words": c["words"], "linux_right": cut(linux) == cut(right) and (c["expect"] is not None or lw == w or True), "box_right": cut(g) == cut(right) and w == lw,
                  "differs": not run.same(c["tool"], g, linux) or w != lw, "needs": needs, "box": g[:2000], "linux": linux[:2000], "w0": [w, lw]})
json.dump({"ran": R, "other": [[s, why, n] for (s, why), n in sorted(other.items())]}, open(D + "/suite.json", "w"), indent=1)
print(f"{'suite':12} {'ran':>4} {'right on Linux':>15} {'right in the box':>17} {'differ':>7} {'needs the OS':>13} {'not run':>8}")
for s in sorted({r["suite"] for r in R} | {s for s, _ in other}):
    r = [x for x in R if x["suite"] == s]
    print(f"{s:12} {len(r):4} {sum(x['linux_right'] for x in r):15} {sum(x['box_right'] for x in r):17} {sum(x['differs'] and not x['needs'] for x in r):7} {sum(x['needs'] for x in r):13} {sum(n for (a, _), n in other.items() if a == s):8}")
for x in R:
    if x["differs"] and not x["needs"]: print("DIFF", x["label"], x["words"], "\n   box  ", repr(x["box"][:200]), x["w0"][0][:60], "\n   linux", repr(x["linux"][:200]), x["w0"][1][:60])
print(f"[{time.time() - t0:.0f} s]")
