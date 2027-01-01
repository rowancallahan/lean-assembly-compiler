#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR [APPLET..]: after sandbox/build.sh OUT ../nano and gnu/build.sh DIR. Each command of cases.py runs in the sandbox in QEMU and, from the same source and config, on Linux: the same text on the screen (a byte that is not printable ASCII is shown as \\xNN) and the same exit status; after each command the whole disk must be as before.
For sed, grep, sort and diff a second comparison, with the GNU tool of this Linux: where busybox itself differs.
Not seen: whether the output ends with a newline. A line in which libc says that there is no clock is set aside and counted. The result: DIR/result.json. UNPROVEN test glue."""
import json, os, shutil, sys, tempfile, time
import cases, run
O, D = map(os.path.abspath, sys.argv[1:3]); GNU = ("sed", "grep", "sort", "diff")
def words_of(line):
    words = line.split(" "); stdin = None
    if len(words[-1]) > 1 and words[-1][0] == "<" and words[-1][1:] in cases.IN: stdin = words.pop()[1:]
    return words, stdin
def case(tool, line):
    words, stdin = words_of(line); assert words[0] == tool, line
    return {"tool": tool, "label": line, "prog": "busybox", "exe": None, "words": words, "files": cases.IN, "stdin": cases.IN[stdin] if stdin else b""}
C = [case(tool, line) for tool, lines in cases.CASES.items() if len(sys.argv) == 3 or tool in sys.argv[3:] for line in lines]
assert C
t0 = time.time(); R = []
with tempfile.TemporaryDirectory() as t:
    os.chmod(t, 0o755); exe = shutil.copy(f"{D}/linux/busybox", t + "/busybox")
    got = run.box(O, {"BUSYBOX": open(f"{D}/box/busybox", "rb").read()}, C)
    for c, (g, w) in zip(C, got):
        c["exe"] = exe; right, lw = (cases.WANT[c["label"]], "") if c["label"] in cases.WANT else run.on_linux(t, c)
        said = run.CLOCK in g and not run.same(c["tool"], g, right); g = g.replace(run.CLOCK, "", 1) if said else g
        r = {"tool": c["tool"], "line": c["label"], "ok": run.same(c["tool"], g, right) and w == lw, "said": said, "written": [w, lw], "got": g[:20000], "want": right[:20000]}
        if c["tool"] in GNU: gnu = run.on_linux(t, {**c, "words": c["words"][1:]}, shutil.which(c["tool"]), c["tool"])[0]; r["gnu_same"] = run.same(c["tool"], right, gnu); r["gnu"] = gnu[:3000]
        R.append(r)
json.dump(R, open(D + "/result.json", "w"), indent=1)
for x in R:
    if not x["ok"]: print("BAD ", x["line"], "|", repr(x["got"][-200:]), "\n     wanted", repr(x["want"][-200:]))
print(sum(x["ok"] for x in R), "of", len(R), f"({sum(x['ok'] and x['said'] for x in R)} with a line about the clock)", f"[{time.time() - t0:.0f} s]"); sys.exit(not all(x["ok"] for x in R))
