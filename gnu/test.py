#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR [APPLET..]: after sandbox/build.sh OUT ../nano and gnu/build.sh DIR. Each command of cases.py runs in the sandbox in QEMU and, from the same source and config, on Linux: the same text on the screen (a byte that is not printable ASCII is shown as \\xNN) and the same exit status; after each command the whole disk must be as before.
For sed, grep, sort and diff a second comparison, with the GNU tool of this Linux: where busybox itself differs.
The files lie in a FAT32 volume on partition 2; standard input is a text space on partition 3. Not seen: whether the output ends with a newline. On Linux a forbidden block is a file without permissions, and the command runs as the user nobody. Only disk images.
A line in which libc says that there is no clock is set aside and counted. The result: DIR/result.json. UNPROVEN test glue."""
import errno, fcntl, json, os, pty, select, shutil, struct, subprocess, sys, tempfile, termios, time, tty
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + "/../sandbox"]
import disk, cases
from machine import Machine
assert os.getuid() == 0, "the forbidden blocks are tried as the user nobody"
O, D = map(os.path.abspath, sys.argv[1:3]); JOBS = int(os.environ.get("JOBS", os.cpu_count()))
GNU = ("sed", "grep", "sort", "diff"); UNORDERED = ("find",)      # the order of a directory is the file system's
CASES = [(tool, line) for tool, lines in cases.CASES.items() if len(sys.argv) == 3 or tool in sys.argv[3:] for line in lines]
assert CASES
def screen(b): return "".join("\\\\" if c == 92 else chr(c) if 32 <= c < 127 or c == 10 else f"\\x{c:02x}" for c in b)
def parse(line):
    words = line.split(" "); stdin = None
    if len(words[-1]) > 1 and words[-1][0] == "<" and words[-1][1:] in cases.IN: stdin = words.pop()[1:]
    return words, stdin
# the text spaces on partition 3: each input that is read as standard input, once
at, SPACE = disk.P[2][0], {}
for _, line in CASES:
    s = parse(line)[1]
    if s and s not in SPACE:
        assert 0 not in cases.IN[s], line; n = len(cases.IN[s]) // 512 + 1; SPACE[s] = (at, n); at += n
assert at <= disk.P[2][0] + disk.P[2][1]
def on_linux(t, tool, words, stdin, binary):
    d = tempfile.mkdtemp(dir=t); os.chmod(d, 0o755); os.mkdir(d + "/v"); v = d + "/v"; os.mkdir(d + "/block"); open(d + "/block/0", "w").close(); os.chmod(d + "/block/0", 0)
    for name, data in cases.IN.items(): open(f"{v}/{name}", "wb").write(data); os.chmod(f"{v}/{name}", 0o444)      # as in the box
    argv = [w.replace("{N}", "nothere").replace("{X}", d + "/block/0") for w in words]
    exe = f"{t}/busybox" if binary == "busybox" else shutil.which(tool)
    # standard output and error go to a terminal of 25 by 80, as the box says it is one
    main, side = pty.openpty(); tty.setraw(side); fcntl.ioctl(side, termios.TIOCSWINSZ, struct.pack("4H", 25, 80, 0, 0))
    inp, feed = os.pipe(); os.write(feed, cases.IN[stdin] if stdin else b""); os.close(feed)      # standard input is a pipe, as the box says; less than it holds
    p = subprocess.Popen((["busybox"] if binary == "busybox" else []) + argv, executable=exe, stdin=inp, stdout=side, stderr=side, cwd=v, env={}, user="nobody" if "{X}" in " ".join(words) else None)
    os.close(side); os.close(inp)
    got = bytearray(); end = time.time() + 10
    while True:
        assert select.select([main], [], [], max(0, end - time.time()))[0], ("no end", argv)
        try: b = os.read(main, 65536)
        except OSError as e: assert e.errno == errno.EIO; break
        if not b: break
        got += b; assert len(got) < 1 << 20, ("too much", argv)
    os.close(main); p.wait(10); stdout = bytes(got)
    out = stdout.replace((v + "/").encode(), b"/").replace((v + "\n").encode(), b"/\n").replace(d.encode(), b"")
    for a, b in ((b"|-- ", "\u251c\u2500\u2500 "), (b"`-- ", "\u2514\u2500\u2500 "), (b"|   ", "\u2502\u00a0\u00a0 ")):      # tree: musl is always UTF-8 in the box
        if tool == "tree": out = out.replace(a, b.encode())
    out = screen(out)
    if p.returncode: out = (out if not out or out.endswith("\n") else out + "\n") + f"status {p.returncode}\n"
    return out
def same(tool, a, b):
    a, b = a.rstrip("\n"), b.rstrip("\n")
    return sorted(a.split("\n")) == sorted(b.split("\n")) if tool in UNORDERED else a == b
def box(t, files, part):
    img = f"{t}/disk{part}"; disk.make(img, O + "/sandbox.efi", files); disk.volume(img, 2, H + "/../files/workspace.py", cases.IN)
    with open(img, "r+b") as f:
        for name, (a, n) in SPACE.items(): f.seek(a * 512); f.write(cases.IN[name].ljust(n * 512, b"\0"))
    want = open(img, "rb").read(); m = None; result = []
    for tool, line in CASES[part::JOBS]:
        words, stdin = parse(line); assert words[0] == tool, line
        # the first space of r: is standard input or the volume with the files, not both
        rights = f"r:{SPACE[stdin][0]}-{SPACE[stdin][0] + SPACE[stdin][1] - 1}" if stdin else "r:2"
        typed = " ".join([rights, "busybox"] + [w.replace("{N}", "nothere").replace("{X}", "/block/0") for w in words])
        assert len(typed) <= 200, line
        right = cases.WANT[line] if line in cases.WANT else on_linux(t, tool, words, stdin, "busybox")
        if m is None: m = Machine(img); m.until("\n$ ", 120)
        try: got = m.do(typed, 30)
        except AssertionError as e: got = f"<the machine: {str(e)[-300:]}>"; m.stop(); m = None
        assert open(img, "rb").read() == want, (line, "the disk has changed")
        clock = "table: there is no clock, call 228\n"      # said once by libc, beside an answer that may be right
        said = clock in got and not same(tool, got, right); got = got.replace(clock, "", 1) if said else got
        r = {"tool": tool, "line": line, "ok": same(tool, got, right), "said": said, "got": got[:3000], "want": right[:3000]}
        if tool in GNU: g = on_linux(t, tool, words, stdin, "gnu"); r["gnu_same"] = same(tool, right, g); r["gnu"] = g[:3000]
        result.append(r)
    if m: m.stop()
    return result
t0 = time.time()
with tempfile.TemporaryDirectory() as t:
    os.chmod(t, 0o755); shutil.copy(f"{D}/linux/busybox", t + "/"); files = {"BUSYBOX": open(f"{D}/box/busybox", "rb").read()}
    with ThreadPoolExecutor(JOBS) as pool: R = [r for part in pool.map(lambda k: box(t, files, k), range(JOBS)) for r in part]
json.dump(R, open(D + "/result.json", "w"), indent=1)
for x in R:
    if not x["ok"]: print("BAD ", x["line"], "|", repr(x["got"][-200:]), "\n     wanted", repr(x["want"][-200:]))
print(sum(x["ok"] for x in R), "of", len(R), f"({sum(x['ok'] and x['said'] for x in R)} with a line about the clock)", f"[{time.time() - t0:.0f} s]"); sys.exit(not all(x["ok"] for x in R))
