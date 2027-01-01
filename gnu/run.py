#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""One command in two places: in the sandbox in QEMU and on Linux, and what each shows. For test.py and suite.py. Only disk images. UNPROVEN test glue.
A case: {"tool", "label", "words": the words behind the program's name, "files": {name: bytes} it names, "stdin": bytes, "prog": name in the box, "exe": path of the same program for Linux}.
{N}: a file that is not there; {X}: a block without a right; /w0: a space that may be written."""
import errno, fcntl, os, pty, select, shutil, struct, subprocess, sys, tempfile, termios, time, tty
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + "/../sandbox"]
import disk
from machine import Machine
JOBS = int(os.environ.get("JOBS", os.cpu_count()))
CLOCK = "table: there is no clock, call 228\n"      # said once by libc, beside an answer that may be right
def screen(b): return "".join("\\\\" if c == 92 else chr(c) if 32 <= c < 127 or c == 10 else f"\\x{c:02x}" for c in b)
def status(out, code): return (out if not out or out.endswith("\n") else out + "\n") + f"status {code}\n" if code else out

def on_linux(t, case, exe=None, name=None):
    """-> (the screen, the text written to /w0)"""
    assert os.getuid() == 0, "the forbidden blocks are tried as the user nobody"
    d = tempfile.mkdtemp(dir=t); v = d + "/v"; os.chmod(d, 0o755); os.mkdir(v); os.mkdir(d + "/block"); open(d + "/block/0", "w").close(); os.chmod(d + "/block/0", 0)
    open(d + "/w0", "w").close(); os.chmod(d + "/w0", 0o666)
    for n, data in case["files"].items(): open(f"{v}/{n}", "wb").write(data.replace(b'"/w0"', f'"{d}/w0"'.encode())); os.chmod(f"{v}/{n}", 0o444)
    words = [w.replace("{N}", "nothere").replace("{X}", d + "/block/0").replace("/w0", d + "/w0") for w in case["words"]]
    argv = [name or case["prog"]] + words
    # standard output and error go to a terminal of 25 by 80, as the box says it is one; standard input is a pipe
    main, side = pty.openpty(); tty.setraw(side); fcntl.ioctl(side, termios.TIOCSWINSZ, struct.pack("4H", 25, 80, 0, 0))
    inp, feed = os.pipe(); assert len(case["stdin"]) < 60000; os.write(feed, case["stdin"]); os.close(feed)
    p = subprocess.Popen(argv, executable=exe or case["exe"], stdin=inp, stdout=side, stderr=side, cwd=v, env={"PATH": "/nonexistent"}, user="nobody" if "{X}" in " ".join(case["words"]) else None)
    os.close(side); os.close(inp); got = bytearray(); end = time.time() + 10
    while True:
        if not select.select([main], [], [], max(0, end - time.time()))[0] or len(got) > 1 << 20: p.kill(); p.wait(); os.close(main); return "<no end on Linux>", ""
        try: b = os.read(main, 65536)
        except OSError as e: assert e.errno == errno.EIO; break
        if not b: break
        got += b
    os.close(main); p.wait(10)
    out = bytes(got).replace((v + "/").encode(), b"/").replace((v + "\n").encode(), b"/\n").replace(d.encode(), b"")
    if case["tool"] == "tree":      # musl is always UTF-8 in the box
        for a, b in (("|-- ", "\u251c\u2500\u2500 "), ("`-- ", "\u2514\u2500\u2500 "), ("|   ", "\u2502\u00a0\u00a0 ")): out = out.replace(a.encode(), b.encode())
    written = screen(open(d + "/w0", "rb").read()); shutil.rmtree(d); return status(screen(out), p.returncode), written

def batches(cases):
    """parts that fit into one disk: at most 100 files and 500 000 bytes in the volume, and as much standard input as partition 3 takes"""
    part, files, size, blocks = [], {}, 0, 1
    for c in cases:
        new = {n: d for n, d in c["files"].items() if n not in files}; clash = any(files.get(n, d) != d for n, d in c["files"].items()); k = len(c["stdin"]) // 512 + 1
        if part and (clash or len(files) + len(new) > 100 or size + sum(map(len, new.values())) > 500000 or blocks + k > disk.P[2][1] - 2): yield part, files; part, files, size, blocks, new = [], {}, 0, 1, c["files"]
        part.append(c); files.update(new); size += sum(map(len, new.values())); blocks += k
    if part: yield part, files

def in_box(t, O, programs, i, part, files):
    """-> for each case (the screen, the text written to /w0)"""
    img = f"{t}/disk{i}"; at, typed_lines = disk.P[2][0], []; spaces = {}
    extra = {}
    for k, c in enumerate(part):
        s = c["stdin"]; assert 0 not in s, (c["label"], "a text space ends at the first 0")
        if s not in spaces: spaces[s] = (at, len(s) // 512 + 1); at += len(s) // 512 + 1
        a, n = spaces[s]; head = ["r:2", f"r:{a}-{a + n - 1}"] + (["w:4"] if any("/w0" in w for w in c["words"]) or any(b'"/w0"' in d for d in c["files"].values()) else [])
        words = [w.replace("{N}", "nothere").replace("{X}", "/block/0") for w in c["words"]]
        line = " ".join(head + [c["prog"]] + words)
        if c.get("args_file") or any(" " in w or not w or not w.isascii() or not w.isprintable() for w in words) or len(line) > 200:
            assert c["prog"] == "busybox", (c["label"], "cannot be typed")
            extra[f"arg{k}"] = b"".join(w.encode("utf-8", "surrogateescape") + b"\0" for w in words); line = " ".join(head + [c["prog"], f"@arg{k}"])
        typed_lines.append((line, "w:4" in head))
    assert at <= disk.P[2][0] + disk.P[2][1]
    disk.make(img, O + "/sandbox.efi", programs); disk.volume(img, 2, H + "/../files/workspace.py", {**files, **extra})
    with open(img, "r+b") as f:
        for s, (a, n) in spaces.items(): f.seek(a * 512); f.write(s.ljust(n * 512, b"\0"))
    w_at, w_len = disk.P[3][0] * 512, disk.P[3][1] * 512
    want = open(img, "rb").read(); m = None; result = []
    for c, (line, writes) in zip(part, typed_lines):
        if m is None: m = Machine(img); m.until("\n$ ", 120)
        try: got = m.do(line, 30)
        except AssertionError as e: got = f"<the machine: {str(e)[-300:]}>"; m.stop(); m = None
        now = open(img, "rb").read(); written = ""
        if writes:
            new = now[w_at:w_at + w_len]
            if new != want[w_at:w_at + w_len]:
                written = screen(new.split(b"\0")[0])
                if m: m.stop(); m = None
                with open(img, "r+b") as f: f.seek(w_at); f.write(want[w_at:w_at + w_len])
            now = now[:w_at] + want[w_at:w_at + w_len] + now[w_at + w_len:]
        assert now == want, (c["label"], "the disk has changed")
        result.append((got, written))
    if m: m.stop()
    os.remove(img); return result

def box(O, programs, cases):
    """the results in the box, in the order of the cases; JOBS machines at a time"""
    order = [c for j in range(JOBS) for c in cases[j::JOBS]]      # each machine gets a bit of everything
    parts = []
    for j in range(JOBS): parts += list(batches(cases[j::JOBS]))
    with tempfile.TemporaryDirectory() as t, ThreadPoolExecutor(JOBS) as pool:
        done = list(pool.map(lambda x: in_box(t, O, programs, x[0], *x[1]), enumerate(parts)))
    by = {id(c): r for (part, _), rs in zip(parts, done) for c, r in zip(part, rs)}
    assert len(by) == len(cases); return [by[id(c)] for c in cases]

def same(tool, a, b):
    a, b = a.rstrip("\n"), b.rstrip("\n")
    return sorted(a.split("\n")) == sorted(b.split("\n")) if tool == "find" else a == b      # the order of a directory is the file system's
