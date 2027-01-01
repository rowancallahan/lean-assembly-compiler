#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""box_test.py OUT VIDIR GNUDIR DUMPDIR: after sandbox/build.sh OUT ../nano, gnu/build.sh GNUDIR, vi.sh VIDIR GNUDIR and build.sh DUMPDIR.
vi on a script of keys in the sandbox in QEMU: the screen must be the one that the same busybox shows under a terminal of 24 by 80 on Linux; saving must be refused and said."""
import fcntl, os, pty, select, signal, struct, subprocess, sys, tempfile, termios, time
O, V, G, T = map(os.path.abspath, sys.argv[1:5]); H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/../../gnu", H + "/../../sandbox"]
import run
TEXT = open(H + "/vi_host.c").read().split("static const char example[] = ")[1].split(";\n")[0]; TEXT = eval(TEXT).encode()
PAUSE = b"\x80"
SAME = [b"", b"jjx", b"ifirst \x1b" + PAUSE, b"Goa new line\x1b" + PAUSE + b"kdd", b"/with\rcwWITH\x1b" + PAUSE, b"dd.ukyyP", b":set nu\r", b":%s/the/THE/g\r", b"\x1b[B\x1b[B\x1b[C" + PAUSE + b"x", b"A end\x1b" + PAUSE + b"0~~"]
SAVE = [b":w\r", b":w!\r", b"x:wq!\r", b"x:w other.txt\r", b"xZZ", b":q!\r"]
def linux(keys):
    with tempfile.TemporaryDirectory() as t:
        open(t + "/example.txt", "wb").write(TEXT); pid, fd = pty.fork()
        if pid == 0: time.sleep(.1); os.chdir(t); os.execve(G + "/linux/busybox", ["vi", "-R", "example.txt"], {})      # -R: as the box shows it, [Readonly]
        fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("4H", 24, 80, 0, 0)); got = bytearray()
        def drain(quiet):
            while select.select([fd], [], [], quiet)[0]: got.extend(os.read(fd, 65536))
        drain(.6)
        for i, part in enumerate(keys.split(PAUSE)):
            for k in part: os.write(fd, bytes([k])); drain(.02)
            drain(.3)
        os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0); os.close(fd)
    out = subprocess.run([T + "/dump", "24", "80"], input=bytes(got), capture_output=True, check=True).stdout.decode().split("\n")
    col, row, unknown, asked = map(int, out[48].split()); assert asked == 0, asked      # it asks only if TIOCGWINSZ fails
    return [l.rstrip() for l in out[0:48:2]], (row, col), unknown
C = [{"tool": "vi", "label": repr(k), "prog": "vi", "exe": None, "words": ["example.txt"], "files": {}, "stdin": k + PAUSE} for k in SAME + SAVE]
with tempfile.TemporaryDirectory() as t:
    got = run.box(O, {"VI": open(V + "/vi", "rb").read()}, C)
bad = 0
for k, (screen, _) in zip(SAME + SAVE, got):
    lines = screen.split("\n")
    if k in (b":q!\r",): ok = "cursor" not in screen and "status" not in screen      # it ends by itself
    else:
        assert len(lines) >= 25 and lines[24].startswith("cursor "), (k, screen)
        grid = [l.rstrip() for l in lines[:24]]; w = lines[24].split(); cursor = (int(w[1]), int(w[2]))
        if k in SAME:
            want, at, unknown = linux(k); ok = (grid, cursor) == (want, at) and w[4] == str(unknown) == "0"
            # the file's name and size are in the last line of both
            assert any("example" in l for l in grid) and sum(map(bool, grid)) > 20, (k, grid)
        else: ok = ("is read only" if k in (b":w\r", b"xZZ") else "no right to save") in grid[23]      # without `!` vi itself refuses
    if not ok: bad += 1; print("BAD ", k, repr(screen[-900:]), linux(k) if k in SAME else "")
print("ok  " if not bad else "BAD ", len(C) - bad, "of", len(C), "key scripts: Linux's screen, and saving refused and said")
sys.exit(bool(bad))
