#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py DIR [SESSIONS [SEED]]: after build.sh DIR: busybox vi and less, unchanged, under tmux on Linux. The bytes that the program writes go into term.c, and its grid must be what tmux shows: letters, reverse, cursor.
Keys are scripted and random. Then a planted mistake in term.c, which must be seen. Needs tmux. About a minute."""
import os, random, re, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); D = os.path.abspath(sys.argv[1]); SESSIONS = int(sys.argv[2]) if len(sys.argv) > 2 else 24; SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 1
TEXT = "".join(f"line {i}: the quick brown fox jumps\n" for i in range(60)) + "a\ttab and a very long line " + "0123456789" * 12 + "\n\nlast\n"
KEYS = ["j"] * 4 + ["k"] * 3 + ["h", "l", "l", "w", "b", "0", "$", "G", "gg", "x", "dd", "yy", "p", "P", "u", "J", "D", "~", ".", "5j", "3dd", "iabc \x1b", "Aend of line\x1b", "onew line\x1b", "Oabove\x1b", "cwword\x1b", "i\tx\r\x1b", "/fox\r", "n", "N", "?line 3\r", ":s/quick/slow/\r", ":12\r", ":set nu\r", ":set nonu\r", ":%s/the/THE/g\r", "\x06", "\x02", "\x04", "\x15", "zz", "ma", "'a", "rZ", ">>", "<<", "Ra long text that overwrites\x1b", "i" + "wide " * 20 + "\x1b", ":nonsense\r", "\x07"]
LESS = ["j", "j", "k", "f", "b", "G", "g", "/fox\r", "n", "d", "u"]
def tmux(sock, *a): return subprocess.run(["tmux", "-S", sock, "-f", "/dev/null", *a], check=True, capture_output=True, text=True).stdout
def settle(raw):
    last, since, end = -1, time.time(), time.time() + 20
    while time.time() - since < .25:
        assert time.time() < end, ("the program does not stop writing", n)
        n = os.path.getsize(raw) if os.path.exists(raw) else 0
        if n != last: last, since = n, time.time()
        time.sleep(.02)
def shown(capture, rows, cols):      # tmux capture-pane -e: letters and which of them are reverse
    out = []
    for line in capture.split("\n")[:rows]:
        rev = 0; cells = []
        for m in re.finditer(r"\x1b\[([0-9;]*)m|([^\x1b])", line):
            if m[2] is None:
                for p in (m[1] or "0").split(";"):
                    if p == "7": rev = 1
                    elif p in ("0", "27"): rev = 0
            else: cells.append((m[2], rev))
        out.append(cells + [(" ", 0)] * (cols - len(cells)))
    return out
def session(k, program, dump):
    R = random.Random(f"{SEED}-{k}"); rows, cols = R.choice([(24, 80), (12, 40), (30, 100)])
    with tempfile.TemporaryDirectory() as t:
        open(t + "/f", "w").write(TEXT); s = t + "/s"; raw = t + "/raw"
        tmux(s, "new-session", "-d", "-x", str(cols), "-y", str(rows), f"sleep 0.4; cd {t} && LC_ALL=C TERM=screen {D}/busybox {program} f; sleep 100")
        try:
            tmux(s, "pipe-pane", "-o", f"cat >> {raw}"); settle(raw); typed = []
            if program == "vi": tmux(s, "send-keys", "-l", "yy")      # busybox 1.36.1: `P` with nothing yanked, then `.`, never ends
            for step in range(R.randrange(5, 40)):
                key = R.choice(KEYS if program == "vi" else LESS); typed.append(key)
                for piece in re.split(r"([\x00-\x1f])", key):
                    if not piece: continue
                    if piece == "\x1b": tmux(s, "send-keys", "Escape"); time.sleep(.12)
                    elif piece == "\r": tmux(s, "send-keys", "Enter"); time.sleep(.02)
                    elif piece < " ": tmux(s, "send-keys", "Tab" if piece == "\t" else "C-" + chr(ord(piece) + 96))
                    else: tmux(s, "send-keys", "-l", "--", piece)
                time.sleep(.01)
            try: settle(raw)
            except AssertionError: print("STUCK", k, program, rows, cols, typed, os.path.getsize(raw), open(raw, "rb").read()[-300:], flush=True); raise
            want = shown(tmux(s, "capture-pane", "-p", "-e", "-N"), rows, cols); cx, cy = map(int, tmux(s, "display-message", "-p", "#{cursor_x} #{cursor_y}").split())
        finally: tmux(s, "kill-server")
        assert b"\x1b[" in open(raw, "rb").read() and any(c != " " for l in want for c, _ in l), (program, typed)      # the program really ran
        got = subprocess.run([dump, str(rows), str(cols)], input=open(raw, "rb").read(), capture_output=True, check=True).stdout.decode().split("\n")
    gx, gy, unknown, _ = map(int, got[2 * rows].split())
    bad = [f"row {r}: {''.join(c for c, _ in want[r])!r} but {got[2 * r]!r}" for r in range(rows) if [(c, v if c != " " else 0) for c, v in want[r]] != [(c, int(v) if c != " " else 0) for c, v in zip(got[2 * r], got[2 * r + 1])]]
    if (gx, gy) != (cx, cy): bad.append(f"cursor {(cx, cy)} but {(gx, gy)}")
    if unknown: bad.append(f"{unknown} sequences not understood")
    return (k, program, rows, cols, typed, bad) if bad else None
def run(dump, n):
    with ThreadPoolExecutor(4) as p: return [r for r in p.map(lambda k: session(k, "less" if k % 6 == 5 else "vi", dump), range(n)) if r]
# busybox 1.38.0 in the box asks how big the screen is; 1.36.1 here does not
asked = subprocess.run([D + "/dump", "12", "40"], input=b"\x1b[999;999H\x1b[6n", capture_output=True, check=True).stdout.decode().split("\n")[24]; assert asked == "39 11 0 1", asked
bad = run(D + "/dump", SESSIONS)
for k, program, rows, cols, typed, why in bad[:4]: print("BAD ", k, program, rows, cols, typed, why[:3])
print("ok  " if not bad else "BAD ", SESSIONS - len(bad), "of", SESSIONS, "sessions: the grid is what tmux shows")
with tempfile.TemporaryDirectory() as t:      # planted: erase-to-end-of-line does nothing
    shutil.copytree(H, t + "/term"); c = open(t + "/term/term.c").read(); old = "else if (c == 'K' && !a) blank("; assert c.count(old) == 1
    open(t + "/term/term.c", "w").write(c.replace(old, "else if (c == 'K' && !a) (void)(")); subprocess.run(["gcc", "-O2", "-o", t + "/dump", t + "/term/term.c", t + "/term/dump.c"], check=True, capture_output=True)
    seen = bool(run(t + "/dump", 6)); print("ok  " if seen else "BAD ", "a planted mistake is seen")
sys.exit(bool(bad) or not seen)
