#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""keys_test.py OUT: after build.sh: request 6 in QEMU, keys sent over the serial port. UNPROVEN test glue."""
import os, sys, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import disk
sys.argv = [sys.argv[0], sys.argv[1], ""]
from machine import Machine
import test
O = os.path.abspath(sys.argv[1]); img = O + "/keys.img"
script = test.program("script"); test.SCRIPT = len(script); T = test.OUT[0] + 0x100000; ask = lambda ms: [11, ms, 0]; kid = lambda l, word: test.child(T, test.q(*l, 9, 0, 0), [], [], w38=word)
# a child that waits with `keys:`; one that has none; one that passes on what it does not have; one that waits for ever
LISTS = {"PASS": kid(ask(10000), 1) + ask(10000), "NONE": kid(ask(10000) + kid(ask(0), 1), 2) + ask(10000), "EVER": kid(ask(10000) * 9, 1)}
disk.make(img, O + "/sandbox.efi", {"KEYS": test.program("keys"), **{n: script + test.q(*l, 9, 0, 0) for n, l in LISTS.items()}})
m = Machine(img)
def begin(line): m.send(line[:8]); m.until(line[:8]); m.send(line[8:]); m.until(line[8:]); m.send("\r"); m.until("\n")
def end(limit=20): return m.until("$ ", limit)
try:
    m.until("\n$ ")
    r = m.do("keys"); assert r == "!0000000D ", r; print("ok   without the right: -13")
    r = m.do("keys: keys l"); assert r == "!00000016 ", r; print("ok   10001 ms: -22")
    for l in ("keys: keys: keys", "keysx: keys", "r:3 keys: keys"): r = m.do(l); assert not r.startswith("!"), r; print("ok   refused:", l, "->", r.strip())
    begin("keys: keys"); time.sleep(1); got = ""
    for k, w in (("a", "00610000 "), ("Z", "005A0000 "), ("\x1b[A", "00000001 "), ("\x1b[D", "00000004 "), ("\r", "000D0000 "), ("\x1b", "00000017 ")): m.send(k); got = m.until(" ", 10); assert got == w, (k, got)
    m.send("q"); r = end(); assert r.startswith("00710000 "), r; print("ok   letters, arrows, Enter, Esc")
    t = time.time(); begin("keys: keys w"); end(); t = time.time() - t; print(f"ok   20 waits of 50 ms: {t:.2f} s with the typing"); assert 1 < t < 4
    begin("keys: r:3 keys"); t = time.time(); m.until(".", 30); t = time.time() - t; assert 9 < t < 14, t; m.until(".", 30); print(f"ok   a wait of 10 s took {t:.1f} s; the program lives longer than 10 s"); m.send("\x03"); r = end(5); print("ok   Ctrl+C while it waits:", r.strip()[:60])
    begin("keys: keys 0"); time.sleep(2); m.send("b"); r = m.until(" ", 5); assert r == "00620000 ", r; t = time.time(); m.send("\x03"); end(5); print(f"ok   Ctrl+C in a loop of waits of 0 ms: {time.time() - t:.2f} s")
    begin("keys: keys 0"); time.sleep(.5); m.send("abcdef\x03"); t = time.time(); r = end(10); print(f"ok   Ctrl+C behind six letters: {time.time() - t:.2f} s", r.strip()[:80])
    begin("keys: keys c"); time.sleep(.3); m.send("123456q"); r = end(30); assert [x[2:4] for x in r.split(" ")[:7]] == ["31", "32", "33", "34", "35", "36", "71"], r; print("ok   seven keys typed while it computes come in their order")
    begin("keys: keys c"); time.sleep(.3); t = time.time(); m.send("\x03"); end(5); print(f"ok   Ctrl+C while it computes: {time.time() - t:.2f} s")
    # what nobody has asked for is thrown away: behind a program that ends at the first key, and before one begins
    begin("keys: keys"); time.sleep(1); m.send("qw:1 X\r"); r = end(); assert r == "00710000 \r\n$ " or r == "00710000 $ ", r; time.sleep(1); m.send("keys"); r = m.until("keys"); assert r == "keys", ("the rest of the line stood at the prompt", r); m.send("\r"); r = end(); assert "!0000000D " in r, r; print("ok   six keys behind the last one a program took: gone")
    m.send("keys: ke"); m.until("keys: ke"); m.send("ys w"); m.until("ys w"); m.send("\rxyz"); r = end(); assert r.replace("\r", "") in ("\n$ ", "\n\n$ "), r; print("ok   three keys typed before the program began: gone")
    # `share:`: a child has the keys only if they were given to it, and then it gets what is typed
    line = lambda k, ax, dx: f"{k:016x} {ax % 2 ** 64:016x} {dx:016x}"; rows = lambda r: [x for x in r.replace("\r", "").split("\n") if x and x != "$ "]
    begin("keys: share: pass"); time.sleep(1); m.send("ab"); r = rows(end()); assert r == [line(11, 1, 0x610000), line(4, 0, 0), line(11, 1, 0x620000)], r; print("ok   a child with keys: gets the first key, its parent the next")
    begin("keys: share: none"); time.sleep(1); m.send("a"); r = rows(end()); assert r == [line(11, -13, 0), line(4, -13, 0), line(4, 0, 0), line(11, 1, 0x610000)], r; print("ok   a child without keys: -13, and it can give none; the key goes to the parent")
    for l in ("keys: pass", "share: pass"): r = rows(m.do(l)); assert r[0] == line(4, -13, 0), (l, r); print("ok   refused:", l)
    r = m.do("share: keys: pass"); assert r.startswith("a name has"), r; print("ok   the order is keys: share:")
    begin("keys: share: ever"); time.sleep(1); t = time.time(); m.send("\x03"); end(5); print(f"ok   Ctrl+C while a child waits: {time.time() - t:.2f} s")
    t = time.time(); r = m.do("keys"); print(f"ok   a command that ends at once takes {time.time() - t:.2f} s")
    print("ok   keys_test.py: all")
finally: m.stop()
