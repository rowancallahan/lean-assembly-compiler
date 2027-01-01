#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR: after sandbox/build.sh OUT NANO and libc/net/build.sh DIR: LOOP, CRYPTO and HACL in the sandbox give what they give on Linux; dbclient gets to its first socket; dropbearkey warns of the one source. Only disk images. UNPROVEN test glue."""
import os, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); O, D = map(os.path.abspath, sys.argv[1:3]); sys.path.insert(0, H + "/../../sandbox"); import disk
from machine import Machine
with tempfile.TemporaryDirectory() as t:
    disk.make(t + "/d", O + "/sandbox.efi", {n: open(f"{D}/net/box/{n}", "rb").read() for n in ("LOOP", "CRYPTO", "HACL", "DBCLIENT", "KEYGEN")}); before = open(t + "/d", "rb").read(); m = Machine(t + "/d"); bad = 0
    try:
        m.until("\n$ ", 120)
        def do(line, ok):
            global bad; got = m.do(line, 240); good = ok(got); bad += not good; print("ok  " if good else "BAD ", line, "|", repr(got[-700:]))
        for n in ("LOOP", "CRYPTO", "HACL"):
            p = subprocess.run([f"{D}/net/linux/{n}"], capture_output=True, text=True, check=True); do(n.lower(), lambda got: got.rstrip("\n") == p.stdout.rstrip("\n"))
        do("dbclient -V", lambda got: got.endswith("Dropbear v2026.95\n"))
        do("dbclient -y root@127.0.0.1 true", lambda got: "MUST FIX BEFORE SHIPPING" in got and "unknown call 41" in got and "status 1" in got)      # it gets as far as the first socket: there is no network
        do("keygen -t ed25519 -f /dev/null", lambda got: "MUST FIX BEFORE SHIPPING" in got and "Generating 256 bit ed25519 key" in got and "Read-only file system" in got)      # it cannot make a file
    finally: m.stop()
    assert open(t + "/d", "rb").read() == before, "the disk has changed"
print("all as it should be" if not bad else f"{bad} wrong"); sys.exit(bad != 0)
