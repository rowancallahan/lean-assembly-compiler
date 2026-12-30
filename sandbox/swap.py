#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""swap.py OUT: after test.py's programs are there: the USB stick is pulled out and another one is put in, in QEMU: at the prompt, and while a program writes. The second stick has the same files, but no mark and no limits, or a mark and limits that allow nothing (`marked`): not one byte of it may change, and the machine must say STOP. With xhci and with ehci.
UNPROVEN test glue."""
import os, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); WHAT = sys.argv[2:]; sys.path.insert(0, H); sys.argv[2:] = []
import disk, test
from machine import Machine
q, OUT = test.q, test.OUT; base = test.program("script")
FILES = {"ONCE": base + q(2, 84104, OUT[0] + 512, 9, 0, 0), "MANY": base + b"".join(q(2, 84104 + i % 8, OUT[0] + 512 * (i % 100)) for i in range(40000)) + q(9, 0, 0), "LOOK": base + q(1, 84000, OUT[0], 9, 0, 0)}
def swap(host, when, second):
    d = f"{O}/swap-{host}-{when}-{second}"; a, b = d + "-a.img", d + "-b.img"; bad = []
    disk.make(a, f"{O}/sandbox.efi", FILES, ([(83968, 100)], [(84104, 8)])); shutil.copy(a, b)
    with open(b, "r+b") as f:
        if second == "bare": f.write(bytes(12)); f.seek(512); f.write(bytes(512))
        else: f.seek(512); f.write(disk.table([], []))
    was = open(b, "rb").read()
    m = Machine(a, drive=["-blockdev", f"driver=raw,node-name=a,file.driver=file,file.filename={a}", "-blockdev", f"driver=raw,node-name=b,file.driver=file,file.filename={b}", "-device", {"xhci": "qemu-xhci", "ehci": "usb-ehci"}[host] + ",id=u", "-device", "usb-storage,drive=a,id=s,bus=u.0"], may_stop=True)
    change = lambda: (m.monitor("device_del s"), time.sleep(PAUSE), m.monitor("device_add usb-storage,drive=b,id=t,bus=u.0"))
    def keys(line):
        for c in range(0, len(line), 8): m.send(line[c:c + 8]); m.read(.4)
    said = ""
    try:
        m.until("\n$ ")
        if when == "during":
            keys("w:84104-84111 many"); m.send("\r"); m.until("0000000000000002 0000000000000000", 30); m.read(.3); change(); t = time.time()      # the firmware tries the stick that is gone for 40 to 55 seconds; then the prompt is back, and the next command must stop
            while "STOP" not in m.text and not m.text.endswith("$ ") and time.time() - t < 150: m.read(.5)
            if "STOP" not in m.text: keys("w:84104-84111 once"); m.send("\r"); m.read(12)
        else:
            assert m.do("w:84104-84111 once") is not None; change(); time.sleep(WAIT); line = "w:84104-84111 once" if when == "write" else "r:84000-84007 look"
            keys(line)
            m.send("\r"); m.read(12)
        said = m.text[-160:]
        if "STOP" not in m.text: bad.append("no STOP")
    except AssertionError as e: bad.append(str(e)[-300:])
    finally: m.stop()
    now = open(b, "rb").read(); l = [i // 512 for i in range(0, len(was), 512) if was[i:i + 512] != now[i:i + 512]]
    if l: bad.append(f"blocks of the second stick have changed: {l[:9]}")
    os.remove(a); os.remove(b)
    return not bad, f"{'BAD ' if bad else 'ok  '} {host} {when} {second}: {bad or ''} {said!r}"
WAIT = float(os.environ.get("WAIT", "4")); PAUSE = float(os.environ.get("PAUSE", "1.5"))      # seconds without a stick
if __name__ == "__main__":
    l = [(h, w, s) for h in ("xhci", "ehci") for w in ("write", "read", "during") for s in ("bare", "marked")]; l = [x for x in l if not WHAT or any(w in "-".join(x) for w in WHAT)]
    with ThreadPoolExecutor(3) as pool: r = list(pool.map(lambda x: swap(*x), l))
    for _, t in r: print(t)
    assert all(g for g, _ in r)
