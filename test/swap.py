#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""swap.py OUTDIR LEANDIR 1 1 NANO: after EFI=1 nano/next/build.sh. In QEMU a USB stick is taken out while the prompt waits, or another one is put in its place. Then its number is dead until the next start: nothing of the second stick may be shown under it, and the other disk goes on. UNPROVEN test glue."""
import os, subprocess, sys, time
import qemu as Q, screens_qemu      # which knows the new bars
from vm import VM, png
O = Q.O + "/swap"; os.makedirs(O, exist_ok=True)
def stick(name, mib, clus):      # the same names and sizes on each, other contents; the last one is larger, with other clusters
    p = f"{O}/{name}.img"; sh = lambda *c, **k: subprocess.run(c, check=True, **k)
    if os.path.exists(p): os.remove(p)
    open(p, "wb").truncate(mib << 20); sh("mformat", "-F", "-c", str(clus), "-T", str(mib * 2048), "-h", "16", "-s", "63", "-i", p, "::")
    for n in ("WHO.TXT", f"ONLY{name}.TXT"): sh("mcopy", "-i", p, "-", "::/" + n, input=f"this is stick {name}\n".encode())
stick("A", 70, 1); stick("B", 70, 1); stick("C", 300, 4); boot = f"{O}/boot.img"; Q.disk(boot, 70, {"ok.txt": b"boot disk\n"}, f"{Q.O}/small.efi")
q = Q.Reader("small"); node = lambda name, f: {"driver": "raw", "node-name": name, "read-only": True, "file": {"driver": "file", "filename": f"{O}/{f}.img", "read-only": True}}
def text(m):      # what is on the screen, when it is quiet; black before the start does not count
    t = time.time(); last = None
    while True:
        w, h, b = m.pixels(); r = q.read(b) if (w, h) == (Q.W, Q.H) else None
        if r and any(r) and r == last: n = 2 * (q.cols + 2); return "\n".join("".join(chr(c) if c else " " for c in r[i:i + n:2]).strip() for i in range(0, len(r), n)).strip()
        assert time.time() - t < 40 and "xception" not in m.said(), m.said()[-1500:]; last = r; time.sleep(.5)
def play(second):
    m = VM(O, ["-drive", "format=raw,snapshot=on,file=" + boot, "-device", "qemu-xhci,id=x", "-blockdev", f"driver=raw,node-name=n0,read-only=on,file.driver=file,file.read-only=on,file.filename={O}/A.img", "-device", "usb-storage,bus=x.0,id=s0,drive=n0"])
    def say(c):      # and wait for its answer and the next prompt
        n = text(m).count(c); m.type(c + "\n"); t = time.time()
        while (s := text(m)).count(c) < n + 2 or s.split("\n")[-1] != "_": assert time.time() - t < 60, s
        return s
    try:
        a = say("cat 1:/WHO.TXT"); assert "this is stick A" in a, a
        m.do("device_del", id="s0"); time.sleep(3)
        if second: m.do("blockdev-add", **node("n1", second)); m.do("device_add", driver="usb-storage", bus="x.0", id="s1", drive="n1"); time.sleep(6)
        say("ls 1:/"); b = say("cat 1:/WHO.TXT"); e = say("cat 2:/OK.TXT"); w, h, p = m.pixels(); png(f"{O}/{second}.png", w, h, p)
        assert b.count("this disk was taken out or changed; restart to read it") == 2 and not any(f"stick {s}" in b or f"ONLY{s}" in b for s in "BC") and "boot disk" in e, e
        print(f"ok   the stick is taken out{', and ' + second + ' put in' if second else ''}: its number is dead, the other disk goes on", flush=True)
    finally: m.stop()
for s in (None, "B", "C", "A"): play(s)
