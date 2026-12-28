#!/usr/bin/env python3
"""test.py OUTDIR [PNG]: starts OUTDIR/disk in QEMU, types commands and compares the whole screen after each, pixel by pixel, with a picture made here (screen_model.py)
of the text that should be there: what the same tools say under Linux. Needs qemu-system-x86 and ovmf. UNPROVEN test glue."""
import os, re, subprocess, sys, time
from screen_model import picture
from vm import VM, png
O = os.path.abspath(sys.argv[1]); D = O + "/disk"; font = open(O + "/font.bin", "rb").read()
open(D + "/a.txt", "w").write("hello foo\nhello foo\nbar\nbar\nfoobar\nThe last line\n"); open(D + "/big.txt", "w").write("".join(f"line {i} of many\n" for i in range(3000)))
open(D + "/ascii.txt", "w").write("".join(map(chr, range(32, 127))) * 7 + "\n")      # every letter, and rows that wrap
C = ["echo no operating system here", "cat < a.txt", "grep foo < a.txt | uniq", "grep zzz < a.txt", "cat < ascii.txt", "rot13 < a.txt | rot13", "glob '*9?9 *' < big.txt", "cat < big.txt", "lines < big.txt", "echo '" + "wrap " * 60 + "'", "echo 'a  b' \"C|D\" ~!@#$%^&*()_+{}:?>"]
vm = VM(O, ["-drive", f"format=raw,file=fat:rw:{D}"])
def expect(text, what, sec=20):
    t = time.time()
    while True:
        w, got = vm.pixels(); cols, rows = min(w // 8, 255), min(len(got) // 16, 255)
        want = [l + bytes(w - cols * 8) for l in picture(cols, rows, font, text + b"_")]; want += [bytes(w)] * (len(got) - len(want))
        if got == want: print(f"ok   {what}  [{time.time() - t:.2f} s, {w} x {len(got)} pixels]"); return w, got
        if time.time() - t > sec or vm.p.poll() is not None or "STOP" in vm.said():
            png(O + "/got.png", w, got); png(O + "/want.png", w, want); bad = sum(a != b for g, k in zip(got, want) for a, b in zip(g, k)); sys.exit(f"BAD  {what}: {bad} pixels differ; {O}/got.png, want.png; serial: {vm.said()[-300:]!r}")
        time.sleep(.02)
try:
    s = b"nanobox: no operating system. Tools compiled by nano, each with a proved theorem. Type help.\n# "; expect(s, "the prompt", 40)
    for c in C:
        r = subprocess.run(["bash", "-c", f"cd {D}; set -o pipefail; " + re.sub(r"(^|\| )(\w+)", lambda m: m[1] + O + "/box/tools/" + m[2], c.replace("~!@#$%^&*()_+{}:?>", "'~!@#$%^&*()_+{}:?>'"))], capture_output=True); assert r.returncode in (0, 1)
        vm.type(c + "x\b"); s += c.encode(); expect(s, "typed: " + c[:60]); vm.type("\n")
        s += b"\n" + r.stdout + (b"[status 1]\n" if r.returncode else b"") + b"# "; pic = expect(s, "   answered")
        if c == "grep zzz < a.txt" and len(sys.argv) > 2: png(sys.argv[2], *pic)
    vm.type("off\n"); vm.p.wait(20); print("switched off")
finally: vm.stop()
