#!/usr/bin/env python3
"""[ONLY=MACHINE] test.py OUTDIR [PNG]: starts OUTDIR/disk in QEMU, presses keys and compares the whole screen, pixel by pixel, with a picture made here (screen_model.py) of the text that should be there:
what the same tools say under Linux, and what is printed on the keys. Machines run in parallel. Needs qemu-system-x86, ovmf, mtools. UNPROVEN test glue."""
import os, re, subprocess, sys, time
from multiprocessing import Pool
from screen_model import picture
from vm import VM, keys, png
O = os.path.abspath(sys.argv[1]); font = open(O + "/font.bin", "rb").read()
PROMPT = b"nanobox: no operating system. Tools compiled by nano, each with a proved theorem. Type help.\n# "
def image(name, files, mb=40):   # a FAT32 disk without partitions
    f = f"{O}/{name}.img"; sh = lambda *c: subprocess.run(c, check=True, stdout=subprocess.DEVNULL); open(f, "wb").truncate(mb << 20); sh("mformat", "-F", "-i", f, "::"); sh("mcopy", "-s", "-i", f, *files, "::/"); return f
class Box(VM):
    def __init__(self, name, *extra): super().__init__(O, extra); self.name, self.text, self.log = name, PROMPT, []; self.expect("the prompt", 60)
    def expect(self, what, sec=20):      # the screen shows the end of self.text
        t = time.time()
        while True:
            w, got = self.pixels(); cols, rows = min(w // 8, 255), min(len(got) // 16, 255)
            want = [l + bytes(w - cols * 8) for l in picture(cols, rows, font, self.text + b"_")]; want += [bytes(w)] * (len(got) - len(want))
            if got == want: self.log.append(f"ok   {self.name}: {what}  [{time.time() - t:.2f} s]"); return w, got
            if time.time() - t > sec or self.p.poll() is not None or "STOP" in self.said():
                f = f"{O}/{self.name}"; png(f + ".got.png", w, got); png(f + ".want.png", w, want); bad = sum(a != b for g, k in zip(got, want) for a, b in zip(g, k))
                raise AssertionError("\n".join(self.log + [f"BAD  {self.name}: {what}: {bad} pixels differ; {f}.got.png, {f}.want.png; serial: {self.said()[-300:]!r}"]))
            time.sleep(.02)
    def command(self, c, answer):
        self.type(c + "x\b"); self.text += c.encode(); self.expect("typed: " + c[:60]); self.type("\n"); self.text += b"\n" + answer + b"# "; return self.expect("   answered")
    def off(self): self.type("off\n"); self.p.wait(20); return "\n".join(self.log + [f"ok   {self.name}: switched off"])
def linux(c, d="/"):      # the answer of the same tools under Linux
    r = subprocess.run(["bash", "-c", f"cd {d}; set -o pipefail; " + re.sub(r"(^|\| )(\w+)", lambda m: m[1] + O + "/box/tools/" + m[2], c)], capture_output=True); assert r.returncode in (0, 1), r; return r.stdout + (b"[status 1]\n" if r.returncode else b"")
def commands(stick):
    vm = Box("commands", "-drive", f"format=raw,file={stick},snapshot=on")
    try:
        for c in ["echo no operating system here", "echo hello foo | rot13", "echo hello | upper | bytesrev", "echo '" + "wrap " * 60 + "'", "echo a | grep b"]: vm.command(c, linux(c))
        for i in range(18): vm.type(f"echo {i}\n"); vm.text += f"echo {i}\n{i}\n# ".encode(); vm.expect(f"echo {i}")      # over the end of the screen
        pic = vm.command("echo 'a  b' \"C|D\" ~!@#$%^&*()_+{}:?>", b"a  b C|D ~!@#$%^&*()_+{}:?>\n")
        if len(sys.argv) > 2: png(sys.argv[2], *pic)
        return vm.off()
    finally: vm.stop()
def keyboard(stick):
    vm = Box("keyboard", "-drive", f"format=raw,file={stick},snapshot=on")
    try:
        rows = [("1234567890-=", "!@#$%^&*()_+"), ("qwertyuiop[]", "QWERTYUIOP{}"), ("asdfghjkl;'`", "ASDFGHJKL:\"~"), ("\\zxcvbnm,./ ", "|ZXCVBNM<>? ")]
        every = [(keys(a)[-1], a, b) for p, q in rows for a, b in zip(p, q)] + [(f"kp_{n}", c, c) for n, c in zip(["7", "8", "9", "subtract", "4", "5", "6", "add", "1", "2", "3", "0", "decimal", "multiply", "divide"], "789-456+1230.*/")]
        for shift, caps in ("", 0), ("", 1), ("shift", 0), ("shift", 1), ("shift_r", 0), ("shift_r", 1):
            if caps: [vm.down("caps_lock", d) for d in (True, True, True, True, False)]      # held: it repeats, an even number of times, and switches once
            for k in "up", "delete", "home", "f1", "f12", "num_lock", "scroll_lock", "alt", "alt_r", "pause", "print", "insert": vm.key([k])      # nothing visible
            if shift: vm.down(shift, True)
            for k, _, _ in every: vm.key([k])
            if shift: vm.down(shift, False)
            line = "".join((b if (a.isalpha() and bool(shift) != bool(caps)) or (not a.isalpha() and shift) else a) for _, a, b in every); before = vm.text; vm.text += line.encode(); vm.expect(f"every key, {shift or 'no shift'}, caps lock {'on' if caps else 'off'}")
            if caps: vm.key(["caps_lock"])
            for i in range(len(line)): vm.key(["ctrl" if i % 2 else "ctrl_r", "h"])      # control-h rubs out
            vm.text = before; vm.expect("   control-h")
        vm.type("echo 1"); vm.key(["kp_enter"]); vm.text += b"echo 1\n1\n# "; vm.expect("the other enter"); return vm.off()
    finally: vm.stop()
if __name__ == "__main__":
    stick = image("stick", [O + "/disk/EFI"])
    with Pool() as p:
        jobs = [p.apply_async(f, (stick,)) for f in (commands, keyboard) if os.environ.get("ONLY", f.__name__) == f.__name__]; bad = 0; assert jobs
        for j in jobs:
            try: print(j.get(100))
            except AssertionError as e: print(e); bad = 1
    sys.exit(bad)
