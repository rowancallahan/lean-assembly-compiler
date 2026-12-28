#!/usr/bin/env python3
"""[ONLY=MACHINE] [PATIENCE=SECONDS] test.py OUTDIR [PNG]: starts OUTDIR/disk in QEMU, presses keys and compares the whole screen, pixel by pixel, with a picture made here (screen_model.py) of the text that should be there:
what the same tools say under Linux, and what is printed on the keys. Machines run in parallel. Needs qemu-system-x86, ovmf, mtools. UNPROVEN test glue."""
import hashlib, os, random, re, shutil, struct, subprocess, sys, time, uuid, zlib
from multiprocessing import Pool
import mem_model
from screen_model import picture
from fat_model import damage, scatter_all
from vm import VM, keys, png
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../nano/v2self"; O = os.path.abspath(sys.argv[1]); font = open(O + "/font.bin", "rb").read()
PROMPT = b"nanobox: no operating system. Tools compiled by nano, each with a proved theorem. Type help.\n# "
sh = lambda *c, **k: subprocess.run(c, check=True, stdout=subprocess.DEVNULL, **k)
def partition(f, table, start, n):      # one FAT32 partition. MBR: UEFI 2.10, 5.2; GPT: 5.3
    old = lambda kind, start, n: bytes(446) + bytes([0, 0, 2, 0, kind, 255, 255, 255]) + struct.pack("<II", start, n) + bytes(48) + b"\x55\xaa"; last = os.path.getsize(f) // 512 - 1
    with open(f, "r+b") as h:
        if table == "dos": h.write(old(0x0C, start, n)); return
        ent = (uuid.UUID("C12A7328-F81F-11D2-BA4B-00A0C93EC93B").bytes_le + uuid.uuid4().bytes_le + struct.pack("<QQQ", start, start + n - 1, 0) + bytes(72)).ljust(128 * 128, b"\0"); disk = uuid.uuid4().bytes_le; h.write(old(0xEE, 1, last))
        for me, other, at in (1, last, 2), (last, 1, last - 32):
            head = lambda crc: b"EFI PART" + struct.pack("<IIIIQQQQ", 0x10000, 92, crc, 0, me, other, 34, last - 33) + disk + struct.pack("<QIII", at, 128, 128, zlib.crc32(ent))
            h.seek(at * 512); h.write(ent); h.seek(me * 512); h.write(head(zlib.crc32(head(0))))
def image(name, table, per, mb=70, box="disk"):   # a FAT32 disk with the files, `per` sectors in a cluster; table: "" for no partitions, "dos" or "gpt"
    f = f"{O}/{name}.img"; open(f, "wb").truncate((mb + 3) << 20); at = f
    if table: partition(f, table, 2048, mb * 2048); at += "@@1M"
    sh("mformat", "-F", "-c", str(per), "-T", str(mb * 2048), "-h", "16", "-s", "63", "-i", at, "::")
    sh("mcopy", "-i", at, O + "/files/pieces.txt", "::/late.txt"); [sh("mcopy", "-i", at, O + "/files/ascii.txt", "::/" + n) for n in ("loop.txt", "wild.txt")]; sh("mmd", "-i", at, "::/ring"); sh("mcopy", "-s", "-i", at, f"{O}/{box}/EFI", "::/"); sh("mcopy", "-s", "-i", at, *(f"{O}/files/{x}" for x in sorted(os.listdir(O + "/files"))), "::/")
    with open(f, "r+b") as h: h.seek((at != f) << 20); img = bytearray(h.read(mb << 20)); scatter_all(img, random.Random(name), [b"LATE    TXT"]); damage(img); h.seek((at != f) << 20); h.write(img)
    return f
def files():      # what lies on the disks
    d = O + "/files"; subprocess.run(["rm", "-rf", d], check=True); os.makedirs(d + "/sub/dir"); os.makedirs(d + "/many"); w = lambda n, b: open(f"{d}/{n}", "wb").write(b)
    w("a.txt", b"hello foo\nhello foo\nbar\nbar\nfoobar\nThe last line\n"); w("a.txa", b"not this one\n"); w("big.txt", b"".join(b"line %d of many\n" % i for i in range(3000))); w("ascii.txt", bytes(range(32, 127)) * 7 + b"\n"); w("empty.txt", b"")
    w("full.bin", b"0123456789abcd\n\n" * 65536); w("over.bin", b"x" * (1 << 20 | 1)); w("sub/dir/deep.txt", b"far down\n"); w("pieces.txt", b"".join(b"piece %d\n" % (i * i) for i in range(50000)))
    for i in range(300): w(f"many/n{i}.txt", b"number %d\n" % i)
    shutil.copy(H + "/../cli/tools/grep.lean", d + "/g.lea"); shutil.copy(V + "/B2.bin", d + "/b2.bin"); shutil.copy(V + "/self_S_input.txt", d + "/self.txt")
class Box(VM):
    def __init__(self, name, disk, nvme=False, mem="2G"):
        self.disk = disk; self.hash = self.sha(); super().__init__(O, ["-drive", f"format=raw,file={disk}" + (",if=none,id=d" if nvme else "")] + ["-device", "nvme,drive=d,serial=1"] * nvme, mem); self.name, self.text, self.log = name, PROMPT, []
        try: self.expect("the prompt", 60); self.memory()
        except: self.stop(); raise
    def memory(self):      # nano's list of free pages against the firmware's map
        raw, got = (bytes.fromhex(re.search(k + " ([0-9a-f]+)\n", self.said())[1]) for k in ("MAP", "FREE")); d = raw[0] | raw[1] << 8; got, want = mem_model.ranges(got), mem_model.free(d, raw[2:])
        assert got == want and got, f"BAD  {self.name}: free pages: {got}, not {want}"; self.log.append(f"ok   {self.name}: memory: {len(raw) // d} entries of the firmware, {len(got)} free ranges, {sum(b - a for a, b in got) // 256} MiB")
    def sha(self): return hashlib.file_digest(open(self.disk, "rb"), "sha256").hexdigest()
    def expect(self, what, sec=float(os.environ.get("PATIENCE", 20))):      # the screen shows the end of self.text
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
    def off(self):
        self.type("off\n"); self.p.wait(20); assert self.sha() == self.hash, f"BAD  {self.name}: something wrote to the disk"
        return "\n".join(self.log + [f"ok   {self.name}: switched off, not a byte of the disk has changed"])
def read(w, got):      # the lines of text on the screen
    glyph = {font[i * 16:i * 16 + 16]: chr(i) for i in range(32, 127)}; cells = lambda y: "".join(glyph[bytes(int("".join(map(str, got[y + k][x:x + 8])), 2) for k in range(16))] for x in range(0, w // 8 * 8, 8)); return [cells(y).rstrip() for y in range(0, len(got) // 16 * 16, 16)]
def linux(c, d=O + "/files"):      # the answer of the same tools under Linux
    r = subprocess.run(["bash", "-c", f"cd {d}; set -o pipefail; " + re.sub(r"(^|\| )(\w+)", lambda m: m[1] + O + "/box/tools/" + m[2], c)], capture_output=True); assert r.returncode in (0, 1), r; return r.stdout + (b"[status 1]\n" if r.returncode else b"")
def commands():      # an AHCI disk without partitions
    vm = Box("commands", image("commands", "", 1))
    try:
        for c in ["echo no operating system here", "cat < a.txt", "grep foo < a.txt | uniq", "grep zzz < a.txt"]: pic = vm.command(c, linux(c))
        if len(sys.argv) > 2: png(sys.argv[2], *pic)
        for c in ["cat < ascii.txt", "cat < empty.txt", "glob '*9?9 *' < big.txt", "cat < big.txt", "lines < full.bin", "cat < sub/dir/deep.txt", "cat < many/n299.txt", "echo '" + "wrap " * 60 + "'"]: vm.command(c, linux(c))
        vm.command("echo 'a  b' \"C|D\" ~!@#$%^&*()_+{}:?>", b"a  b C|D ~!@#$%^&*()_+{}:?>\n")
        vm.command("cat < late.txt | same pieces.txt", b"the same, %d bytes\n" % os.path.getsize(O + "/files/pieces.txt"))      # its clusters lie in any order
        for f in "nofile.txt", "over.bin", "sub", "sub/a.txt", "a.txt/b", "alongername.txt", "loop.txt", "wild.txt", "ring/a.txt": vm.command("cat < " + f, f.encode() + b": cannot read, or over 1 MiB\n[status -]\n")
        return vm.off()
    finally: vm.stop()
def nvme():      # an NVMe disk with a new partition table (GPT); and nano compiles itself, from this disk
    vm = Box("nvme", image("nvme", "gpt", 1), True, "3G"); size = lambda f: os.path.getsize(f"{O}/files/{f}")
    try:
        for c in ["cat < a.txt", "cat < big.txt", "bytesrev < full.bin | lines", "lines < late.txt", "cat < many/n150.txt", "grep '90 ' < late.txt | headn 5"]: vm.command(c, linux(c.replace("late", "pieces")))
        vm.command("cat < late.txt | same pieces.txt", b"the same, %d bytes\n" % size("pieces.txt")); vm.command("try g.lea foo < a.txt", b"hello foo\nhello foo\nfoobar\n"); vm.command("nano < self.txt | same b2.bin", b"the same, %d bytes\n" % size("b2.bin")); return vm.off()
    finally: vm.stop()
def keyboard():      # an AHCI disk with an old partition table (MBR)
    vm = Box("keyboard", image("keyboard", "dos", 1))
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
def flood():      # keys come faster than a slow machine takes them: some are lost, it goes on, and neither shift nor control is stuck
    vm = Box("flood", image("flood", "", 1, box="slow"))
    try:
        for hold in "shift", "ctrl_r", "shift_r", "ctrl":
            vm.down(hold, True); time.sleep(2); vm.down(hold, False)      # this one gets lost, with what follows
            for i in range(80): vm.key(["pause" if i % 7 == 0 else "right" if i % 3 == 0 else "b"], 1)
            time.sleep(4); vm.type("\necho ok\n"); t = time.time()
            while (l := [a for a in read(*vm.pixels()) if a])[-3:] != ["# echo ok", "ok", "# _"] and time.time() - t < 8: time.sleep(.1)
            assert l[-3:] == ["# echo ok", "ok", "# _"], f"BAD  flood, {hold}: {l[-6:]}"
            n = max(a.count("b") + a.count("B") for a in l[1:] if a[:2] == "# "); assert n < 45, f"BAD  flood, {hold}: nothing was lost: {l[-9:]}"; vm.log.append(f"ok   flood: 80 keys after {hold}, some lost (at most {n} of 45 letters came), then a command as usual")
        assert "STOP" not in vm.said(); return vm.off()
    finally: vm.stop()
if __name__ == "__main__":
    files()
    with Pool() as p:
        jobs = [p.apply_async(f) for f in (commands, keyboard, nvme, flood) if os.environ.get("ONLY", f.__name__) == f.__name__]; bad = 0; assert jobs
        for j in jobs:
            try: print(j.get(100))
            except AssertionError as e: print(e); bad = 1
    sys.exit(bad)
