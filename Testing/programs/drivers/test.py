#!/usr/bin/env python3
"""[ONLY=MACHINE] [PATIENCE=SECONDS] [FEW=WORDS] test.py OUTDIR [DIR for two screenshots]: starts OUTDIR/disk in QEMU, presses keys and compares the whole screen, pixel by pixel, with a picture made here (screen_model.py) of the text that should be there:
what the same tools say under Linux, and what is printed on the keys. Machines run in parallel. Needs qemu-system-x86, ovmf, mtools. UNPROVEN test glue."""
import hashlib, os, random, re, shutil, struct, subprocess, sys, time, uuid, zlib
from multiprocessing import Pool
import mem_model
from screen_model import pgm, picture
from fat_model import damage, scatter_all
from vm import VM, keys, png
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../nano/v2self"; O = os.path.abspath(sys.argv[1]); FONT = {n: pgm(f"{H}/fonts/{n}.pgm") for n in ("small", "medium", "large")}
COLOURS = [(205, 209, 217), (255, 255, 255), (126, 200, 145)] + [(0, 0, 0)] * 13 + [(24, 26, 31)]      # output, what is typed, the prompt; the last one is behind the letters
def screen(w, h, font, text):   # the pixels that should be there; text: pairs of letter and colour
    cw, ch, _ = FONT[font]; cols, rows = min(w // cw, 255), min(h // ch, 255); back = bytes(COLOURS[16]); o = bytearray(back * (w * h))
    for y, l in enumerate(picture(cols, rows, FONT[font], COLOURS, text + [(95, 1)])):
        for j in range(3): o[y * w * 3 + j:(y * w + cols * cw) * 3 + j:3] = l[j::4]
    return bytes(o)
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
    w("full.bin", b"0123456789abcd\n\n" * 65536); w("over.bin", b"x" * (1 << 20 | 1)); w("sub/dir/deep.txt", b"far down\n"); w("sub/say.txt", b"Every letter here is drawn by a program that nano compiled,\nand a theorem says that the picture is right.\n"); w("pieces.txt", b"".join(b"piece %d\n" % (i * i) for i in range(50000)))
    for i in range(300): w(f"many/n{i}.txt", b"number %d\n" % i)
    shutil.copy(O + "/box/tools/w/grep.lean", d + "/g.lea"); shutil.copy(O + "/box/tools/w/glob.x86", d + "/glob.bin"); shutil.copy(V + "/B2.bin", d + "/b2.bin"); shutil.copy(V + "/self_S_input.txt", d + "/self.txt")
class Box(VM):
    def __init__(self, name, disk, nvme=False, mem="2G", more=(), font="small"):
        self.disk = disk; self.hash = self.sha(); super().__init__(O, ["-drive", f"format=raw,file={disk}" + (",if=none,id=d" if nvme else "")] + ["-device", "nvme,drive=d,serial=1"] * nvme + list(more), mem); self.name, self.text, self.log, self.font = name, [], [], font; self.add(b"nanobox: no operating system. Tools compiled by nano, each with a proved theorem. Type help.\n", 0); self.prompt()
        try: self.expect("the prompt", 60); self.memory()
        except: self.stop(); raise
    def memory(self):      # nano's list of free pages against the firmware's map
        raw, got = (bytes.fromhex(re.search(k + " ([0-9a-f]+)\n", self.said())[1]) for k in ("MAP", "FREE")); d = raw[0] | raw[1] << 8; got, want = mem_model.ranges(got), mem_model.free(d, raw[2:])
        assert got == want and got, f"BAD  {self.name}: free pages: {got}, not {want}"; self.log.append(f"ok   {self.name}: memory: {len(raw) // d} entries of the firmware, {len(got)} free ranges, {sum(b - a for a, b in got) // 256} MiB")
    def sha(self): return hashlib.file_digest(open(self.disk, "rb"), "sha256").hexdigest()
    def expect(self, what, sec=float(os.environ.get("PATIENCE", 20))):      # the screen shows the end of self.text
        t = time.time()
        while True:
            w, h, got = self.pixels(); want = screen(w, h, self.font, self.text)
            if got == want:
                if what: self.log.append(f"ok   {self.name}: {what}  [{time.time() - t:.2f} s]")
                return w, h, got
            if time.time() - t > sec or self.p.poll() is not None or "STOP" in self.said():
                f = f"{O}/{self.name}"; png(f + ".got.png", w, h, got); png(f + ".want.png", w, h, want); bad = sum(got[i:i + 3] != want[i:i + 3] for i in range(0, len(got), 3))
                raise AssertionError("\n".join(self.log + [f"BAD  {self.name}: {what}: {bad} pixels differ; {f}.got.png, {f}.want.png; serial: {self.said()[-300:]!r}"]))
            time.sleep(.02)
    def command(self, c, answer, look=True):      # look: also before the enter key
        self.write(c + "x\b" * look); self.expect("typed: " + c[:60]) if look else self.log.append(f"     {self.name}: {c}"); self.type("\n"); self.add(b"\n" + answer, 0); self.prompt(); return self.expect("   answered")
    def press(self, l, colour=1):      # keys and what they print; "\b" rubs out. QEMU's keyboard keeps 16 scan codes, and this machine may stand still for a while: so wait for the echo before there are more
        n = 0
        for k, c in l:
            if n + 3 * len(k) > 12: self.expect(""); n = 0
            self.key(k); n += 3 * len(k)
            if c == "\b": self.text = self.text[:-1]
            else: self.add(c.encode(), colour)
    def write(self, s): self.press([(keys(c), c) for c in s])
    def add(self, b, colour): self.text = self.text + [(x, colour) for x in b]
    def prompt(self): self.add(b"# ", 2)
    def off(self):
        self.type("off\n"); self.p.wait(20); assert self.sha() == self.hash, f"BAD  {self.name}: something wrote to the disk"
        return "\n".join(self.log + [f"ok   {self.name}: switched off, not a byte of the disk has changed"])
def read(w, h, got):      # the lines of text on the screen, in small letters
    cw, ch, _ = FONT["small"]; glyph = {bytes(x for i, x in enumerate(b"".join(picture(1, 1, FONT["small"], COLOURS, [(c, k)]))) if i % 4 < 3): chr(c) for c in range(32, 127) for k in range(3)}
    return ["".join(glyph[b"".join(got[((y + k) * w + x) * 3:((y + k) * w + x + cw) * 3] for k in range(ch))] for x in range(0, w // cw * cw, cw)).rstrip() for y in range(0, h // ch * ch, ch)]
def linux(c, d=O + "/files"):      # the answer of the same tools under Linux
    r = subprocess.run(["bash", "-c", f"cd {d}; set -o pipefail; " + re.sub(r"(^|\| )(\w+)", lambda m: m[1] + O + "/box/tools/" + m[2], c)], capture_output=True); assert r.returncode in (0, 1), r; return r.stdout + (b"[status 1]\n" if r.returncode else b"")
def commands():      # an AHCI disk without partitions
    vm = Box("commands", image("commands", "", 1))
    try:
        for c in ["echo no operating system here", "cat < a.txt", "grep foo < a.txt | uniq", "grep zzz < a.txt"]: pic = vm.command(c, linux(c))
        if len(sys.argv) > 2: png(sys.argv[2] + "/screen.png", *pic)
        for c in ["cat < ascii.txt", "cat < empty.txt", "glob '*9?9 *' < big.txt", "cat < big.txt", "cat < sub/dir/deep.txt", "cat < many/n299.txt", "echo '" + "wrap " * 60 + "'"]: vm.command(c, linux(c))
        vm.command("bytesrev < full.bin | bytesrev | same full.bin", b"the same, %d bytes\n" % os.path.getsize(O + "/files/full.bin"))      # 1 MiB, the most a tool can take
        vm.command("echo 'a  b' \"C|D\" ~!@#$%^&*()_+{}:?>", b"a  b C|D ~!@#$%^&*()_+{}:?>\n")
        vm.command("cat < late.txt | same pieces.txt", b"the same, %d bytes\n" % os.path.getsize(O + "/files/pieces.txt"))      # its clusters lie in any order
        for f in "nofile.txt", "over.bin", "sub", "sub/a.txt", "a.txt/b", "alongername.txt", "loop.txt", "wild.txt", "ring/a.txt": vm.command("cat < " + f, f.encode() + b": cannot read, or over 1 MiB\n[status -]\n")
        return vm.off()
    finally: vm.stop()
def nvme():      # an NVMe disk with a new partition table (GPT); and nano compiles itself, from this disk
    vm = Box("nvme", image("nvme", "gpt", 1), True, "3G"); size = lambda f: os.path.getsize(f"{O}/files/{f}")
    try:
        for c in ["cat < a.txt", "cat < big.txt", "wc -l < late.txt", "cat < many/n150.txt", "grep '90 ' < late.txt | head -n 5"]: vm.command(c, linux(c.replace("late", "pieces")))
        vm.command("bytesrev < full.bin | bytesrev | same full.bin", b"the same, %d bytes\n" % size("full.bin"))      # 1 MiB, the most a tool can take
        vm.command("cat < late.txt | same pieces.txt", b"the same, %d bytes\n" % size("pieces.txt")); vm.command("try g.lea foo < a.txt", b"hello foo\nhello foo\nfoobar\n"); vm.command("nano < self.txt | same b2.bin", b"the same, %d bytes\n" % size("b2.bin")); return vm.off()
    finally: vm.stop()
def keyboard():      # an AHCI disk with an old partition table (MBR)
    vm = Box("keyboard", image("keyboard", "dos", 1))
    try:
        rows = [("1234567890-=", "!@#$%^&*()_+"), ("qwertyuiop[]", "QWERTYUIOP{}"), ("asdfghjkl;'`", "ASDFGHJKL:\"~"), ("\\zxcvbnm,./ ", "|ZXCVBNM<>? ")]
        every = [(keys(a)[-1], a, b) for p, q in rows for a, b in zip(p, q)] + [(f"kp_{n}", c, c) for n, c in zip(["7", "8", "9", "subtract", "4", "5", "6", "add", "1", "2", "3", "0", "decimal", "multiply", "divide"], "789-456+1230.*/")]
        for shift, caps in ("", 0), ("", 1), ("shift", 0), ("shift", 1), ("shift_r", 0), ("shift_r", 1):
            if caps: [vm.down("caps_lock", d) for d in (True, True, True, True, False)]      # held: it repeats, an even number of times, and switches once
            for k in "up", "delete", "home", "f1", "f12", "num_lock", "scroll_lock", "alt", "alt_r", "pause", "print", "insert": vm.key([k]); vm.write("7"); vm.expect(""); vm.write("\b"); vm.expect("")      # nothing visible
            if shift: vm.down(shift, True)
            before = vm.text; vm.press([([k], b if (a.isalpha() and bool(shift) != bool(caps)) or (not a.isalpha() and shift) else a) for k, a, b in every])
            if shift: vm.down(shift, False)
            vm.expect(f"every key, {shift or 'no shift'}, caps lock {'on' if caps else 'off'}")
            if caps: vm.key(["caps_lock"])
            vm.press([(["ctrl" if i % 2 else "ctrl_r", "h"], "\b") for i in range(len(every))])      # control-h rubs out
            assert vm.text == before; vm.expect("   control-h")
        vm.write("echo 1"); vm.key(["kp_enter"]); vm.add(b"\n1\n", 0); vm.prompt(); vm.expect("the other enter"); return vm.off()
    finally: vm.stop()
def fonts():      # three sizes, on a screen of 1920 x 1080
    vm = Box("fonts", image("fonts", "", 1), more=["-vga", "none", "-device", "VGA,edid=on,xres=1920,yres=1080,vgamem_mb=32"], font="medium")
    try:
        w, _, b = vm.command("cat < sub/say.txt", linux("cat < sub/say.txt"))
        if len(sys.argv) > 2: png(sys.argv[2] + "/screen_1080.png", w, 320, b)      # the upper part
        vm.command("cat < big.txt", linux("cat < big.txt"))
        for f in "large", "small", "medium", "large":
            vm.write("font " + f); vm.type("\n"); vm.add(b"\n", 0); vm.prompt(); vm.font = f; vm.expect("font " + f); vm.command("cat < ascii.txt", linux("cat < ascii.txt"))
        vm.command("font huge", b"font small, font medium or font large\n[status -]\n"); vm.command("echo a longer line | font small", b"font small, font medium or font large\n[status -]\n"); return vm.off()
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
WHY = {"read": "it read what it may not read", "write": "it wrote what it may not write", "jump": "it jumped where there is no code", "forbidden": "a forbidden instruction or address", "unknown": "no such instruction", "division": "a division",
       "other": "another trap", "time": "time is over", "length": "a status above 255 or a length above 15 MiB"}
def programs():      # box.s -> files/NAME.bin and the runs: command, what must be on the screen
    first, *rest = re.split(r"(?m)^(?=#= )", open(H + "/box.s").read()); body, runs = "", []
    for r in reversed(rest):
        line, code = r.split("\n", 1); words, want = line[3:].rsplit(": ", 1); name = words.split()[0]; runs.insert(0, (words, want)); body = code if code.strip() else body; src = f"{O}/files/{name}"
        if os.path.exists(src + ".bin"): continue
        open(src + ".s", "w").write(first + body); sh("as", src + ".s", "-o", src + ".o"); sh("ld", "-Ttext=0x80000000", "-e0x80000000", "--oformat=binary", src + ".o", "-o", src + ".bin"); os.remove(src + ".s"); os.remove(src + ".o")
    return runs
def box(part, of=3):      # programs that nobody has proved, shut in: each must end as box.s says, and the next command must work
    vm = Box(f"box{part}", image(f"box{part}", "", 1), more=["-smp", "2"]); boss = int.from_bytes(bytes.fromhex(re.search("BOX ([0-9a-f]+)\n", vm.said())[1]), "little")
    try:
        few = os.environ.get("FEW")      # faults.py: only runs with these words, all on one machine
        for words, want in [x for i, x in enumerate(RUNS) if (re.search(few, x[0]) if few else i % of == part or x[0] in ("mark", "look a"))]:
            words = re.sub(r"BOSS\+?(\w*)", lambda m: f"{boss + int(m[1] or '0', 16):x}", words); a, _, b = words.partition(" ")
            vm.command(f"box {a}.bin {b}".strip(), b"the box stopped the program: " + WHY[want].encode() + b"\n[status -]\n" if want in WHY else open(f"{O}/files/{want[1:]}", "rb").read() if want[0] == "*" else want.encode() + b"\n", False)
        vm.command("box glob.bin foo < a.txt", linux("grep foo < a.txt")); vm.command("cat < a.txt | box glob.bin foo | uniq", linux("grep foo < a.txt | uniq")); vm.command("grep foo < a.txt", linux("grep foo < a.txt")); vm.command("box nofile.bin", b"nofile.bin: cannot read, or too long\n[status -]\n"); return vm.off()
    finally: vm.stop()
def box0(): return box(0)
def box1(): return box(1)
def box2(): return box(2)
if __name__ == "__main__":
    files(); RUNS = programs()
    with Pool() as p:
        jobs = [p.apply_async(f) for f in (commands, keyboard, nvme, flood, fonts, box0, box1, box2) if f.__name__.startswith(os.environ.get("ONLY", ""))]; bad = 0; assert jobs
        for j in jobs:
            try: print(j.get(200))
            except AssertionError as e:
                if not str(e).startswith(("ok", "BAD")): raise
                print(e); bad = 1
    sys.exit(bad)
