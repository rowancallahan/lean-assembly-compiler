"""QEMU for the tests: starts OUT/disk by the firmware, presses keys, reads the picture on the screen. Stopped by its process id, and after 100 s in any case. UNPROVEN test glue."""
import json, os, shutil, socket, subprocess, tempfile, time
F = os.environ.get("OVMF", "/usr/share/OVMF")
SHIFTED = dict(zip('!@#$%^&*()_+{}|:"~<>?', "1234567890-=[]\\;'`,./"))
NAMES = {" ": "spc", "-": "minus", "=": "equal", "[": "bracket_left", "]": "bracket_right", "\\": "backslash", ";": "semicolon", "'": "apostrophe", "`": "grave_accent", ",": "comma", ".": "dot", "/": "slash", "\n": "ret", "\b": "backspace", "\t": "tab"}
def keys(c):   # the keys for a character on an American keyboard
    if c.isupper(): return ["shift", c.lower()]
    if c in SHIFTED: return ["shift", NAMES.get(SHIFTED[c], SHIFTED[c])]
    return [NAMES.get(c, c)]
class VM:
    def __init__(self, out, extra=(), mem="2G"):
        self.d = tempfile.mkdtemp(prefix="vm"); shutil.copy(f"{F}/OVMF_VARS_4M.fd", f"{self.d}/vars.fd"); self.serial = f"{self.d}/serial"
        self.p = subprocess.Popen(["timeout", "-k", "2", "100", "qemu-system-x86_64", "-machine", "q35", "-cpu", "max", "-m", mem, "-display", "none", "-net", "none", "-no-reboot", "-serial", "file:" + self.serial, "-qmp", f"unix:{self.d}/qmp,server=on,wait=off",
            "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={self.d}/vars.fd", *extra] + (["-enable-kvm"] if os.access("/dev/kvm", os.W_OK) else []), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)      # `timeout` ends it whatever happens here
        t = time.time()
        while not os.path.exists(f"{self.d}/qmp"): assert time.time() - t < 10 and self.p.poll() is None; time.sleep(.02)
        self.s = socket.socket(socket.AF_UNIX); self.s.settimeout(20); self.s.connect(f"{self.d}/qmp"); self.f = self.s.makefile("r"); self.f.readline(); self.do("qmp_capabilities")
    def do(self, cmd, **a):
        self.s.sendall(json.dumps({"execute": cmd, "arguments": a}).encode() + b"\n")
        while True:
            r = json.loads(self.f.readline()); assert "error" not in r, r
            if "return" in r: return r["return"]
    def key(self, ks, hold=4): self.do("send-key", keys=[{"type": "qcode", "data": k} for k in ks], **{"hold-time": hold}); time.sleep(hold / 1000 * 2 + .004)
    def down(self, k, d): self.do("input-send-event", events=[{"type": "key", "data": {"down": d, "key": {"type": "qcode", "data": k}}}]); time.sleep(.012)
    def type(self, s):
        for c in s: self.key(keys(c))
    def pixels(self):   # -> width, lines of pixels: 1 for white, 0 for black, 2 for anything else
        self.do("screendump", filename=f"{self.d}/s.ppm"); b = open(f"{self.d}/s.ppm", "rb").read(); magic, wh, _, rest = b.split(b"\n", 3); assert magic == b"P6"; w, h = map(int, wh.split())
        t = bytes([0] + [2] * 254 + [1]); r, g, l = rest[0::3], rest[1::3], rest[2::3]; assert len(r) == w * h
        px = r.translate(t) if r == g == l else bytes(2 if not a == b == c else t[a] for a, b, c in zip(r, g, l)); return w, [px[i * w:i * w + w] for i in range(h)]
    def said(self): return open(self.serial, "rb").read().decode(errors="replace")
    def stop(self):
        self.p.terminate(); self.p.wait();      # timeout passes it on
        shutil.rmtree(self.d)
def png(path, w, lines):   # one bit per pixel
    import struct, zlib
    c = lambda k, d: struct.pack(">I", len(d)) + k + d + struct.pack(">I", zlib.crc32(k + d))
    rows = b"".join(b"\0" + int("".join("1" if p else "0" for p in l).ljust((w + 7) // 8 * 8, "0"), 2).to_bytes((w + 7) // 8, "big") for l in lines)
    open(path, "wb").write(b"\x89PNG\r\n\x1a\n" + c(b"IHDR", struct.pack(">IIBBBBB", w, len(lines), 1, 0, 0, 0, 0)) + c(b"IDAT", zlib.compress(rows, 9)) + c(b"IEND", b""))
