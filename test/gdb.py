# SPDX-License-Identifier: GPL-2.0-only
"""QEMU's own debugger, for start.py and gate.py. UNPROVEN test glue."""
import re, socket, time
class Debugger:
    def __init__(self, path):
        self.s = socket.socket(socket.AF_UNIX); t = time.time()
        while True:
            try: self.s.connect(path); break
            except (FileNotFoundError, ConnectionRefusedError): assert time.time() - t < 20; time.sleep(.05)
        self.b = b""
    def send(self, p): self.s.sendall(b"$" + p + b"#%02x" % (sum(p) % 256))
    def answer(self, wait=120):
        self.s.settimeout(wait)
        while not (m := re.search(rb"\$([^#]*)#..", self.b, re.S)): d = self.s.recv(1 << 16); assert d; self.b += d
        self.b = self.b[m.end():]; self.s.sendall(b"+"); return m[1]
    def ask(self, p): self.send(p); return self.answer()
    def ok(self, p): a = self.ask(p); assert a == b"OK", (p, a)
    def go(self): self.send(b"c"); a = self.answer(); assert a[:3] in (b"T05", b"S05"), a
    def regs(self): a = bytes.fromhex(self.ask(b"g").decode()); return [int.from_bytes(a[8 * i:8 * i + 8], "little") for i in range(17)]      # rax rbx rcx rdx rsi rdi rbp rsp r8 .. r15 rip
    def read(self, at, n):
        out = b""
        while len(out) < n: a = self.ask(b"m%x,%x" % (at + len(out), min(1024, n - len(out)))); assert a[:1] != b"E", (hex(at + len(out)), a); out += bytes.fromhex(a.decode())
        return out
    def monitor(self, c):
        self.send(b"qRcmd," + c.encode().hex().encode()); out = b""
        while (a := self.answer()) != b"OK": assert a[:1] == b"O", a; out += bytes.fromhex(a[1:].decode())
        return out.decode()
