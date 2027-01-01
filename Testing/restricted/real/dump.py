#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""dump.py WORK CASE: runs WORK/k.elf in QEMU, stops at entry and return of every driver call, and
writes to WORK/CASE/<n>/ : regs0 regs1 (name value), ram0 ram1 (32 MiB), disk0 disk1, out0 out1.
With BOOT=1 it stops once, at the first instruction at 0x80000000, writes WORK/CASE/0/ and ends.
QEMUCPU: the value of -cpu.
TEST glue, not proof."""
import os, re, socket, subprocess, sys, time

W, case = os.path.abspath(sys.argv[1]), sys.argv[2]
RAM, RAMSIZE = 0x80000000, 0x2000000

class Gdb:
    def __init__(self, path):
        for _ in range(200):
            try:
                self.s = socket.socket(socket.AF_UNIX); self.s.connect(path); break
            except OSError:
                time.sleep(0.05)
        self.buf = b""
    def answer(self):
        while True:
            m = re.search(rb"\$([^#]*)#..", self.buf)
            if m:
                self.buf = self.buf[m.end():]
                if not m[1].startswith(b"W"):        # after W, QEMU has closed the socket
                    self.s.sendall(b"+")
                return m[1]
            d = self.s.recv(65536)
            if not d:
                return None          # QEMU has left
            self.buf += d
    def ask(self, q):
        self.s.sendall(b"$" + q + b"#%02x" % (sum(q) % 256)); return self.answer()
    def xml(self, name):
        out, off = b"", 0
        while True:
            r = self.ask(b"qXfer:features:read:%s:%x,800" % (name.encode(), off))
            assert r[:1] in b"ml", r
            out += r[1:]; off += len(r) - 1
            if r[:1] == b"l":
                return out.decode()

def main():
    syms = {}
    for l in subprocess.run(["riscv64-linux-gnu-nm", W + "/k.elf"], check=True, capture_output=True, text=True).stdout.split("\n"):
        if l:
            a, _, n = l.split(); syms[n] = int(a, 16)
    d = f"{W}/{case}"; os.makedirs(d)
    ram = f"/dev/shm/real{os.getpid()}"
    drive = f"file={d}/disk,format=raw,if=none,id=d,cache=writethrough,rerror=report,werror=report"
    err = os.environ.get("DISKERR")          # read | write: every such request fails
    if err:
        open(d + "/dbg", "w").write(f'[inject-error]\nevent = "{err}_aio"\niotype = "{err}"\nerrno = "5"\n')
        drive = f"driver=raw,if=none,id=d,cache=writethrough,rerror=report,werror=report,file.driver=blkdebug,file.config={d}/dbg,file.image.filename={d}/disk"
    nblocks = int(os.environ.get("NBLOCKS", "16"))
    open(d + "/disk", "wb").write(b"".join((f"this is block {i:02d}\n".encode() * 32)[:512] for i in range(nblocks)))
    q = subprocess.Popen(["qemu-system-riscv64", "-M", "virt,memory-backend=ram", "-m", "128M",
        "-object", f"memory-backend-file,id=ram,size=128M,mem-path={ram},share=on", "-bios", "none", "-smp", "1",
        "-display", "none", "-monitor", "none", "-serial", f"file:{d}/serial",
        "-global", "virtio-mmio.force-legacy=false", "-drive", drive,
        "-device", "virtio-blk-device,drive=d,bus=virtio-mmio-bus.0", "-kernel", W + "/k.elf",
        "-S", "-gdb", f"unix:{d}/gdb,server=on,wait=off"]
        + (["-cpu", os.environ["QEMUCPU"]] if "QEMUCPU" in os.environ else []))
    try:
        g = Gdb(d + "/gdb")
        g.ask(b"qSupported:xmlRegisters=riscv")
        names = {}
        target = g.xml("target.xml")
        n = 0
        for inc in re.findall(r'href="([^"]+)"', target):
            for m in re.finditer(r"<reg ([^>]*)/>", g.xml(inc)):
                a = dict(re.findall(r'(\w+)="([^"]*)"', m[1]))
                n = int(a.get("regnum", n)); names[n] = a["name"]; n += 1
        def read(k):
            r = g.ask(b"p%x" % k)
            return None if not r or r[:1] == b"E" or b"x" in r else int.from_bytes(bytes.fromhex(r.decode()), "little")
        def regs():
            return {name: v for k, name in names.items() if (v := read(k)) is not None}
        pcnum = next(k for k, v in names.items() if v == "pc")
        def go():
            r = g.ask(b"c")
            if r is None or r[:1] == b"W":
                return None
            assert r[:1] in b"TS", r
            return read(pcnum)
        def bp(on, a):
            assert g.ask(b"%s1,%x,4" % (b"Z" if on else b"z", a)) == b"OK"
        entries = {syms[x]: x for x in ("blk_init", "blk_io", "putn")}
        for a in entries:
            bp(True, a)
        def snap(k, i):
            with open(ram, "rb") as f:
                open(f"{d}/{k}/ram{i}", "wb").write(f.read(RAMSIZE))
            for src, dst in (("disk", "disk"), ("serial", "out")):
                open(f"{d}/{k}/{dst}{i}", "wb").write(open(f"{d}/{src}", "rb").read())
            open(f"{d}/{k}/regs{i}", "w").write("".join(f"{a} {b}\n" for a, b in regs().items()))
        if os.environ.get("BOOT"):
            for a in entries:
                bp(False, a)
            bp(True, RAM)
            assert go() == RAM, "the first instruction was not reached"
            os.makedirs(f"{d}/0"); open(f"{d}/0/call", "w").write("boot\n"); snap(0, 0)
            print(f"{case}: stopped at the first instruction")
            return
        k = 0
        while (pc := go()) is not None:
            if pc not in entries:
                raise SystemExit(f"stopped at {pc:x}")
            os.makedirs(f"{d}/{k}"); open(f"{d}/{k}/call", "w").write(entries[pc] + "\n"); snap(k, 0)
            ra = read(next(i for i, v in names.items() if v == "ra"))
            for a in entries:
                bp(False, a)
            bp(True, ra)
            pc = go()
            assert pc == ra, f"{entries.get(pc, pc)}: no return to {ra:x}"
            snap(k, 1); bp(False, ra)
            for a in entries:
                bp(True, a)
            k += 1
        print(f"{case}: {k} driver calls, exit status {q.wait(timeout=30)}")
    finally:
        q.kill(); q.wait()
        if os.path.exists(ram):
            os.remove(ram)

main()
