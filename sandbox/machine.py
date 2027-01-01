# SPDX-License-Identifier: GPL-2.0-only
"""The sandbox in QEMU, for the tests: keys go in and text comes out at the serial port, which the firmware serves beside keyboard and screen. The text goes to a file: a socket that is not read in time gives the firmware an error, and then the machine stops. UNPROVEN test glue."""
import os, re, shutil, socket, subprocess, tempfile, time
F = os.environ.get("OVMF", "/usr/share/OVMF")
def reach(path):      # a socket to QEMU, which has the file a moment before it listens
    s = socket.socket(socket.AF_UNIX); t = time.time()
    while s.connect_ex(path): assert time.time() - t < 10, path; time.sleep(.02)
    return s
class Machine:
    def __init__(self, img, extra=(), mem=os.environ.get("MEM", "2G"), may_stop=False, cpu="max", drive=None, board=os.environ.get("BOARD", "q35")):      # drive: other arguments for the disk
        self.may_stop = may_stop
        self.d = tempfile.mkdtemp(prefix="box"); shutil.copy(f"{F}/OVMF_VARS_4M.fd", self.d + "/vars.fd"); os.mkfifo(self.d + "/in"); self.i = os.open(self.d + "/in", os.O_RDWR)
        self.p = subprocess.Popen(["qemu-system-x86_64", "-machine", board, "-cpu", cpu, "-m", mem, "-display", "none", "-net", "none", "-no-reboot", "-chardev", f"file,id=s,path={self.d}/out,input-path={self.d}/in", "-serial", "chardev:s", "-monitor", f"unix:{self.d}/monitor,server=on,wait=off",
            "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={self.d}/vars.fd", *(drive or (("-drive", f"format=raw,file={img}") if board == "q35" else ("-drive", f"format=raw,file={img},if=none,id=l", "-device", "ahci,id=a", "-device", "ide-hd,drive=l,bus=a.0"))), *extra], stdin=subprocess.DEVNULL)
        t = time.time()
        while not os.path.exists(self.d + "/out"): assert time.time() - t < 10 and self.p.poll() is None; time.sleep(.02)
        self.o = open(self.d + "/out", "rb"); self.text = self.rest = ""
    def more(self):      # what has come, without the colours and places; a piece of such a sequence at the end waits for its rest
        b = self.o.read()
        if not b: assert self.p.poll() is None, "the machine has ended"; time.sleep(.005); return
        assert self.may_stop or b"STOP" not in b, "the machine says STOP"; t = re.sub(r"\x1b\[[0-9;=]*[A-Za-z]", "", self.rest + b.decode("latin1")); i = t.find("\x1b"); i = len(t) if i < 0 else i; self.text += t[:i]; self.rest = t[i:]; assert len(self.rest) < 40
    def read(self, seconds):      # and take what comes
        t = time.time()
        while time.time() - t < seconds: self.more()
    def until(self, what, limit=60):      # the text up to and with `what`, from where we were
        t = time.time(); f = 0
        while (i := self.text.find(what, f)) < 0: assert time.time() - t < limit, f"no {what!r} in {limit} s: {self.text[-600:]!r}"; f = max(0, len(self.text) - len(what)); self.more()
        i += len(what); r = self.text[:i]; self.text = self.text[i:]; return r
    def send(self, s): os.write(self.i, s.encode())
    def do(self, line, limit=60):      # one command: what it shows, up to the next prompt
        for i in range(0, len(line), 8): self.send(line[i:i + 8]); self.until(line[i:i + 8].replace("\\", "\\\\"))      # the serial port has room for 16 letters
        self.send("\r"); r = self.until("$ ", limit); assert r.startswith("\r\n"), r; return r[2:-2].replace("\r\n", "\n")
    def monitor(self, line):      # what QEMU says to a line for it
        s = socket.socket(socket.AF_UNIX); s.settimeout(10); s.connect(self.d + "/monitor"); r = b""
        while not r.endswith(b"(qemu) "):
            d = s.recv(65536); r += d
            if not d: raise ConnectionResetError("QEMU has ended")
        s.sendall(line.encode() + b"\n"); r = b""
        while not r.endswith(b"(qemu) "):
            d = s.recv(65536); r += d
            if not d: raise ConnectionResetError("QEMU has ended")
        s.close(); return r.decode().split("\n", 1)[1][:-7].replace("\r", "")
    def stop(self): self.p.terminate(); self.p.wait(); os.close(self.i); self.o.close(); shutil.rmtree(self.d)
