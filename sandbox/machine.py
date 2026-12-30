# SPDX-License-Identifier: GPL-2.0-only
"""The sandbox in QEMU, for the tests: keys go in and text comes out at the serial port, which the firmware serves beside keyboard and screen. UNPROVEN test glue."""
import os, re, select, shutil, socket, subprocess, tempfile, time
F = os.environ.get("OVMF", "/usr/share/OVMF")
class Machine:
    def __init__(self, img, extra=(), mem="2G"):
        self.d = tempfile.mkdtemp(prefix="box"); shutil.copy(f"{F}/OVMF_VARS_4M.fd", self.d + "/vars.fd")
        self.p = subprocess.Popen(["qemu-system-x86_64", "-machine", "q35", "-cpu", "max", "-m", mem, "-display", "none", "-net", "none", "-no-reboot", "-serial", f"unix:{self.d}/serial,server=on,wait=on", "-monitor", f"unix:{self.d}/monitor,server=on,wait=off",
            "-drive", f"if=pflash,format=raw,readonly=on,file={F}/OVMF_CODE_4M.fd", "-drive", f"if=pflash,format=raw,file={self.d}/vars.fd", "-drive", f"format=raw,file={img}", *extra], stdin=subprocess.DEVNULL)
        t = time.time()
        while not os.path.exists(self.d + "/serial"): assert time.time() - t < 10 and self.p.poll() is None; time.sleep(.02)
        self.s = socket.socket(socket.AF_UNIX); self.s.connect(self.d + "/serial"); self.all = b""; self.seen = 0
    def text(self): return re.sub(r"\x1b\[[0-9;=]*[A-Za-z]", "", self.all.decode("latin1"))      # without the colours and places
    def until(self, what, limit=60):      # the text up to and with `what`, from where we were
        t = time.time()
        while True:
            i = self.text().find(what, self.seen)
            if i >= 0: a = self.seen; self.seen = i + len(what); return self.text()[a:self.seen]
            assert time.time() - t < limit, f"no {what!r} in {self.text()[self.seen:][-600:]!r}"
            if select.select([self.s], [], [], .2)[0]: b = self.s.recv(65536); assert b, "the machine has ended"; self.all += b
    def send(self, s): self.s.sendall(s.encode())
    def do(self, line, limit=60):      # one command: what it shows, up to the next prompt
        for i in range(0, len(line), 8): self.send(line[i:i + 8]); self.until(line[i:i + 8])      # the serial port has room for 16 letters
        self.send("\r"); r = self.until("$ ", limit); assert r.startswith("\r\n"), r; return r[2:-2].replace("\r\n", "\n")
    def stop(self): self.s.close(); self.p.terminate(); self.p.wait(); shutil.rmtree(self.d)
