import subprocess, socket, time, os, struct, json

W = "/tmp/claude-0/s/768440520462/scratchpad/rvpriv"
os.makedirs(W, exist_ok=True)
mon = W + "/mon"
if os.path.exists(mon): os.remove(mon)
p = subprocess.Popen(["qemu-system-riscv64", "-M", "virt", "-bios", "none", "-smp", "1",
    "-nographic", "-monitor", f"unix:{mon},server=on,wait=off", "-serial", "none",
    "-kernel", "/tmp/claude-0/s/768440520462/scratchpad/probe_priv.sys"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    t0 = time.time()
    while not os.path.exists(mon):
        assert time.time() - t0 < 10
        time.sleep(0.05)
    s = socket.socket(socket.AF_UNIX); s.settimeout(30); s.connect(mon)
    def ask(c):
        if c: s.sendall(c.encode() + b"\n")
        r = b""
        while not r.endswith(b"(qemu) "):
            d = s.recv(65536); assert d; r += d
        return r.decode("latin1")
    ask("")
    t0 = time.time()
    while True:
        r = ask("xp /1xw 0x81100000")
        if "0x0000600d" in r or "0x00000bad" in r:
            break
        assert p.poll() is None, "qemu ended"
        assert time.time() - t0 < 60, r
        time.sleep(0.2)
    ask(f'pmemsave 0x81000000 256 "{W}/results"')
finally:
    p.terminate(); p.wait()
data = open(W + "/results", "rb").read()
names = [l.strip() for l in open("/tmp/claude-0/s/768440520462/scratchpad/priv_names.txt")]
out = {}
for i, name in enumerate(names):
    cause, tval = struct.unpack_from("<QQ", data, 16*i)
    out[name] = (cause, tval)
json.dump(out, open(W + "/priv_results.json", "w"), indent=1)
for k, v in out.items():
    print(k, v)
