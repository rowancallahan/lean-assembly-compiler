import subprocess, socket, time, os, struct, hashlib, json

W = "/tmp/claude-0/s/768440520462/scratchpad/rvquiet2"
os.makedirs(W, exist_ok=True)
mon = W + "/mon"
if os.path.exists(mon): os.remove(mon)
p = subprocess.Popen(["qemu-system-riscv64", "-M", "virt", "-bios", "none", "-smp", "1",
    "-nographic", "-monitor", f"unix:{mon},server=on,wait=off", "-serial", "none",
    "-kernel", "/tmp/claude-0/s/768440520462/scratchpad/probe_qc.sys"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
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
    ask(f'pmemsave 0x80000000 0x400000 "{W}/before.bin"')
    t0 = time.time()
    while True:
        r = ask("xp /1xw 0x81100000")
        if "0x0000600d" in r or "0x00000bad" in r:
            break
        assert p.poll() is None, "qemu ended"
        assert time.time() - t0 < 60, r
        time.sleep(0.2)
    ask(f'pmemsave 0x80000000 0x400000 "{W}/after.bin"')
    ask(f'pmemsave 0x81200000 128 "{W}/quiet.bin"')
finally:
    p.terminate(); p.wait()

before = open(W + "/before.bin", "rb").read()
after = open(W + "/after.bin", "rb").read()
print("code/data (0x80000000-0x80400000) hash before:", hashlib.sha256(before).hexdigest())
print("code/data (0x80000000-0x80400000) hash after: ", hashlib.sha256(after).hexdigest())
print("code/data identical:", before == after)
if before != after:
    diffs = [i for i in range(len(before)) if before[i] != after[i]]
    print("first diffs at:", diffs[:20], "count:", len(diffs))

q = open(W + "/quiet.bin", "rb").read()
names = ["mstatus", "mtvec", "mie", "pmpcfg0", "pmpcfg2", "pmpaddr0", "pmpaddr1"]
for label, base in [("before", 0), ("after", 64)]:
    print(f"-- {label} --")
    for i, n in enumerate(names):
        v, = struct.unpack_from("<Q", q, base + 8*i)
        print(f"  {n:10s} = {v:#018x}")
