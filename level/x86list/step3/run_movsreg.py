import json, sys, os
sys.path.insert(0, "/home/user/wt-x86list/sandbox")
sys.path.insert(0, ".")
import disk
from machine import Machine

SELS = json.load(open("/tmp/claude-0/s/768440520462/scratchpad/loops/selectors.json"))
BOX = "/tmp/claude-0/s/768440520462/scratchpad/newbox/sandbox.efi"
RJ = "/tmp/claude-0/s/768440520462/scratchpad/loops/movsreg.json"

REGS = {"ds": 3, "es": 0, "fs": 4, "gs": 5}

def mov(r, v):
    return b"\x48" + bytes([0xb8 + r]) + v.to_bytes(8, "little")

def setup():
    return (mov(3, 0x82001000) + mov(6, 0x82002000) + mov(7, 0x82003000) + mov(1, 1) + mov(2, 0)
            + mov(5, 0x82004000) + mov(4, 0x88ff0000))

def program(regcode, sel):
    # mov ax, sel ; mov Sreg, ax ; finish status 1
    body = b"\x66\xb8" + sel.to_bytes(2, "little") + b"\x8e" + bytes([0xc0 | (regcode << 3)]) + b"\xbf\x01\x00\x00\x00\x31\xc0\xcd\x80"
    return setup() + body

items = [(f"{r}{i}", regcode, sel) for r, regcode in REGS.items() for i, sel in enumerate(SELS)]
results = {}
if os.path.exists(RJ):
    results = json.load(open(RJ))
    print(f"resuming, {len(results)} done", flush=True)

BATCH = 30
O = "/tmp/claude-0/s/768440520462/scratchpad/loops"
for base in range(0, len(items), BATCH):
    chunk = items[base:base+BATCH]
    if all(k in results for k, _, _ in chunk):
        continue
    files = {f"T{i}": program(regcode, sel) for i, (k, regcode, sel) in enumerate(chunk)}
    img = f"{O}/ms_{base}.img"
    disk.make(img, BOX, files)
    m = Machine(img, may_stop=True)
    try:
        m.until("\n$ ")
        for i, (k, regcode, sel) in enumerate(chunk):
            results[k] = m.do(f"T{i}")
    finally:
        m.stop()
    os.remove(img)
    with open(RJ, "w") as f:
        json.dump(results, f)
    print(f"batch {base}: {len(chunk)} done, total {len(results)}", flush=True)

print(f"done {len(results)} / {len(items)}", flush=True)
