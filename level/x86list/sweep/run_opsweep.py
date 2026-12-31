#!/usr/bin/env python3
"""run_opsweep.py CLASSIFY_JSON OUT RESULT_JSON: builds one program per classified opcode (preamble sets rax to the
code window's own address, then the probe bytes from classify.py, padded with NOP, then finish), boots them in
batches of 200 in one QEMU session each (as sandbox/test.py's by_hand does), records the sandbox's own answer."""
import json, sys
sys.path.insert(0, "/home/user/wt-x86list/sandbox")
import disk
from machine import Machine

CJ, O, RJ = sys.argv[1], sys.argv[2], sys.argv[3]
classified = json.load(open(CJ))

def program(probe_hex):
    probe = bytes.fromhex(probe_hex)
    return (b"\x48\xb8" + (0x80000000).to_bytes(8, "little")
            + probe
            + b"\x90" * 16
            + b"\x48\xc7\xc0\x00\x00\x00\x00"
            + b"\x48\xc7\xc7\x01\x00\x00\x00"
            + b"\xcd\x80")

items = [(op, d) for op, d in classified.items() if d.get("probe_hex") is not None]
results = {}
BATCH = 150
for base in range(0, len(items), BATCH):
    chunk = items[base:base + BATCH]
    files = {f"T{op}": program(d["probe_hex"]) for op, d in chunk}
    img = f"{O}/run{base}.img"
    disk.make(img, f"{O}/sandbox.efi", files)
    before = open(img, "rb").read()
    m = Machine(img, may_stop=True)
    try:
        m.until("\n$ ")
        for name in files:
            results[name[1:]] = m.do(name)
    finally:
        m.stop()
    changed = open(img, "rb").read() != before
    print(f"batch {base}: {len(chunk)} probes, disk_changed={changed}", flush=True)

with open(RJ, "w") as f:
    json.dump(results, f, indent=1)
print("done", len(results))
