import sys, pickle, json
sys.path.insert(0, "/home/user/wt-x86list/sandbox")
sys.path.insert(0, ".")
import disk
from machine import Machine

def prog(body):
    mov = lambda r, v: b"\x48" + bytes([0xb8 + r]) + v.to_bytes(8, "little")
    return (mov(3, 0x82001000) + mov(6, 0x82002000) + mov(7, 0x82003000) + mov(1, 1) + mov(2, 0)
            + mov(5, 0x82004000) + mov(4, 0x88ff0000) + body)

sels, tests0 = pickle.load(open("/tmp/claude-0/s/768440520462/scratchpad/loops/farjmp_tests.pkl", "rb"))
tests = {k: prog(v) for k, v in tests0.items()}

img = "/tmp/claude-0/s/768440520462/scratchpad/loops/farjmp.img"
disk.make(img, "/tmp/claude-0/s/768440520462/scratchpad/newbox/sandbox.efi", tests)

results = {}
keys = list(tests.keys())
batch = 30
m = Machine(img, may_stop=True)
try:
    m.until("\n$ ")
    for i in range(0, len(keys), batch):
        for k in keys[i:i+batch]:
            results[k] = m.do(k)
        print("done", i + batch, "/", len(keys))
finally:
    m.stop()

json.dump(results, open("/tmp/claude-0/s/768440520462/scratchpad/loops/farjmp.json", "w"))
