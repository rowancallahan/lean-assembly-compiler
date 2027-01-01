import sys
sys.path.insert(0, "/home/user/wt-x86list/sandbox")
sys.path.insert(0, ".")
import disk
from machine import Machine

def prog(body):
    mov = lambda r, v: b"\x48" + bytes([0xb8 + r]) + v.to_bytes(8, "little")
    return (mov(3, 0x82001000) + mov(6, 0x82002000) + mov(7, 0x82003000) + mov(1, 1) + mov(2, 0)
            + mov(5, 0x82004000) + mov(4, 0x88ff0000) + body + b"\x31\xc0\xcd\x80")

tests = {
    "popfq": prog(open("/tmp/claude-0/s/768440520462/scratchpad/loops/popfq.bin", "rb").read()),
    "popfq_tf": prog(open("/tmp/claude-0/s/768440520462/scratchpad/loops/popfq_tf.bin", "rb").read()),
}

img = "/tmp/claude-0/s/768440520462/scratchpad/loops/popfq.img"
disk.make(img, "/tmp/claude-0/s/768440520462/scratchpad/newbox/sandbox.efi", tests)
m = Machine(img, may_stop=True)
try:
    m.until("\n$ ")
    for k in tests:
        print(k, repr(m.do(k)))
finally:
    m.stop()
