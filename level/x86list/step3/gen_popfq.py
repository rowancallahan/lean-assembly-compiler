import random, struct, json

def mov_eax(v):
    return b"\xb8" + struct.pack("<I", v & 0xFFFFFFFF)

def block(v):
    b = mov_eax(v)
    b += b"\x50"        # push rax
    b += b"\x9d"        # popfq
    b += b"\x9c"        # pushfq
    b += b"\x58"        # pop rax
    b += b"\x41\xd1\xc4"  # rol r12d, 1
    b += b"\x41\x31\xc4"  # xor r12d, eax
    return b

rng = random.Random("step3-popfq")
vals = [1 << i for i in range(32) if i != 8]  # exclude TF (bit 8): traps immediately, tested alone
vals += [rng.getrandbits(32) & ~0x100 for _ in range(50)]  # random mixtures, TF forced off

body = b"\x45\x31\xe4" + b"".join(block(v) for v in vals) + b"\x44\x89\xe7"
with open("/tmp/claude-0/s/768440520462/scratchpad/loops/popfq.bin", "wb") as f:
    f.write(body)
json.dump(vals, open("/tmp/claude-0/s/768440520462/scratchpad/loops/popfq_vals.json", "w"))

# TF alone
tf_body = b"\x45\x31\xe4" + block(1 << 8) + b"\x44\x89\xe7"
with open("/tmp/claude-0/s/768440520462/scratchpad/loops/popfq_tf.bin", "wb") as f:
    f.write(tf_body)

print(len(vals), len(body))
