# SPDX-License-Identifier: Apache-2.0
"""gen_fuzz.py SEED START COUNT OUT: COUNT 16-byte slots (the same layout probe_kernel.S already
uses for CSR.md), each `<one random 32-bit word>; ecall`. Deterministic from SEED: batch i is
words [START, START+COUNT) of one long, fixed stream of 200,000+ random 32-bit words, sliced by
the driver so each QEMU boot covers one 64 KiB window (4096 slots)."""
import random, struct, sys

seed, start, count, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed)
# Deterministic regardless of slicing: skip ahead by re-seeding per index rather than relying on
# stream position, so batch i really is words [start, start+count) of ONE run's worth.
ECALL = struct.pack("<I", 0x00000073)
out_bytes = bytearray(0x10000)
for i in range(count):
    r = random.Random(f"{seed}:{start + i}")
    word = r.getrandbits(32)
    chunk = struct.pack("<I", word) + ECALL
    out_bytes[16 * i:16 * i + len(chunk)] = chunk
open(out, "wb").write(out_bytes)
