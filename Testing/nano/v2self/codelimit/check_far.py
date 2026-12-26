#!/usr/bin/env python3
"""check_far.py LOW HIGH CODE: independent check of the far-jump pass.  LOW / HIGH = the halves of Gen's words (from proto.py's W0.txt / W32.txt), CODE = the
RISC-V code for the same source.  Every J jump's target is read from its word, laid out again here, and compared with what CODE does."""
import sys
def words(f, k):
    b = open(f, "rb").read(); assert b and len(b) % k == 0, f; return [int.from_bytes(b[i:i+k], "little") for i in range(0, len(b), k)]
def sx(v, n): return v - (1 << n) if v >> (n - 1) & 1 else v
def jal(w): return sx((w >> 31 & 1) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21) // 4
def br(w): return sx((w >> 31 & 1) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13) // 4
L, H, C = (words(f, 4) for f in sys.argv[1:4]); assert len(L) == len(H); W = [l | h << 32 for l, h in zip(L, H)]
# walk CODE, one J instruction at a time: a far jump is auipc x16; jalr rd, lo(x16)
pos, far, p = [], 0, 0
for w in W:
    pos.append(p)
    f = w & 127 == 111 and C[p] & 0xfff == 0x817; far += f; p += 1 + f
pos.append(p); assert p == len(C), (p, len(C))
wide = 0
for i, w in enumerate(W):
    p, c = pos[i], C[pos[i]]
    if w & 127 == 111:
        t = i + (sx(w >> 32, 32) if w >> 32 else jal(w)); wide += w >> 32 != 0
        assert 0 <= t < len(W), (i, t)
        if pos[i + 1] - p == 2:
            d = C[p + 1]; assert d & 127 == 103 and d >> 12 & 7 == 0 and d >> 15 & 31 == 16 and d >> 7 & 31 == w >> 7 & 31, i
            off = sx(c & 0xfffff000, 32) + sx(d >> 20, 12); assert off % 4 == 0; got = p + off // 4
        else: assert c & 0xfff == w & 0xfff, i; got = p + jal(c)
        assert got == pos[t], (i, t, got, pos[t])
        if w >> 7 & 31 == 0 and W[i - 1] & 0x707f == 0x7063 and W[i - 2] == 0xff8f8f93: assert t == 1, (i, t)   # a push's stack check goes to the out-of-memory stub
    elif w & 127 == 99:
        assert w >> 32 == 0 and c & 0x1fff07f == w & 0x1fff07f and p + br(c) == pos[i + br(w)], i
    else: assert w == c, (i, hex(w), hex(c))
print(f"ok: {len(W)} J instructions, {wide} wide words, {far} far jumps, {4 * len(C)} bytes")
