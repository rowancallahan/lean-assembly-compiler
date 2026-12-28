"""Models for the box, for fuzz.py: a page walk over the bytes of the tables (Intel SDM volume 3, 4.5.4) and the list of what the program may touch; what the end of a run means; the ways out of ring 3."""
import struct
def walk(tables, base, va):   # -> (real address, ring 3 may use it, writable, executable) or None
    if va >> 47 not in (0, (1 << 17) - 1): return None      # no address
    at, user, write, run = base, True, True, True
    for shift in 39, 30, 21, 12:
        k = at + (va >> shift & 511) * 8 - base; assert 0 <= k <= len(tables) - 8, "a table outside the tables"
        e = int.from_bytes(tables[k:k + 8], "little")
        if not e & 1: return None
        user, write, run = user and bool(e & 4), write and bool(e & 2), run and not e >> 63; assert e >> 52 & 0x7ff == 0, "reserved bits"
        if shift == 21 and e & 128 or shift == 12: size = 1 << shift; return (e & (1 << 52) - 1) // size * size + va % size, user, write, run
        assert not e & 128, "a page of 1 GiB"; at = (e & (1 << 52) - 1) // 4096 * 4096
def areas(p, pages): return [(p[2], 1, 0x80000000, True, False, True), (p[3], 1, 0x81000000, True, False, False), (p[4], 8, 0x82000000, True, True, False), (p[5], pages, 0x88000000, True, True, False), (p[1], 1, p[1], False, True, True)]
def good(p, pages):
    m2 = 2 << 20; r = [(p[0], p[0] + 16384), (p[1], p[1] + m2)] + [(a, a + n * m2) for a, n, *_ in areas(p, pages)[:4]]
    return p[0] % 4096 == 0 and all(a % m2 == 0 for a in p[1:]) and p[1] < 1 << 31 and max(p) < 1 << 51 and pages <= 448 and all(r[i][1] <= r[j][0] or r[j][1] <= r[i][0] for j in range(2, 6) for i in range(j))
def allowed(p, pages, va):
    for real, n, at, user, write, run in areas(p, pages):
        if at <= va < at + (n << 21): return real + va - at, user, write, run
def end(vector, error, cs, status, length, limit):
    if vector == 128 and cs & 3 == 3: return b"\1" + bytes([status]) + length.to_bytes(4, "big") if status < 256 and length <= limit < 1 << 32 else b"\0\1"
    return bytes([0, {32: 2, 14: 5 if error & 16 else 4 if error & 2 else 3, 13: 6, 6: 7, 0: 8}.get(vector, 9)])
def gates(tss, stack, stubs):   # the fields of the manual, one after another: segments (3.4.5: limit, base, access, flags), task state (9.7), gates (7.14.1)
    seg = lambda base, limit, access, flags: struct.pack("<HHBBBB", limit & 0xffff, base & 0xffff, base >> 16 & 255, access, limit >> 16 | flags << 4, base >> 24 & 255)
    ring = lambda r, more: 0x90 | r << 5 | more      # present, not a system segment; more: 10 code that may be read, 2 data that may be written
    table = bytes(8) + seg(0, 0xfffff, ring(0, 10), 10) + seg(0, 0xfffff, ring(0, 2), 12) + seg(0, 0xfffff, ring(3, 2), 12) + seg(0, 0xfffff, ring(3, 10), 10) + seg(tss, 103, 0x89, 0) + struct.pack("<II", tss >> 32, 0)
    state = struct.pack("<I3Q8x7Q10xH", 0, stack, 0, 0, *[0] * 7, 104); assert len(state) == 104
    return table + state + b"".join(struct.pack("<HHBBHII", f & 0xffff, 8, 0, 0x80 | (3 if n == 128 else 0) << 5 | 14, f >> 16 & 0xffff, f >> 32, 0) for n in range(256) for f in [stubs + 16 * n])
