"""The free pages of a UEFI memory map, by counting begins and ends in order: used by fuzz.py and test.py."""
import struct
def free(d, raw):   # -> [(first page, page after the last one)]
    ev = {}
    for i in range(len(raw) // d):
        kind, start, n = struct.unpack("<I4xQ8xQ", raw[i * d:i * d + 32]); a = start // 4096; b = min(a + n, 2 ** 52)
        if a < b:
            for p, s in (a, 1), (b, -1): ev.setdefault(p, [0, 0])[kind != 7] += s
    good = bad = 0; r = []
    for p in sorted(ev):
        was = good > 0 and bad == 0; good += ev[p][0]; bad += ev[p][1]; now = good > 0 and bad == 0
        if now and not was: r.append([p, None])
        if was and not now: r[-1][1] = p
    return [tuple(a) for a in r]
def ranges(out): return [struct.unpack(">QQ", out[i:i + 16]) for i in range(0, len(out), 16)]
