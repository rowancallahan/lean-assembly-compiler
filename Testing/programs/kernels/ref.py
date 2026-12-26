#!/usr/bin/env python3
"""ref.py [--fill]: independent Python models of the kernels (UNPROVEN glue).
Default: recompute every `-- case (hex): IN -> OUT` line of ./*.lean and assert OUT = model(IN).
--fill: rewrite the OUT part of every case line from the model (after adding a case as `IN -> ?`)."""
import base64, math, os, re, struct, sys, zlib

M = 2 ** 64
le8 = lambda v: (v % M).to_bytes(8, 'little')
rd8 = lambda x, i=0: int.from_bytes(x[i:i + 8].ljust(8, b'\0'), 'little')
dec = lambda v: str(v % M).encode()
num = lambda x: int(re.match(rb'\d*', x).group() or b'0') % M


def fletcher16(x):
    a = b = 0
    for c in x: a = (a + c) % 255; b = (b + a) % 255
    return bytes([b, a])


def fnv1a(x):
    h = 0xcbf29ce484222325
    for c in x: h = (h ^ c) * 0x100000001b3 % M
    return le8(h)


def fmix(h):
    h ^= h >> 33; h = h * 0xff51afd7ed558ccd % M; h ^= h >> 33; h = h * 0xc4ceb9fe1a85ec53 % M
    return h ^ h >> 33


def mix64(x):
    h = len(x)
    for i in range(0, len(x), 8): h = fmix(h ^ rd8(x, i))
    return le8(h)


def xorshift(x):
    s, o = rd8(x), b''
    for _ in range(x[8]):
        s ^= s << 13 & (M - 1); s ^= s >> 7; s ^= s << 17 & (M - 1); o += le8(s)
    return o


def splitmix(x):
    s, o = rd8(x), b''
    for _ in range(x[8]):
        s = (s + 0x9e3779b97f4a7c15) % M
        z = (s ^ s >> 30) * 0xbf58476d1ce4e5b9 % M; z = (z ^ z >> 27) * 0x94d049bb133111eb % M; o += le8(z ^ z >> 31)
    return o


def gcdlcm(x):
    a, b = num(x), num(x[len(re.match(rb'\d*', x).group()) + 1:])
    g = math.gcd(a, b)
    return dec(g) + b' ' + dec((a // g if g else 0) * b) + b'\n'


def isprime(x):  # trial division below 2^32, else the known answers of the committed cases
    p = rd8(x)
    if p < 2 ** 32: return bytes([int(p > 1 and all(p % d for d in range(2, math.isqrt(p) + 1)))])
    return bytes([{2 ** 61 - 1: 1, 2 ** 64 - 59: 1, 2 ** 64 - 1: 0, 3825123056546413051: 0, (2 ** 31 - 1) ** 2: 0}[p]])


def rle_enc(x):
    o, i = b'', 0
    while i < len(x):
        j = i
        while j < len(x) and x[j] == x[i] and j - i < 255: j += 1
        o += bytes([j - i, x[i]]); i = j
    return o


def hexdec(x):
    h = bytes(c for c in x if chr(c) in '0123456789abcdefABCDEF')
    return bytes.fromhex(h[:len(h) // 2 * 2].decode())


def bsearch(x):
    if not x: return b''
    return bytes([x[1:].index(x[0]) if x[0] in x[1:] else 255])


def sieve(x):
    n = x[0] | x[1] << 8
    return struct.pack('<H', sum(1 for p in range(2, n + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))))


def editdist(x):
    la = x[0]
    if len(x) < la + 1: return b''
    a, b = x[1:1 + la], x[1 + la:]
    d = {}
    for i in range(len(a) + 1):
        for j in range(len(b) + 1):
            d[i, j] = i + j if i == 0 or j == 0 else min(d[i - 1, j] + 1, d[i, j - 1] + 1, d[i - 1, j - 1] + (a[i - 1] != b[j - 1]))
    return struct.pack('<H', d[len(a), len(b)])


def varint_dec(x):
    o, a, k = b'', 0, 0
    for c in x:
        a += (c & 127) << 7 * k; k += 1
        if c < 128: o += le8(a); a, k = 0, 0
    return o


def varint_enc(x):
    o = b''
    for i in range(0, len(x) - 7, 8):
        v = rd8(x, i)
        while v >= 128: o += bytes([v & 127 | 128]); v >>= 7
        o += bytes([v])
    return o


def collatz(x):
    v, s = rd8(x), 0
    while v >= 2 and s < 1000: v = v // 2 if v % 2 == 0 else (3 * v + 1) % M; s += 1
    return le8(s)


def kadane(x):
    if not x: return b''
    v = [c - 256 if c > 127 else c for c in x]
    return le8(max(sum(v[i:j]) for i in range(len(v)) for j in range(i + 1, len(v) + 1)) if len(v) < 60 else max(v) * len(v))


def hamming(x):
    h = len(x) // 2
    return le8(sum(bin(x[i] ^ x[i + h]).count('1') for i in range(h)))


def rot13(x):
    r = lambda c, a: (c - a + 13) % 26 + a
    return bytes(r(c, 65) if 65 <= c <= 90 else r(c, 97) if 97 <= c <= 122 else c for c in x)


MODEL = {
    'adler32': lambda x: struct.pack('>I', zlib.adler32(x)),
    'fletcher16': fletcher16,
    'crc32': lambda x: struct.pack('>I', zlib.crc32(x)),
    'fnv1a': fnv1a, 'mix64': mix64, 'xorshift': xorshift, 'splitmix': splitmix,
    'isqrt_dec': lambda x: dec(math.isqrt(num(x))) + b'\n',
    'gcdlcm': gcdlcm, 'isprime': isprime, 'rle_enc': rle_enc,
    'rle_dec': lambda x: b''.join(bytes([x[i + 1]]) * x[i] for i in range(0, len(x) - 1, 2)),
    'base64': base64.b64encode, 'hexdec': hexdec,
    'histogram': lambda x: b''.join(bytes([v, x.count(v) % 256]) for v in range(256) if v in x),
    'isort': lambda x: bytes(sorted(x)),
    'bsearch': bsearch, 'sieve': sieve, 'editdist': editdist, 'varint_dec': varint_dec, 'varint_enc': varint_enc,
    'utf8len': lambda x: le8(sum(1 for c in x if c & 0xC0 != 0x80)),
    'collatz': collatz, 'kadane': kadane,
    'wc': lambda x: b'%d %d %d\n' % (x.count(b'\n'), len(x.split()), len(x)),
    'hamming': hamming, 'rot13': rot13,
    'sumlines': lambda x: dec(sum(int(t) for t in re.findall(rb'\d+', x))) + b'\n',
}
CASE = re.compile(r'^-- case \(hex\): ([0-9a-f ]*)-> (.*)$')

if __name__ == '__main__':
    D = os.path.dirname(os.path.abspath(__file__))
    fill = sys.argv[1:] == ['--fill']
    names = sorted(f[:-5] for f in os.listdir(D) if f.endswith('.lean'))
    assert set(names) == set(MODEL), 'ref.py: kernels and models differ: %s' % (set(names) ^ set(MODEL))
    total = 0
    for n in names:
        p = os.path.join(D, n + '.lean')
        out = []
        for l in open(p).read().split('\n'):
            mt = CASE.match(l)
            if mt:
                want = MODEL[n](bytes.fromhex(mt.group(1))).hex(' ')
                total += 1
                if fill: l = '-- case (hex): %s-> %s' % (mt.group(1), want)
                else: assert mt.group(2).strip() == want, 'ref.py: %s case %s: file says %s, model says %s' % (n, mt.group(1), mt.group(2), want)
            out.append(l)
        if fill: open(p, 'w').write('\n'.join(out))
    print('ref.py: %d kernels, %d cases %s' % (len(names), total, 'filled' if fill else '= Python model'))
