#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT [N [SEED]]: OUT/login/seal.x86 against the examples of NIST and against AES-256-XTS of OpenSSL (Python's `cryptography`), N random blocks forwards and back; then how long one block takes, for several keys. Needs login/build.sh OUT NANO before."""
import os, random, statistics, struct, subprocess, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
O = sys.argv[1] + "/login"; N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000; R = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
def run(l, *a):
    p = subprocess.run([O + "/host", O + "/seal.x86", *a], input=b"".join(struct.pack("<I", len(x)) + x for x in l), capture_output=True); assert p.returncode == 0, p.stderr
    r, o = [], p.stdout
    while o: n, = struct.unpack("<I", o[:4]); assert len(o) >= 4 + n; r.append(o[4:4 + n]); o = o[4 + n:]
    assert len(r) == len(l); return r, p.stderr
ask = lambda e, key, n, b: bytes([e]) + bytes(7) + key + n.to_bytes(8, "little") + b
def openssl(key, n, p): e = Cipher(algorithms.AES(key), modes.XTS(n.to_bytes(16, "little"))).encryptor(); return e.update(p) + e.finalize()
# IEEE 1619-2018, Annex B, vector 10: AES-256, 512 bytes
K = bytes.fromhex("2718281828459045235360287471352662497757247093699959574966967627" "3141592653589793238462643383279502884197169399375105820974944592"); P = bytes(range(256)) * 2
C = run([ask(0, K, 0xFF, P)])[0][0]; assert C[:32].hex() == "1c3b3a102f770386e4836c99e370cf9bea00803f5e482357a4ae12d414a3e63b" and C == openssl(K, 0xFF, P); print("ok   IEEE 1619, vector 10")
l = [(R.randbytes(64), R.getrandbits(R.choice([8, 32, 64])), R.randbytes(64 * R.randint(1, 8))) for _ in range(N)]; l += [(bytes(31) + b"\1" + bytes(32), 0, bytes(512)), (b"\xff" * 63 + b"\0", 2**64 - 1, b"\xff" * 512)]
c, _ = run([ask(0, *a) for a in l]); assert all(x == openssl(*a) for x, a in zip(c, l)); p, _ = run([ask(1, k, n, x) for (k, n, _), x in zip(l, c)]); assert all(x == a[2] for x, a in zip(p, l)); print(f"ok   {len(l)} random blocks as OpenSSL does, and back")
for z in (0, 79, 81, 143, 145, 593, 656): assert run([bytes(z)])[0] == [b""]
print("ok   a wrong length: nothing comes out, status 1; the base stops the machine then")
for e in (0, 1):
    t = [int(x) for x in run([ask(e, k, 7, b) for k in (bytes(64), b"\xff" * 64, R.randbytes(64)) for b in (bytes(512), b"\xff" * 512, R.randbytes(512))], "300")[1].split()]; print(f"     {['encrypt', 'decrypt'][e]}: {statistics.median(t) / 1000:.0f} microseconds for 512 bytes; the fastest and slowest of 9 keys and contents {min(t) / 1000:.0f} and {max(t) / 1000:.0f}")
