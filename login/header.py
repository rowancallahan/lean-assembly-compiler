# SPDX-License-Identifier: GPL-2.0-only
"""The header of the encrypted disk, as Header.lean says (`make`). For `disk.py`, when the log-on comes."""
import sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
def xts(key, n, p): e = Cipher(algorithms.AES(key), modes.XTS(n.to_bytes(16, "little"))).encryptor(); return e.update(p) + e.finalize()
def fine(line): return 1 <= len(line) <= 32 and 0 not in line
def derive(line, salt): assert fine(line), "a password has 1 to 32 bytes, none of them 0"; assert len(salt) == 32; return xts(line.ljust(32, b"\0") + salt, 0, bytes(64))
def make(mark, line, salt, key):
    assert len(mark) == 32 and len(key) == 64; body = xts(derive(line, salt), 0, key + bytes(384))
    if len(line) < 12: print(f"WARNING: the password has only {len(line)} letters. Who has the disk can try millions of passwords in a second. Take 12 or more", file=sys.stderr)
    return mark + salt + body
