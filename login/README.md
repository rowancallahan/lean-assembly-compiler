<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The cipher for the encrypted disk (`LOGIN.md`)
| | |
|---|---|
| `lean-aes/` | AES-256 as FIPS 197 defines it, by Keith Adler |
| `Xts.lean` | our definition of XTS (IEEE 1619), on top of it |
| `seal.lean` | our program in nano: a key, the number of a block and up to 512 bytes; encrypted or decrypted |
| `Planes.lean`, `Lanes.lean` | the first part of the proof that `seal.lean` does what `Xts.lean` says: each step inside of a round |
| `build.sh`, `check.sh`, `test.py`, `host.c` | make it, check the proofs, test it |

**Proved:** decrypting undoes encrypting, for every key, number and content (`Xts.decrypt_encrypt`), and the other way round; the definition gives the first 32 bytes of vector 10 of IEEE 1619, computed by Lean's kernel.
**Only tested:** that `seal.lean` does what the definition says: vector 10, and 2002 random blocks as OpenSSL does them, and back. A part of it is proved: S-box, rows and columns, and their inverses, do with each of 64 bytes what FIPS 197 says (`sub_goes` and the others, `Lanes.lean`). Not yet: the rounds together, the round keys, XTS, input and output.
**Measured** on the computer of this session: 0.5 ms for 512 bytes, so 1 MiB takes about one second. By its text no table is asked and no branch taken by a secret; whether nano's machine code keeps to that was not looked at.
