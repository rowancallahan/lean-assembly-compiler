<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The cipher for the encrypted disk (`LOGIN.md`)
| | |
|---|---|
| `lean-aes/` | AES-256 as FIPS 197 defines it, by Keith Adler |
| `Xts.lean` | our definition of XTS (IEEE 1619), on top of it |
| `seal.lean` | our program in nano: a key, the number of a block and up to 512 bytes; encrypted or decrypted |
| `Planes`, `Lanes`, `Rounds`, `Bytes`, `Keys`, `Expand`, `Sealed.lean` | the proof that `seal.lean` does what `Xts.lean` says |
| `build.sh`, `check.sh`, `test.py`, `host.c` | make it, check the proofs, test it |

**Proved** (`check.sh OUT NANO`):
* `Seal.seal_is` (`Sealed.lean`): for each key of 64 bytes, each number of a block below 2^64 and each content of up to 512 bytes, a multiple of 64, the program gives exactly `Xts.encrypt`, or `Xts.decrypt`. It is about the text of the program as Lean reads it.
* `Xts.decrypt_encrypt`: decrypting undoes encrypting, for every key, number and content; and the other way round.
* The definitions give the examples of FIPS 197 (C.3) and the first 32 bytes of vector 10 of IEEE 1619, computed by Lean's kernel.

**Not proved:** that the machine code that nano makes of the text does the same (nano's own proof tool can show it, as for the programs in `code/run.sh`; not run yet for this one). And nothing here says that the cipher hides anything.
**Tested** (`test.py`): the machine code against vector 10 and OpenSSL on 2002 random messages, and back.
**Measured** on the computer of this session: 0.5 ms for 512 bytes, so 1 MiB takes about one second. By its text no table is asked and no branch taken by a secret; whether nano's machine code keeps to that was not looked at.
