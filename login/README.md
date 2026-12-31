<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The cipher for the encrypted disk (`LOGIN.md`)
| | |
|---|---|
| `lean-aes/` | AES-256 as FIPS 197 defines it, by Keith Adler |
| `Xts.lean` | our definition of XTS (IEEE 1619), on top of it |
| `seal.lean` | our program in nano: a key, the number of a block and up to 512 bytes; encrypted, decrypted, or decrypted and looked at (the header) |
| `Planes`, `Lanes`, `Rounds`, `Bytes`, `Keys`, `Expand`, `Sealed.lean` | the proof that `seal.lean` does what `Xts.lean` says |
| `Header.lean` | the header of the disk: how it is made, when a line is accepted; the two runs of the program that open it |
| `Coded.lean`, `Coded86.lean` | the same for the machine code |
| `header.py` | makes a header; refuses what cannot be a password; warns below 12 letters. For `disk.py`, when the log-on comes |
| `build.sh`, `check.sh`, `code.sh`, `test.py`, `host.c` | make it, check the proofs, check them down to the machine code, test it |

**Proved** (`check.sh OUT NANO`):
* `Seal.seal_is` (`Sealed.lean`): for each key of 64 bytes, each number of a block below 2^64 and each content of up to 512 bytes, a multiple of 64, the program gives exactly `Xts.encrypt`, or `Xts.decrypt`. It is about the text of the program as Lean reads it.
* `Xts.decrypt_encrypt`: decrypting undoes encrypting, for every key, number and content; and the other way round.
* `Header.right_opens`: a header made with a password is accepted with that password, and the disk key comes out. For every password of 1 to 32 letters without the letter 0, every salt and disk key. This is theorem B of `LOGIN.md`.
* `Header.accepts_iff`: accepted means that the line has 1 to 32 letters, none of them 0, and that the last 384 bytes come out as zeros; nothing else. `Header.refused`: a longer line opens nothing, whatever the header is. It is not cut. **That another password is not accepted is no theorem**: it is an assumption about AES.
* `Header.first_run`, `second_run`, `answer_first`: two runs of the program on a header of 512 bytes and such a line answer a 1 and the disk key if the line is accepted, else only a 0. The first run gives the key, which `sys` has to copy into the input of the second. **The length is not looked at by the program**: it gets 32 bytes. `sys` has to look before the first run, as `Header.ask` does; `Header.opens` is about both together.
* `Header.full_injective`: two different passwords are two different AES keys.
* The definitions give the examples of FIPS 197 (C.3) and the first 32 bytes of vector 10 of IEEE 1619, computed by Lean's kernel.

**The machine code** (`code.sh OUT GREEN`, `Coded.lean` and `Coded86.lean`):
* `seals86`: the code that nano's compiler makes of the text of `seal.lean`, on Kraken's model of x86-64, comes to its end, and its output is `Xts.encrypt k n p`, or `Xts.decrypt k n p`. For every key, number and content as above.
* `round_trip86`: what it encrypts, the same code decrypts.
* `opens86`: the header is opened by the machine code, in its two runs, with the answer as above.
* `machine_seals`, `machine_round_trip`, `machine_opens`: the same for any machine and any compiler for which nano's theorem holds.

**What stands under this:** the code is started as nano's theorem asks (`Started`: input, code and memory at their places, enough of it); that there is such a start is not shown here; `Calls86.called` shows it for the programs of the base, and for `seal` it has to come with the log-on. The compiler is nano's as a function in Lean, and it is assumed that it takes this text: nano has a script that lets Lean's kernel compute it (`trialexport/compiled/code.sh`), but by the script's own formula our 14,091 bytes need about 200 GB, 175 GB without comments (an estimate, not tried); the program that really compiles is `build.sh`. Kraken's model of the processor. And nothing says that the cipher hides anything.
**Tested** (`test.py`): the machine code against vector 10 and OpenSSL on 2002 random messages, and back. 200 headers made by OpenSSL open with their password; not with one that differs in one bit, nor if one bit of the zeros is wrong. The program gets 208 MiB to work in, as the base gives; 44 MiB were too few for the header.
**Measured** on the computer of this session: 0.5 ms for 512 bytes, so 1 MiB takes about one second. The text has no table and no branch that depends on a secret; whether nano's machine code keeps to that was not looked at. For the header it branches on accepted or not, which is its answer.
