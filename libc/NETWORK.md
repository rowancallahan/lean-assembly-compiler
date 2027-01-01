<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Networking and SSH in C: a compile trial, without a network
    libc/build.sh DIR && libc/net/build.sh DIR            # after sandbox/build.sh OUT ../nano
    python3 libc/net/test.py OUT DIR                      # in QEMU, 20 s

Sources, fetched to DIR/src and not copied here: lwIP 2.2.0 (`0a0452b2`, BSD-3-Clause), Dropbear 2026.95 (`c83774d6`, MIT-like, with libtomcrypt and libtommath: public domain / WTFPL).

| what | in LeanBox |
|---|---|
| lwIP, no operating system, loopback (`net/loop.c`, 87 KB) | works: server and client exchange 30000 bytes over TCP; same output as Linux. Its clock is a count of loop rounds, its first sequence numbers are predictable |
| Dropbear `dbclient` (295 KB) | builds unchanged; **stops at start**, even for `-V`: there are no random numbers |
| Dropbear's crypto (`net/crypto.c`) | SHA-2, HMAC, ChaCha, Poly1305, AES tests of libtomcrypt pass; X25519 (RFC 7748) and Ed25519 sign/verify (RFC 8032) match. Not in this build: SHA-1, MD5; libtomcrypt's CTR test does nothing |

Random numbers: nothing is made up. `getrandom` is refused and said once; `AT_RANDOM` is no longer given (it was a constant). The processor's `rdrand` is there in ring 3, and a program can use it without asking; the library does not.

## What LeanBox lacks for a real SSH connection
Calls from a trace of the same `dbclient` running a command on a Dropbear server over loopback on Linux.

| lacking | calls that ask | what it would be |
|---|---|---|
| packets in and out | `socket` `connect` `setsockopt` `getsockopt`, `read`/`writev` on it | a right for the network card; two requests, send and receive a frame; lwIP in the program then gives TCP |
| a card driver | none (below the calls) | in the base or in a program with a right to the card's registers and DMA; DMA needs the IOMMU, or the program can reach all memory |
| a clock | `clock_gettime` | milliseconds since start, for retransmission and time limits |
| randomness | `getrandom`, `/dev/urandom` | a request that gives bytes, and a decision whom to trust for them (`rdrand`, the firmware's RNG) |
| waiting for several things | `pselect6` | wait for a packet, a key or a time |
| keys as files that only this program reads | `open` of the key, `.ssh/known_hosts` (read and append), `/etc/passwd` for the home folder | a space of its own under `r:`/`w:`; writing files, not only texts |
| typing | `read` of 0, `ioctl` `TCGETS`/`TCSETS`, `/dev/tty` (password, shell) | a request to read keys; a terminal in the library |
| a pipe to itself | `pipe2` | inside the library: one program, no kernel change |
| a server's login shell | `fork` `execve` `wait4` `setuid` | processes: not for the client |

Nothing of this is built.
