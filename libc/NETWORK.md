<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Networking, TLS and SSH in C: a compile trial, without a network
    libc/build.sh DIR && libc/net/build.sh DIR            # after sandbox/build.sh OUT ../nano
    python3 libc/net/test.py OUT DIR                      # in QEMU, 20 s: lwIP, both crypto programs, dbclient
    libc/net/tls.sh DIR                                   # OpenSSL, 2 minutes

## What builds and runs, and what is proved of it
**No proof that we know of says anything about a program that `leanbox-cc` makes.** What holds of all of them here is only the sandbox: a mistake in them stays in the box.

| what | in LeanBox | who proved what, about which form | left when we compile it |
|---|---|---|---|
| lwIP 2.2.0 (`0a0452b2`, BSD-3-Clause), no operating system, loopback (`net/loop.c`, 87 KB) | runs: 30000 bytes there and back over TCP in one program, as on Linux. Its clock counts loop rounds; its first sequence numbers are predictable | not proved | held only by the box |
| Dropbear 2026.95 `dbclient` (`c83774d6`, MIT-like; 295 KB) | builds unchanged; stops at start, no random numbers | not proved | held only by the box |
| Dropbear's libtomcrypt and curve25519 (`net/crypto.c`) | its SHA-2, HMAC, ChaCha, Poly1305, AES tests pass; X25519, Ed25519 vectors match. Not built: SHA-1, MD5; its CTR test does nothing | not proved | tested only |
| HACL\* (`f557259`, the C of `dist/gcc-compatible`, MIT): SHA-2, X25519, Ed25519, ChaCha20-Poly1305 (`net/hacl.c`, 147 KB) | runs: the vectors of FIPS 180-2, RFC 7748, 8032, 8439 match | its README: "The code for all of these algorithms is formally verified using the F\* verification framework for memory safety, functional correctness, and secret independence (resistance to some types of timing side-channels)." About the F\* source, from which the C is generated | what the F\* tools and KaRaMeL guarantee of the C, **if** `gcc` compiles it as C means it; secret independence is not a promise about gcc's machine code |
| OpenSSL 4.1.0 (`2f4e3a5f`), `no-threads no-shared no-asm no-sock`, TLS 1.3 only (`net/tls.c`) | **does not run: 2.17 MB, LeanBox takes 1 MiB.** On Linux the handshake of client and server over memory buffers succeeds (TLS_AES_256_GCM_SHA384, X25519MLKEM768; a wrong name is refused) | see below | nothing of a proof |
| tcp-lean (TCP in Lean, ARM64) | not looked at | – | not for x86-64 |

## OpenSSL and Axiom
The repository github.com/AxiomMath/lean-openssl (`a539d74`, Apache-2.0) says of itself: "A Lean 4 specification of the TLS 1.3 client in OpenSSL 4.1.0 and the cryptography it uses.", with an "[RSA-PSS security proof]" and an "[HTTPS example] using the verified reference implementation. Its sockets and host I/O are unverified." That implementation is Lean code. **In that repository I found no proof about OpenSSL's C or about any compiled form of it.** A web search reports that Axiom proved OpenSSL's client, compiled to WebAssembly, against this reference; its pages (openssl.axiommath.ai, axiommath.ai/research/verifying-openssl) cannot be reached from this machine, so I have not read the theorem and quote nothing of it. Before anyone calls our TLS proved: read there the theorem, its compiler and its options.

Differences of our build from such a proof, as far as known: native x86-64 by gcc, not WebAssembly; our `Configure` options were chosen by us (above; the full list in `net/tls.sh`), not taken from the proof, which I do not have; a server is in the same program; `libc` is musl with our table.

What it asks the system for: random numbers (`getrandom`, through `getentropy`), the time (certificates; the test fixes it), `getpid`, memory. No threads, files or sockets in this build. The random source of the test (`-DTEST_RANDOM`) is not random and is only in `tls.c`; without it the library is refused.

**Licences.** OpenSSL is Apache-2.0; `table.c`, `box.c`, `start.c`, which are linked into the same program, are GPL-2.0-only. Such a program may **not be passed on** as it is. The owner would have to give those three files a second licence, as was done for `spec/Sandbox.lean`, or OpenSSL stays out.

## Random numbers
Nothing is made up. `getrandom` is refused and said once; `AT_RANDOM` is not given. A program can use the processor's `rdrand` without asking; the library does not.

## What LeanBox lacks for a real SSH or TLS connection
Calls from a trace of the same `dbclient` running a command on a Dropbear server over loopback on Linux.

| lacking | calls that ask | what it would be |
|---|---|---|
| packets in and out | `socket` `connect` `setsockopt` `getsockopt`, `read`/`writev` on it | a right for the network card; two requests, send and receive a frame; lwIP in the program then gives TCP |
| a card driver | none (below the calls) | in the base or in a program with a right to the card's registers and DMA; without an IOMMU, DMA reaches all memory |
| a clock | `clock_gettime` | milliseconds since start; the date, for certificates |
| randomness | `getrandom`, `/dev/urandom` | a request that gives bytes, and a decision whom to trust for them (`rdrand`, the firmware's RNG) |
| waiting for several things | `pselect6` | wait for a packet, a key or a time |
| keys as files that only this program reads | `open` of the key, `.ssh/known_hosts` (read and append), `/etc/passwd` | a space of its own under `r:`/`w:`; writing files |
| typing | `read` of 0, `ioctl` `TCGETS`/`TCSETS`, `/dev/tty` | a request to read keys; a terminal in the library |
| programs over 1 MiB | (OpenSSL) | a larger code window |
| a server's login shell | `fork` `execve` `wait4` `setuid` | processes: not for the client |

Nothing of this is built.
