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
| Dropbear 2026.95 `dbclient`, `dropbearkey` (`c83774d6`, MIT-like; 295 KB) | build unchanged. `dbclient -V` runs; a connection ends at `socket` (unknown call 41). `dropbearkey` draws the key and then **cannot store it**: it wants to create a file, and a program here can only write texts into `/wN`. No key has been made in the box; this waits for "a program may replace one file" (`libc/VI.md`, d) | not proved | held only by the box |
| Dropbear's libtomcrypt and curve25519 (`net/crypto.c`) | its SHA-2, HMAC, ChaCha, Poly1305, AES tests pass; X25519, Ed25519 vectors match. Not built: SHA-1, MD5; its CTR test does nothing | not proved | tested only |
| HACL\* (`f557259`, the C of `dist/gcc-compatible`, MIT): SHA-2, X25519, Ed25519, ChaCha20-Poly1305 (`net/hacl.c`, 147 KB) | runs: the vectors of FIPS 180-2, RFC 7748, 8032, 8439 match | its README: "The code for all of these algorithms is formally verified using the F\* verification framework for memory safety, functional correctness, and secret independence (resistance to some types of timing side-channels)." About the F\* source, from which the C is generated | what the F\* tools and KaRaMeL guarantee of the C, **if** `gcc` compiles it as C means it; secret independence is not a promise about gcc's machine code |
| OpenSSL 4.1.0 (`2f4e3a5f`), `no-threads no-shared no-asm no-sock`, TLS 1.3 only (`net/tls.c`) | **does not run: 2.17 MB, LeanBox takes 1 MiB.** On Linux the handshake of client and server over memory buffers succeeds (TLS_AES_256_GCM_SHA384, X25519MLKEM768; a wrong name is refused) | see below | nothing of a proof |
| tcp-lean (TCP in Lean, ARM64) | not looked at | – | not for x86-64 |

## OpenSSL and Axiom
The repository github.com/AxiomMath/lean-openssl (`a539d74`, Apache-2.0) says of itself: "A Lean 4 specification of the TLS 1.3 client in OpenSSL 4.1.0 and the cryptography it uses.", with an "[RSA-PSS security proof]" and an "[HTTPS example] using the verified reference implementation. Its sockets and host I/O are unverified." That implementation is Lean code. **In that repository I found no proof about OpenSSL's C or about any compiled form of it.** A web search reports that Axiom proved OpenSSL's client, compiled to WebAssembly, against this reference; its pages (openssl.axiommath.ai, axiommath.ai/research/verifying-openssl) cannot be reached from this machine, so I have not read the theorem and quote nothing of it. Before anyone calls our TLS proved: read there the theorem, its compiler and its options.

**Reported, not read** (press and secondary reports, relayed by the coordinator): the proof is about WebAssembly made by clang 23.1.1 from one fixed configuration, whenever it terminates; native x86-64 and ARM64 builds, servers and TLS 1.2 are outside. **So OpenSSL built by `leanbox-cc` is NOT covered.** Ours: native x86-64 by gcc, `Configure` options chosen by us (`net/tls.sh`), a server in the same program, musl with our table. Long-term, the only way to use the proof: run that very WebAssembly, which needs the published file and a proved step from WebAssembly to x86.

OpenSSL rests here: too large, not covered, and SSH does not use TLS.

What it asks the system for: random numbers (`getrandom`, through `getentropy`), the time (certificates; the test fixes it), `getpid`, memory. No threads, files or sockets in this build. 

**Licences.** OpenSSL is Apache-2.0; the files of ours that go into every program are `Apache-2.0 OR GPL-2.0-only` (libc/README.md), so such a program can be passed on under Apache-2.0.

## Random numbers
**MUST FIX BEFORE SHIPPING: ONE SOURCE ONLY, NOT FOR REAL KEYS.** See `Testing/notes/MUST_FIX_RANDOMNESS.md` on `keep_round1_extras`; before real keys depend on it, the mixed source comes first.
`getrandom`, `getentropy`, `AT_RANDOM`, `/dev/urandom` and `/dev/random` give the processor's `rdrand` (`libc/random.c`): 10 tries by the carry flag; 16 values looked at first; a value that repeats, is all 0 or all ones, or is missing: `EIO`, one line, and no bytes. `cpuid` is not asked (a fault in ring 3 on the T480): without `rdrand` every program is stopped at its start.

## What LeanBox lacks for a real SSH or TLS connection
Calls from a trace of the same `dbclient` running a command on a Dropbear server over loopback on Linux.

| lacking | calls that ask | what it would be |
|---|---|---|
| packets in and out | `socket` `connect` `setsockopt` `getsockopt`, `read`/`writev` on it | a right for the network card; two requests, send and receive a frame; lwIP in the program then gives TCP |
| a card driver | none (below the calls) | in the base or in a program with a right to the card's registers and DMA; without an IOMMU, DMA reaches all memory |
| a clock | `clock_gettime` | milliseconds since start; the date, for certificates |
| good randomness (MUST FIX) | `getrandom`, `/dev/urandom` | several sources mixed, behind one request of the system |
| waiting for several things | `pselect6` | wait for a packet, a key or a time |
| keys as files that only this program reads | `open` of the key, `.ssh/known_hosts` (read and append), `/etc/passwd` | a space of its own under `r:`/`w:`; writing files |
| typing | `read` of 0, `ioctl` `TCGETS`/`TCSETS`, `/dev/tty` | a request to read keys; a terminal in the library |
| a program larger than 1 MiB | none: OpenSSL's client and server are 2.17 MB | a larger code window; SSH does not need it |
| a server's login shell | `fork` `execve` `wait4` `setuid` | processes: not for the client |

Nothing of this is built.

## HACL* for what `dbclient` needs (a list; nothing built)
| `dbclient` needs | HACL*'s `dist/gcc-compatible` |
|---|---|
| X25519 (key exchange `curve25519-sha256`) | `Hacl_Curve25519_51` |
| ML-KEM-768, sntrup761 (post-quantum key exchange) | no ML-KEM or sntrup761 C there (ML-KEM is in libcrux, another project) |
| Ed25519 (host and user keys) | `Hacl_Ed25519` |
| ECDSA P-256; P-384, P-521 | `Hacl_P256`; no P-384, P-521 |
| RSA, finite-field DH | `Hacl_RSAPSS` only (SSH's `rsa-sha2` is PKCS#1 v1.5: no); `Hacl_FFDHE` |
| chacha20-poly1305@openssh.com | `Hacl_Chacha20`, `Hacl_MAC_Poly1305` (SSH joins them its own way, not as the AEAD of RFC 8439) |
| AES-CTR, AES-GCM | only `EverCrypt`'s, in Vale assembly, which needs AES-NI and asks `cpuid` |
| SHA-256, SHA-512, HMAC | `Hacl_Hash_SHA2`, `Hacl_HMAC` |

Can Dropbear be built with them instead of libtomcrypt's? Dropbear calls libtomcrypt through its tables of hashes and ciphers (`ltc_hash_descriptor`, `ltc_cipher_descriptor`) and curve25519 through `curve25519.c`. X25519 and Ed25519 are two files to replace; hashes, HMAC and ciphers need an adapter for those tables. Not tried.
