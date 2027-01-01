<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `ping`: what it needs
**Built since (the library part only): `net/sock.c`, sockets on lwIP 2.2.0 over a wire of two calls, send and receive a frame; the clock that counts waits; the alarm.** busybox `ping` and `wget`, unchanged, as programs of Linux (`net/linux.c`) against the Linux kernel over a tap device: `net/sockets.sh DIR GNUDIR; net/sock_test.py DIR`, 14 runs pass, names by UDP (musl's resolver, the server at the gateway) among them; `ping` runs with `-s 0` so that no time is printed, curl 8.24.0 (HTTP only, 0.58 MB with the library and lwIP) among them. No listening. Nothing of it runs in the box: the system has no send and receive, and LeanBox was not changed.
The study as written before:
**For the owner first: a program that may send frames can pass on everything it may read.** No rule about addresses prevents that. With `r:` and the net right, the data can leave the machine.

## The C: busybox 1.38.0 `ping.c` (GPL-2.0-only), unchanged
`CONFIG_PING` and `FEATURE_FANCY_PING`, both off in our build today. iputils' ping is BSD-3-Clause, but 5,600 lines with `recvmsg` and many options: not chosen.
Traced on Linux (`ping -c 2`, musl): `socket(AF_INET, SOCK_RAW, ICMP)`, `dup2` onto 0, `setsockopt` (broadcast, buffer: may just say yes), `getpid`, `rt_sigaction` (INT, ALRM), `setitimer` 1 s, `sendto`, `recvfrom`; the clock by `clock_gettime`.
- **Alarm, C unchanged: yes, in the library.** `ping` sends the next request from the ALRM handler while it sits in `recvfrom`. The library keeps the handler, and its `recvfrom` calls it as a plain function when the time is due, then goes on waiting. No signal is needed; a program that computes and never asks would get none.
- **Clock: it is needed.** Without `clock_gettime(MONOTONIC)` busybox stops. Ring 3 has no clock (`rdtsc` faults). The library can only count the waits that passed: good for the 1 s, useless for round trips (0 or 50 ms). `ping -s 0` prints no `time=` (run); without it the times printed are wrong.

## Between the calls and the wire, in the box
ARP (ask, and answer for our address), Ethernet and IPv4 with checksum, no fragments; ICMP goes through the raw socket (the program gets the IP header too). Fixed: 10.0.2.15/24, gateway 10.0.2.2. No DHCP, no names.
**Own C, about 200 lines** (a guess). lwIP's files for this alone are about 11,000 lines.

## The firmware: tried in QEMU with a throwaway EFI program (ARP, then one echo, to 10.0.2.2)
| card | firmware's own driver | with the card's ROM (iPXE, GPL-2.0) |
|---|---|---|
| virtio-net | SNP there, works | works |
| e1000e, e1000 | **no SNP** | works |

- It must be opened **exclusively** (`OpenProtocol`, attribute 0x20). With plain `HandleProtocol` the firmware's own network stack keeps taking the frames: no reply seen.
- It works polled: look at the keys, `Stall` 50 ms, `Receive`. Replies came in the first round (once after 20, e1000).
- **Not tried:** inside LeanBox (its tables and interrupts around the calls), and on a real machine. Whether a T480's firmware offers SNP at all is unknown.
- **Trusted then:** the firmware's driver (or the card's ROM), and the card, which writes into memory by itself. No IOMMU is set up: a wrong driver or card can write anywhere, and `never` and `blind` say nothing about that.

## The two rights, in the style of `spec/Sandbox.lean` (not compiled)
    -- Rights:  send : Bool        receive : Bool
    -- World:   inbox : List (Option (List UInt8))   -- what the next receives answer: a frame, or none: the time has passed
    --          sent : List (List UInt8)             -- what has gone onto the wire
    | .send f =>
      if (r.send = true) ∧ (14 ≤ f.length) ∧ (f.length ≤ 1514) then ({ w with sent := w.sent ++ [f] }, .ok) else (w, .refused)
    | .receive ms =>
      if (r.receive = true) ∧ (ms ≤ 10000) then
        match w.inbox with
        | some f :: t => ({ w with inbox := t }, .frame f)
        | none :: t => ({ w with inbox := t }, .timeout)
        | [] => (w, .timeout)
      else (w, .refused)
Claim: **`never`** stays as it is, for the disk; added: without `send`, `sent` is unchanged. **`blind`** becomes: with the same frames received at the same requests (`inbox`) and the same readable blocks, the program gets the same answers **and sends the same frames**. So what goes out depends on nothing that it may not read; all that it may read can go out. Nothing is said about when.

## Cost (guesses) and what is cheaper
| | hours |
|---|---|
| library: sockets, alarm, clock, ARP and IPv4; tested on Linux | 2 to 3 |
| system: two requests (send, receive), exclusive open; tried in QEMU, not proved | 3 to 4 |
| proofs and promises, as for keys (`level/KEYS.md`) | 8 to 12 |

Cheaper: build the first two only, in QEMU with virtio-net, unproved, before deciding; `-s 0`, so that no clock has to be believed. No cheaper way keeps `ping` itself and avoids the two requests.

## After `ping`: `wget` and `curl` (read and built for Linux with musl; nothing for the box)
**This changes the choice above: use lwIP** (BSD, 2.2.0, already pinned in `libc/net/`), not own code. TCP, UDP and DNS are in it; own code would have to be thrown away at the first `wget`. It is then the larger thing to trust, inside the box only. About the same work for `ping`.

| | busybox `wget` 1.38.0 (GPL-2.0-only) | `curl` (curl's own licence, like MIT), HTTP only, no threads, no TLS |
|---|---|---|
| calls beyond `ping`'s (`strace`, one GET) | `connect`, blocking; `read`, `write`; reads `/etc/hosts` | non-blocking `socket` and `connect`, `poll`, `fcntl`, `getsockopt`, `getsockname`, `sendto`, `recvfrom`, `eventfd2`, `setitimer`; reads `/etc/passwd` |
| signals | none seen | SIGPIPE ignored, SIGALRM around the name lookup |
| program, static, Linux | 0.57 MB (all of busybox with it) | 1.1 MB as set up by default: **over the box's 1 MiB**; 0.52 MB with the extras switched off (`CURL_DISABLE_*`) |

Names: musl asks the server in `/etc/resolv.conf` by UDP, with `poll` and the clock; the library must give both files. Not tried in the box, and the box build adds the library and lwIP to these sizes.

**HTTPS, later, nothing built.** The owner has chosen pyca/verified-garbage (proved assembly; we take it under BSD) for the encryption, with mbedTLS for the TLS talk and those functions put in through its ALT hooks. **busybox's TLS is out: it checks no certificates.** mbedTLS: we take it under GPL-2.0-or-later (not Apache-2.0), which we may use as GPL-2.0.
- **verified-garbage** has no C package but is usable: `crates/verified-garbage-asm-x86_64/src/*.rs` holds each proved function as its machine code (base64, in a naked function), with the System V calling convention; `assembly/*.s` is the same as text. A script (some 50 lines) turns the bytes of `src/` into a `.S` with the same symbol names; the C header is written by hand from the signatures. The bytes are taken from `src/`, not assembled again from the text: the proof speaks of those.
- **mbedTLS**, chosen when https is built: 3.6 with its ALT hooks, or the current version through its PSA driver interface.

**What else HTTPS adds**
- A TLS library. `curl` no longer has BearSSL (no such file in its `lib/vtls`); mbedTLS (Apache-2.0 OR GPL-2.0-or-later; we may only take it as GPL-2.0) is there. Size not measured; with it `curl` may not fit in 1 MiB.
- Random numbers: `random.c`, one source, marked MUST FIX BEFORE SHIPPING.
- The date: a certificate is valid between two days, and the box has no clock. A request for the firmware's time, or a date that is typed.
- The roots: Mozilla's list (MPL-2.0), 115 certificates, 172 KB here: another file for the program to read, and whoever can change it decides whom it trusts.
