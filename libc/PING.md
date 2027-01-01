<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `ping`: what it needs. A study; nothing is built.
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
