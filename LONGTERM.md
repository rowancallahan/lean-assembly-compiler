<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Wanted eventually, no work on it now
**Network: log in over SSH.** In this order:
1. answer a ping through the firmware's network functions, in QEMU;
2. TCP with a plain text connection, in QEMU only;
3. an own driver for QEMU's virtio network card;
4. SSH with one set of algorithms (curve25519, ed25519, chacha20-poly1305) and login by key only. TinySSH is a model for the size.

A real wired card later; no Wi-Fi.

Needed from nano first: memory that is freed, memory managed by hand with proofs, and a way to speak about memory that a device changes. Open questions: timing leaks, and random numbers.

Always a separate build from the safe file viewer, which stays without a network.
