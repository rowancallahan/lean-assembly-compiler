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

**Two computers.** The owner's words: "Two computers: one has the working directory on a disk, an agent on the other one gets read-only access over a network or a direct cable, by typing commands at our prompt; proved down to the assembly that only read commands can run."

Notes for it; the owner writes the specification:
- Read-only protects the disk, not secrets. So it needs a list of the directories that may be read.
- What the agent types is as little trusted as a file.
- No other machine may write to the disk at the same time: our assumption `disks` says that the disk gives the same answer each time.
- Only FAT32 can be read today.
- The first link needs no network: a serial line, in QEMU.
- There already: `never_written` (`code/Image.lean`), that no command, whatever it is, makes the machine write to a disk.
