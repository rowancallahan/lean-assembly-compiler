<!-- SPDX-License-Identifier: GPL-2.0-only -->
# For looking at files that may be hostile

The purpose, from the owner (2026-12-28): start a computer from this stick, look at files and disks from anywhere, and stay safe; with proofs where others have promises.
**A design. Not ready for use: much of it is not proved yet, it has run in QEMU only, and nobody outside has reviewed it. No text for users may say more than the table below does.**

## Who attacks, and with what
The attacker chooses every byte of a file, every file name, and every byte of the file system (sizes, chains, partition tables). They know this program and its source. They do not control the firmware, the processor or this stick.

| promise | how | today |
|---|---|---|
| A file cannot run | nothing read from the disk is ever executed; `try`, `box` and `nano` are left out of this version | to build |
| A file cannot break a tool | the tools' theorems hold for every input; nano's theorem carries them to the machine code (memory, sizes: its conditions) | tools yes; not joined into one theorem |
| A damaged or hostile file system cannot break the reader | `fat`: for every disk, also a damaged one, it gives the file or "none", ends, and asks for no sector behind the end | proved for the Lean program; the loop around it is C |
| A file cannot lie on the screen | `TRUSTED_SCREEN.md`: no fake commands, nothing written over, every byte has its own look, hidden lines are counted | mostly to build |
| A file name cannot lie | names go through the same screen; `ls` shows one name per line, whole, with marks | to build |
| The disk is not changed | only commands that read exist; to prove: every command sent is one of a short list | checked by C, tested |
| Nothing is sent, nothing stays | no network, no writing; each start is fresh; memory is cleared between runs | no network code; clearing in the box only |
| Second wall | each tool runs in the box (ring 3, own page tables), so that a mistake below the proofs still stays inside | the box works in QEMU; the tools do not run in it by default |

## The weak place: the firmware
Firmware reads partition tables and FAT itself, with unproved C, and its mistakes there are attacks from a hostile disk. Therefore:
1. Do not use the firmware's *file* interface for the disk that is looked at. Ask it only for raw sectors, and let our proved `fat` do the reading.
2. That does not stop the firmware from looking at a disk by itself when it is plugged in or at the start. Advice for users: start first, plug in later. It lowers the risk, no more.
3. With our own drivers the firmware is out of the way after the start. This is the reason to write them, USB above all.

## Not covered, to be said openly
* A device that is no disk but claims to be a keyboard, or attacks the USB controller or the memory (DMA). An IOMMU set up by us would help with the last; later.
* A firmware that is already hostile; mistakes of the processor; side channels.
* What a person does after reading: a true picture of a false text is still a false text.
* Formats: PDF, Word, pictures are shown as bytes and text, not drawn. That is the point: a drawing program is where most of the attacks land.

## Before anybody relies on it
The table all "proved" or marked as an assumption; the C gone or behind the box; the page of assumptions; tests with hostile files and file systems (fuzzed, and known attacks); a real machine; a review by somebody who did not write it.
