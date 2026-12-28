# The tools without an operating system

`boot.c` is a program that the firmware of a PC (UEFI) starts by itself: a small command line with the tools of `../cli` inside. No Linux, no drivers: the firmware shows the text, reads the keyboard and the files.
A first step of the route in `Testing/notes/OS_IDEAS.md`.

    ./build.sh OUT       # OUT/disk/EFI/BOOT/BOOTX64.EFI, 1.4 MB with the compiler (needs x86_64-w64-mingw32-gcc)
    ./test.py OUT        # starts it in QEMU, types 36 commands, compares with the same tools under Linux (needs qemu-system-x86 and ovmf)

    # grep foo < a.txt | uniq        help        off
    # try uniq.lea < a.txt           nano compiles the source on the disk, here, and it runs
    # nano < self.txt | same b2.bin  nano compiles itself, without an operating system: the same 686,788 bytes

**Proved:** each tool's code, as before: what it writes for what it is given. **Not proved:** everything in `boot.c`: the command line, files, screen, the memory for the tools, the start of their code.

* nano's code wants its memory between 2 and 3 GiB. A PC may have none free there, so each run gets page tables of its own, in which that gigabyte is memory from elsewhere. All of it outside the blocks faults.
* nano's x86-64 code divides with AVX instructions. An operating system switches those on, the firmware does not: `boot.c` does (the first version crashed on `rot13`). It needs a processor with AVX.
* nano itself gets 1 GiB of memory, so the machine needs 2 GB; with less, the small tools still run (256 MiB) and nano does not.
* Up to 1 MiB of input. The program only reads from the disk, it never writes.
* Tried in QEMU with 2 GB and 8 GB, before nano was in it also with 512 MB and 1 GB, processor types `max` and `Skylake-Client`. **Not tried on a real machine.**

## On a laptop (a T480)
Format a USB stick with FAT32, copy what is in `OUT/disk` onto it, switch Secure Boot off in the setup (F1), start with F12 and choose the stick. Nothing on the laptop's own disk is touched.
