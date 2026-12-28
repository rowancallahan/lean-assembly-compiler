# The tools without an operating system

`boot.c` is a program that the firmware of a PC (UEFI) starts by itself: a small command line with the tools of `../cli` inside. No Linux, no drivers: the firmware shows the text, reads the keyboard and the files.
A first step of the route in `Testing/notes/OS_IDEAS.md`.

    ./build.sh OUT       # OUT/disk/EFI/BOOT/BOOTX64.EFI, about 48 KB (needs x86_64-w64-mingw32-gcc)
    ./test.py OUT        # starts it in QEMU, types 16 commands, compares with the same tools under Linux (needs qemu-system-x86 and ovmf)

    # grep foo < a.txt | uniq        help        off

**Proved:** each tool's code, as before: what it writes for what it is given. **Not proved:** everything in `boot.c`: the command line, files, screen, the memory for the tools, the start of their code.

* nano's code wants its memory between 2 and 3 GiB. A PC may have none free there, so each run gets page tables of its own, in which that gigabyte is memory from elsewhere. All of it outside the blocks faults.
* nano's x86-64 code divides with AVX instructions. An operating system switches those on, the firmware does not: `boot.c` does (the first version crashed on `rot13`). It needs a processor with AVX.
* Up to 1 MiB of input. The program only reads from the disk, it never writes.
* Tried in QEMU with 512 MB, 1 GB and 8 GB, processor types `max` and `Skylake-Client`. **Not tried on a real machine.**

## On a laptop (a T480)
Format a USB stick with FAT32, copy what is in `OUT/disk` onto it, switch Secure Boot off in the setup (F1), start with F12 and choose the stick. Nothing on the laptop's own disk is touched.
