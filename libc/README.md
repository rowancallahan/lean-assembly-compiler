<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Ordinary C programs, with a C library, in the sandbox
**Nothing here is proved or trusted:** the library and the table lie in the box with the program; a mistake here breaks the program, not the system.

## From nothing to the screen
Needs what the top README names (`../nano`, Lean, QEMU, OVMF, mtools, mingw), and `dosfstools git curl tclsh`. From the top folder:

    sandbox/build.sh /tmp/out ../nano                # the system, /tmp/out/sandbox.efi
    libc/build.sh /tmp/c                             # musl and the test programs; 2 minutes
    export MUSL=/tmp/c/src/musl
    make -C libc/example CC=$PWD/libc/leanbox-cc     # libc/example/COUNT
    libc/image.py /tmp/d.img /tmp/out libc/example/COUNT -- libc/example/main.c
    cp /usr/share/OVMF/OVMF_VARS_4M.fd /tmp/vars.fd
    qemu-system-x86_64 -machine q35 -cpu max -m 2G -net none -display none -serial stdio -drive if=pflash,format=raw,readonly=on,file=/usr/share/OVMF/OVMF_CODE_4M.fd -drive if=pflash,format=raw,file=/tmp/vars.fd -drive format=raw,file=/tmp/d.img

At `$ ` type `r:2 count main.c`: `main.c: 8 lines`.

* `leanbox-cc` is used like `cc` (`-c`, `-o`, `-I`, `-D`, `.o`, `.a`). A folder of C files: `libc/leanbox-cc -o NAME dir/*.c`. NAME: at most 8 letters. The only library is musl.
* Names: files and folders of partition 2 (`r:2`), read only; long names work; capitals and small letters are the same (ASCII). A short name with a letter that is not ASCII shows as its bytes. `/r0`: the text in the first space of `r:`, up to a byte 0; standard input is this if the space is no FAT32 volume. `/wN`: write a text into the Nth space of `w:`. `/block/N`: one block. No clock (`libc/NETWORK.md`).
* **MUST FIX BEFORE SHIPPING: RANDOM NUMBERS COME FROM ONE SOURCE ONLY (`rdrand`, `libc/random.c`), NOT FOR REAL KEYS.** See `Testing/notes/MUST_FIX_RANDOMNESS.md` on `keep_round1_extras`. LeanBox needs a processor with `rdrand` (Intel since 2012, AMD since 2015).
* Licence: the files that go into every program (`table.c`, `table.h`, `box.c`, `start.c`, `random.c`, `libc.ld`, `guest/guest.{c,h,ld}`) are `Apache-2.0 OR GPL-2.0-only`, so a program may be linked and passed on under either, with what else it links allowing it; LeanBox as a whole stays GPL-2.0-only.
* A request that the table does not know prints its number and gets "no such call".

## What runs (`libc/test.py OUT DIR`, 20 s: the same sources on Linux give the right answers)
| | |
|---|---|
| works, sources unchanged | sbase: basename cat cksum cmp comm cut dirname echo expand expr false fold grep head join ls md5sum nl od paste printf rev sed seq sha1sum sha256sum sort strings tail tee tr true tsort unexpand uniq uuencode wc; cJSON 1.7.18 `test.c`; sqlite 3.45.1 shell, in memory, 777 KB |
| works with one option | Lua 5.4.6, `-Dluai_makeseed(L)=0`; there is no clock: a program that asks gets "not permitted" and the screen says so once; Lua does at its start, and so does sbase `find`, which then also complains itself |
| works, with that complaint | sbase `find` |
| built, not tried | `_Thread_local` of a program's own (`leanbox-cc` makes it an ordinary variable: there is one thread) |
| does not work | writing files into the volume; time; threads, processes, signals; typing into a running program; quotes, `<` and `\|` on the command line; more than 1 MiB of program, about 55 MiB from `malloc` (43 in one piece: what the program's variables leave of the memory at 0x88000000, and 16 at 0x82000000), 200 typed letters, 10 seconds |

## Files
musl 1.2.6 with Alpine's patches (aports `ee525bf`), then `musl.patch` (MIT, as musl): a request is a call of `lb_answer` instead of `syscall`; the thread pointer is a variable. `table.c`, `table.h`: the answers to Linux's calls, shared with the adapter for unchanged programs (`keep_round1_linuxmap`), which supplies its own `lb_host_*`; `box.c`: those for the sandbox; `start.c`, `libc.ld`: from the first instruction to musl's start.

## Files in the program's own memory
`leanbox-cc --memfiles` (`memfiles.c`): the program may make, write, read, cut, rename and remove files and folders. They are in its memory and **gone when it ends**; 15 MiB, 256 names, names of at most 199 bytes; full is `ENOSPC`. The volume and the built-in files stand in the same tree, read-only. Without `--memfiles` nothing changes: a program that did not ask for it does not lose its output without a word. No new request to the system.
**A result leaves** as it did before: printed, or written by the program into a space of `w:` (`/w0`). For a program that does not: a leading word `--keep=NAME=/wN` (at most 8; the library takes it, the program does not see it) writes the file `NAME` into that space when the program ends: `r:2 w:4 tex --keep=p.dvi=/w0 -interaction=batchmode p.tex`. No such `w:`: said before the program runs. No such file, or the space too small: one sentence, nothing of the file written, status 1.
Tests: `mem/test.py OUT SOCKDIR LUASRC [TEXDIR]` (`mem/tex.sh` builds TeX): 400 random runs of 300 operations as on Linux; full memory; Lua; plain TeX's `p.dvi` is this Linux's byte for byte but for the date, on Linux and, through `--keep`, in QEMU.

## MicroPython
MicroPython 1.30.0 (MIT), standard variant, its C unchanged: `mp/build.sh DIR MUSLDIR`, 479 KB. At the prompt: `r:2 micropython script.py`, or the script as input, or `-c`. `mp/test.py OUT DIR`: in QEMU, 30 of its own test scripts print what they print on Linux; files in memory; a script that never ends is stopped after 10 s; too much memory is `MemoryError`; `print(1)` takes 0.8 s from Enter to the next prompt (QEMU). The heap is 2 MiB unless `-X heapsize=32m`.
**The prompt** needs keys, which the system does not have yet. Built (`DIR/repl`), and tried with keys from a script (`term/host.c`): the screen is Linux's.
![screen](mp/screen.png)

## Interpreters: Lua
Lua 5.4.6 and 5.5.1, unchanged, with a script compiled in, run in the box (tried by hand, QEMU). What a script finds missing: a file it makes (`io.open` for writing, `io.tmpfile`: "Read-only file system"; only `/wN`, if `w:` is typed), `os.remove`, `os.rename`, `io.popen`, `os.execute`, the time (`os.time` is 0, `os.clock` meaningless), the environment. Memory: the library gives all that the box has (`box.c`). Reading files, `require` from the volume, standard input, coroutines and errors work.

## `term/`: the terminal in the library (for `vi`; not yet used in the box)
`term.c` turns what busybox `vi` and `less` write into a grid of letters. `term/build.sh DIR; term/test.py DIR`: under tmux on Linux, the grid is what tmux shows (scripted and random keys, sessions of seed 1).
A bug of busybox 1.36.1 `vi`: `p` or `P` with nothing yanked goes on recording for `.`, so a later `.` repeats itself without end (keys `P .`; seen in `vi.c` and run). The test yanks a line first. Seeds 1 to 5, 48 sessions each, pass.
Not compared yet: the saved file (keys and saving do not go through the library until `vi` runs in the box).
`table.c` keeps `termios` for the screen (1 and 2); it changes nothing yet. Standard input is not a terminal.

### `vi` in the box
busybox's `vi` (the objects of `gnu/build.sh`, unchanged) linked with `term/vi_host.c`: `term/vi.sh DIR GNUDIR`, then `r:2 vi example.txt` with `keys: screen:` once the system has them. It opens a built-in text; `:w` says "is read only", `:w!` says "no right to save", both in reverse.
`DIR/vi` uses requests 6 (wait) and 7 (draw) of `level/KEYS.md`. **The system does not have them yet**, so today it ends with status 1. `DIR/script/vi` answers them itself: keys from a script, the picture printed at its end.
`term/box_test.py OUT DIR GNUDIR DUMPDIR`: in QEMU, 16 key scripts; letters, reverse and cursor are those of the same busybox on Linux.
What the library has: `termios` kept (only ICANON is looked at: reading by lines is refused), one key at a time, `poll` with a time, the size of the screen.
