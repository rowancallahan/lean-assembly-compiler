# SPDX-License-Identifier: GPL-2.0-only
"""Shared harness for attack5. Reuses sbxrev5/sandbox disk.py + machine.py and the
prebuilt review5/out/sandbox.efi. UNPROVEN attacker glue."""
import sys, os, subprocess, tempfile, hashlib
R = "/tmp/claude-0/s/391400392889/scratchpad"
sys.path.insert(0, R + "/sbxrev5/sandbox")
import disk
from machine import Machine
EFI = R + "/review5/out/sandbox.efi"
GUEST = R + "/sbxrev5/guest"

def build_c(outpath, cfile, cc="gcc", extra=()):
    subprocess.run([GUEST + "/build.sh", outpath, cfile, *extra], check=True,
                   env={**os.environ, "CC": cc}, stdout=subprocess.DEVNULL)
    return open(outpath, "rb").read()

def build_asm(outpath, asmtext):
    """Assemble a raw flat binary for load address 0x80000000, first byte = entry."""
    t = tempfile.mkdtemp()
    s = t + "/a.S"; o = t + "/a.o"; e = t + "/a.elf"
    open(s, "w").write(asmtext)
    subprocess.run(["gcc", "-c", "-x", "assembler", s, "-o", o], check=True)
    # link at 0x80000000, .text first
    ld = t + "/a.ld"
    open(ld, "w").write(
        "ENTRY(_start)\nSECTIONS { . = 0x80000000; .text : { *(.start) *(.text*) } "
        ".data : { *(.data*) *(.rodata*) } /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) } }\n")
    subprocess.run(["ld", "-static", "-no-pie", "-nostdlib", "-T", ld, o, "-o", e], check=True)
    subprocess.run(["objcopy", "-O", "binary", e, outpath], check=True)
    return open(outpath, "rb").read()

def make_disk(img, files, read=None, write=None):
    """read/write: lists of (first,count) blocks the typed table allows at most."""
    lim = ([] if read is None else read, [] if write is None else write)
    if read is None and write is None:
        lim = disk.ALL
    disk.make(img, EFI, files, lim)

def readblock(img, blk, n=1):
    with open(img, "rb") as f:
        f.seek(blk * 512); return f.read(512 * n)

def diskbytes(img):
    return open(img, "rb").read()
