#!/usr/bin/env python3
"""Writes Restricted/KernelImage.lean from the linked system (kernel.S, box.S, drivers.S and nano's
code for Box/Program.lean), built as leanbox/run.sh builds it. `--check`: compare, write nothing."""
import os, struct, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__))
V = H + "/../nano/v2self"
def run(*a):
    return subprocess.run(a, check=True, capture_output=True, text=True, cwd=H + "/leanbox").stdout
with tempfile.TemporaryDirectory() as W:
    run("cc", "-O2", V + "/run/nanorun.c", "-o", W + "/nanorun")
    src = "".join(l for l in open(H + "/Box/Program.lean") if not l.startswith("import"))
    open(W + "/p.lean", "w").write(src)
    run(W + "/nanorun", V + "/B2.bin", W + "/p.lean", W + "/decide.rv", "1024")
    open(W + "/guest.bin", "wb").close()
    run("riscv64-linux-gnu-gcc", "-march=rv64imac_zicsr_zifencei", "-mabi=lp64", "-nostdlib",
        "-static", "-fno-pic", "-mcmodel=medany", "-Wl,--build-id=none",
        f'-DDECIDE="{W}/decide.rv"', f'-DGUEST="{W}/guest.bin"', "-Wl,-T,link.ld",
        "kernel.S", "../box.S", "drivers.S", "-o", W + "/k.elf")
    sym = {}
    for line in run("riscv64-linux-gnu-nm", W + "/k.elf").splitlines():
        a, _, n = line.split()
        sym[n] = int(a, 16)
    def section(s):
        run("riscv64-linux-gnu-objcopy", "-O", "binary", "-j", s, W + "/k.elf", W + "/s")
        b = open(W + "/s", "rb").read()
        return b + bytes(-len(b) % 4)
    text, data = section(".text"), section(".data")
assert sym["_start"] == 0x80000000 and sym["inbuf"] == 0x80100000
fields = [("start", "_start"), ("run", "run"), ("decide", "decide"), ("decideEnd", "decide_end"),
          ("blkInit", "blk_init"), ("blkIo", "blk_io"), ("putn", "putn"), ("stop", "stop"),
          ("killed", "killed"), ("panic", "panic"), ("inbuf", "inbuf"), ("outbuf", "outbuf"),
          ("blockbuf", "blockbuf"), ("P", "P"), ("puts", "puts"), ("puthex", "puthex")]
def words(name, b):
    w = ["0x%08x#32" % x[0] for x in struct.iter_unpack("<I", b)]
    rows = ",\n  ".join(", ".join(w[i:i + 6]) for i in range(0, len(w), 6))
    return f"def {name} : List (BitVec 32) := [\n  {rows}]\n"
out = "/- Made by gen_kernel.py from the linked system. Do not edit. -/\nnamespace Restricted.Kernel\n\n"
out += words("kernelText", text) + "\n" + words("kernelData", data) + "\n"
for f, s in fields + [("queue", "desc"), ("queueEnd", "hexbuf")]:
    out += f"def at_{f} : BitVec 64 := 0x{sym[s]:x}\n"
out += "\nend Restricted.Kernel\n"
dst = H + "/Restricted/KernelImage.lean"
if "--check" in sys.argv:
    assert open(dst).read() == out, "KernelImage.lean is not what the sources give"
    print("gen_kernel: the same")
else:
    open(dst, "w").write(out)
    print(f"gen_kernel: {len(text)} bytes of code, {len(data)} of data")
