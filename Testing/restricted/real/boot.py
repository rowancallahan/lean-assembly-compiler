#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""boot.py OUT: which clauses of `Boot` are true of the real start in QEMU? OUT must not exist.
First: lake -f lakefile-link.toml build Boot. TEST, not proof."""
import os, shutil, subprocess, sys

H = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(sys.argv[1]); os.mkdir(OUT)
W = OUT + "/sys"
subprocess.run([H + "/build.sh", W, H + "/../leanbox/guest.S"], check=True)
PINNED = "rv64,h=false,svadu=false"

def dump(case, cpu=None):
    subprocess.run([sys.executable, "-I", H + "/dump.py", W, case], check=True,
                   env=os.environ | {"BOOT": "1"} | ({"QEMUCPU": cpu} if cpu else {}))
    return f"{W}/{case}/0"

def lines(*dirs):
    r = subprocess.run(["lake", "-f", "lakefile-link.toml", "env", "lean", "real/BootRun.lean"],
                       cwd=H + "/..", env=os.environ | {"BOOTDIRS": " ".join(dirs)}, capture_output=True, text=True, check=True)
    print(r.stdout, end="")
    return [l[5:] for l in r.stdout.splitlines() if l.startswith("FAIL ")], r.stdout

def patched(src, name, reg=None, value=None, ram=None):
    d = f"{OUT}/{name}"
    shutil.copytree(src, d)
    if reg:
        rows = [l.split() for l in open(d + "/regs0")]
        assert [r for r in rows if r[0] == reg and int(r[1]) != value], f"nothing planted: {reg}"
        open(d + "/regs0", "w").write("".join(f"{n} {value if n == reg else v}\n" for n, v in rows))
    if ram is not None:
        with open(d + "/ram0", "r+b") as f:
            f.seek(ram); b = f.read(1); f.seek(ram); f.write(bytes([b[0] ^ 1]))
    return d

MISA = "machine.misa: there, C M S U, 64-bit"
MENV = "machine.menvcfg: there, no unnamed bit"
plain, plain2 = dump("plain"), dump("plain2")
pinned = dump("pinned", PINNED)
assert lines(plain)[0] == [], "Boot is not true of the default CPU"
assert lines(pinned)[0] == [], "Boot is not true of the pinned CPU"
_, out = lines(plain, plain2)
differ = out.split("registers that differ from the first: ")[1].strip()
assert "mcycle" in differ and "minstret" in differ, differ

for name, args, line in [
        ("misa-without-U", {"reg": "misa", "value": 0x800000000004112D}, MISA),
        ("misa-without-C", {"reg": "misa", "value": 0x8000000000141129}, MISA),
        ("code-byte", {"ram": 8}, "code: the words of KernelImage.lean"),
        ("input-byte", {"ram": 0x100000}, "input: at inbuf"),
        ("menvcfg-unnamed-bit", {"reg": "menvcfg", "value": 0x100}, MENV),
        ("pmp-on", {"reg": "pmpcfg0", "value": 0x0f}, "machine.pmpcfg0 = 0"),
        ("other-hart", {"reg": "mhartid", "value": 1}, "hart0: mhartid = 0"),
        ("pc-past", {"reg": "pc", "value": 0x80000004}, "at_start: pc = 0x80000000")]:
    assert lines(patched(pinned, name, **args))[0] == [line], name
    print(f"ok   {name} refused")
print("PASS")
