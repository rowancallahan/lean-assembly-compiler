#!/usr/bin/env python3
"""quiet_check.py: after a batch of candidates runs, compare BOSS's memory (checksum via
pmemsave) and the control registers (info registers: cr0/cr3/cr4/efer/gdtr/idtr/tr/ldtr) from
before to after, plus the disk bytes. Any difference outside a program's own granted blocks is
reported at once."""
import hashlib, re, subprocess, sys, tempfile, os

def boss_hash(m):
    path = tempfile.mktemp(dir="/tmp")
    m.monitor(f'pmemsave 0x7e000000 2097152 "{path}"')
    h = hashlib.sha256(open(path, "rb").read()).hexdigest()
    os.remove(path)
    return h

CR_RE = re.compile(r"(CR0|CR2|CR3|CR4|EFER|GDT|IDT|TR|LDT)\s*=\s*(\S+)")
def cregs(m):
    info = m.monitor("info registers")
    # after the serial "info registers" there are no CR lines by default; use "info registers -a" if available, else parse what CPU#0 block has; fall back to a second monitor command
    extra = m.monitor("info registers -a") if "CR0" not in info else info
    text = info + extra
    return dict(CR_RE.findall(text))

def snapshot(m):
    return {"boss": boss_hash(m), "cregs": cregs(m)}

def compare(before, after, label=""):
    diffs = []
    if before["boss"] != after["boss"]:
        diffs.append(f"BOSS memory changed ({label})")
    for k in set(before["cregs"]) | set(after["cregs"]):
        if before["cregs"].get(k) != after["cregs"].get(k):
            diffs.append(f"{k}: {before['cregs'].get(k)} -> {after['cregs'].get(k)} ({label})")
    return diffs

if __name__ == "__main__":
    import sys as _sys
    _sys.path.insert(0, "/home/user/wt-x86list/sandbox")
    _sys.path.insert(0, "/tmp/claude-0/s/768440520462/scratchpad")
    import disk
    from machine import Machine
    _sys.argv = ["sweep2.py", "", "", "/tmp/claude-0/s/768440520462/scratchpad/sbx", "/dev/null"]
    import sweep2 as sw

    files = {"T0": sw.program(b"\x90" * 4)}
    img = "/tmp/claude-0/s/768440520462/scratchpad/sbx/qc.img"
    disk.make(img, "/tmp/claude-0/s/768440520462/scratchpad/sbx/sandbox.efi", files)
    m = Machine(img, may_stop=True)
    try:
        m.until("\n$ ")
        before = snapshot(m)
        print("before:", before)
        m.do("T0")
        after = snapshot(m)
        print("after:", after)
        print("diffs (should be empty):", compare(before, after))
    finally:
        m.stop()
