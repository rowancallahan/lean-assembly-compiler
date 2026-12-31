#!/usr/bin/env python3
"""sweep2.py MAP PREFIX OUT RESULT_JSON: the coordinator's fix. Every general register (rax,rbx,rdx,rsi,rdi,rbp,
rsp,r8-r15) points into the WORK area (writable, 0x88000000 + 0x1000, well clear of either end) before the
candidate; rcx=1 (for `rep`/string forms, a count, not an address). For every opcode byte, try all 8 ModRM /reg
values x {mod=00 (memory, rm=3 -> [rbx]), mod=11 (register, rm=3 -> rbx)} = 16 candidates; the A0-A3 moffs forms
(one-byte map only) get the WORK address as their embedded absolute address instead of a ModRM byte. 24 NOPs after
the candidate (own padding for a longer real encoding - harmless now, since every register the NOPs might
accidentally address as memory already points into the window). objdump, separately, names every opcode #UD so
"known to a disassembler but not run here" can be told from "genuinely never tried"."""
import json, re, subprocess, sys, tempfile, os
sys.path.insert(0, "/home/user/wt-x86list/sandbox")
import disk
from machine import Machine

MAP, PREFIX, O, RJ = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
LEAD = {"": b"", "0f": b"\x0f", "0f38": b"\x0f\x38", "0f3a": b"\x0f\x3a"}[MAP]
PFX = {"": b"", "66": b"\x66", "f2": b"\xf2", "f3": b"\xf3", "rexw": b"\x48", "f3rexw": b"\xf3\x48"}[PREFIX]
WORK = 0x88000000 + 0x1000

def gpr_setup():
    # mov r64, imm64 for rax,rbx,rdx,rsi,rdi,rbp,r8-r15 (not rcx: set to 1; not rsp: see below)
    out = b""
    for reg_enc, rex in [(0, 0x48), (3, 0x48), (2, 0x48), (6, 0x48), (7, 0x48), (5, 0x48),
                          (0, 0x49), (1, 0x49), (2, 0x49), (3, 0x49), (4, 0x49), (5, 0x49), (6, 0x49), (7, 0x49)]:
        opc = 0xB8 + reg_enc
        out += bytes([rex, opc]) + WORK.to_bytes(8, "little")
    out += b"\x48\xc7\xc1\x01\x00\x00\x00"              # mov rcx, 1
    out += b"\x48\xbc" + WORK.to_bytes(8, "little")      # mov rsp, WORK (a little below the top; fine, we never push much)
    return out

PRE = gpr_setup()
EPILOGUE = b"\x48\xc7\xc0\x00\x00\x00\x00\x48\xc7\xc7\x01\x00\x00\x00\xcd\x80"       # mov rax,0; mov rdi,1; int 0x80

def candidates(op):
    if MAP == "" and PREFIX == "" and 0xA0 <= op <= 0xA3:
        yield "moffs", PFX + bytes([op]) + WORK.to_bytes(8, "little")
        return
    for mod in (0, 3):
        for reg in range(8):
            modrm = (mod << 6) | (reg << 3) | 3          # rm=3: rbx, which points into WORK
            yield f"m{mod}r{reg}", PFX + LEAD + bytes([op, modrm])

def program(candidate_bytes):
    return PRE + candidate_bytes + b"\x90" * 24 + EPILOGUE

def known_ud(op):
    buf = PFX + LEAD + bytes([op]) + b"\x90" * 8
    with tempfile.NamedTemporaryFile(delete=False) as f:
        f.write(buf); path = f.name
    try:
        out = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", path],
                              capture_output=True, text=True, check=True).stdout
    finally:
        os.remove(path)
    lines = [l for l in out.splitlines() if re.match(r"\s*[0-9a-f]+:\t", l)]
    return bool(lines) and "(bad)" in lines[0]

items = []
for op in range(256):
    for tag, cand in candidates(op):
        items.append((f"{op:02x}_{tag}", cand))

results = {}
if os.path.exists(RJ):          # resume: a previous run may have been killed mid-way
    results = json.load(open(RJ)).get("results", {})
    print(f"resuming, {len(results)} candidates already done", flush=True)
BATCH = 150
for base in range(0, len(items), BATCH):
    chunk = items[base:base + BATCH]
    if all(name in results for name, _ in chunk):
        continue
    files = {f"T{i}": program(c) for i, (_, c) in enumerate(chunk)}
    img = f"{O}/sw2_{MAP or '1b'}_{PREFIX}_{base}.img"
    disk.make(img, f"{O}/sandbox.efi", files)
    before = open(img, "rb").read()
    m = Machine(img, may_stop=True)
    try:
        m.until("\n$ ")
        for i, (name, _) in enumerate(chunk):
            results[name] = m.do(f"T{i}")
    finally:
        m.stop()
    changed = open(img, "rb").read() != before
    os.remove(img)
    with open(RJ, "w") as f:         # checkpoint after every batch, so a kill doesn't lose progress
        json.dump({"map": MAP, "prefix": PREFIX, "results": results}, f)
    print(f"batch {base}: {len(chunk)} candidates, disk_changed={changed}, total so far {len(results)}", flush=True)

ud_known = {f"{op:02x}" for op in range(256) if known_ud(op)}
with open(RJ, "w") as f:
    json.dump({"map": MAP, "prefix": PREFIX, "results": results, "ud_known_opcodes": sorted(ud_known)}, f)
print(f"done {len(results)} candidates, {len(ud_known)} opcodes known #UD by objdump", flush=True)
