#!/usr/bin/env python3
"""classify.py MAP PREFIX: for every opcode byte 0x00-0xFF, use objdump (a disassembler, ground truth) to find how
many bytes it consumes when followed by 0xCC filler (0xCC, as a ModRM byte, always decodes as a register-form
operand - mod=11 - so it never grows into a memory access on its own, and it is a valid immediate byte too; this
tells us, for each opcode, whether it takes a ModRM byte, an immediate, or nothing, and exactly how many bytes).
Then builds, for each opcode, the real probe: ModRM opcodes get a memory operand [rax+0] (same ModRM reg field as
objdump decoded, mod changed to 01, rm to 000); immediate-only opcodes get zero immediate bytes; no-operand opcodes
are just the opcode. Writes one JSON {opcode: {"len":n,"disasm":text,"probe_hex":hex}} per map/prefix to stdout."""
import json, re, subprocess, sys, tempfile, os

MAP, PREFIX = sys.argv[1], sys.argv[2]
LEAD = {"": b"", "0f": b"\x0f", "0f38": b"\x0f\x38", "0f3a": b"\x0f\x3a"}[MAP]
PFX = {"": b"", "66": b"\x66", "f2": b"\xf2", "f3": b"\xf3", "rexw": b"\x48", "66rexw": b"\x66\x48"}[PREFIX]

def disasm(buf):
    with tempfile.NamedTemporaryFile(delete=False) as f:
        f.write(buf); path = f.name
    try:
        out = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", path],
                              capture_output=True, text=True, check=True).stdout
    finally:
        os.remove(path)
    lines = [l for l in out.splitlines() if re.match(r"\s*[0-9a-f]+:\t", l)]
    return lines

NO_MODRM_ONE_BYTE_OPERAND = {0x04, 0x0C, 0x14, 0x1C, 0x24, 0x2C, 0x34, 0x3C, 0xA8,
                              *range(0xB0, 0xB8), *range(0x70, 0x80), 0xE0, 0xE1, 0xE2, 0xE3, 0xEB, 0xCD}

result = {}
for op in range(256):
    buf = PFX + LEAD + bytes([op]) + b"\xcc" * 15
    lines = disasm(buf)
    if len(lines) < 2:
        result[f"{op:02x}"] = {"len": len(buf), "disasm": "?", "probe_hex": None}
        continue
    first = lines[0]
    off0 = int(first.split(":")[0], 16)
    off1 = int(lines[1].split(":")[0], 16)
    length = off1 - off0
    text = first.split("\t", 2)[-1].strip() if "\t" in first else first
    skip = len(PFX) + len(LEAD)
    consumed = buf[skip:max(length, skip + 1)]        # opcode + whatever operand bytes it took (length counts from buf[0]); at least the opcode byte itself
    modrm_byte = consumed[1] if len(consumed) >= 2 else None
    if MAP == "" and PREFIX == "" and op in NO_MODRM_ONE_BYTE_OPERAND:
        modrm_byte = None       # a known one-byte-operand opcode (imm8/rel8/int): the "CC" byte is data, not ModRM
    # Only operand bytes (after the opcode byte itself) may be zeroed: the opcode byte is `op`, which can itself
    # be 0xCC (one case per map) - a blind .replace(b"\xcc", b"\x00") on the whole probe would corrupt that case.
    if modrm_byte is not None and "[" not in text and length <= 4 and (modrm_byte & 0xC0) == 0xC0:
        # looks like a ModRM form (0xCC decoded as mod=11 register-register); rebuild with a memory operand
        reg_bits = modrm_byte & 0x38
        new_modrm = 0x40 | reg_bits | 0x00     # mod=01 (disp8), rm=000 (rax)
        tail = bytes(b if b != 0xCC else 0x00 for b in consumed[2:])      # any trailing imm bytes, zeroed
        probe = PFX + LEAD + bytes([op, new_modrm, 0x00]) + tail
    else:
        # no ModRM (immediate-only, or no operand, or unusual - e.g. a jump/call rel, or a prefix byte itself)
        tail = bytes(b if b != 0xCC else 0x00 for b in consumed[1:])      # operand bytes only, never the opcode byte
        probe = PFX + LEAD + bytes([op]) + tail
    result[f"{op:02x}"] = {"len": length, "disasm": text, "probe_hex": probe.hex()}

print(json.dumps(result))
