#!/usr/bin/env python3
"""Differential test of the PROPOSED Spec decoder (Testing/x86/Spec/X86/Kraken.lean) against `objdump -d -M intel`.
Encodes N random instances of every accepted form (all 16 registers, random displacements/immediates/targets) with an
encoder written here independently of Lean, disassembles the image with objdump, decodes every instruction with
`x86Decode` (DecodeDump.lean), and compares canonical forms line by line. Also checks that objdump rejects nothing and
that every form has the length the decoder claims. Not trusted; a test. Usage: objdump_check.py [N] [SEED]."""
import os, random, re, subprocess, sys, tempfile

N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261207
R = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + ["r%d" % i for i in range(8, 16)]
CC = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
rnd = random.Random(SEED)

def le32(v): return list((v & 0xFFFFFFFF).to_bytes(4, "little"))
def rex(w, r, b): return 0x40 | (w << 3) | ((r >> 3) << 2) | (b >> 3)
def disp(): return rnd.choice([0, 1, -1, 8, -8, 127, -128, 2**31 - 1, -2**31, rnd.randrange(-2**31, 2**31)])

def mem_form(op, reg, base, d, w=1, pre=()):
    return [rex(w, reg, base), *pre, op, 0x84 | ((reg & 7) << 3), 0x20 | (base & 7)] + le32(d)

def forms(pc):
    """one random instance of each form at offset pc: (bytes, canonical)"""
    a, b, d, i = rnd.randrange(16), rnd.randrange(16), disp(), disp()
    out = []
    out.append(([rex(1, 0, a), 0xC7, 0xC0 | (a & 7)] + le32(i), "mov %s,%d" % (R[a], i)))
    out.append((mem_form(0x8D, a, b, d), "lea %s,[%s+%d]" % (R[a], R[b], d)))
    out.append((mem_form(0x8B, a, b, d), "mov %s,qword [%s+%d]" % (R[a], R[b], d)))
    out.append((mem_form(0x89, a, b, d), "mov qword [%s+%d],%s" % (R[b], d, R[a])))
    out.append(([rex(1, a, b), 0x0F, 0xB6, 0x84 | ((a & 7) << 3), 0x20 | (b & 7)] + le32(d),
                "movzx %s,byte [%s+%d]" % (R[a], R[b], d)))
    b8 = {0: "al", 1: "cl", 2: "dl", 3: "bl", 4: "spl", 5: "bpl", 6: "sil", 7: "dil"}.get(a, R[a] + "b")
    out.append(([rex(0, a, b), 0x88, 0x84 | ((a & 7) << 3), 0x20 | (b & 7)] + le32(d), "mov byte [%s+%d],%s" % (R[b], d, b8)))
    for op, name in [(0x01, "add"), (0x09, "or"), (0x21, "and"), (0x29, "sub"), (0x31, "xor"), (0x39, "cmp"), (0x89, "mov")]:
        out.append(([rex(1, b, a), op, 0xC0 | ((b & 7) << 3) | (a & 7)], "%s %s,%s" % (name, R[a], R[b])))
    out.append(([rex(1, a, b), 0x0F, 0xAF, 0xC0 | ((a & 7) << 3) | (b & 7)], "imul %s,%s" % (R[a], R[b])))
    k = rnd.randrange(64)
    out.append(([rex(1, 0, a), 0xC1, 0xE0 | (a & 7), k], "shl %s,%d" % (R[a], k)))
    out.append(([rex(1, 0, a), 0xC1, 0xE8 | (a & 7), k], "shr %s,%d" % (R[a], k)))
    out.append(([rex(1, 0, a), 0xD3, 0xE0 | (a & 7)], "shl %s,cl" % R[a]))
    out.append(([rex(1, 0, a), 0xD3, 0xE8 | (a & 7)], "shr %s,cl" % R[a]))
    out.append(([rex(0, 0, a), 0xFF, 0xE0 | (a & 7)], "jmp %s" % R[a]))
    out.append(([rex(1, a, 0), 0x8D, 0x05 | ((a & 7) << 3)] + le32(d), "lea %s,[rip+%d]" % (R[a], d)))
    out.append(([rex(1, 0, a), 0x81, 0xF8 | (a & 7)] + le32(i), "cmp %s,%d" % (R[a], i)))
    out.append(([rex(1, 0, a), 0xF7, 0xD8 | (a & 7)], "neg %s" % R[a]))
    k = rnd.randrange(8)
    out.append(([0xC4, 0xE1 if a < 8 else 0xC1, 0xF9, 0x6E, 0xC0 | (k << 3) | (a & 7)], "vmovq xmm%d,%s" % (k, R[a])))
    out.append(([0xC4, 0xE1 if a < 8 else 0xC1, 0xF9, 0x7E, 0xC0 | (k << 3) | (a & 7)], "vmovq %s,xmm%d" % (R[a], k)))
    out.append(([rex(1, 0, b), 0xC7, 0x84, 0x20 | (b & 7)] + le32(d) + le32(i), "mov qword [%s+%d],%d" % (R[b], d, i)))
    q = rnd.choice([0, 1, -1, 2**63 - 1, -2**63, rnd.randrange(-2**63, 2**63)])
    out.append(([rex(1, 0, a), 0xB8 | (a & 7)] + list((q & (2**64 - 1)).to_bytes(8, "little")), "mov %s,%d" % (R[a], q)))
    res, p = [], pc
    for bs, canon in out:
        res.append((bs, canon)); p += len(bs)
    c = rnd.randrange(16); rel = rnd.randrange(-4096, 4096)
    res.append(([0x0F, 0x80 + c] + le32(rel), "j%s %d" % (CC[c], p + 6 + rel))); p += 6
    rel = rnd.randrange(-4096, 4096)
    res.append(([0xE9] + le32(rel), "jmp %d" % (p + 5 + rel)))
    return res

def objdump_canon(line):
    """canonical form of one objdump -M intel instruction text"""
    t = line.split("#")[0].strip().lower()
    t = re.sub(r"\s+", " ", t).replace(" ptr", "").replace("+riz*1", "")
    t = re.sub(r"^rex ", "", t)   # `40 ff e0`: objdump marks the REX prefix that changes nothing (jmp r64, low registers)
    m = re.match(r"(\S+) ?(.*)", t); op, args = m.group(1), m.group(2).replace(" ", "")
    def num(x):
        v = int(x, 16)
        return v - 2**64 if v >= 2**63 else v
    # memory displacements: [base+0x..] / [base-0x..] / [base] ; immediates 0x.. ; branch targets 0x..
    args = re.sub(r"\[(\w+)\]", lambda m: "[%s+0]" % m.group(1), args)
    args = re.sub(r"\[(\w+)([+-])0x([0-9a-f]+)\]",
                  lambda m: "[%s+%d]" % (m.group(1), num(m.group(3)) * (1 if m.group(2) == "+" else -1)), args)
    args = re.sub(r"(byte|qword)\[", r"\1 [", args)
    if op.startswith("j") and re.fullmatch(r"0x[0-9a-f]+", args): args = str(int(args, 16))
    else: args = re.sub(r"(?<![\w\[+])0x([0-9a-f]+)", lambda m: str(num(m.group(1))), args)
    if op == "movabs": op = "mov"
    return (op + " " + args).strip()

def main():
    here = os.path.dirname(os.path.abspath(__file__)); main_dir = os.path.join(here, "..", "..", "..", "Main")
    items, pc = [], 0
    for _ in range(N):
        for bs, c in forms(pc):
            items.append((bs, c)); pc += len(bs)
    with tempfile.TemporaryDirectory() as td:
        binp, hexp = os.path.join(td, "x.bin"), os.path.join(td, "x.hex")
        open(binp, "wb").write(bytes(b for bs, _ in items for b in bs))
        open(hexp, "w").write("".join(" ".join("%02x" % b for b in bs) + "\n" for bs, _ in items))
        od = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "-w", binp],
                            capture_output=True, text=True, check=True).stdout
        dis = []
        for l in od.splitlines():
            m = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", l)
            if m: dis.append((int(m.group(1), 16), len(m.group(2).split()), objdump_canon(m.group(3))))
        env = dict(os.environ, X86_HEX=hexp)
        lean = subprocess.run(["lake", "-f", "lakefile-x86.toml", "--packages=lake-packages-x86.json", "env", "lean",
                               os.path.join(here, "DecodeDump.lean")], cwd=main_dir, capture_output=True, text=True, env=env)
        dec = [l for l in lean.stdout.splitlines() if l and not l.startswith(("warning", "info"))]
    assert len(dis) == len(items), "objdump split the image into %d instructions, expected %d" % (len(dis), len(items))
    assert len(dec) == len(items), "decoder printed %d lines, expected %d\n%s" % (len(dec), len(items), lean.stderr[-2000:])
    def tgt(x):   # branch targets modulo 2^64 (objdump prints them unsigned)
        m = re.fullmatch(r"(j\w+) (-?\d+)", x)
        return "%s %d" % (m.group(1), int(m.group(2)) % 2**64) if m else x
    items = [(bs, tgt(c)) for bs, c in items]; dec = [tgt(x) for x in dec]
    bad, pc = 0, 0
    for (bs, canon), (addr, n, o), d in zip(items, dis, dec):
        if addr != pc or n != len(bs) or not (canon == o == d):
            bad += 1
            if bad <= 20: print("MISMATCH @%d %s\n  enc %s\n  objdump %s\n  decoder %s" % (pc, " ".join("%02x" % b for b in bs), canon, o, d))
        pc += len(bs)
    print("objdump_check: %d instructions (%d forms x %d), %d mismatches" % (len(items), len(items) // N, N, bad))
    # mutations: flip one bit in the first 4 bytes of valid encodings; whatever the decoder still ACCEPTS must be what
    # objdump decodes from the same bytes, with the same length (the decoder may reject more than objdump, never accept
    # something else)
    muts = []
    for bs, _ in items[: 28 * min(N, 30)]:
        for _ in range(3):
            m = list(bs); k = rnd.randrange(min(4, len(m))); m[k] ^= 1 << rnd.randrange(8); muts.append(m)
    with tempfile.TemporaryDirectory() as td:
        hexp = os.path.join(td, "m.hex")
        open(hexp, "w").write("".join(" ".join("%02x" % b for b in m) + "\n" for m in muts))
        lean = subprocess.run(["lake", "-f", "lakefile-x86.toml", "--packages=lake-packages-x86.json", "env", "lean",
                               os.path.join(here, "DecodeDump.lean")], cwd=main_dir, capture_output=True, text=True,
                              env=dict(os.environ, X86_HEX=hexp, X86_MUT="1"))
        dec = [l for l in lean.stdout.splitlines() if l and not l.startswith(("warning", "info"))]
        assert len(dec) == len(muts), lean.stderr[-2000:]
        acc, bad2 = 0, 0
        for m, d in zip(muts, dec):
            if d == "UNDECODABLE": continue
            acc += 1; n, form = d.split(" ", 1)
            binp = os.path.join(td, "m.bin"); open(binp, "wb").write(bytes(m))
            od = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "-w", binp],
                                capture_output=True, text=True, check=True).stdout
            first = [re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", l) for l in od.splitlines()]
            first = [x for x in first if x][0]
            o = tgt(objdump_canon(first.group(3))); ol = len(first.group(2).split())
            if int(n) != ol or tgt(form) != o:
                bad2 += 1
                if bad2 <= 20: print("MUTANT %s\n  objdump %d %s\n  decoder %s" % (" ".join("%02x" % b for b in m), ol, o, d))
    print("objdump_check: %d mutants, %d accepted by the decoder, %d disagree with objdump" % (len(muts), acc, bad2))
    sys.exit(1 if bad or bad2 else 0)

main()
