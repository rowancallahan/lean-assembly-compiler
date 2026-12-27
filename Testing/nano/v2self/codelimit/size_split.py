#!/usr/bin/env python3
"""size_split.py CODE.bin...: where the bytes of nano's RISC-V output go.  Splits the words into Gen's templates
(Nano/Codegen/Gen.lean) by a linear scan, longest template first; every word must match one (assert)."""
import sys, collections
def sx(x, b): return x - (1 << b) if x >> (b - 1) else x
def dec(w):
    op, rd, f3, a, b, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    i = sx(w >> 20, 12)
    if op == 0x13: return ({0: "addi", 1: "slli", 5: "srli"}[f3], rd, a, i)
    if op == 0x03: return ({3: "ld", 4: "lbu"}[f3], rd, a, i)
    if op == 0x23: return ({3: "sd", 0: "sb"}[f3], b, a, sx(f7 << 5 | rd, 12))
    if op == 0x33: return ("alu", f7 << 3 | f3, rd, a, b)
    if op == 0x63: return ("br", f3, a, b, sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13))
    if op == 0x6f: return ("jal", rd, sx((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21) // 4)
    if op == 0x67: return ("jalr", rd, a, i)
    if w == 0: return ("zero",)
    assert 0, hex(w)
def x86len(t):  # bytes of the x86-64 block of one J instruction (C.e140, Testing/x86/X86K/JX86.lean)
    k = t[0]
    if k == "addi": return 7 if t[2] == 0 else 8
    if k in ("slli", "srli"): return 7
    if k == "ld": return 8
    if k == "lbu": return 9
    if k in ("sd", "sb"): return 12 if t[1] == 0 else 8
    if k == "br": return 13 if t[3] == 0 else 9
    if k == "jal": return 5 if t[1] == 0 else 12
    if k == "jalr": return 3
    assert k == "alu"; op, d, a, b = t[1:]
    if op in (13, 15): return 150                       # divu, remu
    if op == 8: return (7 if d == a else 4) if d == b else 7
    if op in (1, 5): return 6
    return (6 if d == a or op == 256 else 3) if d == b else 6
def split(ws, wt=None):
    wt = wt or [1] * len(ws)
    I = [dec(w) for w in ws]; n = len(I); C = collections.Counter(); N = collections.Counter(); D = []
    def push(i, r): return i + 3 < n and I[i] == ("addi", 31, 31, -8) and I[i+1] == ("br", 7, 31, 30, 8) and I[i+2] == ("jal", 0, 1 - (i + 2)) and I[i+3] == ("sd", r, 31, 0)
    def lilong(i): return i + 16 < n and I[i][0] == "addi" and I[i][2:] == (0, 0) and all(I[i+1+2*k] == ("slli", I[i][1], I[i][1], 8) and I[i+2+2*k][:3] == ("addi", I[i][1], I[i][1]) for k in range(8))
    def add(k, i, m): C[k] += sum(wt[i:i+m]); N[k] += 1; return i + m
    LD = lambda i, r, a, o: I[i] == ("ld", r, a, o)
    i = add("start stubs", 0, 11)
    def leaf(i):  # the load of a right operand to t1 (Gen's g72): number of words before `ld t0, 0(t6)`, else 0
        k = 17 if lilong(i) and I[i][1] == 6 else 1 if I[i][0] == "ld" and I[i][1:3] == (6, 8) or I[i][0] == "addi" and I[i][1:3] == (6, 0) else 0
        return k if k and i + k < n and LD(i + k, 5, 31, 0) else 0
    while i < n:
        t = I[i]
        k = leaf(i)
        if k: i = add("right operand in a register (load, pop)", i, k + 1 + (I[i+k+1] == ("addi", 31, 31, 8))); continue
        if t[0] == "br" and t[1] in (0, 4, 6, 7) and {t[2], t[3]} == {5, 6}: i = add("if: compare", i, 2); continue
        if t[0] == "alu" and t[2:] == (5, 5, 6): i = add("arithmetic", i, 5 if I[i+1][0] == "alu" else 2); continue
        if push(i, 1) and push(i + 4, 8): D.append(i); i = add("frame: prologue (push ra,s0; reserve; check)", i, 12); continue
        if lilong(i):
            if t[1] == 5: assert push(i + 17, 5); i = add("constant, 64-bit (17 li + 4 push)", i, 21)
            else: i = add("bnew", i, 17)
            continue
        if t[0] == "addi" and t[1:3] == (5, 0) and push(i + 1, 5): i = add("constant, short (1 li + 4 push)", i, 5); continue
        if t[0] == "ld" and t[1:3] == (5, 8) and push(i + 1, 5): i = add("read local (1 ld + 4 push)", i, 5); continue
        if push(i, 30): i = add("free temp buffer", i, 4); continue
        if push(i, 29): i = add("len", i, 4); continue
        if push(i, 5): i = add("bnew", i, 4); continue
        if LD(i, 5, 31, 0) and i + 2 < n and I[i+1] == ("addi", 31, 31, 8) and I[i+2][0] == "sd" and I[i+2][2] == 8: i = add("write local (ld, addi, sd)", i, 3); continue
        if LD(i, 6, 31, 0) and LD(i+1, 5, 31, 8) and I[i+2] == ("addi", 31, 31, 16): i = add("if: compare", i, 5); continue
        if LD(i, 6, 31, 0) and LD(i+1, 5, 31, 8) and I[i+2] == ("addi", 31, 31, 8):
            if I[i+3][0] == "alu":
                i = add("arithmetic", i, 8 if I[i+3][1] == 13 else 5); continue
            assert LD(i+3, 7, 5, 0)
            if LD(i+4, 14, 5, 8): i = add("bpush (inline)", i, 12); continue
            i = add("bget (inline)", i, 10); continue
        if LD(i, 14, 31, 0) and LD(i+1, 6, 31, 8) and LD(i+2, 5, 31, 16): i = add("bset (inline)", i, 9); continue
        if LD(i, 5, 31, 0) and LD(i+1, 5, 5, 0): i = add("bsize", i, 3); continue
        if LD(i, 5, 31, 0) and LD(i+1, 6, 31, 8): i = add("free temp buffer", i, 5); continue
        if LD(i, 6, 31, 0): assert I[i+1] == ("addi", 5, 0, 0); i = add("input byte", i, 6); continue
        if LD(i, 14, 8, 8) and LD(i+1, 15, 8, 0):
            j = i + 2
            while LD(j, 5, 31, I[j][3]): j += 2
            assert I[j+2] == ("jalr", 0, 14, 0); i = add("frame: epilogue (copy result, return)", i, j + 3 - i); continue
        if t[0] == "ld" and t[1:3] == (5, 8) and I[i+1][0] == "br": i = add("loop: head test", i, 3); continue
        if t == ("addi", 5, 5, -1): i = add("loop: fuel update", i, 2); continue
        if t == ("addi", 30, 12, 16): i = add("start stubs", i, n - i); continue
        if t[0] == "jal": i = add("call (jal ra)" if t[1] == 1 else "jump over else / exit / loop back", i, 1); continue
        if t[0] == "addi" and t[1] == 5 and t[2] == 30: i = add("bnew", i, 1); continue
        if t[0] == "addi" and t[1] in (6, 7) and t[2] == 0: i = add("bnew", i, 1); continue
        if t == ("alu", 0, 6, 6, 30): i = add("bnew", i, 3); continue
        if t[0] == "sd" and t[2] == 5: i = add("bnew", i, 2 if I[i+1][0] == "sd" else 1); continue
        if t == ("addi", 30, 6, 0): i = add("bnew", i, 1); continue
        assert 0, (i, I[i-3:i+6])
    assert sum(C.values()) == sum(wt)
    pushes = sum(1 for j in range(n - 3) if I[j] == ("addi", 31, 31, -8))
    return C, N, D, pushes, n
def words(f):
    b = open(f, "rb").read(); assert len(b) % 4 == 0; return [int.from_bytes(b[j:j+4], "little") for j in range(0, len(b), 4)]
for f in sys.argv[1:] if __name__ == "__main__" else []:
    C, N, D, p, n = split(words(f))
    big = max((y - x, x) for x, y in zip(D, D[1:] + [n]))
    print(f"\n{f}: {4*n} bytes, {len(D)} defs, largest def {4*big[0]} bytes; {p} pushes; stack check (br + jal per push) = {8*p} bytes = {800*p/(4*n):.1f} %")
    L = [x86len(dec(w)) for w in words(f)]; X = split(words(f), L)[0]; m = sum(L); print(f"  (count, RISC-V bytes, x86-64 bytes; x86-64 in all: {m})")
    for k, c in C.most_common(): print(f"  {k:48s} {N[k]:7d} x {4*c:8d} B {100*c/n:5.1f} % {X[k]:8d} B {100*X[k]/m:5.1f} %")
