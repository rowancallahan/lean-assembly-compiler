#!/usr/bin/env python3
"""estimate.py CODE.bin...: bytes the size options of Testing/notes/CODE_LIMIT.md would save, counted on a real RISC-V output."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from size_split import dec, words
for f in sys.argv[1:]:
    I = [dec(w) for w in words(f)]; n = len(I); P = ("addi", 31, 31, -8)
    val = []; i = 0
    while i + 16 < n:
        if I[i][0] == "addi" and I[i][2:] == (0, 0) and all(I[i+1+2*k] == ("slli", I[i][1], I[i][1], 8) and I[i+2+2*k][:3] == ("addi", I[i][1], I[i][1]) for k in range(8)):
            val.append(sum(I[i+2+2*k][3] << 8 * (7 - k) for k in range(8))); i += 17
        else: i += 1
    a1 = sum(17 - (1 + 2 * (max(1, (x.bit_length() + 7) // 8) - 1)) for x in val)
    push = [i for i in range(1, n - 8) if I[i] == P and I[i+3] == ("sd", 5, 31, 0)]
    leaf = [i + 4 for i in push if I[i-1][:3] in (("ld", 5, 8), ("addi", 5, 0))]   # the pushed value is a local or a constant
    two = [j for j in leaf if I[j] == ("ld", 6, 31, 0) and I[j+1] == ("ld", 5, 31, 8)]
    op = sum(I[j+2] == ("addi", 31, 31, 8) for j in two); cmp_ = sum(I[j+2] == ("addi", 31, 31, 16) for j in two)
    let = sum(I[j] == ("ld", 5, 31, 0) and I[j+1] == ("addi", 31, 31, 8) and I[j+2][0] == "sd" for j in leaf)
    np = I.count(P); s8 = lambda o: -128 <= o < 128
    x = sum(3 for t in I if (t[0] == "addi" and t[2] and s8(t[3])) or (t[0] in ("ld", "sd") and s8(t[3])))
    print(f"{f}: {4*n} bytes; {len(val)} long constants of 17 words, {len(set(val))} different")
    print(f"  a1 constants, length by value       {4*a1:7d} B\n  a2 one constant area (2 words a use) {4*(15*len(val) - 2*len(set(val))):6d} B")
    print(f"  b  push in one helper (1 word a use) {12*np:6d} B\n  d1 no push for a leaf right operand  {4*(6*op + 5*cmp_ + 6*let):6d} B ({op} op, {cmp_} compare, {let} let)")
    print(f"  d2 one stack check per def           {8*np:6d} B\n  x86-64 only: 8-bit displacements     {x:6d} B of x86 code")
