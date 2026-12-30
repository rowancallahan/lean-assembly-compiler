#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""sand86.py OUT: SandBytes.lean and SandCalls.lean: what code/Bytes.lean, Sem86.lean and Calls86.lean prove of the bytes of start/base.lean, for those of sandbox/base.lean. The proofs are the same; here stands what is different: the names, where things lie, 6 programs and not 23, and that BOSS is there, too, and has the window that proofs/Disks.lean speaks of. A place that is not found stops it."""
import os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); O = sys.argv[1]
def make(files, name, head, rules):
    s = ""
    for f in files: t = open(f"{H}/{f}").read(); t = t[t.index("namespace Bytes\n") + 16:]; assert t.endswith("end Bytes\n"); s += t[:-10]
    for old, new in rules: assert old in s, (name, old); s = s.replace(old, new)
    s = head + s + "end Sand.Bytes\n"; p = f"{O}/{name}.lean"
    if not os.path.exists(p) or open(p).read() != s: open(p, "w").write(s)
HEAD = "-- SPDX-License-Identifier: GPL-2.0-only\n-- made by code/sand86.py\n"
OPEN = "open _root_.Code (START Ins Reg labels places rex le8 le4 modrm)\n"
make(["Bytes.lean"], "SandBytes", HEAD + "import Part\nimport X86K.KInstM\nimport Moment\nnamespace Sand.Bytes\n", [
  ("open Proven.Top X86K Code Asm JT\n", "open Proven.Top X86K Asm JT\n" + OPEN + "variable [F : Firm]\n"),
  ("(WORK ≤ a ∧ a < TOP)", "(WORK ≤ a ∧ a < Code.TOP) ∨ (F.boss.toNat ≤ a ∧ a < F.boss.toNat + 0x200000)"),
  ("if a < LIMIT then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else 0\n", "if a < LIMIT then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else if Code.W + Sys.BOS + 0x8000 ≤ a ∧ a < Code.W + Sys.BOS + 0xA000 then (s.core.data.dmem[BitVec.ofNat 64 (F.boss.toNat + (a - (Code.W + Sys.BOS)))]?).getD 0 else 0\n"),
])
