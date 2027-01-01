#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""giant.py FILE NAME : split one of the generated if-chains into (condition, accessor) pairs, read from
the model's text. Writes Trial/Acc.lean (one theorem per accessor) and Trial/Split.lean."""
import re, sys
src = open(sys.argv[1]).read()
a = src.index(f"\ndef {sys.argv[2]} ")
b = src.find("\n/-- Type", a + 1)
t = src[a:b]
# a condition of the chain starts at an `if (` that follows `do`; it may itself hold an `if`
arms, last = [], 0
for m in re.finditer(r" : Bool\)\n\s*then \(do \((\w+) el op0 op1 CRn op2 CRm t\)\)", t):
    starts = [x.end() for x in re.finditer(r"\bdo\n\s*if \(", t[last:m.start()])]
    assert starts, "no start"
    arms.append((t[last + starts[-1]:m.start()], m[1]))
    last = m.end()
assert len(arms) == t.count("then (do"), (len(arms), t.count("then (do"))
d = re.search(r"else \((AArch64_UnallocatedSysRegAccess [^()]*)\)", t)[1]
P = "(el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)"
A = "el op0 op1 CRn op2 CRm t"
H = "-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only\n-- GENERATED from the model's text\nimport Trial.Giant\nopen Sail Armv9 Armv9.Functions Trial\nset_option maxRecDepth 100000\n"
names = sorted({n for _, n in arms})
s = H + "namespace Trial\nk0_each " + P.replace("(", "⦃").replace(")", "⦄") * 0 + "[\n" + ",\n".join(names) + "]\nend Trial\n"
open("Trial/Acc.lean", "w").write(s)
s = H + f"namespace Trial\ndef armsW {P} : List (Bool × SailM Unit) := [\n" + ",\n".join(f"  ({c}, {n} {A})" for c, n in arms) + "]\n"
s = s.replace('\ndef armsW', '\nnoncomputable def armsW'); s += f"theorem splitW {P} : {sys.argv[2]} {A} = chain (armsW {A}) ({d}) := by\n  unfold {sys.argv[2]} armsW chain\n  rfl\nend Trial\n"
open("Trial/Split.lean", "w").write(s)
print(len(arms), "arms,", len(names), "accessors")
