#!/usr/bin/env python3
"""mut.py CHECK DIR SEED N [CASES] : N random mutants of the accepted programs of cases.py (or of the one in the folder CASES: ../boolnative, ../enumeq) (a token deleted, doubled, exchanged, replaced by a name or sign of another place, whitespace changed; an arm copied, moved
or deleted).  nano accepts a mutant => Lean accepts it, with the same results.  Exit 1 otherwise."""
import os, random, re, sys
import both
BOOL = len(sys.argv) > 5
if BOOL: sys.path.insert(0, sys.argv[5])
from cases import ACC
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_']*|[0-9]+|:=|=>|==|!=|<<<|>>>|&&|\|\||\|>|<\||--|/-|-/|.", re.S)
SIGN = ["(", ")", "{", "}", "⟨", "⟩", ",", ".", " .", ":=", ":", ";", "|", "=>", "with", "+", "<", "==", "_", "match", "if", "else", "then", "let"] + ["true", "false", "&&", "||", "!", "≤", "=", "≠", "∧", "∨", "¬", "Bool", "!="] * BOOL + (["deriving", "BEq", "DecidableEq", "Repr", "Inhabited", "where"] if BOOL and "enumeq" in sys.argv[5] else [])
ARM = (["_", "true", "false", "x", "0"], ["a", "1", "true", "a < b", "a == b"]) if BOOL else (["_", ".red", ".blue", "C.green", "x", ".green | .red", "0"], ["a", "1", "b + 1", ".red", "F b"])
isn = lambda x: re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", x) is not None
def mutate(g, src):
    k0 = g.randrange(12)
    if k0 < 4 and "| " in src:   # arms
        p = re.split(r"(?=\| )", src); i, j = g.randrange(1, len(p)), g.randrange(1, len(p))
        if k0 == 0: p[i] = ""
        elif k0 == 1: p.insert(j, p[i])
        elif k0 == 2: p[i], p[j] = p[j], p[i]
        else: p.insert(j, "| " + g.choice(ARM[0]) + " => " + g.choice(ARM[1]) + " ")
        return "".join(p)
    t = TOK.findall(src); idx = [i for i, x in enumerate(t) if not x.isspace()]; ws = [i for i, x in enumerate(t) if x.isspace()]; names = sorted({x for x in t if isn(x)})
    for _ in range(g.choice([1, 1, 2])):
        i = g.choice(idx); k = g.randrange(9)
        if k == 0: t[i] = ""
        elif k == 1: t[i] += " " + t[i]
        elif k == 2: j = idx[min(idx.index(i) + 1, len(idx) - 1)]; t[i], t[j] = t[j], t[i]
        elif k == 3: t[i] = g.choice(names)
        elif k == 4: t[i] = g.choice(SIGN)
        elif k < 8: i = g.choice([j for j in idx if isn(t[j])]); t[i] = g.choice([n for n in names if n[0].isupper() == t[i][0].isupper()] + ["UInt64"] * t[i][0].isupper() + ["true", "false"] * (BOOL and t[i][0].islower()))
        else: t[g.choice(ws)] = g.choice([" ", "", "\n", "\n  ", "\n    ", "  ", "\n "])
    return "".join(t)
if __name__ == "__main__":
    CH, D, S, N = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); g = random.Random(S); B = sorted(ACC.values()); T = {}
    while len(T) < N:
        m = mutate(g, g.choice(B))
        if m not in B and "end N" not in m and "namespace" not in m and m.count("/-") == m.count("-/"): T[m] = 1
    T = list(T); W, X = both.report(T, both.run(CH, D, T)); sys.exit(1 if W or X else 0)
