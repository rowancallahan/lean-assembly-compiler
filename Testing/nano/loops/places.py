#!/usr/bin/env python3
"""places.py DIR [SKIP ..] : a lower estimate of the names that a def with loops binds in nano, when each loop becomes a def of its own: parameters, `let`s, every assignment (a new name each time), and after a loop the variables that it changed; one word per variable (arrays: their address).
Two ways: `sum`: every arm has places of its own, as today; `path`: arms of an `if` or `match` share them.  Text only, as count.py."""
import collections, os, re, sys
from text import block, clean, ind
AS = r"(?:^|\bthen\b|\belse\b|;|=>)\s*(?:let mut |let )?(\([\w, ]+\)|[a-zA-Z_]\w*'?)(?:\[[^\n]*?\]!?)?(?:\s*:\s*[^:=\n]+)?\s*:="
def names(l): return sum(x.count(",") + 1 for x in re.findall(AS, l)) + len(re.findall(r"\blet\s+(?:mut\s+)?\w+[^\n]*?←", l))
def changed(B):
    t = "\n".join(B); return len(set(re.findall(r"(?:^|\bthen\b|\belse\b|;|=>|\bdo\b)\s*([a-zA-Z_]\w*'?)(?:\[[^\n]*?\]!?)?\s*:=", t, re.M)) - set(re.findall(r"\blet\s+(?:mut\s+)?(\w+)", t)))
def unit(L, out):
    """(sum, path) of a list of lines; the loops in it are units of their own"""
    s = p = i = 0; arms = []
    while i < len(L):
        l = L[i]
        if re.search(r"\bfor\b.* in .*\bdo\b|\bwhile\b.*\bdo\b|\brepeat\b", l):
            B = block(L, i); rest = l.split(" do", 1)[1] if " do" in l else ""; c = changed(B + [rest]); a = unit(B + ([rest] if rest.strip() else []), out); r = bool(re.search(r"\breturn\b", "\n".join(B))); w = c + r
            out.append((a[0] + 2 * w + 2, a[1] + 2 * w + 2, w)); s += 2 * w + 1; p += 2 * w + 1; i += 1 + len([x for x in range(len(B))]); continue
        if re.match(r"\s*(if|else|\||match|unless)\b|\s*\|", l):
            B = block(L, i); a = unit(B, out); n = names(l); s += a[0] + n; b = a[1] + n
            if re.match(r"\s*(else|\|)", l) and arms: arms[-1] = max(arms[-1], b)
            else: arms.append(b)
            i += 1 + len(B); continue
        s += names(l); p += names(l); i += 1
    return s, p + sum(arms)
if __name__ == "__main__":
    U = []; loops = []; nd = 0; A = collections.Counter()
    for d, _, F in os.walk(sys.argv[1]):
        for f in sorted(F):
            q = os.path.join(d, f)
            if not f.endswith(".lean") or any(x in q[len(sys.argv[1]):] for x in sys.argv[2:]): continue
            L = [l for l in clean(open(q).read()).split("\n") if l.strip()]
            for i, l in enumerate(L):
                if re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |partial )*def\b", l):
                    B = block(L, i); t = "\n".join(B)
                    if not re.search(r"\bfor\b.* in |let mut", l + t): continue
                    o = []; a = unit(B, o); nd += 1; U.append((a, len(o), re.search(r"def\s+(\S+)", l)[1])); loops += o
                    A["`let mut x := number` without a type"] += len(re.findall(r"let mut \w+ := \d+\s*$", t, re.M)); A["`let mut` with a type"] += len(re.findall(r"let mut \w+ :(?!=)", t))
                    for v in re.findall(r"\bfor (\w+) in \[", t):
                        if v != "_": A["index used as `i.toUInt64`"] += bool(re.search(rf"\b{v}\.to(UInt|USize)", t)); A["index of a range with a name"] += 1
                    A["`if` statement without `else`"] += sum(1 for j, x in enumerate(B) if re.match(r"\s*if\b.*then", x) and not re.search(r"\belse\b", x) and not (lambda k: k < len(B) and ind(B[k]) == ind(x) and re.match(r"\s*else\b", B[k]))(j + 1 + len(block(B, j))))
                    A["bound `.size`"] += len(re.findall(r"in \[[^\]]*\.size\]", t)); A["ranges"] += len(re.findall(r"in \[[^\]]*\]", t))
    for k, n in (("as today", 0), ("arms share places", 1)):
        x = sorted((u[0][n] for u in U), reverse=True); y = sorted((l[n] for l in loops), reverse=True); print(f"{k}: defs with loops or let mut {len(U)}: over 250 {sum(a > 250 for a in x)}, over 100 {sum(a > 100 for a in x)}, largest {x[:5]}; loop defs {len(y)}: over 250 {sum(a > 250 for a in y)}, over 100 {sum(a > 100 for a in y)}, largest {y[:5]}")
    print("largest:", [(u[2], u[0], u[1]) for u in sorted(U, reverse=True)[:6]]); print(dict(A))
