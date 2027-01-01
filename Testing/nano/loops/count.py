#!/usr/bin/env python3
"""count.py DIR [SKIP ..] : which forms of `for`, `let mut`, .. the Lean files under DIR use, how often (Testing/notes/FOR.md).  By the text, without comments and strings: the blocks come from the indentation.  SKIP: parts of paths to leave out."""
import collections, os, re, sys
from text import block, clean, ind
C = collections.Counter(); BIG = []; ST = collections.Counter(); D = collections.Counter(); defs = 0; EX = collections.defaultdict(list)
def loop(L, i, path):
    l = L[i]; m = re.search(r"\bfor\s+(.*?)\s+in\s+(.*?)\s+do\b(.*)", l)
    if not m: C["head over several lines"] += 1; return
    v, r, rest = m.groups(); B = block(L, i) + ([rest] if rest.strip() else []); t = "\n".join(B)
    r0 = r.strip(); k = ("range [:n]" if re.match(r"^\[\s*:[^:]*\]$", r0) else "range [a:b]" if re.match(r"^\[[^:\]]+:[^:]*\]$", r0) else "range with step" if r0.startswith("[") and r0.count(":") >= 2 else "several `in`" if re.search(r",\s*\w+\s+in\s", r0) else "`...`, `<..`" if re.search(r"\.\.\.|\.\.<", r0) else "x in " + ("a call" if re.search(r"[ (]", r0) else "a name"))
    C["for: " + k] += 1; EX[k].append(l.strip()[:90])
    if re.search(r"\bh\w*\s*:", v): C["`for h : i in`"] += 1
    if v.startswith("(") or v.startswith("⟨"): C["pattern as the variable"] += 1
    if v == "_": C["`for _ in`"] += 1
    # what belongs to this loop, not to an inner one
    own = []; j = 0
    while j < len(B):
        if re.search(r"\b(for|while|repeat)\b.*\bdo\b|\brepeat\b", B[j]):
            j0 = ind(B[j]); j += 1
            while j < len(B) and ind(B[j]) > j0: j += 1
        else: own.append(B[j]); j += 1
    o = "\n".join(own)
    for w in ("break", "continue"): C[f"loops with their own `{w}`"] += bool(re.search(rf"\b{w}\b", o))
    C["loops with `return` anywhere inside"] += bool(re.search(r"\breturn\b", t)); C["loops with a loop inside"] += bool(re.search(r"\bfor\b.*\bin\b|\bwhile\b", t)); C["loops"] += 1
    mv = {x for x in re.findall(r"(?:^|\bthen\b|\belse\b|;|=>|\bdo\b|\()\s*([a-zA-Z_]\w*'?)(?:\[[^\n]*?\]!?)?\s*:=", t, re.M)}; loc = set(re.findall(r"\blet\s+(?:mut\s+)?(\w+)", t)); mv -= loc
    for a in re.findall(r"^\s*\(([\w, ]+)\)\s*:=", t, re.M): mv |= {x.strip() for x in a.split(",")} - loc
    ST[min(len(mv), 9)] += 1
root = sys.argv[1]
for d, _, F in os.walk(root):
    for f in sorted(F):
        p = os.path.join(d, f)
        if not f.endswith(".lean") or any(x in p[len(root):] for x in sys.argv[2:]): continue
        L = clean(open(p).read()).split("\n")
        for i, l in enumerate(L):
            if re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |partial |noncomputable )*def\b", l):
                b = "\n".join([l] + block(L, i)); D["defs"] += 1
                if not re.search(r"\bdo\b", b): continue
                D["with `do`"] += 1; D["`Id.run do`"] += "Id.run do" in b; n = len(re.findall(r"\bfor\b[^\n]*\bin\b", b)); D["with `for`"] += n > 0; D["with `let mut`"] += "let mut" in b; D["`while`, `repeat`"] += bool(re.search(r"\bwhile\b|\brepeat\b", b)); D["other monad (← or IO, Except, StateM ..)"] += "Id.run" not in b
                BIG.append((n, len(re.findall(r"\blet mut\b", b)), len(b.split("\n")), re.search(r"def\s+(\S+)", l)[1]))
            if re.search(r"^\s*(?:.*[;(]\s*)?for\b", l) and " in " in l: loop(L, i, p)
            for n, r in (("`x := ..`", r"^\s*(?:.*(?:then|else|=>|;)\s+)?[a-zA-Z_]\w*'?\s*:=\s"), ("`x[i] := ..`", r"^\s*(?:.*(?:then|else|=>|;)\s+)?\w+\[.*\]!?\s*:="), ("`(x, y) := ..`", r"^\s*\([\w, ]+\)\s*:="), ("`x := x.push ..`", r"(\b\w+)\s*:=\s*\1\.push\b"), ("`x := x.set! ..`", r"(\b\w+)\s*:=\s*\1\.(?:set!|set|setIfInBounds|modify)\b"), ("`let mut`", r"\blet mut\b"), ("`unless`", r"\bunless\b"), ("`if` in a `do` without `else`", None)):
                if r and re.search(r, l) and not re.match(r"^\s*(let|have|def|field|structure)\b(?!.*(then|else)\s+\w+\s*:=)", l) or n == "`let mut`" and "let mut" in l or n == "`unless`" and re.search(r"\bunless\b", l): C[n] += 1
print(dict(D)); [print(f"  {v:6} {k}") for k, v in sorted(C.items(), key=lambda x: -x[1])]; print("variables of outside that a loop changes: loops", dict(sorted(ST.items()))); BIG.sort(reverse=True); print("most loops in one def (loops, let mut, lines, name)", BIG[:6]); print("most let mut", sorted(BIG, key=lambda x: -x[1])[:6])
print("loops per def with loops", collections.Counter(min(b[0], 9) for b in BIG if b[0]))
for k, v in EX.items(): print("  e.g.", k, "|", v[:3])
