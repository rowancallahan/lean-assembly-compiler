#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""slice.py SRC OUT ROOT... : a lake project holding only the declarations that the ROOTs reach, each as
verbatim text, in the same modules and order. A module with more than PART lines is cut into parts
along the order of its declarations. The model is only read."""
import os, re, sys, shutil
src = open(os.environ['PARTITION']).read()
ns = {}
ns = {'re': re, 'os': os, 'shutil': shutil}
exec(src[src.index('START = re.compile'):src.index('def modname')], ns)
parse, tokens = ns['parse'], ns['tokens']
SRC, OUT, ROOTS = sys.argv[1], sys.argv[2], sys.argv[3:]
PART = int(os.environ.get('PART', 4000))
assert ROOTS
files = ["Armv9.lean"] + sorted("Armv9/" + f for f in os.listdir(SRC + "/Armv9") if f.endswith(".lean"))
imp = {f[:-5].replace("/", "."): [l.split()[1] for l in open(f"{SRC}/{f}") if l.startswith("import ")] for f in files}
above = {"Armv9.V8Base"}
while True:
    more = {m for m in imp if m not in above and m != "Armv9" and any(i in above for i in imp[m])}
    if not more: break
    above |= more
mods = {m: parse(f"{SRC}/{m.replace('.', '/')}.lean") for m in above}
where = {}
for m, (imp_, other, decls, foot) in mods.items():
    for n, t in decls:
        assert n not in where, n
        where[n] = (m, t)
seen, todo = set(), list(ROOTS)
while todo:
    n = todo.pop()
    if n in seen: continue
    assert n in where, f"no declaration {n}"
    seen.add(n)
    todo += [x for x in tokens(where[n][1]) if x in where and x not in seen]
tot = sum(where[n][1].count("\n") + 1 for n in seen)
big = sorted(((where[n][1].count("\n") + 1, n) for n in seen), reverse=True)[:4]
print(f"{ROOTS}: {len(seen)} declarations, {tot} lines; largest {big}")
if OUT == "-": sys.exit()
assert not os.path.exists(OUT), OUT
shutil.copytree(SRC, OUT, ignore=shutil.ignore_patterns('.lake'))
for m, (imp_, other, decls, foot) in mods.items():
    keep = [t for n, t in decls if n in seen]
    p = OUT + "/" + m.replace(".", "/") + ".lean"
    parts, cur, k = [], [], 0
    for t in keep:
        cur.append(t); k += t.count("\n") + 1
        if k >= PART: parts.append(cur); cur, k = [], 0
    if cur: parts.append(cur)
    if len(parts) <= 1:
        open(p, "w").write("\n".join(imp_ + other + keep + foot) + "\n")
    else:
        os.makedirs(p[:-5], exist_ok=True)
        names = []
        for i, part in enumerate(parts):
            names.append(f"{m}.P{i:02d}")
            imps = imp_ + ([f"import {names[i-1]}"] if i else [])
            open(f"{p[:-5]}/P{i:02d}.lean", "w").write("\n".join(imps + other + part + foot) + "\n")
        open(p, "w").write(f"import {names[-1]}\n")
