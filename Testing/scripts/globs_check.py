#!/usr/bin/env python3
"""globs_check.py [ROOT] : bridge/ and Arm/apc/ build modules of the root package that a library of their lakefile.toml claims: by `globs`, or below one of its `roots`
(without `roots`: its name; Arm/apc's library `Nano` claims all of Nano.*).  Every Nano.* and Spec.* module that a claimed one imports must be claimed too, else
`lake build` there says "unknown module prefix 'Nano'" (BytSpec and Byt in bridge/, 2026-12-29).  In the step `generated`."""
import pathlib, re, sys, tomllib
R = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else __file__ + "/../../..").resolve(); bad = []
path = lambda m: R / (m.replace(".", "/") + ".lean")
for f in ("bridge/lakefile.toml", "Arm/apc/lakefile.toml"):
    libs = tomllib.loads((R / f).read_text())["lean_lib"]; roots = {r for l in libs for r in l.get("roots", [l["name"]])}; L = set()
    for g in {g for l in libs for g in l.get("globs", l.get("roots", [])) if re.match(r"(Nano|Spec)\.", g)}:
        L |= {g[:-2] + "." + str(p.relative_to(path(g[:-2]).with_suffix("")).with_suffix("")).replace("/", ".") for p in path(g[:-2]).with_suffix("").rglob("*.lean")} if g.endswith(".+") else {g}
    ours = lambda m: m in L or any(m == r or m.startswith(r + ".") for r in roots); n = 0; todo = sorted(L)
    while todo:   # also what they import, step by step
        m = todo.pop()
        if not path(m).exists(): continue
        n += 1
        for i in re.findall(r"^(?:public )?import ((?:Nano|Spec)\.\S+)", path(m).read_text(), re.M):
            if not ours(i): bad.append(f"{f}: {i} is not listed, {m} imports it")
            elif i not in L: L.add(i); todo.append(i)
    assert n > 50, (f, n); print(f"globs_check: {f}: {n} modules")
print("\n".join(sorted(set(bad))) or "globs_check: OK"); sys.exit(1 if bad else 0)
