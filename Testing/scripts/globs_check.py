#!/usr/bin/env python3
"""globs_check.py [ROOT] : bridge/ and Arm/apc/ build modules of the root package that a library of their lakefile.toml claims.  Lake builds an imported module only
if it is BUILDABLE (Lake/Config/LeanLibConfig.lean, `isBuildableModule`): a glob matches it, or it is below a root that a glob matches.  A root alone is not enough
(a library without `roots` has its name as root).  Every Nano.* and Spec.* module that a claimed one imports must be buildable, else `lake build` there says
"unknown module prefix" (BytSpec and Byt in bridge/, 2026-12-29) or "object file ... does not exist" (Arm/apc).  In the step `generated`.
bridge/ is checked from every module it claims.  Arm/apc/ is checked from what `lake build Blocks` reaches: the imports of Blocks/*.lean (its `Nano.Main.+` also claims
RISC-V files that need Sail and are never built there)."""
import pathlib, re, sys, tomllib
R = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else __file__ + "/../../..").resolve(); bad = []
path = lambda m: R / (m.replace(".", "/") + ".lean")
for f in ("bridge/lakefile.toml", "Arm/apc/lakefile.toml"):
    libs = tomllib.loads((R / f).read_text())["lean_lib"]; L = set()
    roots = {l["name"]: l.get("roots", [l["name"]]) for l in libs}; globs = {l["name"]: l.get("globs", roots[l["name"]]) for l in libs}
    imports = lambda p: re.findall(r"^(?:public )?import ((?:Nano|Spec)\.\S+)", p.read_text(), re.M)
    if f.startswith("bridge/"):
        for g in {g for gs in globs.values() for g in gs if re.match(r"(Nano|Spec)\.", g)}:
            L |= {g[:-2] + "." + str(p.relative_to(path(g[:-2]).with_suffix("")).with_suffix("")).replace("/", ".") for p in path(g[:-2]).with_suffix("").rglob("*.lean")} if g.endswith(".+") else {g}
        start = []
    else:
        start = [(p.relative_to(R).as_posix(), i) for p in (R / f).parent.joinpath("Blocks").rglob("*.lean") for i in imports(p)]
    match = lambda g, m: m.startswith(g[:-1]) or (g.endswith(".+") and m == g[:-2]) if g.endswith((".+", ".*")) else m == g
    ours = lambda m: any(any(match(g, m) for g in gs) or any((m == r or m.startswith(r + ".")) and any(match(g, r) for g in gs) for r in roots[l])
        for l, gs in globs.items()); n = 0
    bad += [f"{f}: {i} is not buildable, {m} imports it" for m, i in start if not ours(i)]; L |= {i for _, i in start if ours(i)}; todo = sorted(L)
    while todo:   # also what they import, step by step
        m = todo.pop()
        if not path(m).exists(): continue
        n += 1
        for i in imports(path(m)):
            if not ours(i): bad.append(f"{f}: {i} is not buildable, {m} imports it")
            elif i not in L: L.add(i); todo.append(i)
    assert n > 50, (f, n); print(f"globs_check: {f}: {n} modules")
print("\n".join(sorted(set(bad))) or "globs_check: OK"); sys.exit(1 if bad else 0)
