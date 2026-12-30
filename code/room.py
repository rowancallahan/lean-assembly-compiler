#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""room.py NAME TEXT.lean FUNCTION: the file NAME_room.txt for a tool that has none of its own: if the output is not over nano's limit, no list on the way is (Keep.lean). The table is read off the heads of the functions; Lean checks it. UNPROVEN GLUE: a wrong table is refused."""
import re, sys
name, text, m = sys.argv[1:]; t = re.sub(r"--.*|/-.*?-/", "", open(text).read()); nones, longs = [("@", 1)], []
for s, fields in re.findall(r"^structure (\S+) where\n((?:  .*\n)+)", t, re.M): nones += [(f"@{s}@{f}", 1) for f in re.findall(r"(\w+) :", fields)]
for f, head in re.findall(r"^def (\S+)(.*?)(?::=|\n  \|)", t, re.M | re.S):
    groups = re.findall(r"\(([^():]+):([^()]*)\)", head); args = [ty.strip() for names, ty in groups for _ in names.split()]
    *more, result = [x.strip() for x in re.sub(r"\([^():]+:[^()]*\)", "", head).strip().removeprefix(":").split("→")]; args += more
    if "List UInt8" not in result and result != "Bytes": nones.append((f, len(args))); continue
    k = [i for i, a in enumerate(args) if a in ("List UInt8", "Bytes")]; assert k or f == "m", f
    longs.append((f, len(args), k[-1] if f != "m" and len(k) > 0 and (len(k) > 1 or "o" in head) else None))
show = lambda l: "[" + ", ".join(l) + "]"
print(f"""-- SPDX-License-Identifier: GPL-2.0-only
/-! ## If the output of `{name}` is not over nano's limit, no list of it is (Keep.lean). Made by room.py -/
open Keep in def nones : Keep.Bare := {show(f'("{f}", {n})' for f, n in nones)}
open Keep in def longs : Keep.Longer := {show(f'("{f}", {n}, {"none" if k is None else f"some {k}"})' for f, n, k in longs)}
open Keep in theorem {name}_fits (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (out : ({m} x).length ≤ 2 ^ 21) : ExprSpec.NoCap NanoUser.nano.src x := by rw [← NanoUser.m.same] at out; keep nones longs x hx out""")
