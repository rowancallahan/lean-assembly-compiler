#!/usr/bin/env python3
"""names.py EXPORT THEOREM... : is every one of these a theorem in the export?  leanexport ends with 0 also for a name that does not exist, and the lemmas of the others hide it."""
import json, sys
full, thms = {0: ""}, set()
with open(sys.argv[1], "rb") as f:
    for l in f:
        if l.startswith(b'{"in"'):
            d = json.loads(l); p = d.get("str") or d["num"]
            full[d["in"]] = (full[p["pre"]] + "." if p["pre"] else "") + str(p["str"] if "str" in p else p["i"])
        elif l.startswith(b'{"thm"'): thms.add(json.loads(l)["thm"]["name"])
have = {full[t] for t in thms}; lost = [n for n in sys.argv[2:] if n not in have]
assert len(sys.argv) > 2 and thms, "no names, or no theorem in the export"
if lost: sys.exit(f"BAD  not a theorem in the export: {' '.join(lost)}")
