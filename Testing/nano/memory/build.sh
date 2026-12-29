#!/usr/bin/env bash
# build.sh OUTDIR: the three test programs of Testing/notes/MEMORY_TIERS.md and OWN_SHARE.md, compiled; run from the repo root after `cd Main && lake build Nano.Main.SemDefs`.
#   OUTDIR/files FILE..     which rule set accepts each program (needs.py DIR writes some), and its value with writes in place
#   OUTDIR/fuzz SEED N      random programs: a rule set that accepts one whose value changes when writes happen in place is wrong; OFF is the control and must be wrong
#   OUTDIR/count SEED N     the same programs with a counter per block (tier 2)
# The parts are put together as text: rules.lean, gen.lean, then one of files, fuzz, count.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH; H=$PWD/Testing/nano/memory; mkdir -p "$1/obj"; O=$(cd "$1" && pwd); I=$PWD/Main/.lake/build/ir
cat "$H/rules.lean" "$H/files.lean" > "$O/files.lean"; cat "$H/rules.lean" "$H/gen.lean" "$H/fuzz.lean" > "$O/fuzz.lean"; cat "$H/rules.lean" "$H/gen.lean" "$H/count.lean" > "$O/count.lean"
python3 - "$O/files.lean" > "$O/mods" <<'P'
import os, re, sys
seen = set(); todo = [sys.argv[1]]
while todo:
    for m in re.findall(r'^import\s+(\S+)', open(todo.pop()).read(), re.M):
        p = m.replace('.', '/') + '.lean'
        if m not in seen and os.path.exists(p): seen.add(m); todo.append(p)
print(*sorted(seen), sep="\n")
P
export O I; xargs -P 4 -I{} bash -c 'm={}; leanc -O1 -c "$I/${m//.//}.c" -o "$O/obj/$m.o"' < "$O/mods"
cd Main; for t in files fuzz count; do echo $t; done | xargs -P 3 -I{} bash -c 'set -e; lake env lean --root="$O" "$O/{}.lean" -c "$O/{}.c" > "$O/{}.log" 2>&1 || { cat "$O/{}.log"; exit 1; }; leanc -O2 "$O/{}.c" "$O"/obj/*.o -o "$O/{}"'
echo "built: $O/files $O/fuzz $O/count"
