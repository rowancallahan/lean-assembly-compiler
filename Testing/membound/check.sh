#!/usr/bin/env bash
# Testing/membound/check.sh: elaborate the memory bounds (not part of any lake build) and show their axioms.
# Needs the RISC-V model next to the repository (../deps), as for the headline theorem; the first build is long.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../.." && pwd); O=$(mktemp -d); cd "$G"
lake build Spec.Loader Spec.RiscvMachine Nano.Main.RvTop Nano.Tests.MainCert Nano.Tests.MainWitness Nano.Main.ParCapBnd \
  > "$O/build.log" || { cat "$O/build.log"; exit 1; }
S="$H/../startwitness"
for f in "$S/Common" "$S/Riscv" "$H/Push" "$H/Space" "$H/Mean" "$H/End" "$H/Proposal" "$H/Planted" "$H/Parser"; do
  n=$(basename "$f")
  lake env bash -c "LEAN_PATH='$O':\$LEAN_PATH lean -R '$(dirname "$f")' -o '$O/$n.olean' '$f.lean'" > "$O/$n.log" || { cat "$O/$n.log"; exit 1; }
  if grep -q "sorry" "$O/$n.log"; then cat "$O/$n.log"; echo "FAIL: sorry"; exit 1; fi
  # the Sail model has some 150 axioms of its own: count them
  python3 -c 'import re,sys
for n,a in re.findall(r"\x27(\S+)\x27 depends on axioms: \[(.*?)\]", open(sys.argv[1]).read(), re.S):
    a=[x.strip() for x in a.split(",")]
    print(n, len(a), "axioms:", a if len(a) < 8 else [x for x in a if x in ("sorryAx","propext","Classical.choice","Quot.sound","Lean.ofReduceBool","Lean.trustCompiler")])' "$O/$n.log"
done
echo "membound: all passed"
