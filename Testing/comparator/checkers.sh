#!/usr/bin/env bash
# checkers.sh CHECKOUT: the independent checkers on Main/Joint.lean of a version for Lean 4.37, after wording_check.sh has built CHECKOUT.  About 10 min, 6 GB of memory, 1 GB of disk.
# Each has to accept the proof and to refuse a damaged one (the last theorem with the proof of the one before).  AGUA: the checker of leanprover/con-agua, DOPPIO: the program of leanprover/doppio; left out if not set, and said so.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); cd "$1"; T=$(lean --print-prefix)/bin; W="nano_theorem nano_theorem_loaded out_unique out_exists model_exists ev_exists"
lake build con-leche/con-leche > .lake/leche.log 2>&1; lake env "$T/leanexport" Joint -- $(printf 'Joint.%s ' $W) > joint.ndjson; python3 "$H/names.py" joint.ndjson $(printf 'Joint.%s ' $W)
python3 - <<'P'
import re
at = last = None
with open("joint.ndjson", "rb") as f:
    for i, l in enumerate(f):
        if b'"thm":' in l[:200]: before = last; last = re.search(rb'"value":(\d+)', l)[1]; at = i
assert at is not None and before != last
with open("joint.ndjson", "rb") as f, open("bad.ndjson", "wb") as o:
    for i, l in enumerate(f): o.write(l.replace(b'"value":' + last, b'"value":' + before) if i == at else l)
P
for f in joint bad; do printf '{"export_file_path":"%s.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}' $f > $f.json; done
judge() { n=$1; shift; "$@" joint > ".lake/$n.log" 2>&1 || { tail -3 ".lake/$n.log"; echo "BAD  $n does not accept the proof"; return 1; }; if "$@" bad > ".lake/$n.bad.log" 2>&1; then echo "BAD  $n accepts a damaged proof"; return 1; fi; echo "ok   $n"; }
file() { p=("${@:1:$#-1}"); "${p[@]}" "${!#}.ndjson"; }; nanoda() { (ulimit -s 8000000; "$T/nanoda_bin" "$1.json"); }
judge nanoda nanoda; judge con-leche-pinned file .lake/packages/con-leche/.lake/build/bin/con-leche --verified; judge con-leche file "$T/con-leche" --verified; judge con-ron file "$T/con-ron" --verified
if [ -n "${DOPPIO:-}" ]; then judge doppio file "$DOPPIO"; else echo "NOT RUN  doppio"; fi; if [ -n "${AGUA:-}" ]; then judge con-agua file "$AGUA" --jobs=2; else echo "NOT RUN  con-agua"; fi
rm joint.ndjson bad.ndjson joint.json bad.json
