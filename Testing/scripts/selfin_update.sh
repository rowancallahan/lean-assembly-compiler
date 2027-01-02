#!/usr/bin/env bash
# selfin_update.sh OLD_INPUT : bring Nano/Tests/SelfInPath.lean and SelfInQuiet.lean up to date after C's defs moved.
#   OLD_INPUT: the self_S_input.txt the two files were written for (a path, or COMMIT:PATH).
# Run after regenerating self_S_input.txt and Nano/SelfHost/Cert (the `self-s` and `cert` groups of generated.py).
#  1. SelfInPath / SelfInQuiet: def indices re-numbered by NAME (reindex_selfin.py; a removed def stops it)
#  2. SelfInQuiet's `S` (push-free defs) recomputed (cert/gen_selfin_S.lean) and its count in the header
# Then build: lake build Nano.Tests.SelfInQuiet Nano.Tests.SelfInPath (a def on the empty-input path whose BODY changed
# still needs its lemma edited by hand).
set -euo pipefail
cd "$(dirname "$0")/../.."
V=Testing/nano/v2self
[ $# = 1 ] || { echo "usage: $0 OLD_INPUT"; exit 2; }
python3 Testing/scripts/reindex_selfin.py "$1" $V/self_S_input.txt Nano/Tests/SelfInPath.lean Nano/Tests/SelfInQuiet.lean
lake build Nano.Tests.SelfInCapFree Nano.SelfHost.Cert.PC > /dev/null
out=$(lake env lean $V/cert/gen_selfin_S.lean)
n=${out%% *}; s=${out#* }
case "$s" in \[*\]) ;; *) echo "gen_selfin_S: unexpected output: $out"; exit 1;; esac
python3 - "$n" "$s" <<'EOF'
import re, sys
p = "Nano/Tests/SelfInQuiet.lean"; t = open(p).read()
t, k1 = re.subn(r"^def S : List Nat := \[.*\]$", lambda _: "def S : List Nat := " + sys.argv[2], t, flags=re.M)
t, k2 = re.subn(r"`quiet`: the \d+ push-free defs", f"`quiet`: the {sys.argv[1]} push-free defs", t)
assert k1 == 1 and k2 == 1, (k1, k2)
open(p, "w").write(t)
EOF
echo "selfin_update: S = $n push-free defs"
