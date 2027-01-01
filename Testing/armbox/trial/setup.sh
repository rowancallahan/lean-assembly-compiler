#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# setup.sh DIR ROOT... : in DIR, a lake project with the declarations of the Sail ARM model (as it was at
# f1b60189, nothing in them changed) that the ROOTs reach. Needs `lean`/`lake` 4.35.0-rc3 in PATH.
# Then: cp -r Trial DIR/slice/ ; cd DIR/slice; LEAN_NUM_THREADS=1 lake build Armv9.SysregsAutogen
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$H/../../..; D=$1; shift
mkdir -p "$D"; D=$(cd "$D" && pwd); M=f1b601899219d3bcb9b331f6d4392110dc32c356
git -C "$R" cat-file -e $M || git -C "$R" fetch origin $M
git -C "$R" archive $M Arm/model | tar -x -C "$D"
git -C "$R" show $M:Arm/gen/partition.py > "$D/partition.py"
[ -d "$D/lean-sail" ] || git clone -q https://github.com/rems-project/lean-sail "$D/lean-sail"
git -C "$D/lean-sail" checkout -q e4745c82fe329f162700020dcd31da6b342473b9
(cd "$D" && PARTITION=$D/partition.py python3 -I "$H/slice.py" Arm/model slice "$@")
python3 -I - "$D/slice/lakefile.toml" <<'PY'
import sys
s = open(sys.argv[1]).read()
s = s.replace('moreLeanArgs = ["--tstack=400000"]', 'moreLeanArgs = ["--tstack=400000", "-M", "12000"]')
s = s[:s.index('[[require]]')] + '[[require]]\nname = "Sail"\npath = "../lean-sail"\n\n[[lean_lib]]\nname = "Trial"\nmoreLeanArgs = ["--tstack=400000", "-M", "12000"]\n'
open(sys.argv[1], "w").write(s)
PY
rm -f "$D/slice/lake-manifest.json"
echo "slice in $D/slice"
