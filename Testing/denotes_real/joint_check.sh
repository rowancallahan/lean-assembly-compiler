#!/bin/bash
# Second checker: export `Joint.joint_close` + dependency closure (toolchain's leanexport = lean4export) and run con-leche --verified.
# Needs: toolchain v4.35.0-rc3 on PATH, `lake build Joint` done in Main/, con-leche exe built (`lake build con-leche:exe` in Main/).
set -e
cd "$(dirname "$0")/../../Main"
LP=$(lake env printenv LEAN_PATH); O=${1:-/tmp/joint_check}; mkdir -p $O
lake env lean --run /dev/stdin <<<'import Joint
#print axioms Joint.joint_close' 2>&1 | tail -1 || true
time LEAN_PATH=$LP leanexport Joint -- Joint.joint_close > $O/joint.ndjson
wc -lc $O/joint.ndjson; sha256sum $O/joint.ndjson
time ../bridge/.lake/packages/con-leche/.lake/build/bin/con-leche --verified $O/joint.ndjson 2>&1 | grep -v "slowest\|pool"
