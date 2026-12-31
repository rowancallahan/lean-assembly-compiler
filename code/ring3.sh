#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# ring3.sh OUT LEANDIR NANO: after check.sh (which made LEANDIR): nano's `box_safe` on Kraken's x86-64, and Rep.lean, Any.lean, Ring3.lean and Crossing.lean on it. Needs Kraken in NANO/../deps/kraken, at the commit below; lake builds it in place. Made in OUT/ring3.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) L=$(cd "$2" && pwd) N=$(cd "$3" && pwd) O=$(mkdir -p "$1/ring3" && cd "$1/ring3" && pwd); K=$(cd "$N/../deps/kraken" && pwd); D=$N/Testing/programs/drivers
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$N" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $N" >&2; exit 1; }
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && [ -z "$(git -C "$K" status --porcelain -uno)" ] || { echo "WRONG COMMIT, or changed files, in $K" >&2; exit 1; }
(cd "$K" && ELAN_TOOLCHAIN=$(cat "$N/lean-toolchain") lake build Kraken.X64.Semantics) > "$O/kraken.log" 2>&1 || { tail -20 "$O/kraken.log"; exit 1; }
cd "$O"; export MORE=$K/.lake/build/lib/lean:$L
{ printf 'import Kraken.X64.Semantics\nimport BoxTables\nnamespace Box.X64\n'; cat "$D"/kraken/{Memory,X64,Run,X64Runs}.lean; echo "end Box.X64"; } > X64.lean
cp "$H"/{Rep,Any,Ring3,Crossing,Always}.lean .; for f in X64 Rep Any Ring3 Crossing Always; do bash "$H/../one.sh" $f; done; LEAN_PATH=.:$MORE lean --run "$H/../there.lean" Rep Any Ring3 Crossing Always
