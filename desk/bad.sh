#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# bad.sh OUTDIR CHK NANO [x86]: can the claim fail? For each of two bases with one mistake (base.py) the same files as in base.sh, and at the end `¬ Claim prog`; with x86 also `¬ Claim86` for its bytes (base/bad)
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"
for b in first late; do BAD=$b "$H/base.sh" "$1/$b" "$2" "$3" ${4:-} > "$1/$b.out" 2>&1 || { grep -v "^ok" "$1/$b.out"; exit 1; }; grep -h "^'[A-Za-z]*.${b}_\(is_\)*wrong" "$1/$b"/Wrong*.out; done
# the claims are the same files as for the right base; what differs is shown: one line of the base, and the lemmas that speak of it
rm -rf "$1/right"; mkdir "$1/right"; python3 "$H/replay.py" "$1/right" ${4:-}
for b in first late; do for f in Claim BMachine BRound Witness Fine Starts $([ "${4:-}" != x86 ] || echo Assumed86 BBytes BSystem BImage); do cmp "$1/right/$f.lean" "$1/$b/$f.lean"; done
  echo "$b, the base:"; diff "$1/right/BBaseCode.lean" "$1/$b/BBaseCode.lean" | cut -c1-260 || true
  echo "$b, files that differ: $(for f in "$1/right"/*.lean; do cmp -s "$f" "$1/$b/$(basename "$f")" || basename "$f" .lean; done | tr '\n' ' ')"; done
