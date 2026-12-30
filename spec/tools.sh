#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# tools.sh NANO: prints one Lean file: nano's prelude, the shared pieces and, each in its own namespace, the tools with their specifications and theorems, all as they are at nano's fixed commit.
set -euo pipefail
P=$1/Nano/Main/Prelude.lean C=$1/Testing/programs/cli
[ "$(git -C "$1" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$1" diff --quiet HEAD || { echo "nano is not at its fixed commit" >&2; exit 1; }
TOOLS="cat echo grep head sort strings tail wc"
uses() { local u; for u in $(sed -n 's/^-- uses: //p' "$1"); do uses "$C/proofs/$u.lean"; echo "$u"; done; }
cat "$P" "$C/proofs/Common.lean"
for t in $TOOLS; do sed -n 's/^-- lib: //p' "$C/tools/$t.lean"; done | tr ' ' '\n' | awk 'NF && !s[$0]++' | while read -r l; do cat "$C/lib/$l.lean"; done
for t in $TOOLS; do uses "$C/proofs/$t.lean"; done | awk '!s[$0]++' | while read -r u; do cat "$C/proofs/$u.lean"; done
for t in $TOOLS; do echo "namespace Tool.$t"; cat "$C/tools/$t.lean" "$C/proofs/$t.lean"; echo "end Tool.$t"; done
