#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# more.sh NANO TOOL: prints one Lean file: one of nano's tools for the shell, from its branch keep_round1_tools at a fixed commit, with its specification and its theorem and all pieces of its own, in the namespace More.TOOL. (In tools.sh the pieces are shared; here two tools use the same name for different things.)
# Only names are changed: `_root_.` means this namespace here. In the proof of `patch` one more lemma is named, because one `simp` ends elsewhere.
set -euo pipefail
C=$1/Testing/programs/cli t=$2
[ "$(git -C "$1" rev-parse HEAD)" = 14cec1c0557f4912eea88658299a3c36c83ae11a ] && git -C "$1" diff --quiet HEAD || { echo "nano's tools are not at their fixed commit" >&2; exit 1; }
uses() { local u; for u in $(sed -n 's/^-- uses: //p' "$1"); do uses "$C/proofs/$u.lean"; echo "$u"; done; }
echo "import Tools"; echo "namespace More.$t"
{ cat "$C/proofs/Common.lean"; for l in $(sed -n 's/^-- lib: //p' "$C/tools/$t.lean"); do cat "$C/lib/$l.lean"; done
  cat "$C/tools/$t.lean"; for u in $(uses "$C/proofs/$t.lean" | awk '!s[$0]++'); do cat "$C/proofs/$u.lean"; done; cat "$C/proofs/$t.lean"; } | sed "s/_root_\./More.$t./g; s/^      simp \[Nat.add_comm, Nat.add_left_comm\]$/      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]/"
echo "end More.$t"
