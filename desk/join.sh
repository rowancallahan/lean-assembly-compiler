#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# join.sh OUT BASE NANO: join/Joined.lean: the theorem about the image (BASE: made by base.sh with x86) and those about the three programs (OUT: by x86.sh) in one file
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) D=$(cd "$1/x86" && pwd) B=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport; . "$H/commits.sh"; nano_at "$G"; kraken_at "$3/../deps/kraken"
for f in ProgramStep ProgramPaint ProgramDesk BSem86; do cmp "$D/$f.lean" "$B/$f.lean"; done      # both sides speak of the same functions
for t in step paint desk; do [ "$D/End_$t.olean" -nt "$D/$t.d/P_$t.olean" ]; done; cmp "$H/base/Claim.lean" <(sed 's/^import BBegins$/import Begins/' "$B/Claim.lean")
cd "$D"; { cat "$H/join/Joined.lean"; for x in texts_meant assumed desk_on_x86 desk_goes exchanged; do echo "#print axioms Bytes.$x"; done; } > Joined.lean
LEAN_PATH=$B:$D:$D/step.d:$D/paint.d:$D/desk.d:$G/join/x86/.lake/build/lib/lean:$3/../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean lean -DmaxRecDepth=100000 Joined.lean > Joined.out 2>&1 || { cat Joined.out; exit 1; }
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" Joined.out)" = 5 ] && [ "$(wc -l < Joined.out)" = 5 ] || { cat Joined.out; exit 1; }
echo "ok   Joined: desk_on_x86"
