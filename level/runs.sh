#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# runs.sh OUT NANO SAND86: Kraken's instructions in the machine of Level.lean. Known.lean: `Own` for ring 3. Around.lean, Flat.lean: ring 0, the flat memory and the page tables agree. Forms.lean, Way.lean, Slice.lean, Trip.lean: our own bytes (way.S), up and down. Marks86.lean: the loop that sets the marks. Ready.lean: all of it on nano's tables. Ring0.lean: with the instructions that Kraken does not know. Stop.lean: an NMI. Launch.lean: the whole start. Begin.lean: there is such a machine. Ride.lean: a whole way into ring 3 and back, any program in between. Joined.lean: so record 9 of `sys` changes only what belongs to the process. One.lean: the whole sandbox in one statement, all assumptions in one structure. There.lean, Busy.lean: a machine that has them all, and whose process does something. Assumed.lean: the check of real_assumed.sh is the assumption itself.
# After code/sand86.sh, which made SAND86 = its OUT/sand86: there our proofs stand on nano's compiled prelude, as nano's library for x86-64 needs it; X64, Rep and Any of code/ring3.sh are checked again here for the same reason. Needs `as`. Made in OUT/runs.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd) R=$(cd "$3" && pwd) O=$(mkdir -p "$1/runs" && cd "$1/runs" && pwd); K=$(cd "$N/../deps/kraken" && pwd) G=$N/Testing/trialexport D=$N/Testing/programs/drivers
bash "$H/../code/at.sh" "$N" cdec48c6ded4c0fd603a08db4990624773d4cbe3; bash "$H/../code/at.sh" "$K" 120924f904a2c541a446c2cd898a24b44c0181a7
cd "$O"; export MORE=$R:$G/join/x86/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean
{ printf 'import Kraken.X64.Semantics\nimport BoxTables\nnamespace Box.X64\n'; cat "$D"/kraken/{Memory,X64,Run,X64Runs}.lean; echo "end Box.X64"; } > X64.lean
mine="Level Down Known Around Flat Forms Way Slice Ring0 Trip Stop Tool Marks86 Ready Launch Begin Ride Joined Hits One Serves Stood Begins There Busy Assumed Mover Able Replies Player Stays Runs1 First Script Story Whole1"; cp "$H"/../code/{Rep,Any}.lean .; for f in $mine; do cp "$H/$f.lean" .; done
for f in X64 Rep Any $mine; do bash "$H/../one.sh" $f; done
export LEAN_PATH=.:$MORE; lean --run "$H/../there.lean" $mine; "$H/way.py" .; "$H/../pins/pins.sh" runs
