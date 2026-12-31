#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT: Level.lean, Claims.lean, Example.lean: no `sorry`, no axiom but Lean's three, nothing missing, and the main statements say what is written in pins/level.says. Needs only Lean; one minute.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd); cp "$H"/{Level,Claims,Example}.lean "$O"; cd "$O"
for f in Level Claims Example; do bash "$H/../one.sh" $f; done
LEAN_PATH=. lean --run "$H/../there.lean" Level Claims Example
LEAN_PATH=. "$H/../pins/pins.sh" level
