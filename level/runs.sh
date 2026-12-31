#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# runs.sh OUT LEANDIR NANO RING3: Runs.lean: `Own` for the instructions that Kraken knows; Around.lean, Flat.lean: ring 0 on Kraken's flat memory and in our machine. After level/check.sh OUT, check.sh of the main directory (LEANDIR) and code/ring3.sh (which made RING3 = its OUT/ring3, and Kraken).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) K=$(cd "$3/../deps/kraken" && pwd) R=$(cd "$4" && pwd); bash "$H/../code/at.sh" "$K" 120924f904a2c541a446c2cd898a24b44c0181a7
cd "$O"; cp "$H"/{Runs,Around,Flat}.lean .; export MORE=$R:$K/.lake/build/lib/lean:$L; for f in Runs Around Flat; do bash "$H/../one.sh" $f; done; LEAN_PATH=.:$MORE lean --run "$H/../there.lean" Runs Around Flat; LEAN_PATH=.:$MORE "$H/../pins/pins.sh" runs
