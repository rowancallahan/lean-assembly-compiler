#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# Builds everything and compares the traces. Needs lake (Lean 4.35.0-rc3) in PATH.
set -euo pipefail
cd "$(dirname "$0")"
lake build
diff Testing/ipc.expected <(.lake/build/bin/simtest ipc)
echo "simulator: ipc trace as expected"
if grep -rnE '\b(sorry|admit|native_decide|axiom|partial|unsafe)\b' --include='*.lean' SEL4 Sim SimMain.lean; then exit 1; fi
echo "all passed"
