#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# clone.sh DIR [COMMIT]: nano, the compiler, at a pinned commit, into DIR outside this port. It is a tool here; its licence is Apache-2.0.
set -euo pipefail
PIN=${2:-d804fa4dd729440b5ea1029c18dc2eecfb322457}
D=$1
if [ ! -d "$D/.git" ]; then
  git init -q "$D"
  git -C "$D" remote add origin https://github.com/rowancallahan/lean-assembly-compiler
fi
[ "$(git -C "$D" rev-parse -q --verify HEAD || true)" = $PIN ] || {
  git -C "$D" sparse-checkout set Testing/nano/v2self Nano/Main
  git -C "$D" fetch -q --depth 1 --filter=blob:none origin $PIN
  git -C "$D" checkout -q $PIN
}
[ -z "$(git -C "$D" status --porcelain)" ]
