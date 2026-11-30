#!/bin/bash
# THE ONE CHECK: con-leche --verified accepts the fixed prelude `pre` (tinyg.ndjson minus m/m_eq, plus Close.preludeX).
# Prints accepted count, sha256 of the input, con-leche commit. Fails (nonzero) on rejection. ~3 min interpreted.
set -e
cd "$(dirname "$0")/../../Main"
sha256sum ../Testing/denotes_real/tinyg.ndjson | sed 's/^/tinyg.ndjson sha256: /'
sha256sum ../bridge/Bridge/Close/PreludeX.lean ../bridge/Bridge/Close/Prelude.lean
echo "con-leche commit: $(git -C ../bridge/.lake/packages/con-leche rev-parse HEAD)"
lake env lean ../Testing/denotes_real/CheckPrelude.lean
