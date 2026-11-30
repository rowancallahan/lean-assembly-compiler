#!/bin/bash
# con-leche (--verified) on every generated export in bridge/_tmp/gen (written by GenE2E.lean)
set -e
cd "$(dirname "$0")/../../bridge"
B=.lake/packages/con-leche/.lake/build/bin/con-leche
for f in _tmp/gen/*.ndjson; do echo "$f: $(timeout 1200 $B "$f" 2>&1 | grep -v 'slowest\|pool' | tail -1)"; done
