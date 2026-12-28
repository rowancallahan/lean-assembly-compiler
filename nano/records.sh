#!/bin/bash
# SPDX-License-Identifier: GPL-2.0-only
# records.sh: after test.sh: a development version of nano, with structures, compiles Bytes/LookupRecords.lean; its code, run by
# nano's interpreter nanorun, answers like the code of Bytes/Lookup.lean on the cases. Not part of test.sh: that version of nano is in development.
set -euo pipefail
cd "$(dirname "$0")/.."
NANO2=${NANO2:-$HOME/.cache/nano-753a180}
mkdir -p "$(dirname "$NANO2")"
nano/clone.sh "$NANO2" 753a180c06e4b4664c6a3c4b0612583a8194ee42
sed '1,/^-- nano$/d' Bytes/LookupRecords.lean > build/records.lean
rm -rf build/records.rv build/rec; mkdir build/rec
build/nanorun "$NANO2/Testing/nano/v2self/B2.bin" build/records.lean build/records.rv 1024
[ -s build/records.rv ]
split -n 400 -a 3 -d build/cases.bin build/rec/in
[ $(($(stat -c %s build/cases.bin) % 400)) = 0 ]
ls build/rec/in* | xargs -P 4 -I{} sh -c 'build/nanorun build/lookup.rv {} {}.a 64 && build/nanorun build/records.rv {} {}.b 64 && cmp {}.a {}.b' > build/records.log 2>&1
[ "$(ls build/rec/*.b | wc -l)" = 400 ]
echo "records: 400 lookups like Bytes/Lookup.lean, $(stat -c %s build/records.rv) bytes of code"
