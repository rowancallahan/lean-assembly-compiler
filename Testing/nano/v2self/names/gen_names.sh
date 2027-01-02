#!/usr/bin/env bash
# gen_names.sh [check]: dump Lean's root names with the repo's pinned toolchain (dump_root.lean) into root_names.txt
# (+ lean.version) and regenerate Nano/Lexer/NameData.lean, NameTab.lean, NameTabP.lean (gen_names.py).
# `check`: write nothing; exit 1 unless the fresh dump and the generated files equal the committed ones.
set -euo pipefail
R=$(cd "$(dirname "$0")/../../../.." && pwd); cd "$R"
export PATH=$HOME/.elan/bin:$PATH
D=Testing/nano/v2self/names; T=$(mktemp -d)
lean --run $D/dump_root.lean > "$T/root_names.txt"
lean --version > "$T/lean.version"
if [ "${1:-}" = check ]; then
  cmp "$T/root_names.txt" $D/root_names.txt || exit 1
  cmp "$T/lean.version" $D/lean.version || exit 1
  mkdir -p "$T/w/Nano/Lexer"; (cd "$T/w" && python3 "$R/$D/gen_names.py" "$T/root_names.txt" > /dev/null)
  for f in NameData NameTab NameTabP; do cmp "$T/w/Nano/Lexer/$f.lean" Nano/Lexer/$f.lean || exit 1; done
  echo "names: root_names.txt and the generated files are current ($(cat $D/lean.version))"
else
  cp "$T/root_names.txt" "$T/lean.version" $D/
  python3 $D/gen_names.py $D/root_names.txt
fi
