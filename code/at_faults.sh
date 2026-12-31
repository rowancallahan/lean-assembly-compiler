#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# at_faults.sh WORK NANO: planted: a wrong commit, a changed file, and a folder without its own .git must stop at.sh and each script that asks for nano's or Kraken's commit. The right commits must go through at.sh.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd); K=$N/../deps/kraken; mkdir "$1"; W=$(cd "$1" && pwd); n=0
NC=cdec48c6ded4c0fd603a08db4990624773d4cbe3 KC=120924f904a2c541a446c2cd898a24b44c0181a7
stops() { local what=$1; shift; if "$@" > "$W/log" 2>&1; then echo "BAD  NOT NOTICED: $what"; exit 1; fi; grep -q "WRONG COMMIT" "$W/log" || { echo "BAD  stopped for another reason: $what"; cat "$W/log"; exit 1; }; echo "ok   noticed: $what"; n=$((n + 1)); }
bash "$H/at.sh" "$N" $NC; bash "$H/at.sh" "$K" $KC; echo "ok   nano and Kraken are at their commits"
# nano: a small repository with the folders that the scripts go into. Kraken: another one, beside a real checkout of nano
g() { git -c user.name=test -c user.email=test@example.invalid "$@"; }
fake() { mkdir -p "$1"; g -C "$1" init -q; echo a > "$1/a"; g -C "$1" add a; g -C "$1" commit -qm a; }
fake "$W/x"; stops "another commit" bash "$H/at.sh" "$W/x" $NC
c=$(git -C "$W/x" rev-parse HEAD); bash "$H/at.sh" "$W/x" "$c"; echo b > "$W/x/a"; stops "a changed file" bash "$H/at.sh" "$W/x" "$c"
fake "$W/bad/nano"; mkdir -p "$W/bad/nano/Testing/trialexport" "$W/bad/deps/kraken" "$W/out/code" "$W/lean"
stops "a folder without its own .git, in another repository" bash "$H/at.sh" "$W/bad/nano/Testing" $NC
git clone -q --shared "$N" "$W/good/nano"; git -C "$W/good/nano" checkout -q $NC; fake "$W/good/deps/kraken"
for s in base carry change ring3 run sand86 x86; do
  grep -q 'at.sh" "$[GN]" cdec48c6' "$H/$s.sh"; ! grep -q 'rev-parse HEAD' "$H/$s.sh"
  l="$W/lean"; if [ $s = x86 ]; then l=; fi      # x86.sh has no LEANDIR
  stops "$s.sh: nano at another commit" bash "$H/$s.sh" "$W/out" ${l:+"$l"} "$W/bad/nano"
  if [ $s != run ]; then stops "$s.sh: Kraken at another commit" bash "$H/$s.sh" "$W/out" ${l:+"$l"} "$W/good/nano"; fi      # run.sh does not use Kraken
done
echo "$n of $n noticed"
