#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run_decoder.sh OUT GREEN: which instructions of the part of files/process/run.S that carries out the rounds (from `change` to `over`, and `get`, `out`, `nano`) does nano's decoder for Kraken know? After files/process/build.sh. gcc, ld and objdump say where each one begins. Kraken as for code/x86.sh.
set -euo pipefail
H=$(cd "$(dirname "$0")/.." && pwd) P=$(cd "$1/p" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport; J=$G/join/x86; T=$(mktemp -d); trap 'rm -r "$T"' EXIT
for c in save add touch rm mv mkdir rmdir cp; do gcc -c -DIS_$c -I"$P" "$H/files/process/run.S" -o "$T/o"; ld -Ttext 0x80000000 -e 0x80000000 "$T/o" -o "$T/elf"; objdump -d -M intel -w "$T/elf" | python3 -c '
import re, sys
part = ""; n = 0
for l in sys.stdin:
    if m := re.match(r"[0-9a-f]+ <(\w+)>:", l): part = m[1]
    elif part in "change begin round record read write fresh both fill flush over get out nano".split() and (m := re.match(r" *([0-9a-f]+):\t([0-9a-f ]+?) *\t(.*)", l)): print(m[2].replace(" ", ""), re.sub(r" *#.*| <.*>", "", m[3]).strip()); n += 1
assert n > 150, n'; done | sort | uniq -c > "$T/list"
cat > "$T/Look.lean" <<'L'
import Spec.X86.Kraken
def nib (c : Char) : UInt8 := if c.isDigit then (c.toNat - 48).toUInt8 else (c.toNat - 87).toUInt8
def hex : List Char → List UInt8 | a :: b :: l => (nib a * 16 + nib b) :: hex l | _ => []
def main (a : List String) : IO Unit := do
  let mut yes := 0; let mut no := 0
  for l in (← IO.FS.lines a[0]!) do
    let w := (l.splitOn " ").filter (· != ""); let b := hex w[1]!.toList; let t := " ".intercalate (w.drop 2)
    match Proven.Top.x86Decode 0 (b ++ List.replicate 16 0) with
    | some d => assert! d.length == b.length; yes := yes + 1
    | none => no := no + 1; IO.println s!"unknown: {t}"
  IO.println s!"different instructions: {yes} known, {no} unknown"
L
export LEAN_PATH=$J/.lake/build/lib/lean:$G/../../../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean; lean --run "$T/Look.lean" "$T/list"
