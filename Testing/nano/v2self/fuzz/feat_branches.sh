#!/usr/bin/env bash
# feat_branches.sh WT SEED N [BRANCH...] : run feat_fuzz.py against the tips of the round-1 feature branches
# (Testing/notes/FUZZ_FEATURES.md).  UNPROVEN test glue.  For each origin/BRANCH that exists and whose tip was not yet
# fuzzed (WT/state/BRANCH holds the last sha): check it out in the worktree WT/BRANCH, build the compiler FROM ITS SOURCE
# (boot/fixpoint.sh's steps: self_S -> B1, Lean-compiled -> B2 = B1(S); native ARM: B2 -> GA_rv -> GA_arm; x86-64 with
# native_x86/test_jx86.sh when the committed B2.bin equals the rebuilt one), then run this checkout's feat_fuzz.py on it
# with the branch's Prelude.  WT/base = the base compiler (the first run builds it from BASE_REV, default 52b8f82f):
# findings base shows too are counted as pre-existing.  One TSV row per run is appended to WT/results.tsv:
# time branch sha programs nano-accepts mismatches strictness pre-existing targets note (the hand probes of feat_hand.py
# included).  Never writes to the branches.  Exit 1 if a build fails, the fuzzer crashes or there is a finding.
set -uo pipefail
R=$(cd "$(dirname "$0")/../../../.." && pwd); WT=$1; SEED=$2; N=$3; shift 3
BR=${*:-compare fepipe feletnl fematch fefuel fetrivia feascribe varshift uint32 nntriage}
export PATH=$HOME/.elan/bin:$PATH
V=Testing/nano/v2self; mkdir -p "$WT/state"; WT=$(cd "$WT" && pwd)
build() {  # build DIR (a checkout) OUT : OUT/{B2.bin,GA_arm.bin,shim_rv,shim_arm[,N_x86.bin,shim_x86]}
  ( set -euo pipefail; cd "$1"; mkdir -p "$2"
    python3 $V/build_self_S.py
    python3 - "$V" <<'PY'
import re, sys
V = sys.argv[1]; t = open(f"{V}/self_S.lean").read()
a = t.split("\n", 4)[4].replace("end C\n", "")
b = re.sub(r"/-.*?-/", "", a, flags=re.S)
c = "\n".join(l for l in b.split("\n") if not l.startswith("--"))
open(f"{V}/self_S_input.txt", "w").write(re.sub(r"\n\n+", "\n\n", c))
PY
    python3 $V/boot/build_B1.py
    lean $V/boot/B1.lean -c "$2/B1.c" > /dev/null; leanc -O2 "$2/B1.c" -o "$2/B1"
    "$2/B1" < $V/self_S_input.txt > "$2/B2.bin"; test -s "$2/B2.bin"
    riscv64-linux-gnu-gcc -O2 -static $V/run/shim/shim_rv.c -o "$2/shim_rv"
    aarch64-linux-gnu-gcc -O2 -static $V/run/shim/shim_arm.c -o "$2/shim_arm"
    qemu-riscv64 "$2/shim_rv" "$2/B2.bin" < $V/self_S_input.txt 2>/dev/null | cmp - "$2/B2.bin"     # B3 = B2
    python3 $V/native_arm/build_self_A.py
    qemu-riscv64 "$2/shim_rv" "$2/B2.bin" < $V/native_arm/self_A_input.txt > "$2/GA_rv.bin" 2>/dev/null; test -s "$2/GA_rv.bin"
    qemu-riscv64 "$2/shim_rv" "$2/GA_rv.bin" < $V/native_arm/self_A_input.txt > "$2/GA_arm.bin" 2>/dev/null; test -s "$2/GA_arm.bin"
    if cmp -s "$2/B2.bin" $V/B2.bin && [ -x $V/native_x86/test_jx86.sh ] && [ "$(uname -m)" = x86_64 ]; then
      if $V/native_x86/test_jx86.sh "$2/x86" > "$2/x86.log" 2>&1 && [ -s "$2/x86/N_x86.bin" ]; then cp "$2/x86/N_x86.bin" "$2/x86/shim_x86" "$2/"; fi
    fi
  )
}
checkout() {  # checkout REV NAME : worktree WT/NAME at REV, clean
  if [ -d "$WT/$2" ]; then git -C "$WT/$2" checkout -q -f --detach "$1" && git -C "$WT/$2" clean -fdq
  else git -C "$R" worktree add -q -f --detach "$WT/$2" "$1"; fi
}
if [ ! -s "$WT/base/B2.bin" ]; then
  checkout "${BASE_REV:-52b8f82f}" base_src && build "$WT/base_src" "$WT/base" > "$WT/base.build.log" 2>&1 || { echo "base build failed: $WT/base.build.log"; exit 1; }
fi
FAILED=0
for b in $BR; do
  sha=$(git -C "$R" rev-parse -q --verify "origin/keep_round1_$b") || { echo "SKIP  $b: no such branch"; continue; }
  [ "$(cat "$WT/state/$b" 2>/dev/null)" != "$sha" ] || { echo "SAME  $b ${sha:0:8}"; continue; }
  O="$WT/out_$b"; rm -rf "$O"; mkdir -p "$O"; now=$(date -u +%H:%M)
  if ! { checkout "$sha" "$b" && build "$WT/$b" "$O"; } > "$O/build.log" 2>&1; then FAILED=1
    echo "BUILD-FAIL $b ${sha:0:8}: $(tail -1 "$O/build.log")"
    printf '%s\t%s\t%s\t0\t0\t-\t-\t-\t-\tbuild failed: %s\n' "$now" "$b" "${sha:0:8}" "$(tail -1 "$O/build.log" | cut -c1-80)" >> "$WT/results.tsv"; echo "$sha" > "$WT/state/$b"; continue
  fi
  note=""; cmp -s "$O/B2.bin" "$WT/$b/$V/B2.bin" || note="committed B2.bin stale (fuzzed the one rebuilt from source)"
  ( cd "$R" && PRELUDE="$WT/$b/Nano/Main/Prelude.lean" BASE="$WT/base" python3 $V/fuzz/feat_fuzz.py "$O" "$SEED" "$N" ${FEATS:-all} ) > "$O/fuzz.log" 2>&1; rc=$?
  grep -E '^(feat|FINDING|RESOURCE)' "$O/fuzz.log" | sed "s/^/  [$b] /"
  [ -s "$O/feat_$SEED.json" ] || { FAILED=1; echo "FUZZ-CRASH $b: $(tail -1 "$O/fuzz.log")"; printf '%s\t%s\t%s\t0\t0\t-\t-\t-\t-\tfuzzer crashed\n' "$now" "$b" "${sha:0:8}" >> "$WT/results.tsv"; continue; }
  # the hand probes (feat_hand/*.txt, without the known base gaps): their findings count as strictness violations / mismatches
  ( cd "$R" && PRELUDE="$WT/$b/Nano/Main/Prelude.lean" python3 $V/fuzz/feat_hand.py "$O" $(ls $V/fuzz/feat_hand/*.txt | grep -v base_gaps) ) > "$O/hand.log" 2>&1 || rc=1
  grep '^!!!' "$O/hand.log" | sed "s/^/  [$b] HAND /" | cut -c1-200
  python3 - "$O/feat_$SEED.json" "$now" "$b" "${sha:0:8}" "$note" "$O/hand.log" >> "$WT/results.tsv" <<'PY'
import json, sys
j = json.load(open(sys.argv[1])); t = j["total"]; h = open(sys.argv[6]).read().split("\n")
hn = sum(l.startswith(("ok ", "!!!")) for l in h); ha = sum("nano=ACC" in l for l in h)
hs = sum(l.startswith("!!! ('STRICT'") for l in h); hv = sum(l.startswith("!!!") for l in h) - hs
note = "; ".join(x for x in [sys.argv[5], f"hand probes: {hs + hv} of {hn}" if hs + hv else ""] if x)
print("\t".join(map(str, [sys.argv[2], sys.argv[3], sys.argv[4], t["gen"] + t["mut"] + hn, t["nano_acc"] + t["mut_acc"] + ha, t["mismatch"] + hv, t["strict"] + hs,
                          t["base_mismatch"] + t["base_strict"], "+".join(j["targets"]), note])))
PY
  tail -1 "$WT/results.tsv"; echo "$sha" > "$WT/state/$b"
  [ $rc = 0 ] || { FAILED=1; echo "FINDINGS $b: $O/findings/ ($O/fuzz.log)"; }
done
exit $FAILED
