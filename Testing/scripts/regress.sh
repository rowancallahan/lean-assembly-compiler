#!/usr/bin/env bash
# regress.sh WORKDIR B1 NA [slow] : the regression scripts that no other step runs (Testing/notes/TEST_AUDIT.md).  UNPROVEN test glue.
#   B1: the Lean-compiled compiler of boot/fixpoint.sh; NA: the directory of native_arm/test_native.sh.
#   default: the cheap ones (main_checks.sh step regress).  slow: the long ones and the fuzzers (step regress_slow, FEAT=1).
# One line per test, JOBS (4) at a time; exit 1 if one fails.  A test fails if its exit code is not 0 or its log lacks the line in column 2.
# x86_input: its two scripts write the same generated files, so they run one after the other; without an x86-64 host the second one is skipped (exit 77).
# To add a test: one line in a table below.  Testing/scripts/test_registry.py fails for a script that is in no step.
set -euo pipefail
cd "$(dirname "$0")/../.."; mkdir -p "$1"
export W=$(cd "$1" && pwd) B1=$2 NA=$3 V=Testing/nano/v2self SEED=${SEED:-20261203}; mode=${4:-cheap}
export NA PATH=$HOME/.elan/bin:$PATH
[ -x "$B1" ] && [ -s "$NA/GA_arm.bin" ] || { echo "needs the selfhost step's B1 and native ARM build"; exit 1; }
mkdir -p "$W/bin"; cp $V/B2.bin $V/native_arm/GA_arm.bin "$NA/shim_rv" "$NA/shim_arm" "$W/bin/"
# NAME | a line its log must have (grep -E) | command
cheap() { cat <<'T'
runcode | ^runcode: 19 planted crashes, all seen | python3 $V/run/runcode.py --selftest
align | . | REFPKG=${REFPKG:-$PWD} Testing/nano/align/run.sh
cg_map | . | (cd "${REFPKG:-$PWD}" && lake env lean "$OLDPWD/$V/cg_map.lean") && echo "cg_map.lean: its loop is C.g39 (theorem)"
examples | . | (cd "${REFPKG:-$PWD}" && "$OLDPWD/$V/examples/run_examples.sh")
x86_input | ^PASS padded | $V/fuzz/scalar_free_regress.sh $W/scalar_free && $V/parcap/self_x_pad.sh $W/self_x_pad
def_cap | OK$ | python3 $V/parcap/def_cap.py $W/def_cap
leandiff | , 0 bad$ | python3 $V/leandiff/nano.py $W/bin $W/leandiff
nn_extra | 0 GAP | python3 Testing/notes/nn_triage/extra_probe.py $W/bin $W/nn_extra
validate | ^ALL OK | python3 $V/run/validate.py
syntax_regress | , 0 failures | python3 $V/fuzz/syntax_regress.py
test_arm | . | $V/arm/test_arm.sh
arm_cross | . | $V/arm/cross_check.sh
listparam | probes OK | python3 Testing/nano/listparam/run.py
fuzz_native | ^big | for f in gen arith calls big; do FAM=$f python3 $V/native_arm/fuzz_native.py $SEED 24 $W/fuzz_native_$f; done
check_cmp | ^PASS | python3 Testing/arm-qemu/cmp/check_cmp.py $W/check_cmp
owndiff | failures: \[\]$ | python3 $V/fuzz/owndiff.py $B1 $W/owndiff 200 1
examples_syntax | . | $V/examples_syntax/run_syntax.sh
refused | 9 checks, all as expected$ | $V/run/refused.sh $W/refused
inputsize | ^inputsize: 30 runs .* 3 runners .* 9 texts | python3 $V/run/inputsize.py $W/inputsize
alias | all PASS | $V/fuzz/alias_regress.sh $W/alias
cap_regress | . | mkdir -p $W/cap; python3 $V/parcap/cap_regress.py $B1 $V/B2.bin $W/cap
speed | , 0 over the limit$ | cc -O2 $V/run/nanorun.c -o $W/nanorun_speed && python3 Testing/bench/nano-compile/speed.py $W/nanorun_speed
named_ops | ^named_ops: | cc -O2 $V/run/nanorun.c -o $W/nanorun_named && python3 $V/fuzz/named_ops.py $W/nanorun_named $V/B2.bin $W/named_ops
nat4_edges | ^edges: .* results right; | cc -O2 $V/run/nanorun.c -o $W/nanorun_nat4 && python3 Testing/nano/nat4/edges.py $W/nanorun_nat4 $V/B2.bin
neg_widths | . | python3 $V/boot/neg_widths.py $B1
rd_facts | . | lean Testing/denotes_real/RdFacts.lean && lean Testing/denotes_real/LenNFacts.lean
lists_thm | . | (cd "${REFPKG:-$PWD}" && lake env lean "$OLDPWD/Testing/nano/lists/building/BldThm.lean")
T
}
slow() { cat <<'T'
strictgaps | ^strictgaps: | $V/strictgaps/run.sh $W/strictgaps
feat_hand | , 0 findings | python3 $V/fuzz/feat_hand.py $W/bin $(ls $V/fuzz/feat_hand/*.txt | grep -v base_gaps)
check_armenc | ^OK | $V/arm/check_armenc.sh
syntax_lean | , 0 failures | python3 $V/fuzz/syntax_regress.py --lean
shim_stress | ^done: 0 DIFF | sh $V/run/fuzz/build.sh $V $W/stress && python3 $V/run/fuzz/stress.py $V $W/stress
shim_fuzz | ^done programs | sh $V/run/fuzz/build.sh $V $W/shimf && python3 $V/run/fuzz/fuzz.py $V $W/shimf 30 $SEED && [ ! -d $W/shimf/found ]
fuzz_arm | "mismatches": 0, "nanorun": 0, "hangs": 0, "crashes": 0, "translate": 0 | python3 $V/arm/fuzz/fuzz_arm.py $W/fuzz_arm 0/1 20
rvfuzz | "fails": 0 | python3 $V/arm/fuzz/rvfuzz.py $W/rvfuzz 20 $SEED
rvsem | "fails": 0 | python3 $V/arm/fuzz/rvsem.py $W/rvsem 20 $SEED
armfuzz | mismatches=0 | python3 $V/fuzz/armfuzz.py $SEED 40 $W/armfuzz
T
}
one() {
  local n p c t0=$(date +%s) rc=0; IFS='|' read -r n p c <<< "$(printf '%s' "$1" | sed 's/ | /|/g')"
  bash -euo pipefail -c "$c" > "$W/$n.log" 2>&1 || rc=$?
  if [ $rc = 77 ]; then echo "skip  $n: $(tail -n 1 "$W/$n.log")"; elif [ $rc = 0 ] && grep -qE -e "$p" "$W/$n.log"; then echo "ok    $n [$(( $(date +%s) - t0 ))s]"; else echo "FAILED $n (exit $rc, log $W/$n.log): $(tail -n 1 "$W/$n.log" | cut -c1-200)"; fi
}
export -f one
$mode | tr '\n' '\0' | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | tee "$W/$mode.out"
n=$($mode | wc -l); [ "$(wc -l < "$W/$mode.out")" = "$n" ]
! grep -q "^FAILED" "$W/$mode.out" || exit 1
echo "regress ($mode): $n tests OK"
