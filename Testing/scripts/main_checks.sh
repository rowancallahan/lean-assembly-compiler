#!/usr/bin/env bash
# main_checks.sh [WORKDIR] : the owner's MAIN CHECKS (2026-12-03), the gate for every merge to green.
# One PASS / FAIL / SKIP line per check; exit 1 on any FAIL and on any SKIP that ALLOW_SKIP="step .." does not name. SKIP = needs another machine (slot 6 / S5), or an env var
# below. Run from a clean checkout; it builds what it checks.
#   0 spec       Testing/scripts/spec_check.sh: every file under Spec/ matches Spec/FROZEN.sha256
#   1 headline   Main/: `lake build Joint JointLean`, `#print axioms` of the Joint.* finals = the 3 standard axioms,
#                `leanchecker --fresh` for JointAccept (imports Joint), JointLean, CleanStop; root (only with ROOT=1): review_axioms.sh, sorry_scan.sh;
#                Main/: `lake build Nano.Expr.NoCapIff`, `#print axioms ExprSpec.noCap_iff` = the 3 standard axioms
#                joint also checks Main/JointAccept.lean and, with Main/AcceptPin.lean, the exact statements of its theorems
#                JointCloseDM (nano_theorem_dm: the 3 standard axioms; leanchecker on JointAcceptDM, which imports it): S5 (Main/lakefile-arm.toml), run
#                here only with ARM=1
#                RISC-V (ROOT=1, needs ../deps/sail-riscv-lean-435): root `lake build JointCloseRV`, the headline
#                JointCloseRV.nano_theorem_rv (Joint.nano_theorem on riscv with compileC, H := C_correctLO): axioms =
#                the pinned list of C_correctLO in review_axioms.txt (the 3 standard + the Sail RV model's own 74;
#                the joint theorem adds none), leanchecker --fresh JointAcceptRV (imports it)
#                x86 (opt-in, X86=1, x86-64 Linux host with ../deps/kraken): Main/lakefile-x86.toml builds the Kraken-bound
#                x86 back end (X86K), objdump differential check of the proposed decoder, M1 native run, and
#                Testing/nano/v2self/native_x86/test_jx86.sh (J -> x86-64 translator: examples, fixpoints, B2, divu/remu),
#                the headline JointCloseX86.nano_theorem_x86 (3 standard axioms, leanchecker --fresh JointAcceptX86, which imports it)
#                bridge/: standalone `lake build BridgeReal` (catches globs missing from bridge/lakefile.toml, which the
#                Main/ build does not see), then `lake env lean ../Testing/denotes_real/CloseE2E.lean`: 17 fragments,
#                every conjunct true, no `emit failed`, PreOk true for the prelude and for closePre
#                prelude: Testing/denotes_real/check_prelude.sh (the ONE external prelude fact `Close.PreludeOk`: sha256 pins of
#                tinyg.ndjson and PreludeX.lean, con-leche --verified accepts, PreOk true, constant count);
#                prelude_reexport: the same with REEXPORT=1 (TinyG.lean re-exported with leanexport must reproduce the
#                pinned tinyg.ndjson: catches ANY edit of the pinned prelude sources, renames included); SKIP without
#                `leanexport` (lean4export v4.35.0-rc3) on PATH
#   2 selfhost   Testing/scripts/selfhost_gate.sh: B3 = B2 (qemu-system + shim), ARM fixpoints, cross matrix, subset, ast
#   3 fuzz       LIGHT, fixed seed SEED (default 20261203): nano vs Lean (fuzz_syntax.py + lean_check.py, NV valid /
#                NM mutants; prec_fuzz.py NP operator chains vs Lean's precedence; layout_probe.py: Lean's offside rules; widen_probe.py: the widenings vs Lean; letnl_probe.py: `let` without `;` vs Lean; match_probe.py: the `match` forms vs Lean; op_probe.py: the operator forms vs Lean; prop_probe.py: conditions with = ≠ ≤ ≥ ∧ ∨ ¬ vs Lean; fun_probe.py: defs written with `fun` or equations; lit_probe.py: literal-only operands vs Lean; kw_probe.py: keywords as names vs Lean), nano vs Sem on QEMU RV + ARM (qfuzz.py, NQ programs), variable shift amounts (Testing/nano/varshift: varshift_diff.py RISC-V = ARM = x86-64 = Sem = Lean = model, amount_probe.py amount forms vs Lean), J-level (fuzz_jarm.py NJ cases,
#                divrem_j.py ND inputs); fuzz_feat (opt-in, FEAT=1): feat_fuzz.py, NF programs + NF mutants per feature
#                (comparisons, pipes, newline lets, match forms, variable shifts, UInt32, ascription, fuel, trivia, prefix operators, literal-only operands) vs Lean; mathlib: Nano/Lib (math library) builds, its theorems use the 3 standard axioms,
#                bridge/ MathE2E.lean (emitXs accepts the library programs), Testing/nano/lib/math_diff.py
#                (RISC-V = ARM = Sem = Lean #eval = Lean's own defs, NL random cases per op)
#                type_place: fuzz/type_place.py, every value type in every place vs Lean (TPSTEP=1: all programs); type_place_struct: with structures (TPSTRUCT=1: all);
#                numrule: numrule/run.sh, which numbers are Nat and which UInt64: NR programs in each of 3 modes vs Lean, and
#                every mode must find a mistake planted in the rule; Testing/notes/NUM_RULE.md
#                stages: stage/stages.py: every must-reject program is refused by the stage it was written for (stages.txt)
#                regress: Testing/scripts/test_registry.py (every test script is in a step, or listed with a reason) and regress.sh: the
#                regression scripts no other step runs; regress_slow (opt-in, FEAT=1): the long ones; Testing/notes/TEST_AUDIT.md
#                kernels (opt-in, KERNELS=1): Testing/programs/kernels/run_kernels.py, 28 user-style programs (checksums,
#                hashes, PRNGs, codecs, sort/search/sieve/DP on a Buf): RISC-V = ARM = x86-64 (x86-64 host) = Lean #eval =
#                the committed outputs (= a Python model); Testing/notes/KERNELS.md
#                proofgen (opt-in, PROOFGEN=1, about 3 min after its build; PROOFGEN=full, about 1.5 h): Testing/trialexport/gate.sh, the proof tool and
#                the oracle for nano's front end; with ROOT=1 also the joining theorem on RISC-V (join/join.sh); Testing/notes/TRIAL_PROOFGEN.md
#   4 frontend   our elaborator vs Lean's on our own program: lean_side.sh + gen_leanc.py regenerate LeanC byte-identically,
#                Main/: `lake build Nano.Expr.CLean` (C_lean_all); nk_lean: DEPFREE's checker, not in this tree (SKIP)
#                terms: the term nano says each def means = the term Lean's elaborator makes, on the examples, kernels, probes
#                and fuzz programs, or equal by a proof the kernel checks (about 1 min; TERMS=full: C, E, 10 times the fuzz, 9 min, and check_E.sh, 14 min);
#                Testing/notes/TERM_CHECK.md
#   0 generated  Testing/scripts/generated.py --check: committed generated files and their generators' inputs match
#                Testing/scripts/generated.sha256 (no hand edits, nothing stale; hashes only, seconds)
#                startwitness: the start conditions can be met on the three models; membound: CompileServes for the three compilers; room: one room check per def; byhand: the compiler with routines written by hand; nofallback: no accepted program of any step is compiled without its frees
#   5 probes     OPTIONAL, off by default (SKIP): PROBES=1 runs Testing/scripts/probe_count.sh in fast mode (about 20 s on 4 cores;
#                PROBES=full: every probe, about 1 min): how many of the probe programs under Testing/nano/probeset/ nano
#                compiles (the measurement, never a failure), FAIL only if nano accepts a program Lean rejects or an
#                accepted program's output differs from Lean's `#eval` (Testing/notes/PROBES.md)
# Order / concurrency (Testing/notes/BUILD_SPEED.md): a leanchecker replay is one core for ~10 min, so the replays do not
# hold up the builds: step leanchecker (JointAccept beside JointLean, CleanStop) runs in the background from the joint step to the
# arm step (joined before it: a replay never runs beside a heavy build, ARM_HEAVY or ROOT_HEAVY; S5 OOM); the x86 replay runs beside the x86 native checks; step rv_leanchecker (the replay of JointAcceptRV, which covers JointCloseRV; formerly the
# last command of step rv) runs in the background from the end of the root step to the end of the leanc step. Same commands,
# same pass conditions; a background step's line is printed where it is joined.
# Slot-6 root targets (CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness, full root build) run here with ROOT=1
# (the root package builds against ../deps/sail-riscv-lean-435); otherwise SKIP (slot 6). Root builds (steps rv, root) run
# at LEAN_NUM_THREADS=ROOT_JOBS (default 4), except the ROOT_HEAVY modules (~12.7 GB each), which are built alone
# (root_heavy below; as ARM_HEAVY in the arm step).
# Needs: Lean 4.35.0-rc3 (elan), leanc, python3, riscv64/aarch64 gcc, qemu-{riscv64,aarch64}(-static), qemu-system-riscv64.
set -uo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd); cd "$R"
W=${1:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
SEED=${SEED:-20261203}; NP=${NP:-300}; NV=${NV:-120}; NM=${NM:-60}; NQ=${NQ:-150}; NJ=${NJ:-150}; ND=${ND:-200}
V=Testing/nano/v2self; N=$V/native_arm
export PATH=$HOME/.elan/bin:$PATH
# qemu user-mode under both the plain and the -static names (images ship one or the other)
mkdir -p "$W/qbin"
for a in riscv64 aarch64; do
  command -v qemu-$a >/dev/null || { [ -x /usr/bin/qemu-$a-static ] && ln -sf /usr/bin/qemu-$a-static "$W/qbin/qemu-$a"; }
  command -v qemu-$a-static >/dev/null || { [ -x /usr/bin/qemu-$a ] && ln -sf /usr/bin/qemu-$a "$W/qbin/qemu-$a-static"; }   # qfuzz.py wants -static
done
export PATH=$W/qbin:$PATH
# stray sources: untracked or ignored .lean files under the Lean source trees get picked up by lakefile globs and can break
# or mask a check (S5, 2026-12-05: leftover Arm/apc/Apc/Src/). FAIL before anything runs; ALLOW_STRAY=1 (a machine that may
# not delete files) downgrades it to a WARN listed at the start and again in the summary.
stray=$(git ls-files --others -x .lake -- Arm Nano bridge Main Spec Testing/x86/X86K Testing/x86/Spec | grep '\.lean$' || true)   # --others without --exclude-standard: ignored files too
if [ -n "$stray" ] && [ "${ALLOW_STRAY:-0}" != 1 ]; then
  echo "$stray" | head -20; echo "FAIL  stray .lean files above (untracked or ignored) under Arm/ Nano/ bridge/ Main/ Spec/ Testing/x86/{X86K,Spec}/; remove them (git clean) and re-run, or ALLOW_STRAY=1 to downgrade to a warning"; exit 1
fi
stray_warn() { [ -z "$stray" ] || { echo "WARN  stray .lean files (ALLOW_STRAY=1; the lakefile libs list modules explicitly):"; echo "$stray" | sed 's/^/        /'; }; }
stray_warn
fail=0
# GATE_STEPS="generated spec joint x86": just these steps, in the script's order (a gate split over machines); every other one is a SKIP line, and a name that is no step is a FAIL.
# selfhost builds what fuzz_lean, fuzz_j, own, fuzz_feat, regress.. use: name it too.
GATE_STEPS=${GATE_STEPS:-}; for s in $GATE_STEPS; do grep -qE "^(step|bg) $s s_" "$R/Testing/scripts/main_checks.sh" || { echo "FAIL  GATE_STEPS: no step $s"; exit 1; }; done
# ALLOW_SKIP="arm nk_lean": the steps that may SKIP on this machine; any other SKIP makes the exit non-zero (a missing dependency is no pass).
ALLOW_SKIP=${ALLOW_SKIP:-}; for s in $ALLOW_SKIP; do grep -qE "^(step|bg) $s s_" "$R/Testing/scripts/main_checks.sh" || { echo "FAIL  ALLOW_SKIP: no step $s"; exit 1; }; done
: > "$W/left_out"; : > "$W/skipped"
export NANO_ACCEPTED="$W/accepted"; mkdir -p "$NANO_ACCEPTED"
step() {  # step NAME FUNC: strict subshell (NOT `( … ) || rc=$?`: bash ignores set -e on the left of ||)
  [ -z "$GATE_STEPS" ] || [[ " $GATE_STEPS " == *" $1 "* ]] || { echo "SKIP  $1  not in GATE_STEPS"; echo "$1" >> "$W/left_out"; return; }
  local rc t0=$(date +%s); ( set -euo pipefail; "$2" ) > "$W/$1.log" 2>&1; rc=$?; local dt="[$(( $(date +%s) - t0 ))s]"
  if [ $rc = 0 ]; then echo "PASS  $1 $dt  $(tail -1 "$W/$1.log")"
  elif [ $rc = 77 ]; then echo "SKIP  $1  $(tail -1 "$W/$1.log")"; echo "$1" >> "$W/skipped"
  else echo "FAIL  $1 $dt  (exit $rc, log $W/$1.log): $(tail -1 "$W/$1.log")"; fail=1; fi
}
# bg NAME FUNC / join NAME: `step NAME FUNC` in the background, its line printed by `join NAME`. Only for leanchecker
# steps: a replay reads .olean files on ONE core for ~10 min, so it runs while the next steps use the other cores
# (Testing/notes/BUILD_SPEED.md). join: anything but a PASS / SKIP line is a FAIL.
declare -A BG
bg() { ( step "$1" "$2" ) > "$W/$1.line" 2>&1 & BG[$1]=$!; }
join() { wait "${BG[$1]}"; cat "$W/$1.line"; grep -q -E "^(PASS|SKIP)  $1 " "$W/$1.line" || fail=1; }
STD="[propext, Classical.choice, Quot.sound]"
FINALS="Joint.nano_close Joint.nano_close_loaded Joint.nano_correct Joint.nano_correct_loaded Joint.nano_theorem Joint.nano_theorem_loaded Joint.nano_correct_lean Joint.ev_exists Joint.nano_stop_capacity Joint.nano_stop_memory Joint.nano_outcome Joint.nano_outcome_full ExprSpec.emitXs_of_accept ExprSpec.emitXs_of_compile Joint.nano_theorem_compiled Joint.nano_theorem_compiled_loaded"
STOPS="nano_stop_memory nano_outcome nano_outcome_full"   # the companions for runs that stop (Main/CleanStop.lean), per target with _rv/_dm/_x86 (no capacity stop there: no list can be full, Nano/Main/NeverFull.lean)

# 1 headline
s_joint() {
  ( cd Main && lake build Joint JointLean CleanStop JointAccept JointTypes AcceptPin > "$W/joint.build" 2>&1 ) || { tail -20 "$W/joint.build"; exit 1; }
  { echo "import Joint"; echo "import JointLean"; echo "import CleanStop"; echo "import JointAccept"; for t in $FINALS; do echo "#print axioms $t"; done; } > "$W/Ax.lean"
  ( cd Main && lake env lean "$W/Ax.lean" ) | tr -d '\n' | grep -o "depends on axioms: \[[^]]*\]" | sort | uniq -c > "$W/ax.txt"
  cat "$W/ax.txt"
  [ "$(wc -l < "$W/ax.txt")" = 1 ] && grep -q "\[propext, Classical.choice, Quot.sound\]" "$W/ax.txt"
  grep -q " $(echo $FINALS | wc -w) depends" "$W/ax.txt"
  ( cd Main && ../Testing/scripts/headline_pin.sh lake JointLean,CleanStop,JointAccept $FINALS )   # the statements: a new hypothesis is no axiom
  # JointTypes: a proposal (TYPE_REC.md), not pinned; the same axioms
  printf 'import JointTypes\n#print axioms Joint.nano_theorem_types\n' > "$W/Ax2.lean"; ( cd Main && lake env lean "$W/Ax2.lean" ) | tr -d '\n' > "$W/ax2.txt"
  grep -qF "'Joint.nano_theorem_types' depends on axioms: [propext, Classical.choice, Quot.sound]" "$W/ax2.txt" || { cat "$W/ax2.txt"; exit 1; }
  SCAN_DIR=Main Testing/scripts/sorry_scan.sh Joint Stops Accept
  echo "Joint + JointLean + CleanStop + JointAccept + JointTypes build; $(echo $FINALS | wc -w) finals depend on $STD"
}
s_nocap() {  # noCap_iff (NoCap ↔ NoCap'): nothing imports it yet, so build it explicitly
  ( cd Main && lake build Nano.Expr.NoCapIff > "$W/nocap.build" 2>&1 ) || { tail -20 "$W/nocap.build"; exit 1; }
  printf 'import Nano.Expr.NoCapIff\n#print axioms ExprSpec.noCap_iff\n' > "$W/AxN.lean"
  ( cd Main && lake env lean "$W/AxN.lean" ) | tr -d '\n' | tee "$W/axn.txt"; echo
  grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/axn.txt"
  echo "ExprSpec.noCap_iff builds; axioms $STD"
}
# replay LAKE MODULE DEFMODULE:THEOREM.. : `leanchecker --fresh MODULE` replays every constant of MODULE and of all it imports
# (LeanChecker.lean, replayFromFresh), so the replay of a JointAccept* covers Joint and its JointClose*, which have no replay of
# their own (Testing/notes/BUILD_SPEED.md, section 5). The guard first: in the environment built from MODULE, each THEOREM must be
# an imported theorem that DEFMODULE declares; else FAIL. (The import of Lean.Elab.Command is for run_cmd; it has no DEFMODULE.)
# `|| return 1`, not set -e: callers chain replays with &&, where bash ignores set -e.
replay() {
  local L=$1 M=$2 l="" t; shift 2
  [ $# -gt 0 ] || { echo "replay $M: no theorem to look for"; return 1; }
  for t in "$@"; do l="$l${l:+, }(\`${t%%:*}, \`${t#*:})"; done
  cat > "$W/Covers_$M.lean" <<EOF
import Lean.Elab.Command
import $M
open Lean in
run_cmd do
  let env ← getEnv
  for ((m, t) : Name × Name) in [$l] do
    unless (env.constants.map₁[t]?) matches some (.thmInfo _) do
      throwError "replay of $M would not cover {t}: it is not among the imported theorems"
    let some i := env.getModuleIdxFor? t | throwError "{t}: no module"
    unless env.header.moduleNames[i]! == m do
      throwError "replay of $M: {t} comes from {env.header.moduleNames[i]!}, expected {m}"
    logInfo m!"replay of $M covers {t} ({m})"
EOF
  $L env lean "$W/Covers_$M.lean" || return 1
  $L env leanchecker --fresh "$M" || return 1
}
s_leanchecker() {  # two independent single-core replays, side by side
  ( cd Main && replay lake JointAccept Joint:Joint.nano_theorem ) & local ck=$!
  ( cd Main && lake env leanchecker --fresh JointLean && lake env leanchecker --fresh CleanStop )
  wait $ck
  echo "leanchecker --fresh JointAccept (covers Joint), JointLean, CleanStop: exit 0"
}
s_bridge() {
  ( cd bridge && lake build BridgeReal > "$W/bridge.build" 2>&1 ) || { tail -20 "$W/bridge.build"; exit 1; }
  SCAN_DIR=bridge SCAN_ROOT=Bridge Testing/scripts/sorry_scan.sh BridgeReal   # a sorry is only a warning; the finals' axioms show one only if a final uses it
  echo "bridge/: lake build BridgeReal: exit 0; no sorry in it"
}
s_close_e2e() {
  ( cd bridge && lake env lean ../Testing/denotes_real/CloseE2E.lean ) > "$W/close_e2e.out" 2>&1 || { tail -20 "$W/close_e2e.out"; exit 1; }
  O="$W/close_e2e.out"
  [ "$(grep -c '^\[[a-z0-9]*\] groups' "$O")" = 17 ] || { echo "expected 17 fragment lines"; exit 1; }
  ! grep -q "emit failed" "$O" || exit 1
  ! grep -q "false" "$O" || exit 1
  [ "$(grep -o 'ProgCkN true; ProgCkE true' "$O" | wc -l)" = 17 ]
  grep -q "^pre: .*PreOk true" "$O"
  grep -q "^closePre: .*PreOk true" "$O"
  echo "CloseE2E: 17/17 fragments all true; PreOk true (prelude, closePre)"
}
s_prelude() {  # after joint: check_prelude.sh runs `lake env lean` in Main/ (needs Main's Joint build and con-leche)
  [ -d bridge/.lake/packages/con-leche ] || { echo "check_prelude.sh: needs con-leche in bridge/.lake/packages (fetched by the joint step's build); not present"; exit 77; }
  REEXPORT= Testing/denotes_real/check_prelude.sh > "$W/prelude.out" 2>&1 || { tail -20 "$W/prelude.out"; exit 1; }
  ! grep -q "FAIL" "$W/prelude.out" || exit 1
  [ "$(grep -c '^sha256 ok: ' "$W/prelude.out")" = 2 ]
  echo "check_prelude.sh: exit 0 (tinyg.ndjson + PreludeX.lean sha256 as pinned; $(tail -1 "$W/prelude.out"))"
}
s_prelude_reexport() {
  [ -d bridge/.lake/packages/con-leche ] || { echo "REEXPORT=1 check_prelude.sh: needs con-leche in bridge/.lake/packages; not present"; exit 77; }
  command -v leanexport >/dev/null || { echo "REEXPORT=1 check_prelude.sh (TinyG.lean re-export = pinned tinyg.ndjson): needs leanexport (lean4export v4.35.0-rc3) on PATH; not present"; exit 77; }
  REEXPORT=1 Testing/denotes_real/check_prelude.sh > "$W/prelude_reexport.out" 2>&1 || { tail -20 "$W/prelude_reexport.out"; exit 1; }
  ! grep -q "FAIL" "$W/prelude_reexport.out" || exit 1
  grep -q "^re-export of TinyG.lean reproduces tinyg.ndjson" "$W/prelude_reexport.out"
  [ "$(grep -c '^sha256 ok: ' "$W/prelude_reexport.out")" = 3 ]
  echo "REEXPORT=1 check_prelude.sh: exit 0 (re-export of TinyG.lean reproduces the pinned tinyg.ndjson)"
}
# the module with the certificate of C.g56 (13 GB alone): found by content, its number changes with every new def of C
heavy_cert() {
  local f; f=$(grep -lF 'defMean_den (C.g56 ' Nano/SelfHost/Cert/Defs*.lean)
  [ "$(echo "$f" | wc -w)" = 1 ] || { echo "heavy_cert: expected one file with the certificate of C.g56, got: $f" >&2; exit 1; }
  f=${f%.lean}; echo "${f//\//.}"
}
s_arm() {
  [ "${ARM:-0}" = 1 ] || { echo "JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointAcceptDM: S5 (Main/lakefile-arm.toml); set ARM=1 to run here"; exit 77; }
  # Memory (Testing/notes/ARM_SPEED.md): two modules of the closure need ~13 GB each as one Lean process
  # (the certificate of C.g56 (S5: OOM in the 4-job pool), Nano.Expr.SelfSrc; more with more threads: SelfSrc at 4 threads killed a 15 GB container).
  # Each ARM_HEAVY module: first its imports with the normal pool, then the module alone with ARM_HEAVY_THREADS.
  # Order matters: SelfSrc imports Cert.All, which contains the g56 certificate. Everything else stays under ~5 GB per process.
  # Blocks.A64DM / A64DMN are no longer heavy (~2 GB, 18 s / 9 s since the `immt` fix). Lake has no -j:
  # LEAN_NUM_THREADS bounds both lake's job pool and each lean's threads (ARM_JOBS, default 4; was 2).
  local L="lake -f lakefile-arm.toml --packages=lake-packages-arm.json"
  local hc; hc=$(heavy_cert)   # own line: `local x=$(..)` would hide a failure
  local H=${ARM_HEAVY:-"$hc Nano.Expr.SelfSrc"} J=${ARM_JOBS:-4} m
  ( cd Main
    for m in $H; do
      LEAN_NUM_THREADS=$J $L build $(sed -n 's/^import //p' "../${m//.//}.lean")
      LEAN_NUM_THREADS=${ARM_HEAVY_THREADS:-2} $L build "$m"
    done
    LEAN_NUM_THREADS=$J $L build JointCloseDM JointAcceptDM ApcSrc BlocksSrc
    replay "$L" JointAcceptDM Joint:Joint.nano_theorem JointCloseDM:JointCloseDM.nano_theorem_dm )
  # the headline nano_theorem_dm: the 3 standard axioms (as the joint and x86 steps; leanchecker does not reject an added axiom)
  { printf 'import JointAcceptDM\n#print axioms JointCloseDM.nano_theorem_dm\n#print axioms JointCloseDM.nano_theorem_compiled_dm\n'; for m in $STOPS; do echo "#print axioms JointCloseDM.${m}_dm"; done; } > "$W/AxDM.lean"
  ( cd Main && $L env lean "$W/AxDM.lean" ) | tr -d '\n' | tee "$W/axdm.txt"; echo
  grep -q "nano_theorem_dm' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/axdm.txt"
  for m in nano_theorem_compiled $STOPS; do grep -q "${m}_dm' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/axdm.txt"; done
  ( cd Main && ../Testing/scripts/headline_pin.sh "$L" JointAcceptDM $(for m in nano_theorem nano_theorem_compiled $STOPS; do echo "JointCloseDM.${m}_dm"; done) )
  echo "JointCloseDM + ApcSrc + BlocksSrc (all of Arm/apc) build; nano_theorem_dm: axioms $STD; leanchecker --fresh JointAcceptDM (covers JointCloseDM): exit 0"
}
s_x86() {
  [ "${X86:-0}" = 1 ] || { echo "x86-64 back end on Kraken (Main/lakefile-x86.toml, native x86-64 self-host): set X86=1 to run here"; exit 77; }
  local L="lake -f lakefile-x86.toml --packages=lake-packages-x86.json" m
  ( cd Main && $L build X86K )
  ( cd Main && $L build X86K.XByHandEx 2>&1 | tee "$W/x86.hand" | tail -1 )   # the compiler with routines written by hand: its three x86-64 theorems
  for m in with_correct_x86K with_runs_x86K none_x86; do grep -q "'X86K.$m' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/x86.hand"; done
  # the headline nano_theorem_x86 (Main/JointCloseX86.lean): the 3 standard axioms, and leanchecker --fresh
  ( cd Main && $L build JointCloseX86 JointAcceptX86 2>&1 | tee "$W/x86.build" | tail -3 )
  grep -q "nano_theorem_x86' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/x86.build"
  for m in nano_theorem_compiled $STOPS; do grep -q "${m}_x86' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/x86.build"; done
  ( cd Main && ../Testing/scripts/headline_pin.sh "$L" JointAcceptX86 $(for m in nano_theorem nano_theorem_compiled $STOPS; do echo "JointCloseX86.${m}_x86"; done) )
  ( cd Main && replay "$L" JointAcceptX86 Joint:Joint.nano_theorem JointCloseX86:JointCloseX86.nano_theorem_x86 ) & local ck=$!   # one core; the native checks run meanwhile
  ( cd Testing/x86/check && python3 ./objdump_check.py 200 && ./m1_native.sh )
  Testing/nano/v2self/native_x86/test_jx86.sh "$W/x86"
  PGLIB=$(cd Main && $L env printenv LEAN_PATH) Testing/trialexport/compiled/stages.sh "$W/stages86" x86   # CEx86.lean against the stages of the x86-64 compiler
  wait $ck
  echo "nano_theorem_x86: axioms $STD; leanchecker --fresh JointAcceptX86 (covers JointCloseX86): exit 0"
  python3 Testing/x86/check/image_check.py "$W/x86/jx86_x86.bin"   # the decoder reads the translator's own x86 image
}
# Memory (Testing/notes/BUILD_SPEED.md, measured on 15 GB, 2026-12-27): the certificate of C.g56 needs 11.3 GB as
# one Lean process. (Nano.Expr.SrcFacts needed 12.2; since 2026-12-30 it checks C's text def by def in 1.6 GB.) Nano.Expr.CExpr (an import of SelfSrc) needs 8.6 GB
# and is in the list too. The other modules measured stay under 5 GB per process. Each ROOT_HEAVY module: first its imports with the normal pool, then the module
# alone. Order matters (SelfSrc imports Cert.All, which contains the g56 certificate). Lake has no -j:
# LEAN_NUM_THREADS bounds lake's job pool.
root_heavy() {
  local hc; hc=$(heavy_cert)   # own line: `local x=$(..)` would hide a failure
  local H=${ROOT_HEAVY:-"$hc Nano.Expr.CExpr Nano.Expr.SelfSrc Nano.Main.SelfC"} m
  for m in $H; do
    LEAN_NUM_THREADS=${ROOT_JOBS:-4} lake build $(sed -n 's/^import //p' "${m//.//}.lean") >> "$W/root_heavy.build" 2>&1 || { tail -20 "$W/root_heavy.build"; exit 1; }
    LEAN_NUM_THREADS=${ROOT_HEAVY_THREADS:-2} lake build "$m" >> "$W/root_heavy.build" 2>&1 || { tail -20 "$W/root_heavy.build"; exit 1; }
  done
}
s_rv() {  # the RISC-V headline, in the ROOT package (lakefile.toml lib JointRV; Main/JointCloseRV.lean)
  [ "${ROOT:-0}" = 1 ] || { echo "RISC-V headline JointCloseRV.nano_theorem_rv (root package, Sail RV model): slot 6; set ROOT=1 to run here"; exit 77; }
  [ -d ../deps/sail-riscv-lean-435 ] || { echo "RISC-V headline JointCloseRV.nano_theorem_rv: needs ../deps/sail-riscv-lean-435 (root package dep); not present"; exit 77; }
  root_heavy
  LEAN_NUM_THREADS=${ROOT_JOBS:-4} lake build JointCloseRV JointAcceptRV > "$W/rv.build" 2>&1 || { tail -20 "$W/rv.build"; exit 1; }
  printf 'import JointCloseRV\n#print axioms JointCloseRV.nano_theorem_rv\n' > "$W/AxRV.lean"
  # NOT the 3 standard axioms alone: the statement is about `riscv`, and the Sail RV model declares 74 axioms of its own
  # (float primitives, reservations, platform hooks). The check: exactly the pinned list of NanoMain.C_correctLO
  # (Testing/scripts/review_axioms.txt = the standard 3 + the model's), i.e. the joint theorem adds none.
  lake env lean "$W/AxRV.lean" | tr -d '\n' | grep -o "nano_theorem_rv' depends on axioms: \[[^]]*\]" | grep -o "\[[^]]*\]" | tr -s ' ' > "$W/axrv.txt"
  grep "^'NanoMain.C_correctLO' depends on axioms" Testing/scripts/review_axioms.txt | grep -o "\[[^]]*\]" > "$W/axrv.pin"
  [ -s "$W/axrv.txt" ] && [ -s "$W/axrv.pin" ]
  cmp "$W/axrv.txt" "$W/axrv.pin"
  for a in propext Classical.choice Quot.sound; do grep -q "[[ ]$a[],]" "$W/axrv.txt"; done
  for m in $STOPS; do   # the companions: the same axiom list
    printf 'import JointCloseRV\n#print axioms JointCloseRV.%s_rv\n' "$m" > "$W/AxRV.lean"
    lake env lean "$W/AxRV.lean" | tr -d '\n' | grep -o "${m}_rv' depends on axioms: \[[^]]*\]" | grep -o "\[[^]]*\]" | tr -s ' ' > "$W/axrv_$m.txt"
    cmp "$W/axrv_$m.txt" "$W/axrv.pin"
  done
  printf 'import JointAcceptRV\n#print axioms JointCloseRV.nano_theorem_compiled_rv\n' > "$W/AxRV.lean"   # the same from the compiler's answer alone (ACCEPT.md)
  lake env lean "$W/AxRV.lean" | tr -d '\n' | grep -o "nano_theorem_compiled_rv' depends on axioms: \[[^]]*\]" | grep -o "\[[^]]*\]" | tr -s ' ' > "$W/axrv_compiled.txt"
  cmp "$W/axrv_compiled.txt" "$W/axrv.pin"
  Testing/scripts/headline_pin.sh lake JointAcceptRV $(for m in nano_theorem nano_theorem_compiled $STOPS; do echo "JointCloseRV.${m}_rv"; done)
  echo "nano_theorem_rv: axioms = pinned C_correctLO list ($(tr ',' '\n' < "$W/axrv.txt" | wc -l): standard 3 + Sail RV model's); leanchecker: step rv_leanchecker"
}
s_rv_leanchecker() {  # the replay of the rv step's build; started after the root step (memory), joined after the leanc step
  [ "${ROOT:-0}" = 1 ] || { echo "leanchecker --fresh JointAcceptRV (root package, Sail RV model): slot 6; set ROOT=1 to run here"; exit 77; }
  [ -d ../deps/sail-riscv-lean-435 ] || { echo "leanchecker --fresh JointAcceptRV: needs ../deps/sail-riscv-lean-435 (root package dep); not present"; exit 77; }
  replay lake JointAcceptRV Joint:Joint.nano_theorem JointCloseRV:JointCloseRV.nano_theorem_rv
  echo "leanchecker --fresh JointAcceptRV (covers JointCloseRV): exit 0"
}
s_root() {
  [ "${ROOT:-0}" = 1 ] || { echo "full root build + CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness + review_axioms: slot 6; set ROOT=1 to run here"; exit 77; }
  # The heavy modules alone (root_heavy; a no-op after the rv step), then the pool ROOT_JOBS (default 4).
  local J=${ROOT_JOBS:-4}
  root_heavy
  LEAN_NUM_THREADS=$J lake build > "$W/root.build" 2>&1 || { tail -20 "$W/root.build"; exit 1; }
  LEAN_NUM_THREADS=$J lake build Nano.Expr.CLean Nano.Tests.SelfInQuiet Nano.Tests.SelfInPath Nano.Tests.AuditSpace Nano.Tests.SelfInWitness
  Testing/scripts/review_axioms.sh
  Testing/scripts/sorry_scan.sh   # no constant of the default root libraries reaches sorryAx, about 20 s
}
# root modules that `lake env lean` (lean_run.sh, qfuzz.py's semrun_batch.lean) loads: with ../deps present lake env
# uses the root package's .lake, so build them there first (without deps, lean_run.sh compiles them itself)
RUNMODS="Nano.Main.Sem Nano.Lexer.DsSpec Nano.Parser.NumSpec Nano.Parser.ParSpec Nano.Main.Compile Nano.Expr.Chk"
prep_run() { if lake env true > /dev/null 2>&1; then lake build $RUNMODS; fi; }
# 2 selfhost
s_selfhost() { prep_run; Testing/scripts/selfhost_gate.sh "$W/gate" | tee "$W/gate.out"; grep -q "SELFHOST GATE PASSED" "$W/gate.out"; }
# 3 fuzz (light, fixed seed)
s_fuzz_lean() {
  [ -s "$W/gate/na/GA_arm.bin" ] || { echo "needs the selfhost step's native ARM build"; exit 1; }
  F="$W/fs"; mkdir -p "$F"
  cp $V/B2.bin "$F/B2_new.bin"; cp $V/B2.bin "$F/B2_main.bin"; cp $N/GA_arm.bin "$F/GA_new.bin"; cp $N/GA_arm.bin "$F/GA_main.bin"
  cp "$W/gate/na/shim_rv" "$W/gate/na/shim_arm" "$F/"
  python3 $V/fuzz/fuzz_syntax.py "$F" "$SEED" "$NV" "$NM"
  python3 $V/fuzz/lean_check.py "$F" "$SEED"
  P="$W/pf"; mkdir -p "$P"; cp $V/B2.bin $N/GA_arm.bin "$W/gate/na/shim_rv" "$W/gate/na/shim_arm" "$P/"
  [ ! -s "$W/x86/N_x86.bin" ] || cp "$W/x86/N_x86.bin" "$W/x86/shim_x86" "$P/"   # X86=1: widen_probe also runs N_x86 natively
  python3 $V/fuzz/prec_fuzz.py "$P" "$SEED" "$NP"   # operator precedence: unparenthesized chains of all 10 ops vs Lean
  python3 $V/fuzz/layout_probe.py "$P"              # Lean's layout (offside) rules: no text Lean rejects compiles (RV + A64)
  python3 $V/fuzz/widen_probe.py "$P"               # front-end widenings (hex numerals, CR LF): Lean's verdict and output (RV + A64)
  python3 $V/fuzz/letnl_probe.py "$P"               # `let` without `;` (newline): accept and reject probes, Lean's verdict, same code as the `;` twin (RV + A64)
  python3 $V/fuzz/match_probe.py "$P" "$SEED"       # `match` forms (or-patterns, two scrutinees; FE_MATCH.md): Lean's verdict and output
  python3 $V/fuzz/fun_probe.py "$P" "$SEED"         # defs written with `fun` or equations, names in patterns (FE_FUN.md): Lean's verdict and output (RV + A64)
  python3 $V/fuzz/lit_probe.py "$P"                 # literal-only operands (3 - 5, 2^64-1 + 1, 7 / 0) in every rewritten form: Lean's output (RV + A64)
  python3 $V/fuzz/op_probe.py "$P"                  # operator forms (OpSpec: -a, ~~~a) in every context, and at a line start: Lean's verdict and output (RV + A64)
  python3 $V/fuzz/prop_probe.py "$P"                # conditions with = ≠ ≤ ≥ ∧ ∨ ¬ (PropSpec): Lean's verdict and output (RV + A64)
  python3 $V/fuzz/cmp_probe.py "$P"                 # if conditions > >= <= != && || ! ( ): Lean's verdict and output (RV + A64)
  python3 $V/fuzz/kw_probe.py "$P"                  # Lean keywords (KwRes) and match/with/_ as names: rejected as by Lean; this/true/fun1/.. kept
}
s_type_place() {  # every value type in every place, used and unused, vs Lean (fuzz/type_place.py): every 7th program, about 4 min; TPSTEP=1: all, about 26 min
  STEP=${TPSTEP:-7} python3 $V/fuzz/type_place.py "$W/tp" | tee "$W/tp.out"
  grep -q '^type_place: OK$' "$W/tp.out"
}
s_type_place_struct() {  # the same with structures as values, places and ways a value travels: every 61st program, about 3 min; TPSTRUCT=1: all, about 85 min
  STRUCT=1 STEP=${TPSTRUCT:-61} python3 $V/fuzz/type_place.py "$W/tps" | tee "$W/tps.out"
  grep -q '^type_place: OK$' "$W/tps.out"
}
s_fuzz_qemu() { prep_run; local rp=$R; [ -d "$R/../deps/sail-riscv-lean-435" ] || rp=$R/Main; REFPKG=${REFPKG:-$rp} python3 $V/fuzz/qfuzz.py "$SEED" "$NQ" "$W/qf" 3 | tee "$W/qf.out"; ! grep -q "ALARM" "$W/qf.out"; }
s_varshift() {  # variable shift amounts (Testing/notes/VAR_SHIFT.md): RISC-V = ARM (= x86-64) = Sem = Lean = model; amount forms vs Lean
  prep_run; local rp=$R; [ -d "$R/../deps/sail-riscv-lean-435" ] || rp=$R/Main
  REFPKG=${REFPKG:-$rp} python3 Testing/nano/varshift/varshift_diff.py "$SEED" "${NS:-12}" "$W/vs"
  python3 Testing/nano/varshift/amount_probe.py "$W/vp" "${VSTEP:-9}"
}
s_fuzz_j() {
  python3 $N/build_jarm.py   # the J -> ARM translator (as test_jarm.sh): B2 compiles it into the gate's native dir
  qemu-riscv64 "$W/gate/na/shim_rv" $V/B2.bin < $N/jarm_input.txt > "$W/gate/na/jarm_rv.bin" 2>/dev/null
  [ -s "$W/gate/na/jarm_rv.bin" ] || { echo "B2 rejects the J -> ARM translator"; exit 1; }
  NA="$W/gate/na" FAM=gen python3 $N/fuzz_jarm.py "$SEED" "$NJ" "$W/fj"
  NA="$W/gate/na" FAM=arith python3 $N/fuzz_jarm.py "$SEED" 60 "$W/fja"   # every operator, against a model: FAM=gen's programs mostly ignore their input
  python3 $N/edge_j/divrem_j.py "$W/gate/na" "$ND" "$SEED"
}
s_proofgen() {  # Lean's own `m` against nano's table and code, proved per program
  [ -n "${PROOFGEN:-}" ] || { echo "proof tool and front-end oracle (Testing/trialexport/gate.sh): set PROOFGEN=1 (about 3 min) or PROOFGEN=full"; exit 77; }
  local m=fast; [ "$PROOFGEN" != full ] || m=full
  Testing/trialexport/gate.sh $m > "$W/proofgen_gate.log" 2>&1 || { tail -30 "$W/proofgen_gate.log"; exit 1; }
  tail -1 "$W/proofgen_gate.log"
  [ "${ROOT:-0}" = 1 ] || exit 0
  (cd Testing/trialexport/join/riscv && LEAN_NUM_THREADS=${ROOT_JOBS:-4} lake build) > "$W/proofgen_join.build" 2>&1 || { tail -20 "$W/proofgen_join.build"; exit 1; }
  Testing/trialexport/join/join.sh riscv Testing/trialexport/PtUser.lean "$W/join" > "$W/join.log" 2>&1 || { tail -20 "$W/join.log"; exit 1; }
  head -1 "$W/join.log"
  Testing/trialexport/compiled/code.sh riscv Testing/trialexport/Example.lean "$W/code" > "$W/code.log" 2>&1 || { tail -20 "$W/code.log"; exit 1; }
  head -1 "$W/code.log"
}
s_own() {  # buffers passed through defs (Testing/notes/OWN_PASS.md): must accept / must refuse (aliasing), random programs against the rules
  # of OwnSpec and Lean, and a self-test: a compiler without the final ownership check must be caught
  [ -s "$W/gate/na/GA_arm.bin" ] || { echo "needs the selfhost step's native ARM build"; exit 1; }
  O="$W/own"; mkdir -p "$O"; cp $V/B2.bin $N/GA_arm.bin "$W/gate/na/shim_rv" "$W/gate/na/shim_arm" "$O/"
  [ ! -s "$W/x86/N_x86.bin" ] || cp "$W/x86/N_x86.bin" "$W/x86/shim_x86" "$O/"
  ( cd Main && lake build Nano.Main.SemDefs Nano.Ownership.Own > /dev/null )   # pass_spec.lean, free_rule.lean import them
  python3 $V/own/pass.py "$O" "$SEED" "${NW:-200}"
  python3 Testing/nano/memory/share.py "$O" "$SEED"   # one list read under several names (Testing/notes/OWN_SHARE.md)
  local F=Testing/nano/memory/free; rm -rf "$O/losses"
  python3 $F/free_rule.py "$O/free"   # wrong and right `free`s placed by hand (the parser writes none)
  python3 $F/build.py "$O/free"; python3 $F/eraser.py "$O/free"; python3 $F/limits.py "$O/free"
  python3 $F/losses.py "$O/free" "$O/losses"; python3 $F/compare.py "$O/free" $F/programs/*.lean "$O"/losses/*.lean   # values, no block left, the check never says no
  python3 $F/planted.py "$O/free"     # thirteen mistakes in the stage: each noticed, none gives a wrong value
  python3 Testing/nano/memory/grow/test.py "$O/free/grow"; python3 Testing/nano/memory/grow/grow_planted.py "$O/free"     # lists that grow: values of Lean on three targets, every amount of memory; mistakes in the routine
}
s_room() {  # one room check per def (Testing/notes/PLAN_ROOM.md): random and extreme programs against a model of the rules, with exactly the memory needed and 8 bytes less; nine planted mistakes
  mkdir -p "$W/room"; SEED="$SEED" N="${NR:-40}" python3 Testing/nano/memory/room/test.py "$W/room/t"
  T=x86 python3 Testing/nano/memory/room/plant.py "$W/room/p"
}
s_startwitness() {  # starts that meet StartCorrect and LoaderMaps exist on the three machine models, exactly if the layout allows it; rvend: a compiled program run from such a start (Testing/startwitness/README.md)
  local m=""; [ "${ROOT:-0}" != 1 ] || m="rv rvend"; [ "${X86:-0}" != 1 ] || m="$m x86"; [ "${ARM:-0}" != 1 ] || m="$m arm"
  [ -n "$m" ] || { echo "start witnesses: need the models in ../deps; ROOT=1: RISC-V and its end-to-end run, X86=1, ARM=1"; exit 77; }
  Testing/startwitness/check.sh $m
  echo "startwitness:$m: starts exist, no sorry"
}
s_membound() {  # CompileServes (end of Spec/Alloc.lean) for the three compilers: four small programs mean what they say, are accepted and need at most 64 KiB + 64 bytes per input byte (Testing/membound/README.md)
  local m=""; [ "${ROOT:-0}" != 1 ] || m="rv"; [ "${ARM:-0}" != 1 ] || m="$m arm"; [ "${X86:-0}" != 1 ] || m="$m x86"
  [ -n "$m" ] || { echo "CompileServes: needs the models in ../deps; ROOT=1: RISC-V, ARM=1, X86=1"; exit 77; }
  Testing/membound/check.sh $m
  echo "membound:$m: CompileServes holds, no sorry"
}
s_byhand() {  # the compiler with routines written by hand (Testing/notes/MEMORY_INTERFACE.md): the empty table is B2.bin, values, a full list, the refusals
  ( cd Main && lake build Nano.Tests.ByHand.App Nano.Tests.ByHand.Own Nano.Tests.ByHand.Swap Nano.Tests.ByHand.Wrong Nano.Tests.ByHand.Applies Nano.Run.ArmRA3 > /dev/null )
  mkdir -p "$W/byhand"; cp $V/B2.bin "$W/byhand/"; python3 Testing/nano/memory/byhand/test.py "$W/byhand"
}
s_nofallback() {  # every program that some step's compiler has accepted (run/accepted.h): the check of the ownership stage accepts it WITH its frees
  local F=Testing/nano/memory/free; python3 $F/build.py "$W/nofallback"
  python3 $F/nofallback.py "$W/nofallback" "$NANO_ACCEPTED"
}
s_kernels() {  # kernel probes (Testing/notes/KERNELS.md): small user-style programs, every target = Lean #eval = expect
  [ "${KERNELS:-0}" = 1 ] || { echo "kernel probes (Testing/programs/kernels/run_kernels.py: RISC-V = ARM = x86-64 = Lean #eval = expect): set KERNELS=1 to run here"; exit 77; }
  local t=rv,arm; [ "$(uname -m)" != x86_64 ] || t=rv,arm,x86   # x86 code runs natively
  TARGETS=${TARGETS:-$t} python3 Testing/programs/kernels/run_kernels.py "$W/kernels"
}
s_fuzz_feat() {  # opt-in (FEAT=1): the round-1 features vs Lean, generated programs and mutants (Testing/notes/FUZZ_FEATURES.md)
  [ "${FEAT:-0}" = 1 ] || { echo "feature fuzz (fuzz/feat_fuzz.py, NF programs per feature): opt-in, FEAT=1"; exit 77; }
  [ -s "$W/gate/na/GA_arm.bin" ] || { echo "needs the selfhost step's native ARM build"; exit 1; }
  F="$W/ff"; mkdir -p "$F"; cp $V/B2.bin $N/GA_arm.bin "$W/gate/na/shim_rv" "$W/gate/na/shim_arm" "$F/"
  [ ! -s "$W/x86/N_x86.bin" ] || cp "$W/x86/N_x86.bin" "$W/x86/shim_x86" "$F/"
  python3 $V/fuzz/feat_fuzz.py "$F" "$SEED" "${NF:-40}"
}
s_numrule() {  # the number rule vs Lean: dense and order modes, attacks, must-reject list; each mode must find its planted mistake (Testing/notes/NUM_RULE.md)
  $V/numrule/run.sh "$W/numrule" "$SEED" "${NR:-600}" | tee "$W/numrule.out"
  grep -q '^numrule: OK$' "$W/numrule.out"
}
s_stages() {  # every must-reject program is refused by the stage it was written for (Testing/notes/TEST_AUDIT.md, section 6)
  local k=""; [ ! -d "$W/numrule/rule/.lake" ] || k="$W/numrule/rule/.lake"
  python3 $V/stage/stages.py check "$W/stages" $k
}
s_regress() {  # the regression scripts no other step runs, about 80 s (Testing/notes/TEST_AUDIT.md); every test script must be in a step
  python3 Testing/scripts/test_registry.py
  Testing/scripts/regress.sh "$W/regress" "$W/gate/fp/B1" "$W/gate/na"
}
s_regress_slow() {  # opt-in (FEAT=1), about 9 min: strictgaps probes, hand-written probes, ARM encoder check, shim and translator fuzzers
  [ "${FEAT:-0}" = 1 ] || { echo "slow regression scripts (Testing/scripts/regress.sh .. slow): opt-in, FEAT=1"; exit 77; }
  Testing/scripts/regress.sh "$W/regress_slow" "$W/gate/fp/B1" "$W/gate/na" slow
}
s_structnative() {  # structures in nano's own front end vs Lean and B2.bin, about 8 min (Testing/notes/STRUCT_NATIVE.md)
  Testing/nano/structnative/run.sh "$W/structnative" "$SEED" | tee "$W/structnative.out"
  grep -q '^structnative: OK$' "$W/structnative.out"
}
s_lexgen() {  # programs one token away from a right one, from Lean's token table and nano's own words, vs Lean (Testing/nano/adv/lexgen.py): a sample, about 1.5 min; the whole: `lexgen.py full`, hours
  sh Testing/nano/adv/prep.sh > "$W/lexgen_prep.log" 2>&1 || { tail -5 "$W/lexgen_prep.log"; exit 1; }
  ADVW="$W/lexgen" python3 Testing/nano/adv/fixed.py || exit 1   # fixed.json: one program per gap that breaking the compiler has shown
  ADVW="$W/lexgen" SEED="$SEED" python3 Testing/nano/adv/lexgen.py gate
}
s_deadarm() {  # a field of every type used as every type in arms that never run, vs Lean and B2.bin: about 1000 programs, under a minute (Testing/nano/deadarm; EVERY=1 there: all 405,328)
  gcc -O2 -o "$W/nanorun_da" Testing/nano/v2self/run/nanorun.c
  python3 Testing/nano/deadarm/deadarm.py "$W/nanorun_da" $V/B2.bin "$W/deadarm" 0
}
s_why() {  # `why`, the program that says the line and the reason of a refusal, vs B2.bin; mistakes planted in accepted programs; four wrong `why`s; x86-64 only, about a minute (Testing/notes/WHY.md)
  [ "$(uname -m)" = x86_64 ] || { echo "why: not on x86-64, not run"; return 0; }
  python3 Testing/nano/why/test.py "$W/why"
  for p in line owner places open; do
    if PLANT=$p N=100 python3 Testing/nano/why/test.py "$W/why_$p" > "$W/why_$p.out"; then echo "why: the planted mistake $p is not found"; return 1; fi
    grep '^test.py: ' "$W/why_$p.out"; done
}
s_crossnative() {  # Nat, structures, enums, Bool and Buf fields together vs Lean, the rules and B2.bin, about 12 min (Testing/nano/crossnative)
  Testing/nano/crossnative/run.sh "$W/crossnative" "$SEED" | tee "$W/crossnative.out"
  grep -q '^crossnative: OK$' "$W/crossnative.out"
}
s_enumnative() {  # enums and Bool in nano's own front end vs Lean, the rules and B2.bin, about 10 min (Testing/notes/ENUM_DESIGN.md)
  Testing/nano/enumnative/run.sh "$W/enumnative" "$SEED" | tee "$W/enumnative.out"
  grep -q '^enumnative: OK$' "$W/enumnative.out"
}
s_texts() {  # constant texts and characters vs Lean, kernel proofs per program, planted mistakes (Testing/notes/TEXTS.md)
  Testing/nano/texts/run.sh "$W/texts" | tee "$W/texts.out"
  grep -q '^texts: OK$' "$W/texts.out"
}
s_optionnative() {  # `Option` and types with fields in nano's own front end vs Lean, the rules and B2.bin, planted mistakes (Testing/notes/OPTION_DESIGN.md)
  Testing/nano/optionnative/run.sh "$W/optionnative" | tee "$W/optionnative.out"
  grep -q '^optionnative: OK$' "$W/optionnative.out"
}
s_readbuilt() {  # programs that read a list they built vs Lean; attacks, random programs, planted mistakes, about 5 min (Testing/notes/READ_BUILT.md)
  Testing/nano/readbuilt/run.sh "$W/readbuilt" 600 "$SEED" | tee "$W/readbuilt.out"
  grep -q '^readbuilt: OK$' "$W/readbuilt.out"
}
s_lists() {  # definitions that take a list apart (`[]`, `b :: t`) vs Lean, the rules and the machine code; planted mistakes, about 8 min (Testing/notes/LISTS.md)
  Testing/nano/lists/run.sh "$W/lists" "$SEED" | tee "$W/lists.out"
  grep -q '^lists: OK$' "$W/lists.out"
}
s_cleanstop() {  # runs that hit the buffer capacity or lack work memory (Testing/notes/CLEAN_STOP.md); x86 runs natively
  [ "$(uname -m)" = x86_64 ] || { echo "run_cleanstop.py: needs an x86-64 host"; exit 77; }
  python3 Testing/programs/cleanstop/run_cleanstop.py "$W/cleanstop"
}
s_mathlib() {  # the nano math library (Testing/notes/PRELUDE_MATH.md): proofs, then the differential test
  # NanoLib is a root-package library: the root package needs ../deps/sail-riscv-lean-435 (lakefile.toml require)
  [ -d ../deps/sail-riscv-lean-435 ] || { echo "nano math library (NanoLib build, axioms, MathE2E, math_diff): needs ../deps/sail-riscv-lean-435 (root package dep); not present"; exit 77; }
  prep_run; lake build NanoLib
  { echo "import Nano.Lib.MathProof"; for t in umin_eq umax_eq uabsdiff_eq upow_eq ugcd_toNat usqrt_toNat ulog2_eq \
      umulmod_eq upowmod_eq upopcount_eq uclz_eq; do echo "#print axioms NanoLib.$t"; done; } > "$W/AxL.lean"
  lake env lean "$W/AxL.lean" | tr -d '\n' | grep -o "depends on axioms: \[[^]]*\]" > "$W/axl.txt"
  [ "$(wc -l < "$W/axl.txt")" = 11 ]
  ! grep -v -E "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" "$W/axl.txt" || exit 1
  ( cd bridge && lake build Bridge.Close.Final Bridge.Close.ProgCkEmit ) > "$W/mathe2e.build" 2>&1 || { tail -20 "$W/mathe2e.build"; exit 1; }
  ( cd bridge && lake env lean ../Testing/nano/lib/MathE2E.lean ) | tee "$W/mathe2e.out"
  grep -q "^MathE2E: .* programs, emitXs ok" "$W/mathe2e.out"
  python3 Testing/nano/lib/math_diff.py "$SEED" "${NL:-12}" "$W/ml"
}
# 4 frontend
s_leanc() {
  XOUT=true Testing/nano/expr/lean_side.sh "$W/LS" $V/self_S_input.txt
  python3 Testing/nano/expr/gen_leanc.py "$W/LS.x" "$W/LeanC.lean"
  cmp "$W/LeanC.lean" Nano/Expr/LeanC.lean
  local m   # one after the other: together they need more than 15 GB
  for m in Nano.Expr.CExpr Nano.Expr.LeanC Nano.Expr.CLean; do ( cd Main && LEAN_NUM_THREADS=2 lake build $m ); done
  echo "LeanC regenerates identically; CLean (C_lean_all) builds"
}
s_terms() {  # nano's term = Lean's term, per def (Testing/notes/TERM_CHECK.md); or a kernel-checked proof that they are equal
  local rp=$R; [ -d "$R/../deps/sail-riscv-lean-435" ] || rp=$R/Main
  ( cd "$rp" && lake build Nano.Expr.ExprSpec )
  SABOTAGE=1 REFPKG=$rp python3 Testing/nano/expr/terms.py "${TERMS:-fast}" "$W/terms_sab"   # self-test: every change of meaning is reported
  [ "${TERMS:-fast}" != full ] || Testing/nano/expr/check_E.sh "$SEED" 40   # the self-hosted emitter E.bin writes what the reference emitter writes (about 14 min)
  REFPKG=$rp python3 Testing/nano/expr/terms.py "${TERMS:-fast}" "$W/terms"
}
s_nk() { echo "nk_lean: DEPFREE's checker, not in this tree"; exit 77; }

# 5 probes (optional)
s_probes() {
  [ "${PROBES:-0}" != 0 ] || { echo "probe count (Testing/scripts/probe_count.sh, Testing/notes/PROBES.md): optional; set PROBES=1 (fast) or PROBES=full to run here"; exit 77; }
  local fast=1; [ "$PROBES" != full ] || fast=0
  FAST=$fast Testing/scripts/probe_count.sh "$W/probes"
}

s_generated() {
  python3 Testing/scripts/generated.py --check
  python3 Testing/scripts/globs_check.py   # bridge/ and Arm/apc/ list every module they need
  # arm/B2_arm.bin = rv2arm(B2.bin) (~1 s under qemu): generated.py checks only its recorded hash, so a B2 change left it stale
  aarch64-linux-gnu-gcc -O2 -static $V/run/shim/shim_arm.c -o "$W/shim_arm_gen"
  # arm/rv2arm_rv.bin = B2(rv2arm.lean), arm/rv2arm_arm.bin = rv2arm(itself): same reason, both were stale at d4e22db5
  riscv64-linux-gnu-gcc -O2 -static $V/run/shim/shim_rv.c -o "$W/shim_rv_gen"
  grep -v '^--' $V/arm/rv2arm.lean > "$W/rv2arm.src"; qemu-riscv64 "$W/shim_rv_gen" $V/B2.bin < "$W/rv2arm.src" > "$W/rv2arm_rv.bin"
  cmp "$W/rv2arm_rv.bin" $V/arm/rv2arm_rv.bin
  RUN="qemu-riscv64 $W/shim_rv_gen $W/rv2arm_rv.bin" $V/arm/rv2arm.sh "$W/rv2arm_rv.bin" > "$W/rv2arm_arm.bin"
  cmp "$W/rv2arm_arm.bin" $V/arm/rv2arm_arm.bin
  RUN="qemu-aarch64 $W/shim_arm_gen $V/arm/rv2arm_arm.bin" $V/arm/rv2arm.sh $V/B2.bin > "$W/B2_arm.bin"
  cmp "$W/B2_arm.bin" $V/arm/B2_arm.bin
  ( cd $V/arm && sha256sum -c --quiet SHA256SUMS )
  ( cd $N && sha256sum -c --quiet SHA256SUMS ); [ "$(cut -c1-64 $V/B2.sha256)" = "$(sha256sum < $V/B2.bin | cut -c1-64)" ]
  python3 Testing/scripts/kwres_gen.py --check
  # nattrial/CapEv.lean = gen_capev.py(Nano/Expr/Correct.lean): stale from Nat 3b to d4e22db5, seen only by proofgen
  python3 Testing/nattrial/gen_capev.py "$W/CapEv.lean"; cmp "$W/CapEv.lean" Testing/nattrial/CapEv.lean
  echo "generated.py --check OK; kwres_gen --check OK; arm/B2_arm.bin = rv2arm(B2.bin), arm/rv2arm_{rv,arm}.bin built again: same, SHA256SUMS OK"
}
s_spec() { Testing/scripts/spec_check.sh; }
step generated s_generated
step spec s_spec
step joint s_joint
bg leanchecker s_leanchecker
step nocap s_nocap
step bridge s_bridge
step close_e2e s_close_e2e
step prelude s_prelude
step prelude_reexport s_prelude_reexport
join leanchecker   # before any heavy build (arm's ARM_HEAVY, rv/root's root_heavy): never beside one (memory)
step arm s_arm
step x86 s_x86
step rv s_rv
step root s_root
bg rv_leanchecker s_rv_leanchecker
step selfhost s_selfhost
step fuzz_lean s_fuzz_lean
step type_place s_type_place
step type_place_struct s_type_place_struct
step numrule s_numrule
step structnative s_structnative
step enumnative s_enumnative
step optionnative s_optionnative
step texts s_texts
step crossnative s_crossnative
step deadarm s_deadarm
step why s_why
step readbuilt s_readbuilt
step lists s_lists
step lexgen s_lexgen
step stages s_stages
step fuzz_qemu s_fuzz_qemu
step varshift s_varshift
step fuzz_j s_fuzz_j
step own s_own
step fuzz_feat s_fuzz_feat
step regress s_regress
step regress_slow s_regress_slow
step mathlib s_mathlib
step kernels s_kernels
step proofgen s_proofgen
step cleanstop s_cleanstop
step leanc s_leanc
step terms s_terms
join rv_leanchecker
step nk_lean s_nk
step probes s_probes
step startwitness s_startwitness
step membound s_membound
step byhand s_byhand
step room s_room
step nofallback s_nofallback   # last: it reads what the steps before it have compiled
stray_warn
grep -hE "^REPORT " "$W"/{joint,arm,x86,rv}.log 2>/dev/null | sort -u || true   # definitions under the headlines that changed (headline_pin.sh): for the owner's review
[ -z "$GATE_STEPS" ] || echo "PART OF THE GATE, GATE_STEPS: $GATE_STEPS"
sk=$(tr '\n' ' ' < "$W/skipped"); bad=; for s in $sk; do [[ " $ALLOW_SKIP " == *" $s "* ]] || bad="$bad $s"; done
[ -z "$bad" ] || { echo "FAIL  skipped, but not in ALLOW_SKIP:$bad"; fail=1; }
[ $fail = 0 ] && r="MAIN CHECKS: no FAIL" || r="MAIN CHECKS FAILED"
echo "$r; skipped: ${sk:-none }; not in GATE_STEPS: $([ -s "$W/left_out" ] && tr '\n' ' ' < "$W/left_out" || echo none)"
exit $fail
