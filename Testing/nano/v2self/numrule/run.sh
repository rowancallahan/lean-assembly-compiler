#!/usr/bin/env bash
# numrule/run.sh OUTDIR [SEED] [N] : the number rule (Nano/Parser/NumSpec.lean) against REAL Lean.  UNPROVEN test glue.
# 1. N programs in each mode: dense, dense with mostly plain numbers, order, `[]` in the branches of a let's value, dense and order with typed numbers; the hand-made attacks; the must-reject list base_gaps.txt;
#    grid.py: a block as the value of a let, every combination of scrutinee, form, place and later use (new syntax: a new row there); blk.py: random blocks in lets;
#    ../../nat3/rows3a.py and fuzz3a.py: `Nat` as the type of parameters and results (Testing/notes/NAT_STEP3.md);
#    ../counter/ctr_fuzz.py: loops written as a `match` on the counter (Testing/notes/COUNTER.md), verdicts and values.
# 2. Self-tests: the rule with a planted mistake must give wrong accepts: `event` (rule 5: a block may stand anywhere) in the dense mode,
#    `open` (`openP` off) in grid.py,
#    `occ` (the counter's name may stand in an arm, Nano/Lexer/CtrSpec.lean) in ctr_fuzz.py,
#    `mix` (a Nat where a UInt64 parameter is) and `late` (`let k := 3` is a UInt64), both in ParSpec, in rows3a.py and fuzz3a.py,
#    `pred` (the `j` of `| j + 1` is a UInt64) and `cnt` (any Nat may stand at the counter's place of a recursive call), both in ParSpec, in the same two,
#    `ann` (`let k : Nat := …` is read as `let k : UInt64 := …`), in AscSpec, in the same two,
#    `nil` (`[]` in every branch) in the mode nil, `cast` (`(3 : Nat)` is a UInt64) in numbers with a type,
#    `order` (rule 2 without its left-to-right condition) in the order mode.  A mode that misses its mistake FAILS: it would prove nothing.
# 3. accept.py: on all these texts and the ones of the step `terms`, B2.bin accepts only what `ExprSpec.emitXs` accepts; self-test: a rule that is too
#    strict (`strict`) must be reported.
# Needs the repo's modules only, no dependencies.  Exit 1 on any finding.
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); SEED=${2:-1}; N=${3:-3000}
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../../.." && pwd); cd "$R"
export LEAN=${LEAN:-lean}
pkg() { # pkg NAME SRC : a lake package that builds check.lean on the modules in SRC
  mkdir -p "$O/$1"; cp lean-toolchain "$O/$1/"
  printf 'name = "%s"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "check"\nsrcDir = "%s"\nroot = "check"\n' "$1" "$2" "$H" > "$O/$1/lakefile.toml"
  ( cd "$O/$1" && lake build check > build.log 2>&1 ) || { tail -20 "$O/$1/build.log"; exit 1; }
}
plant() { # plant NAME OLD NEW [FILE] : a copy of the modules with one changed line of the rule (or of FILE)
  mkdir -p "$O/src_$1"; cp -r Nano Spec "$O/src_$1/"
  python3 - "$O/src_$1/${4:-Nano/Parser/NumSpec.lean}" "$2" "$3" <<'PY'
import re, sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, f'the planted mistake no longer fits the rule: {a}'; s = s.replace(a, b)
s = re.sub(r'(?m)^#guard .*\n(?:[ \t]+.*\n)*', '', s); assert '#guard' not in s; open(p, 'w').write(s)   # the file's own examples find some mistakes, too, and the copy is not built: here the tests must find them
PY
  rm -rf "$O/$1"; mkdir -p "$O/$1"; cp -r "$O/rule/.lake" "$O/$1/" ; pkg "$1" "$O/src_$1"
}
pkg rule "$R"; C=.lake/build/bin/check; F=0
run() { # run NAME CMD : not in a pipe, F would be lost
  echo "== $1"; shift; if ! env "$@" > "$O/run.out" 2>&1; then echo "FAIL"; F=1; fi; }
run "dense" CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d1" "$SEED" "$N" $((N / 6)); head -40 "$O/run.out"
run "mostly plain numbers" NUMS=1 CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d2" "$SEED" "$N" $((N / 6)); head -40 "$O/run.out"
run "order" MODE=order CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d3" "$SEED" "$N" $((N / 6)); head -40 "$O/run.out"
run "[] in a branch" MODE=nil CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d7" "$SEED" "$N"; head -40 "$O/run.out"
run "numbers with a type" TYPED=1 CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d8" "$SEED" "$N"; head -40 "$O/run.out"
run "numbers with a type, order" TYPED=1 MODE=order CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d9" "$SEED" "$N"; head -40 "$O/run.out"
run "attacks" CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d4" "$H/attacks.txt"; cp "$O/run.out" "$O/attacks.out"
echo "$(grep -c '^nano .*Lean ' "$O/attacks.out") programs, $(grep -c '^nano ok .*Lean ok' "$O/attacks.out") accepted by both"; grep '^nano ok .*Lean REJ' "$O/attacks.out" || true
python3 - "$H/attacks_strictgaps.txt" "$O/sg.txt" <<'PY'
import sys
P = """def h (c : UInt64) : UInt64 := c + 1
def h2 (c d : UInt64) : UInt64 := c + d
def pr (p : UInt64 × UInt64) : UInt64 := let (c, d) := p; c + d
def lp : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => lp n (a + 3)
def g (a : UInt64) (b : UInt64) : UInt64 :=
  %s
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))"""
b = [l.rstrip("\n").split(" ", 2)[2] for l in open(sys.argv[1]) if not l.startswith("#")]; assert len(b) > 200
LONG = "lp 18446744073709551616 a"   # valid Lean, but Lean would run 2^64 steps of the loop; nano refuses the number
assert b.count(LONG) == 1; b.remove(LONG)
open(sys.argv[2], "w").write("\n====\n".join(P % x for x in b))
PY
run "attacks of STRICT-GAPS" CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d6" "$O/sg.txt"
echo "$(grep -c '^nano .*Lean ' "$O/run.out") programs, $(grep -c '^nano ok .*Lean ok' "$O/run.out") accepted by both"; grep '^nano ok .*Lean REJ' "$O/run.out" || true
run "typed lets and blocks, every combination" python3 "$H/grid.py" "$O/rule/$C" "$O/grid"; cat "$O/run.out"
run "random blocks in lets" python3 "$H/blk.py" "$O/rule/$C" "$O/blk" "$SEED" "$N"; head -40 "$O/run.out"
run "loops, a match on the counter" python3 "$H/../counter/ctr_fuzz.py" "$O/rule/$C" "$O/ctr" "$SEED" "$N"; head -40 "$O/run.out"
run "Nat parameters and results, hand-made rows" CODE=1 python3 "$H/../../nat3/rows3a.py" "$O/rule/$C" "$O/nat_rows"; tail -40 "$O/run.out"
run "Nat parameters and results, random" CODE=1 python3 "$H/../../nat3/fuzz3a.py" "$O/rule/$C" "$O/nat_fuzz" "$SEED" "$N"; tail -40 "$O/run.out"
run "+ - * / % on Nat, random" python3 "$H/../../nat4/fuzz4.py" "$O/rule/$C" "$O/nat4" "$SEED" "$N"; tail -40 "$O/run.out"
CHECK="$O/rule/$C" python3 "$H/dense.py" "$O/d5" "$H/../fuzz/feat_hand/base_gaps.txt" > "$O/gaps.out" || true
G=$(python3 -c 'import sys; print(sum(1 for b in open(sys.argv[1]).read().split("\n====\n") if b.strip()))' "$H/../fuzz/feat_hand/base_gaps.txt")
if [ "$G" -lt 1 ] || [ "$(grep -c "^nano" "$O/gaps.out")" -lt "$G" ]; then echo "FAIL base_gaps.txt: $G programs, verdicts for $(grep -c '^nano' "$O/gaps.out")"; F=1; fi   # a crash is not a refusal
if grep -q '^nano ok' "$O/gaps.out"; then echo "FAIL base_gaps.txt: accepted:"; grep '^nano ok' "$O/gaps.out"; F=1; else echo "== base_gaps: $(grep -c '^nano' "$O/gaps.out") programs, all refused"; fi
selftest() { # selftest NAME MODE [TYPED]
  local l; TYPED=${3:-} MODE=$2 PLANT=1 CHECK="$O/$1/$C" python3 "$H/dense.py" "$O/p_$1" "$SEED" 1000 > "$O/p_$1.out" 2>&1 || true; l=$(head -1 "$O/p_$1.out"); echo "== planted mistake \`$1\`: $l"
  [[ $l =~ wrong\ accepts\ ([0-9]+) ]] && [ "${BASH_REMATCH[1]}" -ge 5 ] || { echo "FAIL: mode ${2:-dense} does not find the planted mistake \`$1\`"; F=1; }
}
plant event 'if x = .num ∨ p = .ar then none' 'if p = .ar then none'; selftest event dense
plant order '| _, _ => if ev then none else some .um' '| _, _ => some .um'; selftest order order
plant nil ' && (br f v).any known' ''; selftest nil nil
plant cast 'r1.take 3 = [8, 35, z] then some (n, IDK' 'r1.take 3 = [8, 35, z] then some (n, IDN' Nano/Lexer/AscSpec.lean; selftest cast order 1
plant open ': Bool := p.all fun d => (nodes f d.body).all (openN f p)' ': Bool := true || p.all fun d => (nodes f d.body).all (openN f p)'
if PLANT=1 EVERY=11 python3 "$H/grid.py" "$O/open/$C" "$O/p_open" > "$O/p_open.out" 2>&1; then echo "FAIL: grid.py does not find the planted mistake \`open\`"; F=1; fi
grep -q "wrong accepts [1-9]" "$O/p_open.out" || { echo "FAIL: grid.py stopped for another reason"; tail -5 "$O/p_open.out"; F=1; }; echo "== planted mistake \`open\`: $(head -1 "$O/p_open.out")"
plant occ 'if ts.length ≤ k then false else' 'if true then false else' Nano/Lexer/CtrSpec.lean
if python3 "$H/../counter/ctr_fuzz.py" "$O/occ/$C" "$O/p_occ" "$SEED" 1000 > "$O/p_occ.out" 2>&1; then echo "FAIL: ctr_fuzz.py does not find the planted mistake \`occ\`"; F=1; fi
grep -q "wrong accepts [1-9]" "$O/p_occ.out" || { echo "FAIL: ctr_fuzz.py stopped for another reason"; tail -5 "$O/p_occ.out"; F=1; }; echo "== planted mistake \`occ\`: $(head -1 "$O/p_occ.out")"
natplant() { # natplant NAME OLD NEW [FILE [PROGRAMS]] : a mistake in the parser's types; the rows and the random programs must both find it.  (Not as a wrong accept: the term
  # writer checks the types again and refuses, stage `emit`)
  plant "$1" "$2" "$3" "${4:-Nano/Parser/ParSpec.lean}"
  if python3 "$H/../../nat3/rows3a.py" "$O/$1/$C" "$O/p_$1r" > "$O/p_$1r.out" 2>&1; then echo "FAIL: rows3a.py does not find the planted mistake \`$1\`"; F=1; fi
  grep -Eq "WRONG ACCEPT|verdict emit, expected parse" "$O/p_$1r.out" || { echo "FAIL: rows3a.py stopped for another reason"; tail -5 "$O/p_$1r.out"; F=1; }
  if python3 "$H/../../nat3/fuzz3a.py" "$O/$1/$C" "$O/p_$1f" "$SEED" "${5:-3000}" > "$O/p_$1f.out" 2>&1; then echo "FAIL: fuzz3a.py does not find the planted mistake \`$1\`"; F=1; fi
  grep -Eq "wrong accepts [1-9]|disagree [1-9]" "$O/p_$1f.out" || { echo "FAIL: fuzz3a.py stopped for another reason"; tail -5 "$O/p_$1f.out"; F=1; }; echo "== planted mistake \`$1\`: $(tail -1 "$O/p_$1r.out"); $(head -1 "$O/p_$1f.out" | grep -o "wrong accepts.*")"
}
natplant mix '  | .sh s, .s t => s == t' '  | .sh s, .s t => s == t || (s == .uw && t == .nt)'
natplant late '| .lit => some .nt | .s .big' '| .lit => some .uw | .s .big'
natplant pred '    | some (slot, .fuel) => some (.loc slot 1, .s .nt, r, nx)' '    | some (slot, .fuel) => some (.loc slot 1, .s .uw, r, nx)'
T=$'              match findEnv cx.env fn with\n              | some (_, .fuel) =>\n                (pArgs f cx (sps.drop cx.sj) r1 nx0).'
natplant cnt "${T}bind" "${T/(_, .fuel)/(_, .fuel) | some (_, .sh .nt)}bind"
natplant ann '38, 0, 6, 14, 1, 97, 0, 8, 35, 7, 8, 35, 9' '38, 0, 6, 14, 1, 97, 0, 8, 3, 7, 8, 3, 9' Nano/Lexer/AscSpec.lean 6000   # `let x : Nat := E` takes a UInt64; rare in the random programs: 16 of 13000 show it
mkdir -p "$O/terms"; DUMP="$O/terms" DUMP_GEN=1 python3 Testing/nano/expr/terms.py fast "$O/terms_out"
run "B2.bin accepts only what emitXs accepts" python3 "$H/accept.py" "$O/acc" "$O/rule/$C" "$O/terms" "$O"/d[1-6]; cat "$O/run.out"
plant strict '| _, _ => if ev then none else some .um' '| _, _ => none'
if python3 "$H/accept.py" "$O/acc" "$O/strict/$C" "$O/d3" > "$O/p_strict.out" 2>&1; then echo "FAIL: accept.py does not report a rule that is too strict"; F=1; else echo "== planted mistake \`strict\`: $(head -1 "$O/p_strict.out")"; fi
grep -q "only the compiler accepts [1-9]" "$O/p_strict.out" || { echo "FAIL: accept.py stopped for another reason"; tail -5 "$O/p_strict.out"; F=1; }
[ "$F" = 0 ] && echo "numrule: OK" || { echo "numrule: FAILED"; exit 1; }
