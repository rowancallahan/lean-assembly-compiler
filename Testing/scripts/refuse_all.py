#!/usr/bin/env python3
"""refuse_all.py GATE OUT [NAME..] : does a test notice a compiler that refuses EVERYTHING?  UNPROVEN test glue.
A refusal is status 0 and length 0.  A test that takes it for the right answer of a program, or for "both refuse", can pass with such a compiler.  OUT/t is a copy of the tree
whose compilers (RISC-V, and the two ARM ones) end at once with status 0 and length 0.  Every command of TABLE runs there and must FAIL, in time, with its pattern in what it prints:
so it fails because programs are refused and not for a missing file.  GATE: the folder of a run of main_checks.sh with the steps selfhost, crossnative, enumnative, optionnative,
lists, structnative and texts (its checkers and programs are used, copied to OUT/g)."""
import os, re, shutil, struct, subprocess, sys
from multiprocessing.pool import ThreadPool
R = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/../.."); G, O = map(os.path.abspath, sys.argv[1:3]); T, g = O + "/t", O + "/g"; V = "Testing/nano/v2self"
TABLE = r"""
crossnative/cross.py | nano accepts 0,(.|\n)*too few accepted | python3 Testing/nano/crossnative/cross.py $G/crossnative/ck/.lake/build/bin/check $g/nanorun $g/cross 1 200
enumnative/binary.py | accepted | python3 Testing/nano/enumnative/binary.py $G/enumnative/check/.lake/build/bin/check $G/enumnative/code/.lake/build/bin/code $g/nanorun $g/natural
enumeq/clash.py | . | python3 Testing/nano/enumeq/clash.py $g/nanorun $g/clash
optionnative/many.py | . | python3 Testing/nano/optionnative/many.py $V/B2.bin $g/nanorun $g/many
front.py | . | python3 Testing/scripts/front.py $g/nanorun $V/B2.bin $g/front $g/natural
readbuilt/fuzz.py cases | 'wanted', 'same', 'got', 'valid' | python3 Testing/nano/readbuilt/fuzz.py $g/nanorun $V/B2.bin $g/rb 0 0
readbuilt/fuzz.py random | . | python3 Testing/nano/readbuilt/fuzz.py $g/nanorun $V/B2.bin $g/rbf 60 1
readbuilt/programs.py | . | python3 Testing/nano/readbuilt/programs.py $g/nanorun $V/B2.bin $g/rbp 5
structnative/chk.py | DISAGREE | OUT=$g/struct python3 Testing/nano/structnative/chk.py
texts/texts.py | . | python3 Testing/nano/texts/texts.py $G/texts/check/.lake/build/bin/check $g/texts $g/nanorun $V/B2.bin
deadarm.py | . | python3 Testing/nano/deadarm/deadarm.py $g/nanorun $V/B2.bin $g/deadarm 0
memory/free/build.py | . | python3 Testing/nano/memory/free/build.py $g/free
memory/byhand/test.py | . | mkdir -p $g/byhand; cp $V/B2.bin $g/byhand/; python3 Testing/nano/memory/byhand/test.py $g/byhand
memory/room/test.py | . | N=3 python3 Testing/nano/memory/room/test.py $g/room
memory/grow/test.py | . | python3 Testing/nano/memory/grow/test.py $g/grow
own/pass.py | . | python3 $V/own/pass.py $g/bin 1 20
why/test.py | . | python3 Testing/nano/why/test.py $g/why
stages.py | . | python3 $V/stage/stages.py check $g/stages
listparam/run.py | rejects, expected | python3 Testing/nano/listparam/run.py
refused.sh | . | $V/run/refused.sh $g/refused
runcode.py --selftest | . | python3 $V/run/runcode.py --selftest
syntax_regress.py | . | python3 $V/fuzz/syntax_regress.py
alias_regress.sh | . | $V/fuzz/alias_regress.sh $g/alias
scalar_free_regress.sh | . | $V/fuzz/scalar_free_regress.sh $g/scalar
def_cap.py | . | python3 $V/parcap/def_cap.py $g/def_cap
cap_regress.py | . | mkdir -p $g/cap; python3 $V/parcap/cap_regress.py $G/gate/fp/B1 $V/B2.bin $g/cap
validate.py | . | python3 $V/run/validate.py $g/nanorun
run/fuzz/stress.py | DIFF | sh $V/run/fuzz/build.sh $V $g/stress && python3 $V/run/fuzz/stress.py $V $g/stress
run/fuzz/fuzz.py | . | sh $V/run/fuzz/build.sh $V $g/shimf && python3 $V/run/fuzz/fuzz.py $V $g/shimf 10 1
run_examples.sh | REJECTED | NOSEM=1 $V/examples/run_examples.sh
run_syntax.sh | . | $V/examples_syntax/run_syntax.sh
test_arm.sh | . | $V/arm/test_arm.sh
cross_check.sh | . | $V/arm/cross_check.sh
fuzz_arith.py | . | python3 $V/arm/fuzz/fuzz_arith.py $g/fa 1 10
fuzz_arm.py | . | python3 $V/arm/fuzz/fuzz_arm.py $g/farm 0/1 20
armfuzz.py | . | python3 $V/fuzz/armfuzz.py 1 20 $g/armfuzz
fuzz_native.py | accepts | NA=$g/bin FAM=gen python3 $V/native_arm/fuzz_native.py 1 24 $g/fn
fuzz_native.py arith | accepts | NA=$g/bin FAM=arith python3 $V/native_arm/fuzz_native.py 1 24 $g/fna
feat_fuzz.py | . | python3 $V/fuzz/feat_fuzz.py $g/bin 1 20 cmp
nanofuzz.py | . | python3 $V/fuzz/nanofuzz.py 1 20 $g/nanofuzz
type_place.py | . | STEP=400 python3 $V/fuzz/type_place.py $g/tp
fuzz_syntax.py | . | for x in new main; do cp $g/bin/B2.bin $g/bin/B2_$x.bin; cp $g/bin/GA_arm.bin $g/bin/GA_$x.bin; done; python3 $V/fuzz/fuzz_syntax.py $g/bin 1 20 20
prec_fuzz.py | . | python3 $V/fuzz/prec_fuzz.py $g/bin 1 20
layout_probe.py | . | python3 $V/fuzz/layout_probe.py $g/bin
widen_probe.py | . | python3 $V/fuzz/widen_probe.py $g/bin
letnl_probe.py | . | python3 $V/fuzz/letnl_probe.py $g/bin
match_probe.py | . | python3 $V/fuzz/match_probe.py $g/bin 1
cmp_probe.py | . | python3 $V/fuzz/cmp_probe.py $g/bin
kw_probe.py | . | python3 $V/fuzz/kw_probe.py $g/bin
extra_probe.py | GAP | python3 Testing/notes/nn_triage/extra_probe.py $g/bin $g/extra
amount_probe.py | . | python3 Testing/nano/varshift/amount_probe.py $g/amount 9
run_kernels.py | . | TARGETS=rv python3 Testing/programs/kernels/run_kernels.py $g/kernels
run_cleanstop.py | . | python3 Testing/programs/cleanstop/run_cleanstop.py $g/cleanstop
accept_cmp.py | . | python3 Testing/scripts/accept_cmp.py $g/nanorun $R/$V/B2.bin $V/B2.bin $g/natural
speed.py | . | python3 Testing/bench/nano-compile/speed.py $g/nanorun
run_bench.sh | . | Testing/bench/nano-compile/run_bench.sh
test_jx86.sh | . | $V/native_x86/test_jx86.sh $g/jx86
test_jarm.sh | B2 rejects the translator | $V/native_arm/test_jarm.sh
test_native.sh | nano: program refused | $V/native_arm/test_native.sh $g/tn
self_x_pad.sh | nano: program refused | $V/parcap/self_x_pad.sh $g/pad
"""
L = [[x.strip() for x in l.split(" | ", 2)] for l in TABLE.strip().split("\n")]; names = [n for n, _, _ in L]; assert len(set(names)) == len(L)
want = sys.argv[3:] or names; assert set(want) <= set(names), set(want) - set(names)
def sh(c): subprocess.run(c, shell=True, check=True, cwd=R)
shutil.rmtree(O, ignore_errors=True); os.makedirs(T); os.makedirs(g + "/bin"); os.symlink(os.path.dirname(R) + "/deps", O + "/deps")
sh(f"git ls-files -co --exclude-standard Testing | tar cf - -T - | tar xf - -C {T}")
for d in os.listdir(R):
    if d not in ("Testing", ".git"): os.symlink(f"{R}/{d}", f"{T}/{d}")
def plant(f, *words):
    b = open(f"{T}/{f}", "rb").read(); w = struct.pack(f"<{len(words)}I", *words); assert len(b) > 500000; open(f"{T}/{f}", "wb").write(w + b[len(w):])
plant(V + "/B2.bin", 0x00000513, 0x00000593, 0x00008067)                                           # li a0, 0; li a1, 0; ret
for f in ("arm/B2_arm.bin", "native_arm/GA_arm.bin"): plant(f"{V}/{f}", 0xD2800000, 0xD2800001, 0xD65F03C0)     # mov x0, 0; mov x1, 0; ret
sh(f"cc -O2 {V}/run/nanorun.c -o {g}/nanorun; cp {T}/{V}/B2.bin {T}/{V}/native_arm/GA_arm.bin {G}/gate/na/shim_rv {G}/gate/na/shim_arm {g}/bin/; cp {g}/bin/B2.bin {g}/bin/GA_rv.bin")
shutil.copytree(G + "/optionnative/natural", g + "/natural"); shutil.copytree(G + "/optionnative/attack", g + "/front"); os.makedirs(g + "/struct")
for f in os.listdir(G + "/structnative"):
    if os.path.isfile(f"{G}/structnative/{f}") and os.access(f"{G}/structnative/{f}", os.X_OK): os.symlink(f"{G}/structnative/{f}", f"{g}/struct/{f}")
env = {**os.environ, "G": G, "g": g, "V": V, "R": R}; env.pop("NANO_ACCEPTED", None)
def one(l):
    n, p, c = l; f = f"{O}/{re.sub(r'[^A-Za-z0-9.]+', '_', n)}.log"
    with open(f, "wb") as h: r = subprocess.run(["timeout", "600", "bash", "-euo", "pipefail", "-c", c], stdout=h, stderr=subprocess.STDOUT, cwd=T, env=env).returncode
    t = open(f, errors="replace").read(); last = (t.strip().split("\n") or [""])[-1][:170]
    ok = r not in (0, 77, 124, 126, 127) and bool(re.search(p, t, re.M)) and not re.search("No such file or directory|ModuleNotFoundError|usage:|IndexError|SyntaxError|package directory not found|No module named", t)
    print(f"{'fails, right' if ok else 'BLIND' if r == 0 else 'OTHER REASON'} | {n} | exit {r} | {last}", flush=True); return ok
with ThreadPool(int(os.environ.get("JOBS", "2"))) as p: res = p.map(one, [l for l in L if l[0] in want], 1)
print(f"refuse_all: {sum(res)} of {len(res)} tests notice a compiler that refuses everything"); sys.exit(not all(res))
