#!/bin/bash
# TRIAL: code.sh riscv|arm|x86 USER.lean [OUTDIR]: for small programs (up to about 1,000 bytes of nano text): the theorem about the user's own `m` on the real machine model, about the
# literal bytes of OUTDIR/USER.bin. As ../join/join.sh, without its hypothesis `compiled`: Lean's kernel evaluates nano's compile function on the text
# (README.md). Needs `lake build` in ../join/riscv, arm or x86. MAXKB: memory for the evaluation (default: 80 % of what is free). Exit 4: too big for it.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); [ $# -ge 2 ] || { echo "usage: code.sh riscv|arm|x86 USER.lean [OUTDIR]" >&2; exit 2; }
T=$1; U=$(readlink -f "$2"); N=$(basename "$U" .lean); O=${3:-$PWD/$N.$T}; mkdir -p "$O"; O=$(readlink -f "$O"); R=$H/../../..
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$H/../lean-toolchain")}   # in a folder without lean-toolchain elan would take the machine's default Lean, or none
case $T in riscv) MODS="PT CE" CE=CE THM=NanoMain.C_correctLO COMP=compileC PER=11000;; arm) MODS="PT CE CE70 CEarm" CE=CEarm THM=Proven.Apc.Blocks.C_correct_native_release_armDM COMP=compileNano PER=12500;;
  x86) MODS="PT CE CE70 CEx86" CE=CEx86 THM=X86K.C_correct_release_x86K COMP=X86K.compileNanoX86 PER=14500;; *) echo "usage: code.sh riscv|arm|x86 USER.lean [OUTDIR]" >&2; exit 2;; esac
# the text, the theorem for the compile function's result, the RISC-V file N.bin, which is run on 50 inputs
NORUN= "$H/../join/join.sh" "$T" "$U" "$O" > "$O/join.out"
B=$(stat -c %s "$O/$N.nano"); NEED=$((700000 + B * PER)); FREE=$(awk '/MemAvailable/ {print int($2 * 0.8)}' /proc/meminfo); MAX=${MAXKB:-$FREE}
if [ "$NEED" -gt "$MAX" ]; then
  echo "code.sh: $2 is too big: evaluating nano's compiler on its text ($B bytes) in Lean's kernel needs about $((NEED / 1000000)) GB, and $((MAX / 1000000)) GB may be used. join.sh gives the theorem with the hypothesis \`compiled\`" >&2; exit 4
fi
# the parser on a tree, and the general theorems: compiled once per version of their sources
D=$H/../../../../deps; J=$H/../join/$T/.lake
LIB=$J/build/lib/lean:$D/sail-riscv-lean-435/.lake/build/lib/lean:$J/packages/Sail/.lake/build/lib/lean:$D/code-verification/arm64-semantics/Arm64/.lake/build/lib/lean:$D/kraken/.lake/build/lib/lean
G=$J/compiled/$(cat "$H"/{gen.py,CE*} "$R"/Nano/{Parser/Par1,Codegen/Gen,Codegen/JArm,Codegen/JArmTop,Main/SemDefs,Main/Compile}.lean "$R"/Testing/x86/X86K/JX86*.lean | sha256sum | cut -c1-16)
S=$(lean --print-prefix)/lib/lean
if [ ! -f "$G/done" ]; then
  mkdir -p "$G"; cp "$H"/CE*.lean "$G/"; python3 "$H/gen.py" "$G/PT.lean" > /dev/null; cd "$G"
  for m in $MODS; do LEAN_PATH=$LIB:.:$S lean --tstack=400000 -DmaxHeartbeats=2000000 -DmaxRecDepth=100000 -o $m.olean $m.lean > $m.log 2>&1 || { grep -A5 error $m.log >&2; echo "code.sh: $m.lean fails (a changed stage of nano's compiler?)" >&2; exit 1; }; done; touch done
fi
cd "$O"; export LEAN_PATH=$LIB:$G:.:$S
{ echo "import $CE"; echo "def tgt : CE.Tgt := CE.$T"; cat "$H/Mk.lean"; } > Mk.lean; lean --run Mk.lean "$N.nano" "C_$N" "$CE"
# the process is capped: address space = the allowed memory + 3 GB for the mapped library and the stack
(ulimit -v $((MAX + 3000000)); exec lean --tstack=400000 -DElab.async=false -o "C_$N.olean" "C_$N.lean") > code.log 2>&1 || {
  if grep -q "out of memory\|bad_alloc" code.log; then echo "code.sh: $2 is too big: the evaluation reached its limit of $((MAX / 1000000)) GB" >&2; exit 4; fi; cat code.log >&2; echo "FAIL: C_$N.lean" >&2; exit 1; }
# the program's theorems: those of join.sh, with the literal code for the variable `code` and `compiled` a theorem
python3 -I - "$N" "$COMP" > OnCode.lean <<'P'
import sys
n, comp = sys.argv[1:]; t = open('OnMachine.lean').read(); k = t.count('theorem m_on_')
def cut(a, b, c):
    global t
    assert t.count(a) == c, (a, t.count(a)); t = t.replace(a, b)
cut('(code : CompiledA) ', '', k); cut(f'    (compiled : {comp} (SrcC.mk nano.src) = some code)\n', '', k)
cut(f'import P_{n}\n', f'import P_{n}\nimport C_{n}\n', 1); cut(f'the code nano makes from `nano.src` (= {n}.nano) computes', 'the bytes `T.code` compute', 1)
cut('namespace NanoUser\n', f'''namespace NanoUser

/-- the bytes `T.code` (C_{n}.lean), with the work memory that nano's code asks for -/
noncomputable def code : CompiledA := ⟨T.code, 1, fun input => [.alloc (spaceC nano.src input)]⟩
theorem src_eq : nano.src = T.x := by decide +kernel
theorem compiled : {comp} (SrcC.mk nano.src) = some code := by unfold code; rw [src_eq]; exact T.compiled
''', 1)
print(t)
P
{ cat OnCode.lean; echo "#print axioms NanoUser.m_on_$T"; echo "#print axioms $THM"; } > ax2.lean
lean --tstack=400000 ax2.lean > ax2.log 2>&1 || { cat ax2.log >&2; echo "FAIL: OnCode.lean" >&2; exit 1; }
# the file against the literal in the checked source, and the axioms. RISC-V: N.bin is what B2.bin, run by nanorun, wrote; ARM, x86: the file is written here
python3 -I - "$N" "$T" "$THM" <<'P'
import re, sys
n, t, thm = sys.argv[1:]; m = re.findall(r'(?m)^def code : List UInt8 := \[([\d, ]*)\]$', open(f'C_{n}.lean').read()); assert len(m) == 1
b = bytes(int(x) for x in m[0].split(',')); f = f'{n}.bin' if t == 'riscv' else f'{n}.{t}.bin'
if t != 'riscv': open(f, 'wb').write(b)
assert open(f, 'rb').read() == b, f'{f} is not the byte list T.code of C_{n}.lean'
a = [set(x.replace('\n', ' ').replace(' ', '').split(',')) for x in re.findall(r"depends on axioms: \[(.*?)\]", open('ax2.log').read(), re.S)]; assert len(a) == 2, a
assert 'sorryAx' not in a[0] | a[1] and a[0] <= a[1], a[0] - a[1]
print(f"proved: NanoUser.m_on_{t}, about the {len(b)} bytes of {f}; axioms: {len(a[0])}, all of them used by nano's own theorem ({thm})")
P
sed -n '/^\/--/,$p' OnCode.lean
