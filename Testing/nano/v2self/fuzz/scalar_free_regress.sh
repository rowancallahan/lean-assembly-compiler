#!/usr/bin/env bash
# scalar_free_regress.sh [WORKDIR]: regression for Testing/notes/SCALAR_FREE.md (UNPROVEN glue around B2.bin).
# alias/fresh2 (BSIZE of a call on two fresh buffers) and alias/loopfree (BGET of a call on a fresh buffer), one per
# loop step: a BSIZE / BGET with a non-LOCAL operand restores the heap top, so the memory a run needs does not grow
# with n. Checked: status 0 and Lean's output at n = 1, 16, 1000, 100000
#   RISC-V: nanorun at 64 MiB of work memory (three 16 MiB buffers live at most: the output and the two in flight);
#   RISC-V: qemu-riscv64 + shim_rv; ARM: rv2arm translation on qemu-aarch64 + shim_arm; native ARM: GA_arm;
#   x86-64: the J -> x86-64 translator (native, x86-64 hosts only; else reported as skipped).
# Before SCALAR_FREE: fresh2 gave status -12 from n = 16 at 512 MiB (Testing/notes/ALIAS_BUG.md).
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); V=$D/..; W=${1:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
fail() { echo "FAIL: $*"; exit 1; }
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
riscv64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_rv.c" -o "$W/shim_rv"
QA=$(command -v qemu-aarch64-static || command -v qemu-aarch64); QR=$(command -v qemu-riscv64-static || command -v qemu-riscv64)
[ "$V/arm/shim_arm" -nt "$V/run/shim/shim_arm.c" ] || aarch64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_arm.c" -o "$V/arm/shim_arm"
X86=0; if [ "$(uname -m)" = x86_64 ]; then X86=1; cc -O2 "$V/run/shim/shim_x86.c" -o "$W/shim_x86"
  python3 "$V/native_x86/build_jx86.py" > /dev/null
  "$W/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$W/jx86.bin" > /dev/null 2>&1 || true
  [ -s "$W/jx86.bin" ] || fail "B2 rejects the x86 translator"; fi
st() { sed -n 's/.*\(a0 =\|status\) \(-*[0-9]*\).*/\2/p' | head -1; }
for p in fresh2 loopfree; do
  grep -v '^--' "$D/alias/$p.lean" > "$W/$p.src"; rm -f "$W/$p.rv"
  "$W/nanorun" "$V/B2.bin" "$W/$p.src" "$W/$p.rv" > /dev/null 2>&1 || true; [ -s "$W/$p.rv" ] || fail "B2 rejects $p"
  "$V/arm/rv2arm.sh" "$W/$p.rv" > "$W/$p.arm"
  "$V/native_arm/compile.sh" "$D/alias/$p.lean" > "$W/$p.a64"
  [ $X86 = 0 ] || { "$W/nanorun" "$W/jx86.bin" "$W/$p.rv" "$W/$p.x86" > /dev/null 2>&1 || true; [ -s "$W/$p.x86" ] || fail "x86 translator rejects $p"; }
  for n in 1 16 1000 100000; do
    head -c $n /dev/zero > "$W/in"
    if [ $p = fresh2 ]; then want=$((2 * n % 256)); else want=$((n % 256)); fi
    rm -f "$W/o"; s=$("$W/nanorun" "$W/$p.rv" "$W/in" "$W/o" 64 2>&1 | st)
    [ "$s" = 0 ] && [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $want ] || fail "$p n=$n nanorun 64 MiB: status $s"
    s=$("$QR" "$W/shim_rv" "$W/$p.rv" < "$W/in" 2>&1 > "$W/o" | st)
    [ "$s" = 0 ] && [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $want ] || fail "$p n=$n qemu-riscv64: status $s"
    s=$("$QA" "$V/arm/shim_arm" "$W/$p.arm" < "$W/in" 2>&1 > "$W/o" | st)
    [ "$s" = 0 ] && [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $want ] || fail "$p n=$n rv2arm on qemu-aarch64: status $s"
    s=$("$QA" "$V/native_arm/shim_arm" "$W/$p.a64" < "$W/in" 2>&1 > "$W/o" | st)
    [ "$s" = 0 ] && [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $want ] || fail "$p n=$n native ARM: status $s"
    if [ $X86 = 1 ]; then s=$("$W/shim_x86" "$W/$p.x86" < "$W/in" 2>&1 > "$W/o" | st)
      [ "$s" = 0 ] && [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $want ] || fail "$p n=$n x86-64: status $s"; fi
  done
  echo "PASS $p: n = 1, 16, 1000, 100000 -> status 0 and Lean's output (nanorun 64 MiB, qemu RISC-V, rv2arm ARM, native ARM$([ $X86 = 1 ] && echo ', x86-64 native'))"
done
echo "scalar_free_regress: all PASS"
