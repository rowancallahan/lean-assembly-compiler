#!/usr/bin/env bash
# layout_probe.sh : Lean's offside (layout) rules vs nano.  Each probe is compiled by B2 (RV, qemu) and elaborated by
# Lean; "GAP" = nano accepts what Lean rejects (a strictness bug).  Prints one line per probe; exit 1 on any GAP.
# Needs qemu-riscv64, riscv64-linux-gnu-gcc, Lean (elan).  Survey for the LAYOUT job (G5_DESIGN.md §16).
set -uo pipefail
R=$(cd "$(dirname "$0")/../../../.." && pwd); cd "$R"; T=$(mktemp -d); V=Testing/nano/v2self
riscv64-linux-gnu-gcc -O2 -static $V/run/shim/shim_rv.c -o $T/shim_rv
M='def m ( x : List UInt8 ) : List UInt8 := put [ ] ( g ( rd x 0 ) )'
i=0; gaps=0
probe() {
  i=$((i+1)); printf '%s' "$2" > $T/p$i.src
  printf 'import Nano.Main.Prelude\nnamespace P%s\n%s\nend P%s\n' $i "$2" $i > $T/p$i.lean
  L=$(lake env lean $T/p$i.lean 2>&1 | grep -c "error"); N=$(qemu-riscv64 $T/shim_rv $V/B2.bin < $T/p$i.src 2>/dev/null | wc -c)
  [ "$L" -gt 0 ] && L=REJ || L=ok; [ "$N" -gt 0 ] && N=ok || N=REJ
  f=""; [ $L = REJ ] && [ $N = ok ] && { f="  <== GAP"; gaps=$((gaps+1)); }
  echo "lean=$L nano=$N :: $1$f"
}
H='def h ( a : UInt64 ) : UInt64 := a'
probe "R2 arm | left of first |"       "$(printf 'def g ( a : UInt64 ) : UInt64 := match a with | 1 => 2\n | _ => 3\n\n%s\n' "$M")"
probe "R1 arm | at col 0"              "$(printf 'def g ( a : UInt64 ) : UInt64 :=\n  match a with\n  | 1 => 2\n| _ => 3\n\n%s\n' "$M")"
probe "R2 arm inside parens, left"     "$(printf 'def g ( a : UInt64 ) : UInt64 := ( match a with   | 1 => 2\n | _ => 3 )\n\n%s\n' "$M")"
probe "R2 nested match arms"           "$(printf 'def g ( a : UInt64 ) : UInt64 := match a with | 1 => ( match a with | 2 => 2\n | _ => 4 ) | _ => 3\n\n%s\n' "$M")"
probe "R1 arm rhs at col 0"            "$(printf 'def g ( a : UInt64 ) : UInt64 := match a with | 1 =>\n2 | _ => 3\n\n%s\n' "$M")"
probe "R1 app arg at col 0"            "$(printf '%s\n\ndef g ( a : UInt64 ) : UInt64 := h\na\n\n%s\n' "$H" "$M")"
probe "R1 app arg at an indented def's col" "$(printf '  %s\n\n  def g ( a : UInt64 ) : UInt64 := h\n  a\n\n%s\n' "$H" "$M")"
probe "R1 prim arg at col 0"           "$(printf 'def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [ ]\n( g ( rd x 0 ) )\n')"
# Lean accepts these; R1 would reject them (narrower, no existing program does it)
probe "ok: operator at col 0"          "$(printf 'def g ( a : UInt64 ) : UInt64 := a\n+ 1\n\n%s\n' "$M")"
probe "ok: else at col 0"              "$(printf 'def g ( a : UInt64 ) : UInt64 := if a < 1 then 2\nelse 3\n\n%s\n' "$M")"
probe "ok: fuel-def arm at col 0"      "$(printf 'def f : Nat → UInt64 → UInt64\n| 0 , a => a\n| n + 1 , a => f n a\n\ndef g ( a : UInt64 ) : UInt64 := f 3 a\n\n%s\n' "$M")"
probe "ok: app arg col 0 inside parens" "$(printf '%s\n\ndef g ( a : UInt64 ) : UInt64 := ( h\na )\n\n%s\n' "$H" "$M")"
probe "ok: arm | right of first"       "$(printf 'def g ( a : UInt64 ) : UInt64 := match a with\n | 1 => 2\n   | _ => 3\n\n%s\n' "$M")"
echo "layout_probe: $i probes, $gaps GAP"; [ $gaps = 0 ]
