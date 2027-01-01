#!/usr/bin/env bash
# Two checks of Box/Program.lean. Run after `lake build Box`.
# 1. Each planted mistake in the program must break the proof (Box/Nano.lean).
# 2. TEST, not proof: nano's compiled code gives the bytes that the Lean function gives.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); cp Box/Program.lean "$W/keep"; trap 'cp "$W/keep" Box/Program.lean; rm -rf "$W"' EXIT
planted() { # $1: a sed command
  cp "$W/keep" Box/Program.lean; sed -i "$1" Box/Program.lean
  ! cmp -s "$W/keep" Box/Program.lean || { echo "nothing planted: $1"; exit 1; }
  ! lake build Box.Nano > "$W/log" 2>&1 || { echo "NOT REFUSED: $1"; exit 1; }
  grep -q "error: Box/Nano.lean" "$W/log" || { echo "failed elsewhere: $1"; cat "$W/log"; exit 1; }
  echo "refused: $1"; }
planted 's/b - w8 x p < w8 x (p + 8)/b - w8 x p <= w8 x (p + 8)/'          # one block too many
planted 's/if has (len. x) x p k b == 0 then/if k == 0 then/'              # rights not looked at
planted 's/n <= w8 x 8 \&\& a - w8 x 0 <= w8 x 8 - n/a - w8 x 0 <= w8 x 8/' # buffer past the window
planted 's/blk x 440 (w8 x 24) 2/blk x 440 (w8 x 24 + w8 x 32) 2/'          # may read what it may write
cp "$W/keep" Box/Program.lean; lake build Box > "$W/log" 2>&1

V=$PWD/../nano/v2self
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
sed '/^import/d' Box/Program.lean > "$W/p.lean"
"$W/nanorun" "$V/B2.bin" "$W/p.lean" "$W/p.rv" 1024 2> "$W/log"
cat > "$W/cases.py" <<'PY'
import random, struct, sys
random.seed(1); d = sys.argv[1]
edge = [0, 1, 2, 7, 8, 9, 99, 100, 511, 512, 513, 4095, 4096, 0x80400000, 2**64-1, 2**64-512]
def v(): return (random.choice(edge) + random.choice([-1, 0, 1])) % 2**64
for i in range(400):
    r = [(v(), random.choice([0, 1, 2, 50])) for _ in range(random.randrange(3))]
    w = [(v(), random.choice([0, 1, 2, 50])) for _ in range(random.randrange(3))]
    blocks = random.choice([100, v()])
    call = [random.choice([93, 64, 0x10000, 0x10001, 5]), random.choice([1, v()]),
            random.choice([0x80400000 + random.choice([0, 3584, 3585]), v()]), v()]
    if i % 2:  # a request that is likely to be allowed, or just beside it
        r, w = [(7, 2)], [(9, 1)]
        n, near = random.choice([(0x10000, [6, 7, 8, 9]), (0x10001, [8, 9, 10])])
        call = [n, random.choice(near), 0x80400000 + random.choice([0, 512, 3584, 3585]), 0]
        if i % 4 == 1: call = [64, 1, 0x80400000 + random.choice([0, 4000]), random.choice([5, 96, 97, 513])]
        blocks = random.choice([9, 100])
    regs = [v() for j in range(50)]
    regs[17], regs[10], regs[11], regs[12] = call
    ws = [0x80400000, 4096, blocks, len(r), len(w)] + regs + [x for p in r + w for x in p]
    open(f"{d}/{i}.in", "wb").write(struct.pack(f"<{len(ws)}Q", *ws))
PY
python3 -I "$W/cases.py" "$W"
printf 'import Box.Program\ndef main : IO Unit := do\n  for i in [0:400] do\n    let x ← IO.FS.readBinFile s!"%s/{i}.in"\n    IO.FS.writeBinFile s!"%s/{i}.lean" ⟨(m x.data.toList).toArray⟩\n#eval main\n' "$W" "$W" > "$W/run.lean"
lake env lean "$W/run.lean"
kinds=
for i in $(seq 0 399); do
  "$W/nanorun" "$W/p.rv" "$W/$i.in" "$W/$i.out" 1024 2> "$W/log"
  cmp "$W/$i.out" "$W/$i.lean"
  kinds="$kinds $(od -An -tu8 -N8 "$W/$i.out" | tr -d ' ')"
done
echo "400 cases, compiled code = Lean; cases by kind (0 answer 1 print 2 read 3 write 4 stop):"
echo $kinds | tr ' ' '\n' | sort | uniq -c
