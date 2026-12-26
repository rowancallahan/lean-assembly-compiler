#!/usr/bin/env python3
"""enum_fuzz.py WORKDIR [N] [SEED] : mutation fuzz of the enum PROTOTYPE vs REAL Lean.  Valid enum programs (a fixed
set) get 1-2 random token replacements / deletions / insertions from a pool of enum and scalar tokens; every mutant the
reference `EnumSpec.emitXsE` accepts must be accepted by Lean with the same `#eval m` outputs as its lowered text.
FAIL (exit 1) on GAP / MEANING / LOWERED (as enum_probe.py).  UNPROVEN test glue."""
import os, random, re, subprocess, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(__file__))
import enum_probe as E
W = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 400; SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 20261226
TYPES = ["Color", "Size", "UInt64", "Buf", "Color × UInt64"]
ATOMS = ["Color.red", "Color.green", "Color.blue", "Size.small", "Size.big", "1", "0", "c", "s", "a", "( rd x 0 )", "( pick a )",
         "( code c )", "bnew", "( c , a )", "( sz s c )", "( flp s )", "Color.pink", ".red", "( a + 1 )", "( if a < 1 then c else Color.red )"]
PATS = [".red", ".green", ".blue", ".small", ".big", "Color.red", "Color.blue", "Size.small", "Size.big", "_", "0", "1", "d"]
BASE = [
 E.B + "inductive Size where\n  | small | big\n\ndef sz ( s : Size ) ( c : Color ) : UInt64 :=\n  match s with\n  | .small => code c\n  | .big => code c + 100\n\n"
   + "def mix ( a : UInt64 ) ( s : Size ) : Color × UInt64 := let c := pick a ; if a < 1 then ( c , sz s c ) else ( Color.blue , a )\n\n"
   + E.M("let ( c , a ) := mix ( rd x 0 ) Size.big ; put ( put [] ( code c ) ) ( a + sz Size.small ( pick ( rd x 1 ) ) )"),
 E.B + "inductive Size where\n  | small | big\n\ndef flp ( s : Size ) : Size :=\n  match s with\n  | Size.small => Size.big\n  | _ => Size.small\n\n"
   + "def sz ( s : Size ) ( c : Color ) : UInt64 :=\n  match s with\n  | .small => code c\n  | .big => 7\n\n"
   + "def it : Nat → Color → Size → UInt64 → UInt64\n  | 0 , c , s , a => a + code c\n  | n + 1 , c , s , a => it n ( pick a ) ( flp s ) ( a + sz s c )\n\n"
   + E.M("put [] ( it 4 Color.red Size.small ( rd x 0 ) )"),
]
def mutant(rng):
    t = re.findall(r"\S+|\s+", rng.choice(BASE))
    for _ in range(rng.choice([1, 1, 1, 2])):
        cls = rng.choice([TYPES, ATOMS, ATOMS, PATS])
        if cls is PATS: idx = [i for i, w in enumerate(t) if i >= 2 and t[i - 2] == "|" and not w.isspace()]
        elif cls is TYPES: idx = [i for i, w in enumerate(t) if w in ("Color", "Size", "UInt64")]
        else: idx = [i for i, w in enumerate(t) if (w in ATOMS or w in ("x",) or w.isdigit()) and not (i >= 2 and t[i - 2] == "|")]
        if idx: t[rng.choice(idx)] = rng.choice(cls)
        if rng.random() < 0.25:   # any name or numeral token, binder positions included
            idx = [i for i, w in enumerate(t) if re.fullmatch(r"[A-Za-z0-9_.']+", w) and w not in ("def", "match", "with", "if", "then", "else", "let", "inductive", "where")]
            t[rng.choice(idx)] = rng.choice(ATOMS[:9] + PATS + TYPES[:3])
    return "".join(t)

if __name__ == "__main__":
    os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
    os.makedirs(W, exist_ok=True)
    rng = random.Random(SEED); ms = [mutant(rng) for _ in range(N)]
    for i, t in enumerate(ms): open(f"{W}/p{i}.txt", "wb").write(t.encode())
    r = subprocess.run(["lake", "env", "lean", "--run", "../Testing/nano/enum/enum_run.lean", W, str(N)], cwd=f"{E.R}/bridge", capture_output=True, text=True)
    lines = r.stdout.strip().split("\n"); assert len(lines) == N, r.stdout[-2000:] + r.stderr[-2000:]
    acc = [i for i in range(N) if lines[i].split()[1] == "ACCEPT"]
    with Pool(4) as pool:
        orig = pool.map(E.lean_eval, [(f"{W}/o{i}.lean", ms[i]) for i in range(N)])
        low = pool.map(E.lean_eval, [(f"{W}/l{i}.lean", open(f"{W}/low{i}.txt").read()) for i in acc])
    fails = []
    for j, i in enumerate(acc):
        if orig[i][0] is None: fails.append(f"GAP {i}\n{ms[i]}\n{orig[i][1][:300]}")
        elif low[j][0] is None: fails.append(f"LOWERED {i}\n{low[j][1][:300]}")
        elif low[j][0] != orig[i][0]: fails.append(f"MEANING {i}: {orig[i][0]} vs {low[j][0]}")
    lean_ok = sum(1 for o in orig if o[0] is not None)
    print(f"{N} mutants (seed {SEED}): reference accepts {len(acc)}, Lean accepts {lean_ok}, narrow {lean_ok - len(acc) + sum(1 for i in acc if orig[i][0] is None)}")
    for f in fails[:10]: print(f)
    print("PASS enum_fuzz" if not fails else f"FAIL enum_fuzz ({len(fails)})")
    sys.exit(1 if fails else 0)
