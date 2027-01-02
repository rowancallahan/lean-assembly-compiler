#!/usr/bin/env python3
"""user.py CHECK DIR facts|natural|grid|sums [EVERY [FROM]] : `Option` and types with fields as a user writes them, through nano's rules (CHECK = numrule/check.lean), against Lean.  Nothing is lowered by hand here.
Must hold: nano accepts => Lean accepts, with the same values.  facts: the programs of facts.txt, where Lean's answer is written down.  natural: the user's text of natural.py.  grid, sums: value x place x use of grid.py and sums.py,
also the combinations that the two rules of the design refuse.  Exit 1 on a wrong accept or a wrong value, or if a value, place or use of step 1 has no accepted program."""
import collections, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); CH, W, what = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]
N = [int(a) for a in sys.argv[4:] if a != "-v"] + [1, 0]; E = N[0]; F = N[1] if len(N) > 3 else 0
import grid as G, both
STEP2 = {"== none", "!= none", "= none", "== o", "isSome", "getD", "getD 5", "if let", "lit", "some <<<", "S.rect 3", "num untyped", "m untyped"}   # what nano refuses for now: step 2, a number in a pattern; and always (NUM_RULE.md): `3 <<< a`, a block without a type
if what == "facts":
    import facts
    L = [(g, s) for g, l in facts.GROUPS.items() for s in l]; D = [l.split(" | ", 2) for l in open(H + "/facts.txt").read().splitlines()]; assert [d[0] for d in D] == [g for g, _ in L]
    R = both.run(CH, W, [s + "def m (x : List UInt8) : List UInt8 := put [] (g 3 5 (some 7) none)\n" for _, s in L]); bad = 0; acc = 0; ref = collections.Counter()
    for (g, s), d, (l, v) in zip(L, D, R):
        ok = v.startswith("ok"); acc += ok; want = None if d[1] == "refused" else str(int(d[1]) % 256)
        if ok and (want is None or l is None or set(v[5:].split(";")) != {want}): bad += 1; print("  BAD", d, l, v)
        if not ok and want: ref[g] += 1; "-v" in sys.argv and print("  valid, refused:", v, "|", d[2][:200])
    print(f"facts: {len(L)} programs, Lean accepts {sum(d[1] != 'refused' for d in D)}, nano {acc}, bad {bad}; valid ones refused {dict(ref)}"); sys.exit(1 if bad else 0)
if what == "natural":   # step 1: nano must accept them; the others need what it refuses for now
    import natural
    R = both.run(CH, W, [t[2] for t in natural.T]); bad = 0
    for t, (l, v) in zip(natural.T, R): e = l is None or (v != "ok = " + l if t[1] == 1 else v.startswith("ok") and v != "ok = " + l); bad += e; print("BAD" if e else "ok ", t[0], "| step", t[1], "| nano", v[:60])
    print(f"natural: {len(R)} programs, nano accepts {sum(v.startswith('ok') for _, v in R)}, bad {bad}"); sys.exit(1 if bad else 0)
if what == "sums": import sums
I = list(range(F, len(G.IT), E)); T = [G.HL + G.text(i, 0) + G.M for i in I]; R = both.run(CH, W, T); X, Y = both.report(T, R)
A = [G.IT[i] for i, (_, v) in zip(I, R) if v.startswith("ok")]; V = [G.IT[i] for i, (l, v) in zip(I, R) if l is not None and not v.startswith("ok")]
print("  accepted without the design's rules (`RULE`):", sum(not G.RULE(i) for i, (_, v) in zip(I, R) if v.startswith("ok")))
for j, n in ((1, "value"), (2, "place"), (3, "use")): print("  per", n, dict(collections.Counter(a[j] for a in A)), "\n    valid ones refused", dict(collections.Counter(a[j] for a in V)))
none = [x for j in (1, 2, 3) for x in {G.IT[i][j] for i in I} - {a[j] for a in A} - STEP2]; print("  without an accepted program:", none); sys.exit(1 if X or Y or (none and E < 12) else 0)
