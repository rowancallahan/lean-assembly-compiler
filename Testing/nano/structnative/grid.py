"""grid.py : a field's value in every combination of value x way to build the structure x place x use (the values that `TypSpec.wrap` writes as
`( @ ( … ) )`).  Accepted by the rules => Lean accepts the program and nano's text of it, and both give the same results.  Exit 1 on a finding.
A new form of expression adds a row to E, a new way to build a structure one to B.  Run build.sh first.  Test glue, proves nothing."""
import collections, os, re, shutil, subprocess, sys
from multiprocessing import Pool
import chk
B1 = ["b", "b + 1", "1 + b", "b <<< 3", "3 <<< b", "7 + (b <<< 3)", "(b <<< 3) + 7", "7 + b * 2", "3", "3 - 5", "(3 - 5) + b", "b + (3 - 5)", "(3)", "((3)) - 5", "h 3", "h (3 - 5)", "h (b <<< 3) - 7", "s.x", "s.x - 3", "3 - s.x", "s.1", "s.2 - 3", "(h2 b).x", "3 - (h2 b).y", "(P.mk (3 - 5) b).x - 5", "(match s with | ⟨c, d⟩ => c - 3 - d)"]
E = B1 + [f"({x})" for x in B1] + ["(3 - 5) <<< 60 >>> 60", "((3 - 5) >>> 60)", "(1 <<< 65)", "1 <<< 65", "(b + 1) <<< (3 - 5)", "7 - (3 - 5) >>> 1", "k0", "k0 - 9", "(k0 - 9)", "k", "k - 9", "(k - 9)", "(k <<< 60)"] + \
    [f"if {c} then {t} else {e}" for c in ("b < 3", "3 - 5 < b", "3 - 5 < 1", "b == 3 && 1 < 2") for t, e in (("5", "7"), ("3 - 5", "b"), ("b", "3 - 5"), ("(3 - 5)", "(7)"), ("b <<< 3", "7"), ("7 + (b <<< 3)", "1"), ("if b < 5 then 3 - 5 else 1", "9"))] + \
    [f"({m})" for m in ("if b < 3 then 3 - 5 else 7", "match b with | 1 => 3 - 5 | _ => 9", "match b + 1 with | 1 => 3 - 5 | _ => b", "match 3 - 5 with | 0 => 1 | _ => 2", "match k with | 5 => 3 - 5 | _ => 2",
     "let z := 3; z - 5", "let z := 3 - 5; z", "let z : UInt64 := 3; z - 5", "let z := b; 3 - z", "let z := (3 - 5); b + z", "let z := if b < 3 then 3 else 5; z - 9", "let z := b + 1; if z < 3 then 3 - 5 else 1")] + \
    ["(if b < 3 then 3 - 5 else 7) - 9", "9 - (if b < 3 then 3 else 7)", "(match b with | 1 => 3 | _ => 9) - 10", "b + (if b < 3 then 3 - 5 else 7)", "(if b < 3 then 3 else 7) <<< 62", "b |> (· - 3)", "(b |> h)", "1 ||| 6 &&& (3 - 5)", "len' i - 9", "(len' i) - (3 - 9)",
     "if s.x = b ∨ 3 ≤ b then 3 - 5 else b", "if ¬ b = 3 - 5 ∧ b ≠ s.y then 5 else 7", "(if 3 - 5 ≥ b then b else 1) - 3", "match b with | 1 => (if s.x = 3 then 3 - 5 else 9) | _ => 4"]
B = {"anon1": "⟨{e}, b⟩", "anon2": "⟨b, {e}⟩", "both": "⟨{e}, {e}⟩", "mk1": "P.mk ({e}) b", "mk2": "P.mk b ({e})", "mknum": "P.mk 3 ({e})", "rec1": "{{ x := {e}, y := b }}", "rec2": "{{ x := 1, y := {e} }}", "with1": "{{ s with x := {e} }}",
     "with2": "{{ s with y := {e} }}", "with12": "{{ s with x := {e}, y := {e} }}"}
P = {"typed": "let p : P := {b}; {u}", "blk": "let p : P := match b + 1 with | 1 => s | _ => {b}; {u}", "blk2": "let p : P := (match b with | 1 => {b} | _ => let z := b + 1; ⟨z, 3 - 5⟩); {u}", "untyped": "let p := {b}; {u}", "inner": "let p : P := (let q : P := {b}; q); {u}", "branch": "let p : P := if b < 2 then s else {b}; {u}", "arg": "let p := idp ({b}); {u}", "argin": "let v := idp ({b}); let p := v; {u}",
     "nest": "let r : R := ⟨{b}, 3⟩; let p := r.p; {u}", "nestnum": "let r : R := ⟨{b}, 3⟩; let p : P := ⟨r.1.2, r.p.1⟩; let p := (let r2 := r.1; r2.1 - 3); let p := P.mk p r.1.y; {u}", "nestmk": "let r := R.mk ({b}) (3); let p := r.p; {u}", "result": "let p := mkp i b k0; {u}",
     "proj": "let p0 : P := {b}; let p := (idr ⟨p0, 3⟩).p; {u}", "match": "match idp ({b}) with | ⟨c, d⟩ => let p : P := ⟨d, c - 1⟩; {u}", "matchlet": "let p := (match P.mk 7 ({b}).x with | ⟨_, d⟩ => idp ⟨d, 3 - 5⟩); {u}", "loop": "ml 2 i s b"}
U = {"num": "let q := p; q.1 + p.2 * 3", "sum": "p.x + p.y * 3", "cmp": "if p.x < p.y then 1 else p.x >>> 60", "rev": "7 - p.y", "match": "match p with | ⟨c, d⟩ => if c - d < 3 then c - 5 else d", "proj": "(idp p).x - 3 * (idp p).y", "prop": "if p.x = p.y ∧ ¬ p.x ≤ 3 then 1 else if p.y ≥ p.x ∨ p.x ≠ 7 then 3 - p.x else 5"}
H = "structure P where\n  x : UInt64\n  y : UInt64\nstructure R where\n  p : P\n  z : UInt64\ndef k0 : UInt64 := 5\ndef h (a : UInt64) : UInt64 := a * 3 + 1\ndef idp (p : P) : P := p\ndef idr (r : R) : R := r\ndef h2 (a : UInt64) : P := ⟨a, 3 - a⟩\n"
E = list(dict.fromkeys(E)); IT = [(e, b, p, u) for e in E for b in B for p in P for u in U]
def text(e, b, p, u):
    v = B[b].format(e=e)
    return H + f"def mkp (i : List UInt8) (b k : UInt64) : P := let s := P.mk b 9; " + (v if p == "result" else "s") + \
        ("\ndef ml (n : Nat) (i : List UInt8) (p : P) (b : UInt64) : UInt64 :=\n  match n with\n  | 0 => " + U[u] + "\n  | j + 1 => let k := 5; let s := p; ml j i (" + v + ") (s.x + 1)" if p == "loop" else "") + \
        "\ndef f (i : List UInt8) (s : P) (b : UInt64) : UInt64 := let k := 5; " + P[p].format(b=v, u=U[u]) + "\ndef m (i : List UInt8) : List UInt8 := put [] (f i ⟨rd i 1, 4⟩ (rd i 0))\n"
def job(z):
    W, js = z; r = {}
    todo = js
    if todo:   # one error in a def does not hide the others: every program is in its own namespace
        t = chk.PRE + "\n"; at = []
        for j, v in todo:
            a = t.count("\n"); t += f"namespace O{j}\n{open(f'{W}/{j}.src').read()}end O{j}\n"; b = t.count("\n")
            if v == "ACCEPT":
                t += f"namespace L{j}\n{open(f'{W}/{j}.low').read()}\nend L{j}\n"
                for q in chk.INS: t += f'#eval s!"EQ {j} {{decide (O{j}.m {q} = L{j}.m {q})}}"\n'
            at.append((j, a, b, t.count("\n")))
        open(f"{W}/b{js[0][0]}.lean", "w").write(t); p = subprocess.run(["lean", "-DmaxErrors=1000000", f"{W}/b{js[0][0]}.lean"], capture_output=True, text=True); assert p.returncode in (0, 1), p.stderr
        L = {int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", p.stdout)}
        eq = collections.Counter(re.findall(r"EQ (\d+) true", p.stdout)); assert (p.returncode == 1) == bool(L)
        for j, a, b, c in at: r[j] = (not any(a < l <= b for l in L), not any(b < l <= c for l in L) and eq[str(j)] == len(chk.INS))
    return r
def main(IT, text, dir, names, skip, least=8):
    W = chk.S + "/" + dir; shutil.rmtree(W, ignore_errors=True); STEP = int((sys.argv + ["1"])[1]); I = IT[::STEP]; n = 4
    for k in range(n): os.makedirs(f"{W}/{k}")
    for i, x in enumerate(I): open(f"{W}/{i % n}/{i}.src", "w").write(text(*x))
    with Pool(n) as pool:
        V = {}; [V.update(v) for v in pool.map(chk.nano, [f"{W}/{k}" for k in range(n)])]; assert len(V) == len(I)
        Z = [(f"{W}/{k}", [(i, V[str(i)]) for i in range(k + n * c, min(k + n * (c + 60), len(I)), n)]) for k in range(n) for c in range(0, len(I) // n + 1, 60)]
        R = {}; [R.update(r) for r in pool.map(job, [z for z in Z if z[1]], chunksize=1)]
    acc = [i for i in range(len(I)) if V[str(i)] == "ACCEPT"]; bad = [i for i in acc if R[i] != (True, True)]; ok = sum(r[0] for r in R.values())
    print(f"{len(I)} programs; Lean accepts {ok}; nano accepts {len(acc)}; BAD {len(bad)}; valid ones refused", dict(collections.Counter(V[str(i)] for i in range(len(I)) if R[i][0] and V[str(i)] != "ACCEPT")))
    for k, nm in enumerate(names):
        c = collections.Counter(I[i][k] for i in range(len(I)) if R[i][0] and V[str(i)] != "ACCEPT"); print("refused by", nm, c.most_common(14))
        if bad: print("BAD by", nm, collections.Counter(I[i][k] for i in bad).most_common(8))
    for i in bad[:4]: print(i, R[i], text(*I[i])[skip:])
    assert not bad and len(acc) > len(I) // least
    return [I[i] for i in acc]
if __name__ == "__main__": main(IT, text, "grid", ("value", "build", "place", "use"), len(H))
