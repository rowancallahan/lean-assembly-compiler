#!/usr/bin/env python3
"""copy.py CHECK OUT [NANORUN B2.bin] : `let q := p` and `match p with` for a variable `p` of a structure, a sum or an `Option` (`TypSpec.copy`: one `let` for each field) against real Lean, verdict and values.  UNPROVEN test glue.
Every type of a field; the old and the new variable used, shadowed, changed, given away; nested types; and the number of places a type may have.  A line `+` must be accepted, `-` refused, ` ` only: never accepted wrongly."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../texts"); import texts, both
E = "inductive E where\n  | r | g | b\n"; P = "structure P where\n  a : UInt64\n  b : UInt64\n"; Q = P + "structure Q where\n  p : P\n  c : UInt64\n  d : P\n"
S = "inductive S where\n  | u (a : UInt64)\n  | n\n  | w (a b : UInt64)\n"; M = "def m (x : List UInt8) : List UInt8 :=\n  let i := rd x 0\n  let j := rd x 1\n"
W = "def w (o : Bytes) (a b : UInt64) : List UInt8 := put (put o a) b\n"
T = ["+" + d + M + "".join("  " + l + "\n" for l in b.split("; ")) for d, b in [
 # the old one and the new one
 (P, "let p : P := ⟨i, j⟩; let q := p; put (put [] (p.a + q.b)) (q.a - p.b)"), (P, "let p : P := ⟨i, j⟩; let p := p; put (put [] p.a) p.b"), (P, "let p : P := ⟨i, j⟩; let q := p; let p : P := ⟨7, 8⟩; put (put (put [] p.a) q.a) q.b"),
 (P, "let p : P := ⟨i, j⟩; let q := p; let q : P := { q with a := 9 }; put (put (put [] p.a) q.a) q.b"), (P, "let p : P := ⟨i, j⟩; let q := p; let r := q; let p := r; let q := p; put (put [] q.a) r.b"),
 (P + W, "let p : P := ⟨i, j⟩; let a := i + 1; let b := i + 2; let q := p; w (put (put [] q.a) q.b) a b"), (P, "let p : P := ⟨i, j⟩; let q := p; if q == p then [] else put [] 1".replace("q == p", "q.a == p.a")),
 (P, "let p : P := ⟨i, j⟩; let q := p; if q.a < p.b then put [] q.a else put (put [] q.b) p.a"), (P + "def f (p : P) : P :=\n  let q := p\n  q\n", "let p : P := f ⟨i, j⟩; put (put [] p.a) p.b"), (P + "def f (p : P) : P :=\n  let q := p\n  ⟨q.b, p.a⟩\n", "let p : P := f (f (f ⟨i, j⟩)); put (put [] p.a) p.b"),
 (P + "def f (p q : P) : UInt64 :=\n  let r := p\n  let p := q\n  let q := r\n  p.a * 3 + q.a\n", "put [] (f ⟨i, j⟩ ⟨j, i⟩)"), (P + "def f : Nat → P → UInt64\n  | 0, p => p.a\n  | n + 1, p =>\n    let q := p\n    f n ⟨q.b, q.a + 1⟩\n", "put [] (f 5 ⟨i, j⟩)"),
 # nested
 (Q, "let q : Q := ⟨⟨i, j⟩, i + j, ⟨j, 5⟩⟩; let r := q; let q : Q := ⟨r.d, r.c + 1, r.p⟩; put (put (put (put (put [] q.p.a) q.p.b) q.c) q.d.a) r.d.b"), (Q, "let q : Q := ⟨⟨i, j⟩, i + j, ⟨j, 5⟩⟩; let r := q; let p := r.d; put (put [] p.a) p.b"), (Q, "let q : Q := ⟨⟨i, j⟩, i + j, ⟨j, 5⟩⟩; let r := q; let r : Q := { r with p := q.d }; put (put (put [] r.p.a) r.p.b) q.p.a"),
 (Q + "structure R where\n  q : Q\n  z : UInt64\n", "let r : R := ⟨⟨⟨i, j⟩, 3, ⟨j, 5⟩⟩, 4⟩; let s := r; let t := s; put (put (put (put [] t.q.d.b) t.q.p.b) s.z) r.q.c"),
 # every type of a field
 ("structure N where\n  n : Nat\n  a : UInt64\ndef f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 2)\n", "let p : N := ⟨3, i⟩; let q := p; put (put [] (f q.n q.a)) p.a"), ("structure N where\n  a : UInt64\n  n : Nat\ndef f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 2)\n", "let p : N := ⟨i, 3⟩; let q := p; put (put [] (f q.n q.a)) p.a"),
 ("structure N where\n  k : Nat\n  n : Nat\n  a : UInt64\n", "let p : N := ⟨2, 3, i⟩; let q := p; if q.n == 3 then put [] q.a else []"),
 ("structure B where\n  b : Buf\n  a : UInt64\n", "let p : B := ⟨bpush (bpush bnew i) j, 3⟩; let q := p; put (put [] (bget q.b 1)) q.a"), ("structure B where\n  a : UInt64\n  b : Buf\n", "let p : B := ⟨3, bpush (bpush bnew i) j⟩; let q := p; let q : B := ⟨4, bpush q.b 9⟩; put (put [] (bget q.b 2)) q.a"),
 ("structure B where\n  b : Buf\n  a : UInt64\n  c : Buf\ndef f (p : B) : UInt64 :=\n  let q := p\n  bget q.b 0 + bget q.c 0 * 2 + q.a\n", "put [] (f ⟨bpush bnew i, 3, bpush bnew j⟩)"), ("structure L where\n  o : List UInt8\n  a : UInt64\n", "let p : L := ⟨put [] i, 3⟩; let q := p; put q.o q.a"), ("structure L where\n  a : UInt64\n  o : List UInt8\n", "let p : L := ⟨3, put [] i⟩; let q := p; put q.o q.a"),
 (E + "structure V where\n  e : E\n  a : UInt64\n", "let p : V := ⟨if i < 2 then .r else .g, j⟩; let q := p; match q.e with | .r => put [] q.a | .g => put [] 7 | .b => []"), (E + "structure V where\n  a : UInt64\n  e : E\n", "let p : V := ⟨j, .b⟩; let q := p; let e := q.e; match e with | .r => [] | .g => put [] 7 | .b => put [] p.a"),
 ("structure O where\n  o : Option UInt64\n  a : UInt64\n", "let p : O := ⟨if i < 2 then none else some i, j⟩; let q := p; match q.o with | none => put [] q.a | some a => put (put [] a) p.a"), (S + "structure O where\n  s : S\n  t : S\n", "let p : O := ⟨.w i j, .u 4⟩; let q := p; match q.s with | .u a => put [] a | .n => [] | .w a b => (match p.t with | .u c => put (put (put [] a) b) c | .n => [] | .w _ _ => [])"),
 ("structure O where\n  a : UInt64\n", "let p : O := ⟨i⟩; let q := p; put [] q.a"),
 # sums and `match`
 (S + "def f (s : S) : UInt64 :=\n  let t := s\n  match t with | .u a => a | .n => 9 | .w a b => a * b\n", "put (put (put [] (f (.u i))) (f .n)) (f (.w i j))"), (S + "def f (s : S) : S :=\n  let t := s\n  match s with | .u _ => t | .n => .u 1 | .w a b => .w b a\ndef g (s : S) : UInt64 := match f (f s) with | .u a => a | .n => 9 | .w a b => a * 2 + b\n", "put (put (put [] (g (.u i))) (g .n)) (g (.w i j))"),
 (S + "def f (s : S) : UInt64 := match s with | .u s => s | .n => 9 | .w a s => a - s\n", "put (put (put [] (f (.u i))) (f .n)) (f (.w i j))"), (S + "def f (s : S) (a b : UInt64) : UInt64 := match s with | .u b => a + b | .n => b | .w b a => a + b * 2\n", "put (put (put [] (f (.u i) 1 2)) (f .n 1 2)) (f (.w i j) 1 2)"),
 (S + "def f (s t : S) : UInt64 := match s with\n  | .u a => (match t with | .u s => a - s | .n => (match s with | .u b => b + 1 | .n => 0 | .w _ _ => 3) | .w a t => a + t)\n  | .n => 5\n  | .w a b => (match s with | .w b a => a * 2 + b | _ => a + b)\n", "put (put (put (put [] (f (.u i) (.u j))) (f (.u i) .n)) (f (.u i) (.w i j))) (f (.w i j) .n)"),
 (S + "def f (s : S) : UInt64 := match s with | .n => 1 | _ => (match s with | .u a => a | _ => 4)\n", "put (put (put [] (f (.u i))) (f .n)) (f (.w i j))"), ("def f (o : Option UInt64) : UInt64 :=\n  let q := o\n  match q with | none => 5 | some o => o\n", "put (put [] (f none)) (f (some i))"), ("def f (o : Option UInt64) : Option UInt64 :=\n  let q := o\n  let o := q\n  o\n", "match f (some i) with | none => [] | some a => put [] a"),
 (S + "def f : Nat → S → UInt64\n  | 0, s => (match s with | .u a => a | .n => 0 | .w a _ => a)\n  | n + 1, s =>\n    let t := s\n    match t with | .u a => f n (.w a 1) | .n => f n (.u 6) | .w a b => f n (.u (a + b))\n", "put (put [] (f 5 (.u i))) (f 4 .n)")]]
D = lambda n, k: "inductive T where\n" + "".join(f"  | c{i} (a : UInt64)\n" for i in range(n)) + "def g (t : T) : UInt64 := match t with\n" + "".join(f"  | .c{i} x => x + {i}\n" for i in range(n)) + "def m (x : List UInt8) : List UInt8 :=\n  " + "\n  ".join(f"let y{i} := g (.c{i} (rd x 0))" for i in range(n)) + "\n  " + "put (" * n + "[]" + "".join(f") y{i}" for i in range(n)) + "\n"
T += ["+" + D(n, 0) for n in (1, 2, 13, 14, 17, 18)]
F = [D(n, 0) for n in (19, 20, 30)]   # more than 250 places in g: refused by the code generator, so the front end says yes
X = ["-" + d + M + "".join("  " + l + "\n" for l in b.split("; ")) for d, b in [
 (P, "let p : P := ⟨i, j⟩; let q := p; q.a"), (P, "let p : P := ⟨i, j⟩; let q := p; put [] q"), (P, "let p : P := ⟨i, j⟩; let q := p; put [] q.c"), (P, "let p : P := ⟨i, j⟩; let q := p; put [] (q + 1)"), (P, "let p : P := ⟨i, j⟩; let q := r; put [] q.a"), (P + S, "let p : P := ⟨i, j⟩; let q := p; match q with | .u a => put [] a | _ => []"),
 (P + "structure Z where\n  a : UInt64\n  b : UInt64\ndef f (z : Z) : UInt64 := z.a\n", "let p : P := ⟨i, j⟩; let q := p; put [] (f q)"), (S, "let s : S := .u i; let t := s; put [] t.a"), (S + "def f (s : S) : UInt64 := s\n", "let s : S := .u i; put [] (f s)"), (P, "let p : P := ⟨i, j⟩; let q := p.a; put [] q.a"), (P, "let p : P := ⟨i, j⟩; let q := p p; put [] q.a")]]
B = [" " + d + M + "".join("  " + l + "\n" for l in b.split("; ")) for d, b in [   # Lean accepts; nano may refuse a list or buffer that is given away
 ("structure B where\n  b : Buf\n  a : UInt64\n", "let p : B := ⟨bpush (bpush bnew i) j, 3⟩; let q := p; let c := bpush q.b 7; put (put (put [] (bget c 2)) (bsize p.b)) (bsize c)"), ("structure B where\n  b : Buf\n  a : UInt64\n", "let p : B := ⟨bpush (bpush bnew i) j, 3⟩; let q := p; let c := bset q.b 0 7; let d := bset p.b 0 8; put (put [] (bget c 0)) (bget d 0)"),
 ("structure L where\n  o : List UInt8\n  a : UInt64\n", "let p : L := ⟨put [] i, 3⟩; let q := p; let r := put q.o 1; if len x == 0 then r else put p.o 2"), ("structure B where\n  b : Buf\n  c : Buf\n", "let p : B := ⟨bpush bnew i, bpush bnew j⟩; let q := p; let r : B := ⟨q.c, q.b⟩; let s := bset r.b 0 5; put (put (put [] (bget s 0)) (bget r.c 0)) (bget p.c 0)"),
 (P, "let p : P := ⟨i, j⟩; let q := (p); put [] q.a"), (P, "let p : P := ⟨i, j⟩; let q : P := p; put [] q.a"), (Q, "let q : Q := ⟨⟨i, j⟩, 3, ⟨j, 5⟩⟩; let p := q.p; let p := p; put [] p.b")]]
T += X + B
if __name__ == "__main__":
    R = both.run(os.path.abspath(sys.argv[1]), sys.argv[2], [t[1:] for t in T]); bad = gone = 0
    for i, (t, (l, n)) in enumerate(zip(T, R)):
        ok = n.startswith("ok"); w = "wrong accept" if ok and l is None else "wrong value" if ok and n[5:] != l else "must be accepted" if not ok and t[0] == "+" else "must be refused" if ok and t[0] == "-" else "Lean refuses a program meant to be right" if l is None and t[0] == "+" else ""
        if not w and sys.argv[3:]:
            v = texts.native(sys.argv[3], sys.argv[4], sys.argv[2], t[1:]); gone += t[0] == " " and ok and v is None
            if v != (n[5:] if ok else None) and not (t[0] == " " and v is None): w = "the compiler says something else"
        bad += bool(w)
        if w: print(f"BAD: {w}: program {i}, Lean {str(l)[:60]}, nano {n[:60]}\n   " + t[1:].replace("\n", "\n   ")[:700])
    for t in F if sys.argv[3:] else ():
        if texts.native(sys.argv[3], sys.argv[4], sys.argv[2], t) is not None: bad += 1; print("BAD: more than 250 places, and accepted:", t.count("(a :"), "constructors")
    print(f"copy: {len(T)} programs, Lean accepts {sum(l is not None for l, _ in R)}, nano {sum(n.startswith('ok') for _, n in R)}; {gone} refused by the compiler only (given away); bad {bad}"); sys.exit(bad > 0)
