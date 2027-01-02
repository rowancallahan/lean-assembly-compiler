#!/usr/bin/env python3
"""lit_probe.py DIR [SEED [STEP]] : LITERAL-ONLY operands in every form the desugaring rewrites, nano vs REAL Lean.
In Lean `3 - 5` is a Nat (0), `-5` an Int, unless a UInt64 meets it in ITS operator tree, comparison or argument; a rewrite that puts an
operand into a tree with another one changes that (`match 5 - 7, b with | 0, 0 => ..` was 222 instead of 111).  Every
literal of LIT in every context of CTX: conditions, matches (one, two scrutinees, or-patterns), pipes, fuel loops, lets,
tuples.  Random programs of the same kind: feat_fuzz.py, feature `lit`.  nano must reject the text or print what Lean's
`#eval` prints, and accept the texts marked must.  STEP k: every context with every k-th literal (default 5; the contexts
of a `p , q` arm always with all).  DIR as feat_fuzz.py's.  Exit 1 on any finding.  UNPROVEN test glue."""
import os, sys
LIT = ["3 - 5", "18446744073709551615 + 1", "7 % 0", "4294967296 * 4294967296", "2 - 3 + 1", "((3 - 5))", "(18446744073709551615 + 2) / 2",
       "7 / 0", "(if 1 == 1 then 3 - 5 else 0)", "5 ^^^ 3", "3 - 5 + 18446744073709551615 * 3 / 5", "-5", "~~~0", "-(3 - 5)", "~~~(3 - 5) + 1", "3 - -~~~5", "UInt64.sub 3 5", "max 0 1", "min 5 3 - 4", "UInt64.shiftLeft 1 64 - 1", "7", "18446744073709551615"]
CTX = []   # bodies of `g (a b : UInt64) : UInt64`, @ = the literal
for op in [">", ">=", "<=", "!=", "<", "=="]:
    CTX += [c.replace("OP", op) for c in ["if @ OP 1 then 111 else 222", "if 1 OP @ then 111 else 222", "if @ OP b then 111 else 222", "if b OP @ then 111 else 222",
      "if @ OP 1 && b == 0 then 111 else 222", "if b == 0 && @ OP 1 then 111 else 222", "if b == 0 || @ OP 1 then 111 else 222", "if !(@ OP 1) then 111 else 222",
      "if !(@ OP 1 && b == 0) || a < b then 111 else 222", "if (@ OP 1 || a > b) && b < 9 then 111 else 222", "if (@ OP 1) && b == 0 then 111 else 222",
      "(if @ OP 1 then 5 else 6) + b", "let c := @; if c OP 1 && b == 0 then 111 else 222", "let c := @; if c OP b then 111 else 222"]]
CTX += ["match @ with | 0 => 111 | _ => 222", "match @ with | 0 | 1 => 111 | _ => 222", "match @ with | x => x + b", "match @ with | x => if x > 0 then 111 else 222",
  "match @, b with | 0, _ => 111 | _, 0 => 5 | _, _ => 222", "match b, @ with | 0, _ => 111 | _, 0 => 5 | _, _ => 222",
  "let c := @; match c with | 0 | 1 => 111 | _ => 222", "let t := (match b with | 0 => @ | _ => 1); if t == 0 then 111 else 222",
  "let t := (match b, a with | 0, 0 => @ | _, _ => 1); if t == 0 then 111 else 222", "match (if b == 0 then @ else 1) with | 0 => 111 | _ => 222",
  "@", "(@) + b", "let c := @; 5", "let c := @; c + b", "let c := @; let d := c + 1; if d == 1 then 111 else 222", "let (c, d) := (@, b); if c > 0 && d == 0 then 111 else 222",
  "let c := (if b == 0 then @ else 1); if c == 0 then 111 else 222", "let c := (if @ > 1 then 111 else 222); c + b"]
PQ = ["match @, b with | 0, 0 => 111 | _, _ => 222", "match b, @ with | 0, 0 => 111 | _, _ => 222", "match @, 0 with | 0, 0 => 111 | _, _ => 222",
  "match @, b with | 0, 0 => 111 | 1, 1 => 5 | 1, 0 => 6 | _, _ => 222", "let c := @; match c, b with | 0, 0 => 111 | _, _ => 222",
  "let c := @; let d := c; match b, d with | 0, 0 => 111 | _, _ => 222", "let t := (match @, b with | 0, 0 => 111 | _, _ => 222); t + a",
  "let t := (match b, a with | 0, 0 => @ | _, _ => 1); match t, b with | 0, 0 => 111 | _, _ => 222", "match (if b == 0 then @ else 1), b with | 0, 0 => 111 | _, _ => 222",
  "if b == 0 then (match @, a with | 0, 0 => 111 | _, _ => 222) else 9", "let (c, d) := (@, b); match c, d with | 0, 0 => 111 | _, _ => 222"]
H = "def f (x : UInt64) : UInt64 := if x == 0 then 111 else 222\n"
FCTX = ["f (@)", "f <| @", "f $ @", "@ |> f", "f (f <| @)", "b + (f <| @)", "let c := @; c |> f", "match f <| @, b with | 111, 0 => 1 | _, _ => 2",
  "match @ |> f, b with | 111, 0 => 1 | _, _ => 2", "if (f <| @) > 111 && b == 0 then 1 else 2"]
L = lambda s, z="| 0, x => x": f"def lp : Nat → UInt64 → UInt64\n  {z}\n  | n + 1, x => {s}\n"
LCTX = [(L("lp n (x + 1)"), "lp 3 (@)"), (L("lp n (x + 1)"), "lp 3 <| @"), (L("lp n (x + 1)"), "(@) |> lp 3"), (L("lp n (@)"), "lp 3 b"), (L("lp n (x + 1)", "| 0, _ => @"), "lp 3 b"),
  (L("if @ > 1 && x == 0 then x + 9 else lp n (x + 1)"), "lp 3 b"), (L("match @ with | 0 | 1 => x + 9 | _ => lp n (x + 1)"), "lp 3 b"),
  (L("match @, x with | 0, 0 => x + 9 | _, _ => lp n (x + 1)"), "lp 3 b"), (L("lp n (x + 1)"), "match lp 3 b, @ with | 3, 0 => 111 | _, _ => 222")]
FCTX2 = [(L("lp n (x + 1)"), "lp (@) b"), (L("lp n (x + 1)"), "let c := @; lp c b")]   # the fuel: small literals only
MUST = {"match @, b with | 0, 0 => 111 | _, _ => 222", "match b, @ with | 0, 0 => 111 | _, _ => 222", "let c := @; match c, b with | 0, 0 => 111 | _, _ => 222",
  "match @ with | 0 | 1 => 111 | _ => 222", "if @ >= 1 && b == 0 then 111 else 222", "if @ >= b then 111 else 222", "f <| @"}   # with the plain literals
W = ("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n"
     "def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1))\n")
NATCTX = "let c := @; let d := c + 1; if d == 1"   # `+` of two Nats: the unproven native ARM back end (GenArm) has no code for primitives 11 to 13 and refuses
STEP = int(sys.argv[3]) if len(sys.argv) > 3 else 5
ALL = [("", c, 1 if c in PQ else STEP) for c in PQ + CTX] + [(H, c, STEP) for c in FCTX] + [(h, c, 1 if ", 0 =>" in h + c else STEP) for h, c in LCTX]
P = []   # (name, text, must)
for k, (h, c, st) in enumerate(ALL):
    for i, l in enumerate(LIT):
        plain = l.isdigit()
        if (i + k) % st == 0 or plain: P.append((f"{h.split(chr(10))[2].strip() + chr(32) if h.count(chr(10)) == 3 else str()}{c} [@ = {l}]", h.replace("@", l) + "def g (a b : UInt64) : UInt64 := " + c.replace("@", l) + "\n" + W, plain and c in MUST))
P += [(f"{c} [@ = {l}]", h + "def g (a b : UInt64) : UInt64 := " + c.replace("@", l) + "\n" + W, False) for h, c in FCTX2 for l in ["3 - 5", "7", "2 - 3 + 1", "7 % 0", "((3 - 5))"]]

if __name__ == "__main__":
    argv, sys.argv = sys.argv, ["feat_fuzz", sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "1", "0"]
    import feat_fuzz as F
    from multiprocessing import Pool
    INS = [[0, 0], [1, 0], [3, 7], [0, 1], [1, 1], [7, 7], [255, 2]]
    with Pool(F.JOBS) as pool:
        nres = pool.map(F.nano, [(f"l{i}", t, INS) for i, (_, t, _) in enumerate(P)], 8)
        items = [(f"l{i}", t, "m", INS, any(v is not None for v in n.values())) for i, ((_, t, _), n) in enumerate(zip(P, nres))]
        lres = {}
        for d in pool.imap_unordered(F.lean_batch, [(f"l{j}", items[j:j + 60]) for j in range(0, len(items), 60)]): lres.update(d)
    acc = narrow = both = fails = noarm = 0
    for i, ((name, t, must), n) in enumerate(zip(P, nres)):
        l = lres[f"l{i}"]
        if name.startswith(NATCTX) and n.get("arm") is None and any(v is not None for v in n.values()): noarm += 1; n = {k: v for k, v in n.items() if k != "arm"}   # only a refusal is passed over; the other targets are judged as always
        x = F.verdict(n, l)
        if x is None: acc += 1
        elif x != "skip": fails += 1; print(f"{x[0]}: {name}: {x[1]}")
        elif l is None: both += 1
        else:
            narrow += 1
            if must: fails += 1; print(f"REJECTED (a supported form): {name}")
    print(f"lit_probe: {len(P)} texts on {' '.join(t[0] for t in F.TARGETS)}: {acc} accepted with Lean's output, {narrow} narrow (Lean-valid, nano rejects), {both} rejected by both, {noarm} refused by the native ARM prototype alone (+ on Nat), {fails} FAIL")
    sys.exit(1 if fails or acc < 100 else 0)
