"""typeplace.py [plain] [STEP]: VALUE TYPE x PLACE.  A value of every type nano has (UInt64, Buf, List UInt8, pairs, two structures with the same fields, a structure
in a structure, a loop's counter), as a variable, a call and an expression, in every place that expects a value of one of these types: a field (each way to build),
an argument, a result, a typed `let`, both arms of `if` and `match`, a loop's start and next state, a pair's part.  Lean decides which ones fit; nano may accept
no other one, and every type must be accepted somewhere in its own place.  `plain`: without structures.  Run build.sh first.  Test glue, proves nothing."""
import collections, sys
PLAIN = "plain" in sys.argv; sys.argv = [a for a in sys.argv if a != "plain"]
import chk, grid
chk.OWN = True
T = {"U": "UInt64", "B": "Buf", "L": "List UInt8", "UU": "UInt64 × UInt64", "BU": "Buf × UInt64", "UB": "UInt64 × Buf", "N": "Nat"} | ({} if PLAIN else {"P": "P", "Q": "Q", "R": "R", "O": "O", "X": "X", "Y": "Y"})
# values: variables first (every type), then calls and expressions; `n` is the counter of the loop they stand in
V = {"U": ["b", "k0", "(b + 1)", "(h b)", "3"], "B": ["bb", "kb", "bnew", "(bpush bb b)", "(idb bb)", "(if b < 3 then bb else bpush bnew 1)"], "L": ["ll", "[]", "(put ll b)", "(idl ll)"],
     "UU": ["tt", "(b, b)", "(tup b)"], "BU": ["bt", "(bb, b)", "(mbt b)"], "UB": ["tb", "(b, bb)"], "N": ["(len' i)", "n", "(n)", "(len i)"]} | ({} if PLAIN else
     {"P": ["p0", "(P.mk b b)", "(idp p0)", "r0.p", "{ p0 with x := b }"], "Q": ["q0", "(Q.mk b b)", "(idq q0)"], "R": ["r0", "(R.mk p0 b)", "(idr r0)"], "O": ["o0", "(O.mk (bpush bnew 3) b)", "(ido o0)", "{ o0 with n := 3 }"], "X": ["x0", "(X.mk [] b)", "(idx x0)"], "Y": ["y0", "(Y.mk bb)", "(idy y0)"]})
USE = {"U": "{} + 1", "B": "bsize {}", "L": "(let zz := put {} b; b)", "UU": "(let (c, d) := {}; c + d)", "BU": "(let (c, d) := {}; bsize c + d)", "UB": "(let (c, d) := {}; bsize d + c)", "N": "b"} | ({} if PLAIN else
     {"P": "{}.x + {}.y", "Q": "{}.x", "R": "{}.p.y + {}.z", "O": "{}.n", "X": "{}.k", "Y": "bsize {}.only"})
# places that expect the type of the key: (extra defs, expression of type UInt64 with the value {v}, and the value's use)
def places(k):
    t = T[k]; W = "g" + k; r = []
    if k == "N": return [("", "lp {v} b")]
    r += [(f"def {W} (a : {t}) (w : UInt64) : UInt64 := w", W + " {v} b"), (f"def {W} (w : UInt64) (a : {t}) : UInt64 := w", W + " b {v}")]
    r += [(f"def {W} : Nat → {t} → UInt64\n  | 0, a => 1\n  | j + 1, a => {W} j a", W + " 3 {v}")]
    r += [("RES " + t, "{v}")]                                      # a def's result
    r += [("STATE " + t, "{v}")]                                    # a loop's next state
    r += [(f"def {W} : {t} → Nat → UInt64\n  | a, 0 => 1\n  | a, j + 1 => {W} a j", W + " {v} 3"), ("LATER " + t, "{v}")]   # the same with the counter at a later place
    r += [(f"def {W} : {t} := KK", None)] if False else []
    r += [("", f"let z : {t} := {{v}}; b")] if k in ("U", "P", "Q", "R", "O", "X", "Y") else []
    r += [("RES " + t, "if b < 3 then {v} else {own}"), ("RES " + t, "if b < 3 then {own} else {v}"), ("RES " + t, "match b with | 1 => {own} | _ => {v}"), ("RES " + t, "let z := {v}; z")]
    r += [(f"def {W} (a : {t} × UInt64) (w : UInt64) : UInt64 := w", W + " ({v}, b) b"), (f"def {W} (a : UInt64 × {t}) (w : UInt64) : UInt64 := w", W + " (b, {v}) b")]
    if k == "U": r += [("", "{v} + b"), ("", "b + {v}"), ("", "if {v} < b then 1 else 2"), ("", "if b = {v} then 1 else 2"), ("", "match {v} with | 1 => b | _ => 2"), ("", "bget bb {v}"), ("", "rd i {v}"), ("", "bsize (bpush bb {v})"),
        ("", "bsize (bset bb 0 {v})"), ("", "let z := put ll {v}; b")]
    if k == "B": r += [("", "bsize {v}"), ("", "bget {v} 0"), ("", "bsize (bpush {v} b)"), ("", "bsize (bset {v} 0 b)")]
    if k == "L": r += [("", "let z := put {v} b; b"), ("", "len' {v}")]
    if k in ("UU", "BU", "UB"): r += [("", "let (c, d) := {v}; b")]
    if PLAIN: return r
    if k in ("U",): r += [("", f"let p : P := {c}; {u}") for c in ("⟨{v}, b⟩", "⟨b, {v}⟩", "P.mk {v} b", "P.mk b {v}", "{{ x := {v}, y := b }}", "{{ x := b, y := {v} }}", "{{ p0 with x := {v} }}", "{{ p0 with y := {v} }}", "if b < 3 then p0 else ⟨{v}, b⟩", "(let q : P := ⟨{v}, b⟩; q)") for u in ("b", "p.x", "bsize p.x", "p.y")]
    if k in ("U",): r += [("", f"let p := {c}; {u}") for c in ("P.mk {v} b", "idp ⟨{v}, b⟩", "R.mk ⟨{v}, b⟩ b", "R.mk p0 {v}", "(idp (P.mk {v} b))") for u in ("b",)] + [("", "(P.mk {v} b).y"), ("", "(idp ⟨{v}, b⟩).y"), ("", "match P.mk {v} b with | ⟨c, d⟩ => d"), ("RES P", "⟨{v}, b⟩"), ("RES P", "{{ p0 with x := {v} }}"), ("STATE P", "⟨b, {v}⟩")]
    if k in ("P", "Q"): r += [("", f"let r : R := {c}; {u}") for c in ("⟨{v}, b⟩", "R.mk {v} b", "{{ p := {v}, z := b }}", "{{ r0 with p := {v} }}") for u in ("b", "r.p.x")] + [("", "let r := R.mk {v} b; r.z"), ("", "({v}).x")]
    if k in ("B", "L"):   # fields of these types: `O` and `X` have the same shape
        N, x, n = ("O", "buf", "n") if k == "B" else ("X", "o", "k"); z = N.lower()
        r += [("", f"let p : {N} := {c}; {u}") for c in ("⟨{v}, b⟩", f"{N}.mk {{v}} b", f"{{{{ {x} := {{v}}, {n} := b }}}}", f"{{{{ {z}0 with {x} := {{v}} }}}}", f"if b < 3 then {z}0 else ⟨{{v}}, b⟩") for u in ("b", f"p.{n}", "bsize p.buf" if k == "B" else "(let z := put p.o 1; b)")]
        r += [("", f"let p := {N}.mk {{v}} b; b"), ("", f"(id{z} ⟨{{v}}, b⟩).{n}"), ("", f"match {N}.mk {{v}} b with | ⟨c, d⟩ => d"), (f"RES {N}", "⟨{v}, b⟩"), (f"RES {N}", f"{{{{ {z}0 with {x} := {{v}} }}}}"), (f"STATE {N}", "⟨{v}, b⟩")]
    if k == "B": r += [("", f"let p : Y := {c}; {u}") for c in ("⟨{v}⟩", "Y.mk {v}", "{{ only := {v} }}", "{{ y0 with only := {v} }}") for u in ("b", "bsize p.only")]
    if k in ("O", "X", "Y"): r += [("", "(id%s {v}).%s" % (k.lower(), {"O": "n", "X": "k", "Y": "only"}[k]) if k != "Y" else "bsize (idy {v}).only")]
    if k in ("P", "Q", "R"): r += [("", "(id%s {v}).%s" % (k.lower(), "z" if k == "R" else "y")), ("", "match {v} with | ⟨c, d⟩ => b")]
    return r
OWN = {k: V[k][1] if k in ("P", "Q", "R", "O", "X", "Y") else V[k][0] for k in V}
H = ("" if PLAIN else "structure P where\n  x : UInt64\n  y : UInt64\nstructure Q where\n  x : UInt64\n  y : UInt64\nstructure R where\n  p : P\n  z : UInt64\nstructure O where\n  buf : Buf\n  n : UInt64\nstructure X where\n  o : List UInt8\n  k : UInt64\nstructure Y where\n  only : Buf\ndef ido (p : O) : O := p\ndef idx (p : X) : X := p\ndef idy (p : Y) : Y := p\ndef idp (p : P) : P := p\ndef idq (p : Q) : Q := p\ndef idr (r : R) : R := r\n") + \
    "def k0 : UInt64 := 5\ndef kb : Buf := bpush bnew 7\ndef h (a : UInt64) : UInt64 := a * 3 + 1\ndef idb (o : Buf) : Buf := bpush o 1\ndef idl (w : Buf) (i : List UInt8) (o : List UInt8) : List UInt8 := put o 1\ndef tup (a : UInt64) : UInt64 × UInt64 := (a, a)\ndef mbt (a : UInt64) : Buf × UInt64 := (bpush bnew a, a)\ndef lp : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => lp n (a + 1)\n"
V["L"][3] = "(idl bnew i ll)"
LETS = "let bb := bpush bnew b; let ll := put [] b; let tt := tup b; let bt := mbt b; let tb := (b + 1, bpush bnew 2); " + ("" if PLAIN else "let p0 := P.mk b b; let q0 := Q.mk b b; let r0 := R.mk p0 b; let o0 := O.mk (bpush bnew b) 1; let x0 := X.mk (put [] b) 1; let y0 := Y.mk (bpush bnew b); ")
IT = [(tv, v, tp, j) for tp in T for j in range(len(places(tp))) for tv in V for v in V[tv]]
def text(tv, v, tp, j):
    d, e = places(tp)[j]; e = e.format(v=v, own=OWN[tp]); two = ""
    if d.startswith("RES "): d, e = f"def g (i : List UInt8) (b : UInt64) (n : Nat) : {d[4:]} := {LETS}{e}", "let z := g i b n; b"
    elif d.startswith("LATER "): d, e = f"def g : List UInt8 → {d[6:]} → Nat → UInt64 → UInt64\n  | i, w, 0, b => b\n  | i, w, n + 1, b => {LETS}g i {e if e[0] in '([⟨{' or ' ' not in e else '(' + e + ')'} n b", "b"
    elif d.startswith("STATE "): d, e = f"def g : Nat → List UInt8 → UInt64 → {d[6:]} → UInt64\n  | 0, i, b, w => b\n  | n + 1, i, b, w => {LETS}g n i b {e if e[0] in '([⟨{' or ' ' not in e else '(' + e + ')'}", "b"
    return H + d + ("\n" if d else "") + f"def f : Nat → List UInt8 → UInt64 → UInt64\n  | 0, i, b => b\n  | n + 1, i, b => {LETS}{e}\ndef m (i : List UInt8) : List UInt8 := put [] (f 2 i (rd i 0))\n"
if __name__ == "__main__":
    step = int((sys.argv + ["1"])[1]); sys.argv = sys.argv[:1]; S = set(IT[::step]) | {x for x in IT if x[0] == x[2] and x[1] == V[x[0]][0]}   # each type in its own places: always
    print(len(IT), "programs in all"); IT = [x for x in IT if x in S]; acc = grid.main(IT, text, "typeplace" + "P" * PLAIN, ("type", "value", "place", "nr"), len(H), 40)
    assert {x[0] for x in acc if x[0] == x[2]} == set(T), collections.Counter(x[0] for x in acc if x[0] == x[2])
