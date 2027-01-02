"""fldty.py [STEP]: values of every type where a field is a `UInt64`: a Buf, a list, a tuple, a structure, as a variable, a call and an expression, in every way
to build a structure x place x use, also uses that do not look at the field or that read it as a Buf.  Only the declaration of the structure says that they are
wrong: a pair has no field types.  Checked as in grid.py (the compiler B2.bin accepts => Lean accepts, same results).  Run build.sh first.  Test glue, proves nothing."""
import chk, grid
chk.OWN = True
BAD = ["bb", "bnew", "(bpush bb b)", "(bset bb 0 b)", "idb bb", "idb bnew", "(bb)", "[]", "ll", "put [] b", "(put ll b)", "tt", "(b, b)", "tup b", "s", "(P.mk b b)", "idp s", "(if b < 3 then bb else bb)", "(let z := bb; z)", "(let z := tup b; z)", "let z := bb; z", "kb", "kl"]
GOOD = ["b", "h b", "(b + 1)", "s.x", "k0", "bsize bb", "(bget bb 0)", "(rd i 0)", "(let z := b; z)", "k0 + 1", "b - 3", "bsize (idb bnew)", "(h b)", "s.y + b", "rd i 0 + 1", "b <<< 3", "len' i"]
U = {"no": "b", "y": "p.y", "x": "p.x", "buf": "bsize p.x", "buf2": "bget p.y 0", "tup": "let (c, d) := p.x; c + d", "tup2": "let (c, d) := p.y; c + d", "pass": "(idp p).y", "match": "match p with | ⟨c, d⟩ => d"}
H = grid.H + "def idb (o : Buf) : Buf := bpush o 1\ndef tup (a : UInt64) : UInt64 × UInt64 := (a, a)\ndef kb : Buf := bpush bnew 7\ndef kl : List UInt8 := put [] 7\n"
LETS = "let k := 5; let bb := bpush bnew b; let ll := put [] b; let tt := tup b; "
IT = [(e, b, p, u) for e in BAD + GOOD for b in grid.B for p in grid.P if p != "loop" for u in U]
def text(e, b, p, u):
    v = grid.B[b].format(e=e)
    return H + "def mkp (i : List UInt8) (b k : UInt64) : P := " + LETS + "let s := P.mk b 9; " + (v if p == "result" else "s") + \
        "\ndef f (i : List UInt8) (s : P) (b : UInt64) : UInt64 := " + LETS + grid.P[p].format(b=v, u=U[u]) + "\ndef m (i : List UInt8) : List UInt8 := put [] (f i ⟨rd i 1, 4⟩ (rd i 0))\n"
if __name__ == "__main__": grid.main(IT, text, "fldty", ("value", "build", "place", "use"), len(H))
