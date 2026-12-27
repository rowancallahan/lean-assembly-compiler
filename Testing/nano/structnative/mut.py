"""mut.py SEED N: token and layout mutants of the accepted programs of cases.py; an accepted mutant must be valid Lean."""
import sys,re,random,chk
from cases import ACCEPT
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_']*|[0-9]+|:=|=>|==|<<<|>>>|&&&|\|\|\||\^\^\^|--|/-|-/|.", re.S)
PUNCT = ["(", ")", "{", "}", "⟨", "⟩", ",", ".", ":=", ":", ";", "|", "=>", "with", "+", "<", "=="]
def mutate(rnd, src):
    t = TOK.findall(src)
    idx = [i for i, x in enumerate(t) if not x.isspace()]
    ws = [i for i, x in enumerate(t) if x.isspace()]
    isn = lambda x: re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", x) is not None
    names = sorted({x for x in t if isn(x)})
    for _ in range(rnd.choice([1, 1, 2])):
        i = rnd.choice(idx); k = rnd.randrange(8)
        if k == 0: t[i] = ""
        elif k == 1: t[i] = t[i] + " " + t[i]
        elif k == 2:
            j = idx[min(idx.index(i) + 1, len(idx) - 1)]; t[i], t[j] = t[j], t[i]
        elif k == 3: t[i] = rnd.choice(names)
        elif k == 4: t[i] = rnd.choice(PUNCT)
        elif k == 5:   # a name by another name of the same kind (type-like: capitalised; else value-like)
            i = rnd.choice([j for j in idx if isn(t[j])])
            t[i] = rnd.choice([n for n in names if n[0].isupper() == t[i][0].isupper()] + ["UInt64"] * t[i][0].isupper())
        else:          # layout: a whitespace token by another
            i = rnd.choice(ws); t[i] = rnd.choice([" ", "", "\n", "\n  ", "\n    ", "  ", "\n "])
    return "".join(t)

B=[c[1] for c in ACCEPT]
if __name__=="__main__":
    seed,N=int(sys.argv[1]),int(sys.argv[2]); r=random.Random(seed); c=[]
    # only bases the prototype accepts
    v=chk.run(chk.S+"/mb",[(f"b{i}",b) for i,b in enumerate(B)],verbose=False); good=[B[int(n[1:])] for n in v if v[n]=="ACCEPT"]
    good+=[b.replace(";\n","\n") for b in good]
    for i in range(N): c.append((f"m{i}",mutate(r,r.choice(good))))
    chk.run(chk.S+f"/mu{seed}",c,allLean=False)
