import json,csv,collections,itertools,sys,os
L=os.environ["BLW"]+"/bk/"; F=json.load(open(L+"feat.json"))
S=[r for r in csv.DictReader(open(L+"s3.csv")) if r["status"].split(" ")[0] in("blocked","compiled","not") and not r["status"].startswith("not a function")]
lam=collections.Counter()
NOHOF={"GetElem?.getElem?","GetElem.getElem","PSigma.mk","InvImage","ForIn.forIn","ForIn'.forIn'","Eq.mpr","Eq.rec","ExceptCpsT.runCatch","Id.run","letFun","Eq.ndrec","False.elim","Decidable.casesOn","List.rec","Nat.rec","namedPattern","absurd","dbgTraceIfShared","Std.Legacy.Range.forIn'","MonadExcept.tryCatch","outOfBounds","WellFounded.Nat.fix","tryCatchThe","Pure.pure","MProd.mk","Except.bind","ExceptT.bind"}
def bl(j):
    b=set(); fs=j["f"]
    ty={f.split(":",1)[1] for f in fs if f.startswith(("c:","field:"))}
    def has(*p): return any(t==q or t.startswith(q+".") for t in ty for q in p)
    if has("IO","EIO","BaseIO"): b.add("IO")
    if has("Nat"): b.add("Nat")
    if has("Int"): b.add("Int")
    if has("String","Char","Substring"): b.add("String/Char")
    if has("Float"): b.add("Float")
    if has("List"): b.add("List")
    if has("Array","ByteArray","Subarray","Vector"): b.add("Array")
    if any(f.startswith("recursive:") for f in fs): b.add("recursive type")
    if "poly" in fs: b.add("polymorphism")
    if "classparam" in fs or any(f.startswith("class:") for f in fs): b.add("type classes")
    if "hkt" in fs: b.add("generic monads")
    ls=[f[4:] for f in fs if f.startswith("lam:")]
    for x in ls: lam[x]+=1
    if "hof" in fs or "funfield" in fs or any(x not in NOHOF for x in ls): b.add("function values")
    if "TYPEVALUED" in fs or "proof" in fs or any(f.startswith("indexed:") for f in fs) or has("Fin","Subtype"): b.add("dependent types / proofs")
    if has("WellFounded.fix","WellFounded.Nat.fix","WellFoundedRelation"): b.add("termination_by")
    if "c:sorryAx" in fs: b.add("SORRY")
    return b
if __name__=="__main__":
    B={}
    for r in S:
        j=F[r["file"]+":"+r["line"]]["j"]
        if j: B[r["file"][9:]+":"+r["line"]+" "+r["name"]]=bl(j)
    bad=[k for k,b in B.items() if "SORRY" in b]; io=[k for k,b in B.items() if "IO" in b and "SORRY" not in b]
    print(len(B),"sorry",len(bad),"IO",len(io)); B={k:b for k,b in B.items() if k not in bad and k not in io}
    json.dump({k:sorted(b) for k,b in B.items()},open(L+"book.json","w"),indent=0)
    n=collections.Counter(x for b in B.values() for x in b); a=collections.Counter(next(iter(b)) for b in B.values() if len(b)==1)
    print("programs",len(B),"no blocker",[k for k,b in B.items() if not b])
    for x,c in n.most_common(): print(f"{x:28}{c:5}{a[x]:5}",[k.split(' ')[1] for k,b in B.items() if b=={x}][:9])
    print(collections.Counter(len(b) for b in B.values()))
    print(collections.Counter(tuple(sorted(b)) for b in B.values()).most_common(22)); print(lam.most_common(50)); print(bad[:12])
    # greedy
    done=set(); 
    for _ in range(9):
        best=max((x for x in n if x not in done),key=lambda x:sum(b<=done|{x} for b in B.values())); done.add(best); print("greedy",best,sum(b<=done for b in B.values()))
    pr=sorted(((sum(b<={x,y} for b in B.values()),x,y) for x,y in itertools.combinations(n,2)),reverse=True)[:8]; print(pr)
