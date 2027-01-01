"""table.py: the tables of TARGETS_SVG.md; writes svg_path.txt next to itself.  Measuring tool."""
from main_path import *
FN=[n for n in P if X.AR[n]>0]; BP={n:B[n] for n in P}; CP={n:{c for c in C[n] if c in P} for n in P}
STG=[("reading the file and its XML",("LeanSvg.Xml","LeanSvg.Bytes","Main","LeanSvg.Cli")),("what the elements say (styles, groups, colours)",("LeanSvg.Svg","LeanSvg.Css","LeanSvg.Units","LeanSvg.Use","LeanSvg.Viewport","LeanSvg.RootFit","LeanSvg.SvgImage")),("paths, transforms, curves",("LeanSvg.Geom","LeanSvg.Fixed","LeanSvg.BasicShape")),("filling",("LeanSvg.Raster","LeanSvg.Shader")),("pixels",("LeanSvg.Canvas",)),("the whole picture",("LeanSvg.Render",)),("writing PNG",("LeanSvg.Png",))]
def stage(n):
    for s,m in STG:
        if U[n]['m'] in m: return s
    return "others that run in every picture"
G={'`Nat` arithmetic':'`Nat` arithmetic','`Int`':'`Int`','UInt32, UInt16':'small words','USize, Int64, Int32':'small words','ByteArray':'byte arrays','Array of numbers':'arrays of numbers','Array of structures or pairs':'arrays of structures','Array of arrays/strings':'arrays of arrays','List of other things':'lists','`for`, `let mut`':'`for`, `let mut`','`fun` to map, foldl, ..':'functions as values','local functions':'functions as values','function parameters':'functions as values','function fields':'functions as values','Except, State, own monads':'`do`, Except','`do` with Option':'`do`, Except','recursive types':'trees','String/Char':'String','HashMap':'rest','match on two values':'rest','type parameters':'rest','IO':'rest','proofs, Fin':'rest','numbers above 64 bits':'above 64 bits','numerals above 64 bits':'above 64 bits','Task, Thunk':'rest','type classes':'rest','termination_by':'rest'}
g=lambda b:{G[x] for x in b}
BG={n:g(b) for n,b in BP.items()}; cnt=collections.Counter(x for n in FN for x in BG[n]); al=collections.Counter(next(iter(BG[n])) for n in FN if len(BG[n])==1)
fs=collections.Counter(G.get(first(n),first(n)) for n in FN)
own=lambda d:sum(BG[n]<=d for n in FN); wh=lambda d:len([n for n in closed(BG,CP,d) if X.AR[n]>0])
if __name__=='__main__':
    print(len(FN),"functions, constants",len(P)-len(FN)); print("nothing",own(set()),wh(set()))
    for x,c in cnt.most_common(): print(f"{x:24} need {c:4} first {fs[x]:4} only {al[x]:4}")
    d=set(); r=set(cnt)
    while r:
        b=max(r,key=lambda x:(own(d|{x}),wh(d|{x}),cnt[x])); d.add(b); r.discard(b); print(f"  -> {b:24} {own(d):4} {wh(d):4}")
    print("the order of the message"); d=set()
    for x in ['`Nat` arithmetic','`Int`','byte arrays','arrays of numbers','`for`, `let mut`','small words','functions as values','arrays of structures','arrays of arrays','lists','trees','`do`, Except','String','above 64 bits','rest']: d.add(x); print(f"  {x:24} {own(d):4} {wh(d):4}")
    for s in [s for s,_ in STG]+["others that run in every picture"]:
        l=[n for n in FN if stage(n)==s]; print(s,len(l),collections.Counter(G.get(first(n),first(n)) for n in l).most_common())
    print("median needs",sorted(len(BG[n]) for n in FN)[len(FN)//2]); A={'`Nat` arithmetic','`Int`','byte arrays','arrays of numbers','`for`, `let mut`'}
    for s in [s for s,_ in STG]: l=[n for n in FN if stage(n)==s]; c=closed(BG,CP,A); print("  numbers+arrays+for",s,len(l),sum(BG[n]<=A for n in l),sum(n in c for n in l),[n.split('.')[-1] for n in l if not BG[n]<=A][:12])
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"svg_path.txt"),"w") as f:
        f.write("# function | part | the first thing that stops it | everything that stops it (table.py; names of classify.py)\n")
        for n in sorted(FN,key=lambda n:([s for s,_ in STG]+["others that run in every picture"]).index(stage(n))*10**9+U[n]['l']): f.write(f"{n} | {stage(n)} | {first(n)} | {', '.join(sorted(B[n]))}\n")
    print("Float anywhere:",[n for n in U if any("Float" in k for k in U[n]['f'])])
