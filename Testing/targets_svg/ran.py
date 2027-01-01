"""ran.py: which definitions of lean-svg run for eight plain pictures, and where a result outside 64 bits comes up (the files of hook.c, without what runs at start-up).  Measuring tool."""
import subprocess,glob,re,bisect,collections,json
import os; S=os.environ["W"]; B=S+"/svg/.lake/build/bin/lean-svg"
PICS="01_triangle 02_rect_circle 03_curves 05_transform 06_evenodd 09_viewbox 104_root_background 19_sierpinski".split()
sym=sorted((int(a,16),n) for a,t,n in (l.split(maxsplit=2) for l in subprocess.run(["nm","--defined-only",B],capture_output=True,text=True,check=True).stdout.splitlines()) if t in "tT")
base=[n for a,n in sym if n=="__executable_start"]; AD=[a for a,_ in sym]
off=0
def name(x): return sym[bisect.bisect_right(AD,x)-1][1]
def read(p):
    F=set();G=set()
    for l in open(f"{S}/h/{p}.hk"):
        k,x=l.split(); (F if k=="F" else G).add(name(int(x,16)))
    return F,G
ST={}; INL={}; AR={}
for l in open(S+"/svg/stems.txt"):
    s,n,i,k=l.rstrip("\n").split("\t"); ST[s]=n; INL[n]=i=="1"; AR[n]=int(k)
def owner(s):
    if s.startswith(("_init_","initialize_","l___private_Lean")): return None
    t=s
    if t in ST: return ST[t]
    while "___" in t:
        t=t[:t.rindex("___")]
        if t in ST: return ST[t]
    return None
b,bg=read("BASE"); E=set(); big=collections.defaultdict(set); un=collections.Counter()
for p in PICS:
    F,G=read(p)
    for s in F-b:
        o=owner(s)
        if o: E.add(o)
        elif "LeanSvg" in s: un[s]+=1
    for s in G: big[s].add(p)
if __name__=="__main__":
    print("executed defs",len(E),"unknown svg symbols",len(un),list(un)[:12]); print("big in start-up",sorted(bg)); print("big",{s:len(v) for s,v in big.items() if s not in bg})
