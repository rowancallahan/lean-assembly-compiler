"""today.py: gives the unchanged source text of every definition that misses nothing (with its types and callees) to nano.  Measuring tool."""
from main_path import *
import os
strip=lambda t:'\n'.join(l for l in re.sub(r'--.*','',re.sub(r'/-.*?-/','',t,flags=re.S)).split('\n') if l.strip())
import importlib.util
R0=os.path.dirname(os.path.abspath(__file__))+"/../nano/why/test.py"; sys.argv=["w",X0+"/why"]; sp=importlib.util.spec_from_file_location("whyt",R0); Y=importlib.util.module_from_spec(sp); sp.loader.exec_module(Y); Y.build()
SRC=X0+"/src/"
def lines(m): return open(SRC+m.replace(".","/")+".lean").read().split("\n")
TY={}
for m in {r['m'] for r in R.values() if not r['m'].startswith('LeanSvg.Fonts')}:
    L=lines(m)
    for i,l in enumerate(L):
        g=re.match(r"(?:private )?(structure|inductive) ([\w.]+)",l)
        if g:
            j=i+1
            while j<len(L) and (L[j].startswith((" ","deriving")) or (L[j].strip()=="" and j+1<len(L) and L[j+1].startswith("  "))): j+=1
            TY.setdefault(g[2].split(".")[-1],strip("\n".join(L[i:j])))
def text(n):
    r=U[n]; L=lines(r['m'])[r['l']-1:r['e']]; t="\n".join(L); return re.sub(r"^(/--.*?-/\s*)","",t,flags=re.S)
def prog(n):
    o=[]; s=set()
    def go(x):
        if x in s: return
        s.add(x)
        for c in R[x]['calls']:
            if c in U: go(c)
        o.append(x)
    go(n); ts="\n".join(text(x) for x in o); ty=[]
    def t(w):
        for k in re.findall(r"[A-Z]\w*",w):
            if k in TY and k not in done: done.add(k); t(TY[k]); ty.append(TY[k])
    ts=re.sub(r'\b(Xml|Grad|ClipMode)\.(?=[a-z])','',ts); done=set(); t(ts)
    return "\n".join(ty+[ts])+"\ndef m (x : List UInt8) : List UInt8 := []\n"
free=sorted(n for n in B if not B[n] and closed(B,C,set())); cl=closed(B,C,set()); res={}
for n in sorted(cl): res[n]=Y.verdict(prog(n).encode())[3]
if __name__=='__main__':
    print('accepted with Option or fields',[n for n in cl if res[n]=='accepted' and re.search(r'Option|structure|inductive .*\n.*\(',prog(n))])

    print("fitting with all callees",len(cl)); fa=[n for n in cl if X.AR[n]>0]
    print("constants",len(cl)-len(fa),"accepted",sum(res[n]=='accepted' for n in cl if X.AR[n]==0)); print("functions",len(fa),"accepted",sorted(n for n in fa if res[n]=='accepted'))
    for n in sorted(cl):
        if res[n]!='accepted': print("  refused",n,X.AR[n],res[n][:110],"|",text(n).replace("\n"," ⏎ ")[:150])
    print("on the path: functions",len([n for n in P if X.AR[n]>0]),"constants",len([n for n in P if X.AR[n]==0]),"accepted functions",[n for n in P if X.AR[n]>0 and res.get(n)=='accepted'],"accepted constants",len([n for n in P if X.AR[n]==0 and res.get(n)=='accepted']))
