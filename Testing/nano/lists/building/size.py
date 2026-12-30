import re,subprocess
S="/tmp/claude-0/s/312860961646/scratchpad/"; s=open(S+"wt/Testing/nano/v2self/self_S_input.txt").read()
D=re.split(r"(?=^def )",s,flags=re.M); N=[re.match(r"def (\S+)",d)[1] if d.startswith("def") else "" for d in D]
def sz(k): return len(subprocess.run([S+"free3/new"],input=("".join(D[:k])+"\ndef m (x : List UInt8) : List UInt8 := put [] 1\n").encode(),capture_output=True).stdout)
def rng(a,b):
    p=sz(N.index(a)); o=[]
    for k in range(N.index(a),N.index(b)+1):
        q=sz(k+1); assert q; o.append((q-p,N[k])); p=q
    return o
for a,b in (("t279","t309"),("t400","t430")):
    o=rng(a,b); print(a,"-",b,sum(x for x,_ in o)); print("  "+", ".join(f"{n} {x}" for x,n in sorted(o,reverse=True)))
