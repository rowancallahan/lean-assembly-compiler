"""weird.py FILE WORKDIR (with nanorun as nr in it): programs, one after another: a line `=== name | inputs in hex, by commas`, then the text (with byte escapes if the name ends in *). For each: what nano says and what Lean says."""
import sys,os,subprocess,concurrent.futures as cf,re
H=os.path.dirname(os.path.abspath(__file__)); G=os.path.abspath(H+"/../../..")+"/"; B2=G+"Testing/nano/v2self/B2.bin"; PRE=open(G+"Nano/Main/Prelude.lean","rb").read(); FILE=os.path.abspath(sys.argv[1]); os.chdir(sys.argv[2])
def nano(n,src,ins):
    open(n+".lean","wb").write(src); r=subprocess.run(["./nr",B2,n+".lean",n+".bin","1024"],capture_output=True,text=True)
    if not os.path.exists(n+".bin") or os.path.getsize(n+".bin")==0: return None
    o=[]
    for i in ins:
        open(n+".in","wb").write(i); open(n+".out","wb").write(b""); r=subprocess.run(["./nr",n+".bin",n+".in",n+".out","256"],capture_output=True,text=True)
        s=re.search(r"a0 = (-?\d+)",r.stderr); o.append((int(s[1]) if s else r.stderr[:60], open(n+".out","rb").read()))
    return o
def lean(n,src,ins):
    ev="".join("\n#eval IO.println s!\"@{m [%s]}\"" % ",".join(map(str,i)) for i in ins)
    open(n+"_l.lean","wb").write(PRE+b"\n"+src+ev.encode())
    try: r=subprocess.run(["lean",n+"_l.lean"],capture_output=True,text=True,timeout=50,errors="replace")
    except subprocess.TimeoutExpired: return "timeout",[]
    err=[l for l in r.stdout.split("\n")+r.stderr.split("\n") if "error" in l]; err=[err[0].split("error",1)[1][:110]] if err else ["Lean crashed: deep recursion"] if "deep recursion" in r.stderr else []; return (err[0] if err else None),[bytes(eval(l[1:])) for l in r.stdout.split("\n") if l.startswith("@[")]
def one(t):
    n,ins,src=t; return n,ins,nano(n,src,ins),lean(n,src,ins)
if __name__=="__main__":
    ps=[]
    for b in open(FILE,"rb").read().split(b"=== ")[1:]:
        h,src=b.split(b"\n",1); n,i=h.decode().split("|"); n=n.strip()
        if n.endswith("*"): n=n[:-1]; src=re.sub(rb"\\x(..)",lambda m:bytes([int(m[1],16)]),src)
        ps.append((n,[bytes.fromhex(x.strip()) for x in i.split(",")],src))
    with cf.ThreadPoolExecutor(8) as e:
        for n,ins,a,(err,l) in e.map(one,ps):
            v="SAME" if a and not err and [x[1] for x in a]==l else "both refuse" if not a and err else "nano refuses" if not a else "LEAN REFUSES" if err else "DIFFERENT"
            f=lambda b:b.hex() if any(c<32 or c>126 for c in b) else repr(b.decode())
            print(f"{n:14} {v:12} nano {[(s,f(b[:24])) for s,b in a] if a else '-'}"+(f"  Lean {[f(x[:24]) for x in l]}" if v=="DIFFERENT" else "")+(f"  Lean: {err}" if err else ""))
