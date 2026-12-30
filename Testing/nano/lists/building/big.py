import subprocess,re,time,os
F="/tmp/claude-0/s/312860961646/scratchpad/free3/"; W="/tmp/claude-0/s/312860961646/scratchpad/lay/mw/"
P={"up":("def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => if b.toUInt64 - 97 < 26 then (b.toUInt64 - 32).toUInt8 :: f t else b :: f t\n",lambda x:bytes(c-32 if 97<=c<123 else c for c in x)),
"rev":("def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => f t ++ [b]\n",lambda x:x[::-1]),
"crlf":("def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => (if b.toUInt64 == 10 then [13, 10] else [b]) ++ f t\n",None),
"crlf2":("def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => if b.toUInt64 == 10 then 13 :: 10 :: f t else b :: f t\n",lambda x:x.replace(b"\n",b"\r\n")),
"drop":("def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => if b.toUInt64 == 10 then t else f t\n",lambda x:x[x.index(10)+1:] if 10 in x else b""),
"copy":("def f (x : List UInt8) : List UInt8 := x\n",lambda x:x)}
import random; r=random.Random(5); x=bytes(r.choice(b"abcXYZ  \n019") for _ in range(2**20)); open(W+"big","wb").write(x)
for k,(t,m) in P.items():
  c=subprocess.run([F+"new"],input=(t+"def m (x : List UInt8) : List UInt8 := f x\n").encode(),capture_output=True).stdout
  if not c: print(f"{k:6} refused"); continue
  open(W+k+".b","wb").write(c)
  for mb in (1024,128):
    t0=time.time(); e=subprocess.run([F+"nanorun",W+k+".b",W+"big",W+k+".o",str(mb)],capture_output=True,text=True).stderr; a=re.search(r"a0 = (-?\d+)",e)[1]
    print(f"{k:6} {len(c):5} bytes of code, {mb:4} MB: a0={a} {'right' if a in '01' and m and open(W+k+'.o','rb').read()==m(x) else '?'} {time.time()-t0:.2f}s")
