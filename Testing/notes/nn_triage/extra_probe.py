#!/usr/bin/env python3
"""extra_probe.py DIR OUT : the NN_TRIAGE candidate probes (155 one-construct programs: else-if chains, unary minus,
where / let rec / local fun, def forms incl. `fun` bodies and ASCII `->`, do / return / Id.run, comments in odd spots,
have, method-call spellings, Bool/Prop conditions).  Each is elaborated by Lean (Prelude inlined) and compiled by
DIR/B2.bin under qemu-riscv64 DIR/shim_rv (as widen_probe.py; NOT run/nanorun.c, which rejects programs B2 accepts).
Prints one row per probe: ok / NARROW (Lean-valid, nano rejects) / both-rej / GAP!! (nano accepts, Lean rejects);
exit 1 on a GAP.  OUT: work directory (rows.json).  UNPROVEN test glue."""
import os, subprocess, sys, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../nano/v2self/run")); import runcode as RC   # accept / reject / crash
from concurrent.futures import ThreadPoolExecutor
R=os.path.abspath(os.path.join(os.path.dirname(__file__),"../../.."))
D=sys.argv[1]; OUT=sys.argv[2]; os.makedirs(OUT,exist_ok=True)
B2=f"{D}/B2.bin"; PRE=open(f"{R}/Nano/Main/Prelude.lean").read()
W=("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) "
   "(v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n")
M="def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1) (rd x 2))\n"
F="def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n"
MF="def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"
P=[]
def E(c,e): P.append((c,f"def g (a b c : UInt64) : UInt64 := {e}\n{W}{M}"))
def G(c,s): P.append((c,s))
for e in ["if a == 1 then b else if a == 2 then c else a","if a == 1 then b\n  else if a == 2 then c\n  else a","if a == 1 then\n    b\n  else if a == 2 then\n    c\n  else\n    a",
          "if a < 1 then 1 else if a < 2 then 2 else if a < 3 then 3 else if a < 4 then 4 else 5"]: E("else-if",e)
for e in ["-1","a + -1","a + (-1)","-a","a - -1","(-1) + a","-1 + a","a * -2","0 - 1","-(a + b)","- 1"]: E("unary-minus",e)
G("where",f"def g (a b c : UInt64) : UInt64 := h a + b\nwhere h (z : UInt64) : UInt64 := z + 1\n{W}{M}")
G("where",f"def g (a b c : UInt64) : UInt64 := h a + b\n  where h (z : UInt64) : UInt64 := z + 1\n{W}{M}")
G("where",f"def g (a b c : UInt64) : UInt64 := h a + b\n  where\n    h (z : UInt64) : UInt64 := z + 1\n{W}{M}")
G("let-rec",f"def g (a b c : UInt64) : UInt64 :=\n  let rec h (z : UInt64) : UInt64 := z + 1\n  h a + b\n{W}{M}")
G("let-fun",f"def g (a b c : UInt64) : UInt64 :=\n  let h (z : UInt64) : UInt64 := z + 1; h a + b\n{W}{M}")
G("let-fun",f"def g (a b c : UInt64) : UInt64 :=\n  let h := fun (z : UInt64) => z + 1; h a + b\n{W}{M}")
for s in ["def g : UInt64 → UInt64 → UInt64 → UInt64 := fun a b c => a + b","def g : UInt64 → UInt64 → UInt64 → UInt64 := fun a b _ => a + b",
          "def g : UInt64 → UInt64 → UInt64 → UInt64 := fun (a b c : UInt64) => a + b","def g : UInt64 → UInt64 → UInt64 → UInt64 := fun (a : UInt64) (b : UInt64) (c : UInt64) => a + b",
          "def g (a : UInt64) : UInt64 → UInt64 → UInt64 := fun b c => a + b","def g : UInt64 → UInt64 → UInt64 → UInt64 := λ a b c => a + b","def g : UInt64 → UInt64 → UInt64 → UInt64 :=\n  fun a b c => a + b",
          "def g : UInt64 → UInt64 → UInt64 → UInt64\n  | a, b, c => a + b","def g : UInt64 -> UInt64 -> UInt64 -> UInt64 := fun a b c => a + b","def g : UInt64 → UInt64 → UInt64 → UInt64 := fun a b c ↦ a + b",
          "def g (a b c : UInt64) := a + b","def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := a + b","def g (a b : UInt64) (c : UInt64) : UInt64 := a + b","def g (a b c : UInt64) : UInt64 := (fun z => z + 1) a",
          "def g(a b c : UInt64) : UInt64 := a + b","def g (a b c : UInt64): UInt64 := a + b","def g (a b c : UInt64) :UInt64 := a + b","def g (a b c:UInt64) : UInt64 := a + b","def g (a b c : UInt64) : UInt64 :=a + b","def g (a b c : UInt64) : UInt64:= a + b",
          "def g (a b c : (UInt64)) : UInt64 := a + b","def g (a b c : UInt64) : (UInt64) := a + b","def g {a b c : UInt64} : UInt64 := 1","def g (a b _c : UInt64) : UInt64 := a + b","def g (a b _ : UInt64) : UInt64 := a + b"]:
    G("def-form", s+"\n"+W+M)
G("arrow",F.replace("→","->")+W+MF)
G("arrow","def f : Nat -> List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n"+W+MF)
G("arrow",F.replace("=>","↦")+W+MF)
for e in ["do a + b","do\n  a + b","Id.run do\n  return a + b","Id.run do\n  let v := a + 1\n  return v + b","Id.run do\n  let mut v := a\n  v := v + 1\n  return v","Id.run do\n  let mut v := a\n  for i in [0:3] do\n    v := v + 1\n  return v",
          "Id.run (do return a + b)","Id.run do\n  pure (a + b)","Id.run do\n  if a == 1 then return b\n  return c","(pure (a + b) : Id UInt64)"]: E("do/return",e)
for e in ["a + /- c -/ b","a + b -- c","a +\n  -- c\n  b","/- c -/ a + b","a + b /- c -/","a + b\n-- trailing\n","a + b\n  -- indented trailing","a + b\n/-- doc -/","let v := a; -- c\n  v + b","if a == 1 -- c\n  then b else c","if a == 1 then /- t -/ b else /- e -/ c","(a /- x -/ )","a + b /- nested /- c -/ d -/","a + b /-! mod -/","a + b --","a + b /--/ c -/"]: E("comment",e)
G("comment",f"-- first\ndef g (a b c : UInt64) : UInt64 := a + b\n{W}{M}")
G("comment",f"def /- c -/ g (a b c : UInt64) : UInt64 := a + b\n{W}{M}")
G("comment",f"def g (a b c : UInt64) /- c -/ : UInt64 := a + b\n{W}{M}")
G("comment",f"def g (a b c : /- c -/ UInt64) : UInt64 := a + b\n{W}{M}")
G("comment",f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}-- end")
G("comment",f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}/- end -/\n")
G("comment",f"/-! module doc -/\ndef g (a b c : UInt64) : UInt64 := a + b\n{W}{M}")
G("comment",F.replace("| 0, x","-- arm\n  | 0, x")+W+MF)
G("comment",F.replace("x, i, a => a\n","x, i, a => a -- base\n")+W+MF)
G("comment",F.replace("| 0, x","| /- z -/ 0, x")+W+MF)
for e in ["have v := a; v","have v := a + 1; v + b","let v := a; have u := v; u","show UInt64 from a + b","(a + b : UInt64)","a + b |>.add c","a.add b","UInt64.add a b","a + b + c + a + b + c","a\n  + b","id a","(a, b).1","a |> id","Nat.toUInt64 5","a.toNat.toUInt64","5 + 5","a + 1 + 1","(a + b)\n","a + b;","a + b\n\n",
          "let v := a + 1; let u := v + 1; u","let v := a + 1 ; v","let v:=a+1;v","let  v  :=  a ;  v","let v := a;v","let v := a;\n  v","let _ := a; b","let x1 := a; let x2 := x1; x2",
          "if a == 1 then b else c","if a == 1 then b else (c)","if a=1 then b else c","if a = 1 then b else c","if a ≠ 1 then b else c","if a ≤ 1 then b else c","if a ≥ 1 then b else c","if 1 < a then b else c","if a < b then a else if b < c then b else c","if h : a == 1 then b else c","bif a == 1 then b else c","cond (a == 1) b c","if a == 1 ∨ b == 2 then b else c","if ¬ (a == 1) then b else c","if True then a else b","if true then a else b",
          "a + 1 * 2","a +1","a+ 1","a <<< 3","a >>> 3 + 1","a &&& 255","a ||| 1","a ^^^ 1","a % 2","a / 2","a * b * c","a - b - c","a ^ 2","a ∣∣∣ b","max a b","min a b","a.land b","a + (b)","((a + b))","a + b * c - a / (b + 1)","~~~a","a &&& ~~~b","a.xor b","2^10","a + 2^3","1 <<< 4"]: E("misc",e)
def nano(i,src):
    d=f"{OUT}/p{i}"; open(d+".lean","w").write(src)
    return RC.compiled(["qemu-riscv64",f"{D}/shim_rv",B2],src.encode()) is not None
def lean(i,src):
    d=f"{OUT}/p{i}"; open(d+"_l.lean","w").write(PRE+"\n"+src)
    p=subprocess.run([os.path.expanduser("~/.elan/bin/lean"),d+"_l.lean"],capture_output=True,text=True,timeout=600)
    return p.returncode==0 and "error" not in p.stdout
def one(a): i,(c,s)=a; return [i,c,nano(i,s),lean(i,s),s]
rows=list(ThreadPoolExecutor(4).map(one,enumerate(P)))
json.dump(rows,open(f"{OUT}/rows.json","w"))
for i,c,n,l,s in rows:
    tag={(True,True):"ok",(False,True):"NARROW",(False,False):"both-rej",(True,False):"GAP!!"}[(n,l)]
    ls=[x for x in s.split('\n') if not x.startswith('def w (v') and not x.startswith('def m (x : List UInt8) : List UInt8 := w (')]
    print(i,c,tag,'|','⏎'.join(ls)[:150])
gaps=sum(1 for r in rows if r[2] and not r[3]); nar=sum(1 for r in rows if r[3] and not r[2])
print(f"extra_probe: {len(rows)} probes, {gaps} GAP, {nar} narrow")
both = sum(1 for r in rows if r[2] and r[3]); assert 3 * both >= len(rows), f"nano accepts {both} of {len(rows)} probes, under a third: the test covers little"
sys.exit(1 if gaps else 0)
