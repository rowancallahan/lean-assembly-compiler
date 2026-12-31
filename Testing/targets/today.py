import subprocess,os
M0="\ndef m (x : List UInt8) : List UInt8 := put [] "
D=os.getcwd()+'/nano/'
def run(t,inp=b"\x01\x02\x03hello",mem="512"):
    open(D+'p.nano','w').write(t)
    if os.path.exists(D+'p.bin'): os.remove(D+'p.bin')
    subprocess.run([D+'nanorun',D+'B2.bin',D+'p.nano',D+'p.bin','1024'],capture_output=True)
    n=os.path.getsize(D+'p.bin') if os.path.exists(D+'p.bin') else 0
    if not n: return 0,None
    open(D+'in','wb').write(inp)
    if os.path.exists(D+'out'): os.remove(D+'out')
    r=subprocess.run([D+'nanorun',D+'p.bin',D+'in',D+'out',mem],capture_output=True,text=True)
    return n,(open(D+'out','rb').read() if os.path.exists(D+'out') else r.stderr)
if __name__=='__main__':
    CLS="inductive Cls where\n  | B | S | WS | ON | FSI | LRI | RLI | PDI | RLE | LRE | RLO | LRO | PDF | BN\n"
    T={}
    T['isIsoInit']=CLS+"def isIsoInit : Cls → Bool\n  | .RLI | .LRI | .FSI => true\n  | _ => false"+M0+"(if isIsoInit .RLI then 1 else 0)"
    T['isIsoInit rewritten match']=CLS+"def isIsoInit (c : Cls) : Bool :=\n  match c with\n  | .RLI => true\n  | .LRI => true\n  | .FSI => true\n  | _ => false\n"+M0+"(if isIsoInit .RLI then 1 else 0)"
    T['Bool const']="def deepCaps : Bool := false\n"+M0+"(if deepCaps then 1 else 0)"
    T['MIXC,mix']="def MIXC : UInt64 := 0x9E3779B97F4A7C15\n/-- Odd multiplier mod `2^50`: a bijection on 50-bit values. -/\n@[inline] def mix (x : UInt64) : UInt64 := (x * MIXC) &&& 0x3FFFFFFFFFFFF\n"+M0+"(mix (rd x 0))"
    T['cnt64U']="""@[inline] def cnt64U (x : UInt64) : UInt64 :=
  let t := (x ||| x >>> 1) &&& (0x5555555555555555 : UInt64)
  let a := (t &&& (0x3333333333333333 : UInt64)) + (t >>> 2 &&& (0x3333333333333333 : UInt64))
  let b := (a &&& (0x0f0f0f0f0f0f0f0f : UInt64)) + (a >>> 4 &&& (0x0f0f0f0f0f0f0f0f : UInt64))
  b % 255
"""+M0+"(cnt64U (rd x 0))"
    T['combU']="@[inline] def combU (cur nxt : UInt64) (z : Bool) (sh sh' : UInt64) : UInt64 :=\n  if z then cur else (cur >>> sh) ||| (nxt <<< sh')\n"+M0+"(combU 1 2 true 3 4)"
    T['eqWU']="@[inline] def eqWU (x sh m : UInt64) : Bool := ((x >>> sh) &&& m) == 0\n"+M0+"(if eqWU 1 2 3 then 1 else 0)"
    T['fold']="@[inline] def fold (x : UInt64) : UInt64 := (x ||| x >>> 1) &&& 0x5555555555555555\n"+M0+"(fold (rd x 0))"
    T['laneZ']="@[inline] def laneZ (m : UInt64) : UInt64 :=\n  let x := m ||| m >>> 2\n  let x := x ||| x >>> 4\n  let x := x ||| x >>> 8\n  ~~~x &&& 0x0001000100010001\n"+M0+"(laneZ (rd x 0))"
    T['lcU']="@[inline] def lcU (F : UInt64) : UInt64 :=\n  (F &&& (1 : UInt64)) + ((F >>> (16 : UInt64)) &&& (1 : UInt64)) + ((F >>> (32 : UInt64)) &&& (1 : UInt64)) +\n    ((F >>> (48 : UInt64)) &&& (1 : UInt64))\n"+M0+"(lcU (rd x 0))"
    T['revF']="@[inline] def revF (x : UInt64) : UInt64 :=\n  let x : UInt64 := ((x >>> 2) &&& (0x3333333333333333 : UInt64)) ||| ((x &&& (0x3333333333333333 : UInt64)) <<< 2)\n  (x >>> 32) ||| (x <<< 32)\n"+M0+"(revF (rd x 0))"
    T['zt']="@[inline] def zt (x : UInt64) : UInt64 :=\n  ~~~(((x &&& 0x7FFF7FFF7FFF7FFF) + 0x7FFF7FFF7FFF7FFF) ||| x) &&& 0x8000800080008000\n"+M0+"(zt (rd x 0))"
    T['stepH']="def HC : UInt64 := 0x9E3779B97F4A7C15\n@[inline] def stepH (v kmU : UInt64) (sh : UInt64) (bh : UInt64) : UInt64 :=\n  let h := ((v >>> sh) &&& kmU) * HC &&& kmU\n  if h < bh then h else bh\n"+M0+"(stepH 5 6 1 9)"
    T['newStrand']="inductive Strand where\n  | fwd | rev\ninductive Str2 where\n  | forward | reverse\ndef newStrand : Strand → Str2\n  | .fwd => .forward\n  | .rev => .reverse\ndef k (s : Str2) : UInt64 := match s with | .forward => 1 | .reverse => 2\n"+M0+"(k (newStrand .rev))"
    T['reportable']="inductive Tag where\n  | t1 | t1g | t1gm | t1um | t2\ndef reportable (ties : Bool) : Tag → Bool\n  | .t1 | .t1g | .t2 => true\n  | .t1gm | .t1um => ties\n  | _ => false\n"+M0+"(if reportable true .t1gm then 1 else 0)"
    T['Mate.other']="inductive Mate where\n  | one | two\ndef Mate.other : Mate → Mate\n  | .one => .two\n  | .two => .one\ndef k (s : Mate) : UInt64 := match s with | .one => 1 | .two => 2\n"+M0+"(k (Mate.other .one))"
    for k,t in T.items(): print(k,*run(t))
