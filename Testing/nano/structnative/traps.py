"""Named cases: n_ nominal typing, l_ w_ g_ plain numbers, t_ types Lean finds late, b_ names bound twice, s_ scoping and projections; prints both verdicts."""
import chk,subprocess,sys
def L1(a):
    W,n=a; b=chk.PRE+"\nset_option linter.all false\nnamespace Orig\n"+open(f"{W}/{n}.src").read()+"\nend Orig\n"; f=f"{W}/{n}.o.lean"; open(f,"w").write(b)
    try: p=subprocess.run(["lean",f],capture_output=True,text=True,timeout=8)
    except subprocess.TimeoutExpired: return n,None
    return n,": error" not in p.stdout+p.stderr
H="structure P where\n  x : UInt64\n  y : UInt64\nstructure Q where\n  x : UInt64\n  y : UInt64\nstructure W where\n  v : UInt64\ndef g (a : UInt64) : P := ⟨a, 1⟩\n"
M=lambda e:"def m (x : List UInt8) : List UInt8 := put [] ("+e+")\n"
C=dict(
 n_other="def f (p : P) : Q := p\n"+M("(1)"),
 n_pair="def f (p : P) : UInt64 × UInt64 := p\n"+M("1"),
 n_arg="def h (q : Q) : UInt64 := q.x\ndef f (p : P) : UInt64 := h p\n"+M("1"),
 n_if="def f (p : P) (q : Q) : P := if p.x == 0 then p else q\n"+M("1"),
 n_one="def f (w : W) : UInt64 := w + 1\n"+M("1"),
 n_oneL="def f (a : UInt64) : W := a + 1\n"+M("1"),
 n_destr="def f (p : P) : UInt64 := let (a, b) := p; a + b\n"+M("1"),
 n_tuple="def f (a : UInt64) : P := (a, a)\n"+M("1"),
 n_noexp="def f (a : UInt64) : UInt64 := let p := ⟨a, a⟩; a\n"+M("1"),
 n_loop="def l : Nat → P → UInt64\n  | 0, p => p.x\n  | n + 1, p => l n (Q.mk 1 2)\n"+M("1"),
 l_shift="def f (a : UInt64) : UInt64 := let k := 1; let p := P.mk a (a >>> 3); k + p.y\n"+M("f (rd x 0)"),
 l_wrap="def f (a : UInt64) : UInt64 := let p := P.mk 5 7; (p.x - p.y) >>> 60\n"+M("f (rd x 0)"),
 l_wrap2="def f (a : UInt64) : UInt64 := let p := P.mk (5 - 7) a; p.x >>> 60\n"+M("f (rd x 0)"),
 l_wrap3="def f (a : UInt64) : UInt64 := let k := 5 - 7; let p := P.mk k a; p.x >>> 60\n"+M("f (rd x 0)"),
 l_match="def f (a : UInt64) : UInt64 := let p : P := { x := 5 - 7, y := a }; match p.x with | 0 => 1 | _ => 2\n"+M("f (rd x 0)"),
 l_match2="def f (a : UInt64) : UInt64 := let p := P.mk 5 7; match p.x - p.y with | 0 => 1 | _ => 2\n"+M("f (rd x 0)"),
 l_with="def f (p : P) : UInt64 := let k := 0; let q := { p with x := k - 1 }; q.x >>> 60\n"+M("f (g 3)"),
 l_fuel="def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l n (a + 1)\ndef f (p : P) : UInt64 := l p.x p.y\n"+M("1"),
 l_fuel2="def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => l n (a + 1)\ndef f (a : UInt64) : UInt64 := let k := 3; let p := P.mk k a; l k p.x\n"+M("1"),
 l_cmp="def f (a : UInt64) : UInt64 := let p := P.mk 5 7; if p.x - p.y < 3 then 1 else 2\n"+M("f 0"),
 l_order="def f (a : UInt64) : P := { y := a, x := 1 }\n"+M("1"),
 w_shl="def f (a : UInt64) : UInt64 := let p := P.mk (7 + (a <<< 3)) 1; p.x\n"+M("f (rd x 0)"),
 w_shl2="def f (a : UInt64) : UInt64 := let p : P := ⟨7 + (a <<< 3), 1⟩; p.x\n"+M("f (rd x 0)"),
 w_shl3="def f (a : UInt64) : UInt64 := let p : P := { x := (7) + (a >>> 3), y := 1 }; p.x\n"+M("f (rd x 0)"),
 w_shl4="def f (a : UInt64) : UInt64 := let p : P := { x := 5 <<< 3, y := a }; p.x\n"+M("f (rd x 0)"),
 w_shl5="def f (a : UInt64) : UInt64 := let p : P := { x := 5 <<< a, y := a }; p.x\n"+M("f (rd x 0)"),
 w_let="def f (a : UInt64) : UInt64 := let p : P := { x := 7 + (let k := a; k), y := 1 }; p.x\n"+M("f (rd x 0)"),
 w_if="def f (a : UInt64) : UInt64 := let p : P := ⟨if a < 3 then 5 else a >>> 3, 1⟩; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 w_if2="def f (a : UInt64) : UInt64 := let p : P := ⟨(if a < 3 then 5 else a >>> 3), 1⟩; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_mk="def f (a : UInt64) : UInt64 := let p := P.mk (5 - 7) 3; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_par="def f (a : UInt64) : UInt64 := let p : P := ⟨(5), a⟩; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_par2="def f (a : UInt64) : UInt64 := let p : P := ⟨(5), (7)⟩; if p.x - p.y < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_rec="def f (a : UInt64) : UInt64 := let p : P := { x := (5 - 7), y := a }; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_rec0="def f (a : UInt64) : UInt64 := let p : P := { x := 5 - 7, y := a }; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_with="def f (q : P) : UInt64 := let p := { q with x := (5 - 7) }; if p.x < 3 then 1 else 2\n"+M("f (g 1)"),
 g_ifpar="def f (a : UInt64) : UInt64 := let p : P := ⟨(if a < 3 then 5 - 7 else 1), a⟩; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 g_letpar="def f (a : UInt64) : UInt64 := let p : P := ⟨(let k := 5; k - 7), a⟩; if p.x < 3 then 1 else 2\n"+M("f (rd x 0)"),
 t_with="def f (p : P) (a : UInt64) : UInt64 := let q := { p with x := a }; match 64 + q.y with | 0 => 1 | _ => a\n"+M("f (g 1) 2"),
 t_withT="def f (p : P) (a : UInt64) : UInt64 := let q : P := { p with x := a }; match 64 + q.y with | 0 => 1 | _ => a\n"+M("f (g 1) 2"),
 t_shift="def f (p : P) (a : UInt64) : UInt64 := let q := (let z := a; { p with x := z }); q.y >>> 1\n"+M("f (g 1) 2"),
 t_match="def f (p : P) (a : UInt64) : UInt64 := let q := (match a with | 0 => p | _ => P.mk a a); q.y >>> 1\n"+M("f (g 1) 2"),
 t_matchT="def f (p : P) (a : UInt64) : UInt64 := let q : P := (match a with | 0 => p | _ => P.mk a a); q.y >>> 1\n"+M("f (g 1) 2"),
 t_arm="def f (p : P) (a : UInt64) : UInt64 := let q := { p with x := a }; match a with | 0 => (if q.y < 5 then 1 else 2) | _ => 3\n"+M("f (g 1) 2"),
 b_same="def f (p : P) (p : Q) : UInt64 := p.x\n"+M("f (g 1) (Q.mk 5 6)"),
 b_same2="def f (p : P) (p : Q) : Q := p\n"+M("(f (g 1) (Q.mk 5 6)) |> hq").replace("def m","def hq (q : Q) : UInt64 := q.y\ndef m").replace("(f (g 1) (Q.mk 5 6)) |> hq","hq (f (g 1) (Q.mk 5 6))"),
 b_same3="def f (p : P) (p : Q) : P := p\n"+M("1"),
 b_fuel="def l : Nat → P → UInt64\n  | 0, p => p.x\n  | n + 1, n => n.x\n"+M("1"),
 b_fuel2="def l : Nat → P → UInt64\n  | 0, p => p.x\n  | n + 1, m => l n m\n"+M("l 3 (g 4)"),
 b_inner="def f (p : P) (w : W) : UInt64 := let z := (let p := w; p.v); p.x + z\n"+M("f (g 3) (W.mk 9)"),
 b_inner2="def f (p : P) (q : Q) : UInt64 := let z := (let p := q; p.y); p.x * 10 + z\n"+M("f (g 3) (Q.mk 5 6)"),
 b_inner3="def f (p : P) (q : Q) : P := let z := (let p := q; p.y); p\n"+M("(let r := f (g 3) (Q.mk 5 6); r.x)"),
 b_letpair="def f (a : UInt64) : UInt64 := let (b, b) := (a, 2); b\n"+M("1"),
 b_pat="def l : Nat → P → P → UInt64\n  | 0, p, p => p.x\n  | n + 1, p, q => p.x\n"+M("1"),
 s_shadow="def f (p : P) : UInt64 := let p := p.x; p.y\n"+M("1"),
 s_shadow2="def f (p : P) : UInt64 := let p := g p.y; p.x\n"+M("f (g 1)"),
 s_scope="def f (p : P) : UInt64 := (let p := g 9; p.x) * p.y\n"+M("f ⟨2, 3⟩"),
 s_dot="def f (p : P) : UInt64 := p.1 + p.2\n"+M("f ⟨2, 3⟩"),
 s_dot3="def f (p : P) : UInt64 := p.3\n"+M("1"),
)
v=chk.run(chk.S+"/tr",[(k,H+c) for k,c in C.items()],verbose=False)
for k in C:
    a=L1((chk.S+"/tr",k))[1]; o=[l.split("true ")[1].strip('"') for l in subprocess.run(["lean",chk.S+f"/tr/{k}.lean"],capture_output=True,text=True).stdout.split("\n") if "EQ true" in l]
    if len(sys.argv)<2 or k[0] in sys.argv[1]: print(k,"nano:",v[k][:70],"| Lean:","accept" if a else "reject",*o[:3])
