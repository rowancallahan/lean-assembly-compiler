"""new9.py : enums and `Bool` with the short structure forms (fields by number, `(f a).x`, `match p with | ⟨a, b⟩`), a loop counter at any place with parameters of every type, and `_` binders.  See attack.py."""
import importlib.util, itertools, os
_s = importlib.util.spec_from_file_location("mix6", os.path.dirname(os.path.abspath(__file__)) + "/mix6.py"); M6 = importlib.util.module_from_spec(_s); _s.loader.exec_module(M6); E3 = M6.E3
PRE = M6.A + "def fr (a b : UInt64) : R := ⟨kc a, kb b, f a, b⟩\n"
def pr(b, extra=""): return PRE + extra + M6.SIG + b + M6.CALL + E3.M
def use(e):   # one use per type an expression may have: at most one of them is right
    return [f"if {e} then 1 else 2", f"kd {e}", f"kp {e}", f"{e} + 1", f"kt {e} 5", f"let z := {e}; a", f"let z := {e}; if z == {e} then 1 else 2", f"match {e} with | true => 5 | false => a", f"match {e} with | .red => 5 | _ => a",
            f"let z : R := ⟨{e}, t, p, a⟩; kd z.c", f"let z : R := ⟨c, {e}, p, a⟩; kt z.b 3", f"let z : UInt64 := {e}; z >>> 1", f"let z : Bool := {e}; if z then 5 else 7", f"let z : C := {e}; kd z", f"if {e} = {e} then 1 else 2", f"if {e} == true then 1 else 2", f"if {e} == .red then 1 else 2", f"if !{e} then 1 else 2", f"if {e} && t then 1 else 2"]
def ideas():
    I = {"numbers": [], "projections of calls": [], "destructuring": [], "destructuring let": [], "counter places": [], "holes": []}
    for b in ("r", "(fr a b)", "p", "(f a)", "c", "t", "r.p", "(if t then r else fr a b)", "(R.mk c t p 5)"):
        for q in ("1", "2", "3", "4", "5", "0", "3.1", "3.2", "3.3", "2.1", "1.1", "2.2", "p.1", "p.2", "c.1", "x", "b", "c", "01", "3.x"):
            I["numbers" if b in ("r", "p", "c", "t", "r.p") else "projections of calls"] += [(f"{b}.{q}: {w[:30]}", pr(w)) for w in use(f"{b}.{q}")]
    R4 = ["⟨U, V, W, Z⟩", "⟨U, V, ⟨W, W2⟩, Z⟩", "{ c := U, b := V, p := W, u := Z }", "R.mk U V W Z", "⟨U, V, W⟩", "⟨U, V⟩", "⟨U, V, W, W2, Z⟩", "⟨U, _, _, Z⟩", "⟨U, V, W, _⟩", "⟨U, U, W, Z⟩", "⟨_, _, _, _⟩", "⟨.red, V, W, Z⟩", "⟨U, true, W, Z⟩", "⟨U, V, W, 5⟩", "⟨t, c, W, Z⟩", "⟨a, b, W, Z⟩", "(U, V, W, Z)"]
    E = ["kd U", "kt V 5", "kp W", "Z", "Z >>> 1", "if V then Z else 5 - 7", "if U == .red then 1 else 2", "if U == V then 1 else 2", "U", "V", "W", "W2", "W.1 + Z", "a", "kd c", "if t then a else b", "(5 - 7) >>> 60", "match U with | .red => 5 | _ => Z", "match V with | true => 1 | false => Z", "if V == t && U = c then 1 else 2"]
    nm = lambda s: s.replace("W2", "j").replace("U", "u").replace("V", "w").replace("W", "q").replace("Z", "n").replace("kn", "kn")
    for P in R4:
        for e in E:
            x, y = nm(P).replace("R.mk", "R.mk"), nm(e).replace("uInt64", "UInt64")
            for s in ("r", "fr a b"): I["destructuring"] += [(f"{s} {x} {y}", pr(f"match {s} with | {x} => {y}"))]
            I["destructuring"] += [(f"2 arms {x} {y}", pr(f"match r with | {x} => {y} | _ => 1"))]
            I["destructuring let"] += [(f"let {x} {y}", pr(f"let {x} := r; {y}")), (f"let z match {x} {y}", pr(f"let z := match r with | {x} => {y}; b")), (f"let z match shift {x} {y}", pr(f"let z := match r with | {x} => {y}; z >>> 60"))]
    T = {"C": ("c", "kd c", ["c", ".red", "(kc s)"]), "Bool": ("t", "(if t then 1 else 2)", ["t", "(!t)", "true"]), "P": ("p", "kp p", ["p", "⟨s, 5⟩", "(swap p)", "{ p with y := s }"]), "R": ("r", "kd r.c", ["r", "{ r with u := s }", "⟨kc s, t0, r.p, 5⟩"]), "UInt64": ("a", "a", ["a", "(5 - 7)", "(a + s)"])}
    ARG = {"C": ".blue", "Bool": "true", "P": "⟨a, 5⟩", "R": "(fr a b)", "UInt64": "7"}
    for ts in itertools.product(T, repeat=2):
        for pos in range(4):
            for k in range(4):
                ty = list(ts) + ["UInt64"]; ty.insert(pos, "Nat"); ns = [T[ts[0]][0] + "1", T[ts[1]][0] + "2", "s"]
                re1 = [T[ts[i]][2][k % len(T[ts[i]][2])].replace("t0", "true") for i in (0, 1)]
                for i in (0, 1):
                    v = T[ts[i]][0]; re1[i] = __import__("re").sub(rf"(?<![\w.]){v}(?!\w)", ns[i], re1[i]).replace("s2", "s")
                use2 = " + ".join(__import__("re").sub(rf"(?<![\w.]){T[ts[i]][0]}(?!\w)", ns[i], T[ts[i]][1]) for i in (0, 1))
                z = ns[:]; z.insert(pos, "0"); st = ns[:]; st.insert(pos, "n + 1"); rec = re1 + [f"(s * 3 + {use2})"]; rec.insert(pos, "n"); arg = [ARG[x] for x in ts] + ["b"]; arg.insert(pos, "(len' x)"); arg2 = arg[:]; arg2[pos] = "3"
                hol = z[:]; hol = [h if h in ("0", "s") else "_" for h in hol]
                for zz, nme in ((z, "names"), (hol, "holes")):
                    lp = f"def lp : {' → '.join(ty)} → UInt64\n  | {', '.join(zz)} => s\n  | {', '.join(st)} => lp {' '.join(rec)}\n"
                    I["counter places"].append((f"{ts} pos {pos} k {k} {nme}", PRE + lp + "def m (x : List UInt8) : List UInt8 := let a := rd x 0; let b := rd x 1; put (put [] (lp " + " ".join(arg) + ")) (lp " + " ".join(arg2) + ")\n"))
                bad = [y for y in rec]; i = 0 if pos else 1; bad[i], bad[(i + 1) if i + 1 != pos else i + 2] = bad[(i + 1) if i + 1 != pos else i + 2], bad[i]
                I["counter places"].append((f"swapped {ts} pos {pos} k {k}", PRE + f"def lp : {' → '.join(ty)} → UInt64\n  | {', '.join(z)} => s\n  | {', '.join(st)} => lp {' '.join(bad)}\n" + "def m (x : List UInt8) : List UInt8 := let a := rd x 0; let b := rd x 1; put [] (lp " + " ".join(arg) + ")\n"))
    for ty, v in (("C", ".red"), ("C", "c"), ("Bool", "true"), ("Bool", "t"), ("Bool", "(a < b)"), ("Bool", "(a == b)"), ("P", "p"), ("P", "⟨a, 5 - 7⟩"), ("R", "r"), ("UInt64", "(5 - 7)"), ("UInt64", "c"), ("Bool", "c"), ("C", "t"), ("P", "r")):
        for w in ("let _ : T := V; a", "let _ := V; a", "have _ : T := V; b", "have _ := V; b", "let _ : T := V; let _ := V; if t then 1 else 2", "let _ : T := V; _", "let (_, w) := (V, a); w", "let (w, _) := (a, V); w", "match V with | _ => a", "match V with | z => a", "k9 V", "k9 V + (if _ then 1 else 2)", "let z := V; let _ := z; b", "(fun _ => a) V", "if t then (let _ : T := V; a) else b"):
            I["holes"].append((f"{ty} {v} {w}", pr(w.replace("T", ty).replace("V", v), f"def k9 (_ : {ty}) : UInt64 := 9\n")))
            I["holes"].append((f"2 {ty} {v} {w}", pr(w.replace("T", ty).replace("V", v), f"def k9 (_ : {ty}) (_ : Bool := true) : UInt64 := 9\n" if "k9" in w else f"def k8 (_ _ : {ty}) (_ : Bool) : UInt64 := 9\n")))
    return I
