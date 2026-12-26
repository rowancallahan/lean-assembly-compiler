#!/usr/bin/env python3
"""mask_probe.py WORKDIR NUMSPEC [N] [SEED]: does the number rule give Lean's verdict on UInt32 programs?  (Testing/notes/UINT32.md)
Reference grammar only, no compiler.  NUMSPEC = a NumSpec.lean (that of keep_round1_strictgaps).  Two grammars are built in WORKDIR:
  shift  ParSpec as it is: a UInt32 result is masked by `<<< 32 >>> 32`
  node   the proposal: prim 10 = the mask of a UInt32 operator (the number rule runs on the program WITHOUT these nodes, `unmask`);
         prim 11 = the conversions toU32 / toU64 (an ordinary prim for the number rule).  Both mean x mod 2^32.
Every program is one def `a`; it is checked by Lean and by both grammars, and if accepted run on input values (Sem = Lean's value)."""
import json, os, random, re, subprocess, sys
R = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../.."))
W = os.path.abspath(sys.argv[1]); NS = open(sys.argv[2]).read(); N = int(sys.argv[3]) if len(sys.argv) > 3 else 600
rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 20261227)
LEAN = os.path.expanduser("~/.elan/bin/lean")
def sub(t, a, b):
    assert t.count(a) == 1, (t.count(a), a); return t.replace(a, b)
def lean(d, args, **k): return subprocess.run([LEAN, "--tstack=400000"] + args, cwd=d, capture_output=True, text=True, **k)
def build(name, patch):
    d = f"{W}/{name}"; env = dict(os.environ, LEAN_PATH=d)
    order = []
    def need(m):   # the modules and their repo imports, imports first
        for i in re.findall(r"^import (Nano\S+)", open(f"{R}/{m}.lean").read(), re.M): need(i.replace(".", "/"))
        if m not in order: order.append(m)
    for m in ["Nano/Lexer/DsSpec", "Nano/Parser/NumSpec", "Nano/Main/SemCore"]: need(m)
    for m in order:
        t = NS if m.endswith("NumSpec") else open(f"{R}/{m}.lean").read()
        if patch: t = patch.get(m, lambda q: q)(t)
        os.makedirs(os.path.dirname(f"{d}/{m}"), exist_ok=True); open(f"{d}/{m}.lean", "w").write(t)
        r = lean(d, ["-o", f"{m}.olean", f"{m}.lean"], env=env); assert r.returncode == 0, (name, m, (r.stdout + r.stderr)[:1500])
    return d, env
def par(t):
    t = sub(t, "(e : Nd) : Nd := .bin 7 (.bin 6 e (.const (UInt64.ofNat (64 - k)))) (.const (UInt64.ofNat (64 - k)))", "(e : Nd) : Nd := .prim 10 [e]")
    t = sub(t, ".bin op a (.bin 4 (.const (UInt64.ofNat n)) (.const (UInt64.ofNat (k - 1))))", ".bin op a (.const (UInt64.ofNat (n % k)))")
    t = sub(t, "def toU32Nd (e : Nd) : Nd := .bin 5 (maskU 32 e) (.bin 2 (.prim 1 []) (.prim 1 []))", "def toU32Nd (e : Nd) : Nd := .prim 11 [e]")
    t = sub(t, "def toU64Nd (e : Nd) : Nd := .bin 7 e (.const 0)", "def toU64Nd (e : Nd) : Nd := .prim 11 [e]")
    i = t.index("/-! ### fixed-width scalars"); j = t.index("\nend ParSpec", i); return t[:i] + t[j:]      # its #guards pin the old AST
UNMASK = """mutual
/-- the program without the mask nodes -/
def unmask : Nd → Nd
  | .prim 10 [e] => unmask e
  | .prim p as => .prim p (unmaskL as) | .call i as => .call i (unmaskL as) | .pair cs => .pair (unmaskL cs)
  | .bin op a b => .bin op (unmask a) (unmask b) | .ite c a b t e => .ite c (unmask a) (unmask b) (unmask t) (unmask e)
  | .letE s w v b => .letE s w (unmask v) (unmask b) | .loop z s => .loop (unmask z) (unmask s) | .cont e => .cont (unmask e)
  | .const v => .const v | .loc s w => .loc s w
def unmaskL : List Nd → List Nd | [] => [] | e :: r => unmask e :: unmaskL r
end
"""
def num(t):
    a = "def numOkP (p : List DefA) : Bool := p.all (numOkD (p.map (·.kind)) (p.map (·.nres)))\n"
    return sub(t, a, a.replace("numOkP", "numOkP0") + UNMASK + "def numOkP (p : List DefA) : Bool := numOkP0 (p.map fun d => { d with body := unmask d.body })\n")
def sem(t): return sub(t, "  | 9, [.b l, .w v] => push cx.κ l v\n", "  | 9, [.b l, .w v] => push cx.κ l v\n  | 10, [.w v] => .ok [.w (v % 4294967296)]\n  | 11, [.w v] => .ok [.w (v % 4294967296)]\n")
G = {"shift": build("shift", None), "node": build("node", {"Nano/Parser/ParSpec": par, "Nano/Parser/NumSpec": num, "Nano/Main/SemCore": sem})}

# ---- programs: (kind, result type, body, extra defs)
HAND = [("listed", "UInt32", b, "") for b in ["(p - 1) + (q <<< 3)", "3 + (p + q)", "if 7 == p + q then p else q", "let k := toU32 5; let c := p + q; c + k",
  "(p - 1) + q", "(p <<< 7) ||| (p >>> 25)", "1 + (p <<< 3)", "(p <<< 3) + 1", "(q >>> 3) + (p - 1)"]]
HAND += [("listed", "UInt64", "let k := 5; let c := p + q; toU64 c + (z + k)", "")]
HAND += [("literal-only", t, b, "") for t, b in [("UInt32", "p + (1 + 2)"), ("UInt32", "(1 + 2) + p"), ("UInt32", "p + (1 + 2 * 3)"), ("UInt32", "(1 + 2) * (p + q)"), ("UInt32", "5"), ("UInt32", "1 + 2"),
  ("UInt32", "if 1 < 2 then p else q"), ("UInt32", "if p < 1 + 2 then p else q"), ("UInt32", "toU32 5"), ("UInt32", "toU32 (1 + 2)"), ("UInt64", "toU64 5"), ("UInt64", "toU64 (1 + 2)"), ("UInt32", "if p < q then 0 else q"),
  ("UInt32", "if p < q then q else 0"), ("UInt32", "let k := 5; p + k"), ("UInt32", "let k := 5; k + p"), ("UInt32", "let k := 5; let j := k + p; j * k"), ("UInt32", "3 <<< 2"), ("UInt32", "p + (3 <<< 2)"), ("UInt32", "p / 0"), ("UInt32", "p + 4294967295"), ("UInt32", "p + 4294967296")]]
HAND += [("nested masks", "UInt32", b, "") for b in ["((p + q) * 3) - 1", "1 + (2 + (3 + p))", "((p <<< 3) <<< 5) + 1", "1 - ((p + 2) * (q - 3))", "(((p + 1) + 2) + 3) <<< 4", "3 * ((p <<< 1) + 1)", "toU32 (toU64 (p + 1) + 1) + 1"]]
HAND += [("32 beside 64", t, b, "") for t, b in [("UInt64", "let k := 5; z + k + toU64 (p + q)"), ("UInt64", "let k := 5; let c := p + 1; y + k"), ("UInt32", "let k := 5; let c := y + k; toU32 c + p"), ("UInt32", "let k := 5; let c := y + k; p + k"),
  ("UInt64", "toU64 p + z"), ("UInt64", "p + z"), ("UInt32", "p + z"), ("UInt64", "if p < q then z else y + 1"), ("UInt64", "if z < y then toU64 (p + 1) else 1"), ("UInt32", "if z < y then p + 1 else q"), ("UInt32", "if z < p then p else q")]]
HAND += [("shifts", t, b, "") for t, b in [("UInt32", "p <<< 0"), ("UInt32", "p <<< 32"), ("UInt32", "p <<< 33"), ("UInt32", "(p <<< 32) >>> 32"), ("UInt64", "(z <<< 32) >>> 32"), ("UInt64", "1 + ((z <<< 32) >>> 32)"), ("UInt64", "((z <<< 32) >>> 32) + 1"),
  ("UInt32", "(p - 1) >>> 3"), ("UInt32", "(p + 1) <<< 3"), ("UInt32", "p <<< q"), ("UInt32", "p >>> q"), ("UInt32", "let k := 3; p <<< k"), ("UInt32", "let k := 3; let c := p <<< 2; c + k"), ("UInt32", "let c := (p <<< 3); 1 + c"), ("UInt32", "p + (q <<< 3) + 1")]]
HAND += [("conversions", t, b, "") for t, b in [("UInt32", "toU32 z"), ("UInt32", "toU32 (z + 1)"), ("UInt32", "1 + toU32 z"), ("UInt32", "toU32 (1 + z)"), ("UInt64", "toU64 (toU32 z)"), ("UInt64", "1 + toU64 p"), ("UInt32", "toU32 p"), ("UInt64", "toU64 z"),
  ("UInt32", "toU32 (z <<< 3) + (p - 1)"), ("UInt32", "(p - 1) + toU32 (z <<< 3)"), ("UInt32", "(p - 1) + toU32 z"), ("UInt64", "let k := 3; toU64 (toU32 (z >>> 2)) + k")]]
HAND += [("tuples, calls, loops", t, b, e) for t, b, e in [("UInt32", "let (u, v) := (p + 1, q); u * v", ""), ("UInt32", "let (u, v) := (1, q); u + v", ""), ("UInt32", "g 3 + p", "def g (b : UInt32) : UInt32 := b + 1\n"), ("UInt32", "g (1 + 2) + p", "def g (b : UInt32) : UInt32 := b + 1\n"),
  ("UInt32", "l 5 p", "def l : Nat → UInt32 → UInt32\n  | 0, b => b\n  | n + 1, b => l n (b * 3 + 1)\n"), ("UInt32", "l 5 1", "def l : Nat → UInt32 → UInt32\n  | 0, b => 7\n  | n + 1, b => l n (1 + (b <<< 2))\n"),
  ("UInt32", "match z with | 0 => p + 1 | 1 => q | _ => p - q", ""), ("UInt32", "match p with | 0 => q | _ => p + 1", "")]]
def gen():
    env = {"32": ["p", "q"], "64": ["y", "z"], "lit": []}; k = [0]
    def e(t, d, mix):
        if rnd.random() < mix: t = "64" if t == "32" else "32"
        r = rnd.random()
        if d == 0 or r < 0.16:
            c = rnd.random()
            if c < 0.30: return str(rnd.choice([0, 1, 2, 3, 7, 31, 32, 255, 4294967295]))
            if c < 0.42 and env["lit"]: return rnd.choice(env["lit"])
            return rnd.choice(env[t])
        if r < 0.56: return f"({e(t, d-1, mix)} {rnd.choice(['+', '-', '*', '/', '%', '&&&', '|||', '^^^', '+', '-'])} {e(t, d-1, mix)})"
        if r < 0.72: return f"({e(t, d-1, mix)} {rnd.choice(['<<<', '>>>'])} {rnd.choice([1, 2, 3, 16, 31, 32, 33])})"
        if r < 0.84: return f"(toU32 {e('64', d-1, mix)})" if t == "32" else f"(toU64 {e('32', d-1, mix)})"
        u = rnd.choice(["32", "64"]); return f"(if {e(u, d-1, mix)} {rnd.choice(['<', '=='])} {e(u, d-1, mix)} then {e(t, d-1, mix)} else {e(t, d-1, mix)})"
    t = rnd.choice(["32", "64"]); mix = rnd.choice([0, 0, 0, 0.06]); b = ""
    for _ in range(rnd.choice([0, 0, 1, 1, 2, 3])):
        u = rnd.choice(["32", "64", "32", "64", "lit"]); n = f"k{k[0]}"; k[0] += 1
        b += f"let {n} := {rnd.randrange(300) if u == 'lit' else e(u, 2, mix)}; "; env[u].append(n)
    return "generated", "UInt" + t, b + e(t, rnd.choice([1, 2, 3]), mix), ""
P = HAND + [gen() for _ in range(N)]
def defs(t, b, x): return f"{x}def a (p q : UInt32) (y z : UInt64) : {t} := {b}\n"

# ---- Lean's verdict: one namespace per program
o = open(f"{W}/lean.lean", "w"); o.write("def rd (xs : List UInt8) (i : UInt64) : UInt64 := (xs.getD i.toNat 0).toUInt64\ndef toU32 (a : UInt64) : UInt32 := a.toUInt32\ndef toU64 (a : UInt32) : UInt64 := a.toUInt64\n")
line, at = 4, {}
for i, (_, t, b, x) in enumerate(P):
    s = f"namespace P{i}\n{defs(t, b, x)}end P{i}\n"; o.write(s)
    for _ in s.split("\n")[:-1]: at[line] = i; line += 1
o.close(); bad = set()
for l in lean(W, ["-DmaxErrors=1000000", "--json", "lean.lean"]).stdout.splitlines():   # default: Lean stops after 100 errors
    m = json.loads(l)
    if m["severity"] == "error": bad.add(at[m["pos"]["line"]])
ok = [i not in bad for i in range(len(P))]; assert any(ok) and not all(ok)

# ---- the grammars' verdicts and values
IN = "def in8 (x : List UInt8) (i : UInt64) : UInt64 := " + " ||| ".join(f"(rd x (i + {k}) <<< {8*k})" if k else "rd x i" for k in range(8)) + "\n"
def nano(t, b, x):
    r = "toU64 (a (toU32 (in8 x 0)) (toU32 (in8 x 8)) (in8 x 16) (in8 x 24))" if t == "UInt32" else "a (toU32 (in8 x 0)) (toU32 (in8 x 8)) (in8 x 16) (in8 x 24)"
    acc = "[]"
    for k in range(8): acc = f"put {'(' + acc + ')' if k else acc} {f'(r >>> {8*k})' if k else 'r'}"
    return defs(t, b, x) + IN + f"def m (x : List UInt8) : List UInt8 := let r := {r}; {acc}\n"
q = lambda s: json.dumps(s, ensure_ascii=False)
V = [0, 1, 7, 2**31, 2**32 - 1, 2**32, 2**64 - 1, 0x123456789abcdef0]; IV = [[rnd.choice(V) for _ in range(4)] for _ in range(12)]
HEAD = """import Nano.Main.SemCore
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec
open ParSpec NanoMain
def toU32 (a : UInt64) : UInt32 := a.toUInt32
def toU64 (a : UInt32) : UInt64 := a.toUInt64
def le8 (a : Nat) : List UInt8 := (List.range 8).map fun s => UInt8.ofNat (a >>> (8 * s))
def de (l : List UInt8) : Nat := l.foldr (fun b a => b.toNat + 256 * a) 0
def go (i : Nat) (s : String) (f : List Nat → Nat) (vs : List (List Nat)) : IO Unit := do
  let r := match (lexAll (s.utf8ByteSize + 1) s.toUTF8.toList).bind DsSpec.ds |>.bind refParse with
    | none => "grammar"
    | some p => if !NumSpec.numOkP p then "number" else
      if vs.all fun v => (match Sem 524288 p (v.flatMap le8) with | .ok o => o.length == 8 && de o == f v | .error _ => false) then "ok" else "VALUE"
  IO.println s!"{i} {r}"
"""
def ask(g):
    d, env = G[g]; t = HEAD
    for i, (_, ty, b, x) in enumerate(P):
        if ok[i]: t += f"namespace P{i}\n{defs(ty, b, x)}def f : List Nat → Nat\n  | [p, q, y, z] => (a (UInt32.ofNat p) (UInt32.ofNat q) (UInt64.ofNat y) (UInt64.ofNat z)).toNat\n  | _ => 0\nend P{i}\n"
        t += f"#eval go {i} {q(nano(ty, b, x))} {f'P{i}.f' if ok[i] else '(fun _ => 0)'} {IV if ok[i] else '[]'}\n"
    open(f"{d}/ask.lean", "w").write(t); r = lean(d, ["ask.lean"], env=env)
    v = dict(re.findall(r"^(\d+) (\w+)$", r.stdout, re.M)); assert len(v) == len(P), (len(v), len(P), r.stdout[-1500:], r.stderr[-500:])
    return [v[str(i)] for i in range(len(P))]
RES = {g: ask(g) for g in G}
kinds = list(dict.fromkeys(p[0] for p in P))
print(f"{len(P)} programs, Lean accepts {sum(ok)}\n\n{'':22}{'Lean ok':>8}" + "".join(f" | {g+': ok':>9}{'number':>8}{'grammar':>8}{'WRONG':>7}" for g in G))
for k in kinds:
    I = [i for i, p in enumerate(P) if p[0] == k]; s = f"{k:22}{sum(ok[i] for i in I):8}"
    for g in G:
        r = RES[g]; c = lambda x: sum(ok[i] and r[i] == x for i in I)
        s += f" | {c('ok'):9}{c('number'):8}{c('grammar'):8}{sum((not ok[i] and r[i] in ('ok', 'VALUE')) or r[i] == 'VALUE' for i in I):7}"
    print(s)
print("\nWRONG = accepted where Lean rejects, or a value that differs from Lean's; number / grammar = valid in Lean, rejected by that check")
for g in G:
    for i, (k, t, b, x) in enumerate(P):
        r = RES[g][i]
        if r == "VALUE" or (not ok[i] and r == "ok"): print(f"WRONG {g}: [{r}] {t} := {b}")
for i, (k, t, b, x) in enumerate(P):
    if ok[i] and RES["node"][i] != "ok" and k != "generated": print(f"narrow node: [{RES['node'][i]}] {t} := {b}")
json.dump([dict(kind=p[0], ty=p[1], body=p[2], lean=ok[i], **{g: RES[g][i] for g in G}) for i, p in enumerate(P)], open(f"{W}/res.json", "w"), indent=0)
