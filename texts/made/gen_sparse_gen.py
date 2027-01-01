#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""gen_sparse_gen.py NANO OUT: writes OUT, nano's code generator (Nano/Codegen/Gen.lean, what its main loop calls) over the sparse heap of membound's Sparse.lean, with a
proof for every def that it is the same function. The method is that of membound's gen_sparse.py; here results may also be nested pairs of buffers."""
import re, sys
src = open(sys.argv[1] + "/Nano/Codegen/Gen.lean").read()
src = re.sub(r"/-.*?-/", "", src, flags=re.S)
src = re.sub(r"--.*", "", src)
chunks = [c.strip() for c in re.split(r"(?m)^(?=def |end C|attribute )", src) if c.startswith("def ")]
defs = {c.split()[1]: c for c in chunks}
uses = lambda c: [w for w in re.findall(r"\bg_?\d+\b", c) if w in defs]
need, todo = set(), ["g34", "g54", "g55", "g56", "g39"]
while todo:
    n = todo.pop()
    if n not in need:
        need.add(n); todo += uses(defs[n])
head = lambda c: re.split(r":=|\n\s*\|", c)[0]
copied = [n for n in defs if n in need and "Buf" in head(defs[n]) and n != "g83"]
kept = sorted(need - set(copied) - {"g83"})
ops = {"Buf": "SB", "g83": "spush", "bget": "sget", "bset": "sset", "bpush": "spush", "bsize": "ssize", "bnew": "snew"}
def split_top(s, sep):
    d, out, last = 0, [], 0
    for i, ch in enumerate(s):
        d += (ch == "(") - (ch == ")")
        if d == 0 and ch == sep:
            out.append(s[last:i]); last = i + 1
    out.append(s[last:])
    return [x.strip() for x in out]
def fn(t):
    t = t.strip()
    if t.startswith("(") and len(split_top(t, "×")) == 1: return fn(t[1:-1])
    p = split_top(t, "×")
    if len(p) > 1:
        a, b = fn(p[0]), fn("×".join(p[1:]))
        return "id" if a == b == "id" else f"(Prod.map {a} {b})"
    return "A.val" if t == "Buf" else "id"
wrap = lambda f, x: x if f == "id" else f"({f} {x})"
def arity(n):
    return sum(len(ns.split()) for ns, t in re.findall(r"\(([^():]+):\s*([^()]+)\)", head(defs[n])))
# the numbers and encoders that are used as they are: the proofs take their values as letters, or the kernel computes with unknown 64-bit words
words = ", ".join(f"(``C.{n}, {arity(n)})" for n in kept if arity(n) > 0)
def sb(s):
    n = 0
    while True:
        m = re.search(r"let \((\w+), (\w+)\) := ([^;]+);", s)
        if not m: break
        a, b, e = m.groups(); p = f"q{n}_"; n += 1
        s = s[:m.start()] + f"let {p} := {e}; let {a} := {p}.1; let {b} := {p}.2;" + s[m.end():]
    for a, b in ops.items():
        s = re.sub(rf"\b{a}\b", b, s)
    return s
out = ["/- written by gen_sparse_gen.py; do not edit -/", "import Lean", "import Sparse", "import Nano.Codegen.Gen", "",
       "set_option linter.unusedVariables false", "set_option linter.unusedSimpArgs false",
       "set_option maxRecDepth 100000", "set_option maxHeartbeats 1000000", "set_option autoImplicit false", "",
       "namespace CS", "open C (" + " ".join(kept) + ")", "",
       "theorem pm {a b c d : Type} (f : a → c) (g : b → d) (p : a × b) : Prod.map f g p = (f p.1, g p.2) := by cases p; exact Prod.map_apply f g _ _",
       "open Lean Meta Elab Tactic in",
       "elab \"gen_words\" : tactic => do",
       "  let names : List (Name × Nat) := [" + words + "]",
       "  for g in (← getGoals) do",
       "    let mut g := g",
       "    while true do",
       "      let some e := (← instantiateMVars (← g.getType)).find? (fun e => !e.hasLooseBVars && e.isApp && names.any (fun p => e.getAppFn.isConstOf p.1 && e.getAppNumArgs == p.2)) | break",
       "      let (_, g') ← g.generalize #[{ expr := e }]",
       "      g := g'",
       "    replaceMainGoal [g]",
       "/-- `abs`, in a box that the kernel cannot open: else it may unfold `abs` first, and build the whole list, where it should unfold what is inside -/",
       "opaque A : {f : SB → List UInt64 // f = abs} := ⟨abs, rfl⟩",
       "@[par_abs] theorem a_new : bnew = A.val snew := by rw [A.property]; exact new_abs",
       "@[par_abs] theorem a_size (s : SB) : bsize (A.val s) = ssize s := by rw [A.property]; exact size_abs s",
       "@[par_abs] theorem a_get (s : SB) (i : UInt64) : bget (A.val s) i = sget s i := by rw [A.property]; exact get_abs s i",
       "@[par_abs] theorem a_set (s : SB) (i v : UInt64) : bset (A.val s) i v = A.val (sset s i v) := by rw [A.property]; exact set_abs s i v",
       "@[par_abs] theorem a_push (s : SB) (v : UInt64) : bpush (A.val s) v = A.val (spush s v) := by rw [A.property]; exact push_abs s v",
       "@[par_abs] theorem a_ite (c : Prop) [Decidable c] (a b : SB) : (if c then A.val a else A.val b) = A.val (if c then a else b) := by split <;> rfl",
       "theorem pm2 {a b c d : Type} (f : a → c) (g : b → d) (x : a) (y : b) : (f x, g y) = Prod.map f g (x, y) := (Prod.map_apply f g x y).symm",
       "macro \"pairs_tac\" \"(\" pre:tacticSeq \")\" \"(\" u:tacticSeq \")\" : tactic =>",
       "  `(tactic| ((try (conv => lhs; simp only [par_abs, pm])); (repeat' split); all_goals ((try simp only [pm2 A.val A.val, pm2 A.val (Prod.map A.val A.val), pm2 A.val (Prod.map A.val (Prod.map A.val A.val)), pm2 A.val (Prod.map A.val (Prod.map A.val (Prod.map A.val A.val)))]); ($pre); apply congrArg; ($u); (try dsimp (config := { zeta := true, zetaHave := true }) only); (try simp only [*, ite_true, ite_false, Bool.false_eq_true]); gen_words; (try rfl))))",
       "@[par_abs] theorem g83_abs (o : SB) (a : UInt64) : C.g83 (A.val o) a = A.val (spush o a) := by unfold C.g83; exact a_push o a", ""]
for name in copied:
    c = defs[name]
    m = re.match(r"def (\S+)\s+(\(.*\))?\s*:\s*(.*?)(:=|\n\s*\|)", head(c) + (":=" if ":=" in c and "\n  |" not in c else "\n  |"), re.S)
    _, binders, ty, sep = m.groups()
    out += [sb(c), ""]
    args = [(n, t.strip()) for ns, t in re.findall(r"\(([^():]+):\s*((?:[^()]|\([^()]*\))+?)\)", binders or "") for n in ns.split()]
    if sep == ":=":
        params = " ".join(f"({n} : {sb(t)})" for n, t in args)
        lhs = f"C.{name} " + " ".join(wrap(fn(t), n) for n, t in args)
        rhs = wrap(fn(ty), f"({name} " + " ".join(n for n, t in args) + ")")
        if "×" in ty and fn(ty) != "id":
            # pairs: nano's side becomes `Prod.map abs abs X` case by case, and then `X` is compared with ours, where no `abs` is left
            out += [f"@[par_abs] theorem {name}_abs {params} : {lhs} = {rhs} := by", f"  unfold C.{name}", "  pairs_tac (skip) (unfold " + name + ")", ""]
        else:
            out += [f"@[par_abs] theorem {name}_abs {params} : {lhs} = {rhs} := by", f"  unfold C.{name} {name}",
                    "  try simp only [par_abs, pm]", "  all_goals (try dsimp (config := { zeta := true, zetaHave := true }) only)", "  all_goals gen_words", "  all_goals (repeat' split)", "  all_goals (try simp only [par_abs, pm, *])", ""]
    else:
        ts = split_top(ty.replace("→", "\x00"), "\x00")
        assert ts[0] == "Nat" and not args, name
        ret, ts = ts[-1], ts[1:-1]
        vs = [f"a{i}" for i in range(len(ts))]
        params = " ".join(f"({v} : {sb(t)})" for v, t in zip(vs, ts))
        lhs = f"C.{name} n " + " ".join(wrap(fn(t), v) for v, t in zip(vs, ts))
        rhs = wrap(fn(ret), f"({name} n " + " ".join(vs) + ")")
        if "×" in ret and fn(ret) != "id":
            out += [f"@[par_abs] theorem {name}_abs : ∀ (n : Nat) {params}, {lhs} = {rhs}",
                    "  | 0, " + ", ".join(vs) + " => by", f"    unfold C.{name}", f"    pairs_tac (skip) (unfold {name})",
                    "  | n + 1, " + ", ".join(vs) + " => by", f"    rw [C.{name}.eq_2]", f"    have ih := {name}_abs n", f"    pairs_tac (try rw [ih]) (rw [{name}.eq_2])", ""]
            continue
        out += [f"@[par_abs] theorem {name}_abs : ∀ (n : Nat) {params}, {lhs} = {rhs}",
                "  | 0, " + ", ".join(vs) + " => by", f"    unfold C.{name} {name}", "    try simp only [par_abs, pm]", "    all_goals (try dsimp (config := { zeta := true, zetaHave := true }) only)", "    all_goals gen_words", "    all_goals (repeat' split)", "    all_goals (try simp only [par_abs, pm, *])",
                "  | n + 1, " + ", ".join(vs) + " => by", f"    rw [C.{name}.eq_2, {name}.eq_2]", f"    have ih := {name}_abs n", "    try simp only [par_abs, pm, ih]", "    all_goals (try dsimp (config := { zeta := true, zetaHave := true }) only)", "    all_goals gen_words", "    all_goals (repeat' split)", "    all_goals (try simp only [par_abs, pm, ih, *])", ""]
out += ["end CS", ""]
open(sys.argv[2], "w").write("\n".join(out))
print(f"{len(copied)} defs copied, {len(kept)} used as they are")
