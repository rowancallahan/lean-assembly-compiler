#!/usr/bin/env python3
"""Writes SparseParser.lean: Nano/Parser/Par1.lean again, over the sparse heap, with a proof for every def that it is the
same function."""
import os, re
H = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(H, "../../Nano/Parser/Par1.lean")).read()
body = src[src.index("def y0 : Nat"):src.index("end C\n", src.index("def y0 : Nat"))]
body = re.sub(r"/-.*?-/", "", body, flags=re.S)
body = re.sub(r"--.*", "", body)
chunks = [c.rstrip() for c in re.split(r"(?m)^(?=def )", body) if c.strip()]
ops = {"Buf": "SB", "bget": "sget", "bset": "sset", "bpush": "spush", "bsize": "ssize", "bnew": "snew"}
out = ["/- written by gen_sparse.py; do not edit -/", "import Sparse", "import Nano.Parser.Par1", "",
       "set_option linter.unusedVariables false", "set_option linter.unusedSimpArgs false",
       "set_option maxRecDepth 100000", "set_option maxHeartbeats 1000000", "set_option autoImplicit false", "",
       "namespace CS", "open C (" + " ".join(sorted(set(re.findall(r"\b([dk]\d+)\b", body)))) + ")", "",
       "/-- `y15`: 201,792 zero words, which the sparse form does not store -/",
       "def y15 (h : SB) : SB := ⟨h.n + 201792, h.t⟩",
       "theorem y5_replicate : ∀ (n : Nat) (h : Buf), C.y5 n h = h ++ List.replicate n 0",
       "  | 0, h => by simp [C.y5]",
       "  | n + 1, h => by rw [C.y5, y5_replicate n, bpush, List.append_assoc, List.replicate_succ]; rfl",
       "@[par_abs] theorem y15_abs : C.y15 (abs snew) = abs (y15 snew) := by",
       "  show C.y5 201792 [] = (List.range (0 + 201792)).map fun i => T.get .nil (i + 1)",
       '  rw [y5_replicate, Nat.zero_add, List.nil_append]',
       "  refine (List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩).symm",
       "  obtain ⟨_, _, e⟩ := List.mem_map.1 hx",
       "  exact e.symm", ""]
def emit(c):
    m = re.match(r"def (\S+)\s+(\(.*?\))?\s*:\s*(.*?)(:=|\n\s*\|)", c, re.S)
    name, binders, ty, sep = m.groups()
    s = c
    for a, b in ops.items():
        s = re.sub(rf"\b{a}\b", b, s)
    out.extend([s, ""])
    wrap = lambda x, t: f"(abs {x})" if t == "Buf" else x
    args = [(n, t.strip()) for ns, t in re.findall(r"\(([^():]+):\s*([^()]+)\)", binders or "") for n in ns.split()]
    if sep == ":=":
        params = " ".join(f"({n} : {ops.get(t, t)})" for n, t in args)
        lhs = f"C.{name} " + " ".join(wrap(n, t) for n, t in args)
        rhs = f"{name} " + " ".join(n for n, t in args)
        if ty.strip() == "Buf":
            rhs = f"abs ({rhs})"
        out.extend([f"@[par_abs] theorem {name}_abs {params} : {lhs} = {rhs} := by",
                f"  unfold C.{name} {name}", "  simp only [par_abs]", ""])
    else:
        ts = [t.strip() for t in ty.split("→")]
        assert ts[0] == "Nat" and not args, name
        ret, ts = ts[-1], ts[1:-1]
        vs = [f"a{i}" for i in range(len(ts))]
        params = " ".join(f"({v} : {ops.get(t, t)})" for v, t in zip(vs, ts))
        lhs = f"C.{name} n " + " ".join(wrap(v, t) for v, t in zip(vs, ts))
        rhs = f"{name} n " + " ".join(vs)
        if ret == "Buf":
            rhs = f"abs ({rhs})"
        out.extend([f"@[par_abs] theorem {name}_abs : ∀ (n : Nat) {params}, {lhs} = {rhs}",
                "  | 0, " + ", ".join(vs) + f" => by",
                f"    simp only [C.{name}, {name}, par_abs]",
                "  | n + 1, " + ", ".join(vs) + f" => by",
                f"    simp only [C.{name}, {name}, par_abs, {name}_abs n]", ""])
for c in chunks:
    emit(c)
out += ["end CS", ""]
open(os.path.join(H, "SparseParser.lean"), "w").write("\n".join(out))

# the x86-64 translator (X86K/JX86.lean) and the accessors it reads Gen's words with (Nano/Codegen/JArm.lean): only the
# defs that take or give a buffer are written again, the others are used as they are
def defs(path):
    t = open(os.path.join(H, path)).read()
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    t = re.sub(r"--.*", "", t)
    return [c.strip() for c in re.split(r"(?m)^(?=def |end C|namespace )", t) if c.startswith("def ")]
buf = lambda c: "Buf" in re.split(r":=|\n\s*\|", c)[0]
name = lambda c: c.split()[1]
accessors = [c for c in defs("../../Nano/Codegen/JArm.lean") if name(c) in ("e0", "e20", "e21", "e22", "e23", "e24")]
chunks = accessors + [c for c in defs("../x86/X86K/JX86.lean") if buf(c) and name(c) not in ("e131", "e125")]
copied = {name(c) for c in chunks}
used = sorted(set(re.findall(r"\b(e_\d+|e\d+)\b", "\n".join(chunks))) - copied)
out = ["/- written by gen_sparse.py; do not edit -/", "import Sparse", "import X86K.JX86", "",
       "set_option linter.unusedVariables false", "set_option linter.unusedSimpArgs false",
       "set_option maxRecDepth 100000", "set_option maxHeartbeats 1000000", "set_option autoImplicit false", "",
       "namespace CS", "open C (" + " ".join(used) + ")", ""]
for c in chunks:
    emit(c)
out += ["end CS", ""]
open(os.path.join(H, "SparseX86.lean"), "w").write("\n".join(out))
