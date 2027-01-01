#!/usr/bin/env python3
"""gen.py: random program generator for round5 fuzz (WEIRD round five), pushing on: Option as a loop's
accumulated result, Option of a structure, constructors with many fields vs none in the same type, and
(separately, via run_status.py) the status-number axis.  Produces plain Lean program texts (each its own
`def m (x : List UInt8) : List UInt8 := ...`), nano primitives (rd/len/len'/put) used but not redefined
(nano's front end knows them; Nano/Main/Prelude.lean defines them for real Lean).  UNPROVEN test glue."""
import random

OPS_ARITH = ["+", "-", "*", "&&&", "|||", "^^^"]
OPS_SHIFT = ["<<<", ">>>"]
OPS_CMP = ["<", "==", "!="]


def rnd_expr(rng, a, b, k, depth=2):
    """a small random UInt64 expression over names a, b, k (all UInt64 in scope)."""
    names = [a, b, k]
    if depth <= 0 or rng.random() < 0.35:
        return rng.choice(names + [str(rng.randrange(0, 12))])
    op = rng.choice(OPS_ARITH + OPS_ARITH + ["/", "%"] + OPS_SHIFT)
    l = rnd_expr(rng, a, b, k, depth - 1)
    r = rnd_expr(rng, a, b, k, depth - 1)
    if op in OPS_SHIFT:
        r = str(rng.randrange(0, 5))  # keep shift amounts small
    return f"({l} {op} {r})"


def rnd_cond(rng, a, b, k):
    op = rng.choice(OPS_CMP)
    l = rnd_expr(rng, a, b, k, 1)
    r = rnd_expr(rng, a, b, k, 1)
    return f"{l} {op} {r}"


# ---------- AXIS A: Option of a primitive ----------
def gen_axis_a(rng, i):
    guarded = rng.random() < 0.5
    cond = rnd_cond(rng, "a", "b", "0")
    expr = rnd_expr(rng, "a", "b", "7")
    fallback = rng.randrange(0, 256)
    if guarded:
        body = f"if {cond} then none else some ({expr})"
    else:
        # no guard: raw arithmetic that may divide/mod by a possibly-zero value
        body = f"some ({expr})"
    t = (
        f"def calcv (a b : UInt64) : Option UInt64 := {body}\n"
        f"def m (x : List UInt8) : List UInt8 :=\n"
        f"  match calcv (rd x 0) (rd x 1) with\n"
        f"  | none => put [] {fallback}\n"
        f"  | some v => put [] v\n"
    )
    return t


# ---------- AXIS B: Option as the accumulated result of a loop ----------
def gen_axis_b(rng, i):
    combine = rng.choice(["sum", "xor", "min", "max", "last", "count"])
    fallback = rng.randrange(0, 256)
    if combine == "sum":
        initexpr, stepexpr = "c", "b + c"
    elif combine == "xor":
        initexpr, stepexpr = "c", "b ^^^ c"
    elif combine == "min":
        initexpr, stepexpr = "c", "if c < b then c else b"
    elif combine == "max":
        initexpr, stepexpr = "c", "if b < c then c else b"
    elif combine == "last":
        initexpr, stepexpr = "c", "c"
    else:  # count
        initexpr, stepexpr = "1", "b + 1"
    skipcond = rng.choice(["c == 0", "c < 4", "c == 255", "false"])
    t = (
        f"def scan (n : Nat) (x : List UInt8) (i : UInt64) (acc : Option UInt64) : Option UInt64 :=\n"
        f"  match n with\n"
        f"  | 0 => acc\n"
        f"  | k + 1 =>\n"
        f"    let c := rd x i\n"
        f"    if {skipcond} then scan k x (i + 1) acc else\n"
        f"    match acc with\n"
        f"    | none => scan k x (i + 1) (some ({initexpr}))\n"
        f"    | some b => scan k x (i + 1) (some ({stepexpr}))\n"
        f"def m (x : List UInt8) : List UInt8 :=\n"
        f"  match scan (len' x) x 0 none with\n"
        f"  | none => put [] {fallback}\n"
        f"  | some v => put [] v\n"
    )
    return t


# ---------- AXIS BS: Option of a STRUCTURE as the accumulated result of a loop ----------
def gen_axis_bs(rng, i):
    nf = rng.choice([1, 2, 2, 3])  # fields besides idx
    fnames = ["f" + str(j) for j in range(nf)]
    fields = "\n".join(f"  {fn} : UInt64" for fn in ["idx"] + fnames)
    how = rng.choice(["better_val", "last", "first"])
    cmpop = rng.choice(["<", ">"])
    mkexprs = ", ".join(["i"] + [f"rd x (i + {j + 1})" for j in range(nf)])
    mk_new = "⟨" + mkexprs + "⟩"
    if how == "better_val":
        step = f"if c {cmpop} b.{fnames[0]} then some {mk_new} else some b"
    elif how == "last":
        step = f"some {mk_new}"
    else:
        step = "some b"
    t = (
        f"structure Best where\n{fields}\n"
        f"def step (n : Nat) (x : List UInt8) (i : UInt64) (acc : Option Best) : Option Best :=\n"
        f"  match n with\n"
        f"  | 0 => acc\n"
        f"  | k + 1 =>\n"
        f"    let c := rd x i\n"
        f"    match acc with\n"
        f"    | none => step k x (i + 1) (some {mk_new})\n"
        f"    | some b => step k x (i + 1) ({step})\n"
        f"def m (x : List UInt8) : List UInt8 :=\n"
        f"  match step (len' x) x 0 none with\n"
        f"  | none => put [] 255\n"
        f"  | some b => " + build_put_chain(["idx"] + fnames) + "\n"
    )
    return t


def build_put_chain(fields):
    # put (put (put [] b.f0) b.f1) b.f2 ...
    expr = "[]"
    for fn in fields:
        expr = f"put ({expr}) b.{fn}"
    return expr


# ---------- AXIS C: Option of a structure (no loop) ----------
def gen_axis_c(rng, i):
    nf = rng.choice([0, 1, 2, 3, 5])  # include zero-field structure too
    fnames = ["g" + str(j) for j in range(nf)]
    fields = "\n".join(f"  {fn} : UInt64" for fn in fnames) if nf else "  tag : UInt64"
    cond = rnd_cond(rng, "a", "b", "0")
    if nf == 0:
        mkexpr = "⟨1⟩"
        sumexpr = "e.tag"
    else:
        mkexpr = "⟨" + ", ".join(f"rd x (i + {j})" for j in range(nf)) + "⟩"
        sumexpr = build_put_chain(fnames) if False else " + ".join(f"e.{fn}" for fn in fnames)
    t = (
        f"structure Entry{'0' if nf == 0 else ''} where\n{fields}\n"
        f"def mk (x : List UInt8) (i a b : UInt64) : Option Entry{'0' if nf == 0 else ''} :=\n"
        f"  if {cond} then none else some {mkexpr}\n"
        f"def m (x : List UInt8) : List UInt8 :=\n"
        f"  match mk x 0 (rd x 0) (rd x 1) with\n"
        f"  | none => put [] 254\n"
        f"  | some e => put [] ({sumexpr})\n"
    )
    return t


# ---------- AXIS D: inductive, constructors with many fields vs none in the same type ----------
def gen_axis_d(rng, i, with_option=False):
    nf_many = rng.choice([2, 3, 4, 5])
    t0 = "".join(f"a{j}" + " " for j in range(nf_many))
    ctor_decl = f"  | empty\n  | solo (v : UInt64)\n  | many ({t0.strip()} : UInt64)\n"
    c1 = rnd_cond(rng, "a", "b", "0")
    c2 = rnd_cond(rng, "a", "b", "1")
    manyargs = " ".join(f"(rd x (i + {j}))" for j in range(nf_many))
    valmany = " + ".join(f"a{j}" for j in range(nf_many))
    T = "Obj"
    classify_ret = f"Option {T}" if with_option else T
    wrap = (lambda e: f"some ({e})") if with_option else (lambda e: e)
    novalue = "none" if with_option else "0"
    t = (
        f"inductive {T} where\n{ctor_decl}"
        f"def classify (x : List UInt8) (i a b : UInt64) : {classify_ret} :=\n"
        f"  if {c1} then {novalue if with_option and rng.random() < 0.3 else wrap('Obj.empty')}\n"
        f"  else if {c2} then {wrap(f'Obj.solo (rd x i)')}\n"
        f"  else {wrap(f'Obj.many {manyargs}')}\n"
        f"def value (o : {T}) : UInt64 :=\n"
        f"  match o with\n"
        f"  | .empty => {rng.randrange(0, 50)}\n"
        f"  | .solo v => v + {rng.randrange(0, 20)}\n"
        f"  | .many {t0.strip()} => {valmany}\n"
    )
    if with_option:
        t += (
            f"def m (x : List UInt8) : List UInt8 :=\n"
            f"  match classify x 0 (rd x 0) (rd x 1) with\n"
            f"  | none => put [] 253\n"
            f"  | some o => put [] (value o)\n"
        )
    else:
        t += "def m (x : List UInt8) : List UInt8 := put [] (value (classify x 0 (rd x 0) (rd x 1)))\n"
    return t


AXES = {
    "a": gen_axis_a,
    "b": gen_axis_b,
    "bs": gen_axis_bs,
    "c": gen_axis_c,
    "d": lambda rng, i: gen_axis_d(rng, i, with_option=False),
    "do": lambda rng, i: gen_axis_d(rng, i, with_option=True),
}
