#!/usr/bin/env python3
"""kw_probe.py DIR : Lean keywords as names (Testing/notes/LEX_KEYWORDS.md) vs REAL Lean.  Every word of the lexer's
list (KwRes.resWords, read from Testing/scripts/kwres_gen.py), the desugaring's `match` / `with` / `_`, and words starting
with `'`, each as a `let` name, a parameter name and a def name: Lean must reject the text (plain `lean`, no import) and
B2 (RISC-V) and GA_arm (native A64) under qemu, and N_x86 (native x86-64; main_checks X86=1) when DIR has N_x86.bin and
shim_x86, must reject it with a driver `m` that uses the name.  Names that must stay names, and `_` as a binder (`this`, `true`, `false`,
`fun_prop`, keyword-prefixed words like `fun1`, `doit`, `inx`): Lean (Prelude inlined, `#eval m` on a fixed input) and
nano accept, with the same output.  FAIL (exit 1): nano accepts a text Lean rejects (GAP), nano rejects a name that must
stay valid, or the outputs differ (MEANING).  A reject probe Lean accepts is listed as narrow (allowed).
DIR holds B2.bin GA_arm.bin shim_rv shim_arm (and N_x86.bin shim_x86).  UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
from multiprocessing import Pool
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
sys.path.insert(0, os.path.join(R, "Testing/scripts"))
from kwres_gen import WORDS
INP = bytes([7, 200, 3, 0, 255])
M = lambda call: f"def m ( x : List UInt8 ) : List UInt8 := put [ ] ( {call} )\n"
POS = [  # (position, the text with the name W, the driver's call)
    ("let", "def g ( a b c : UInt64 ) : UInt64 := let W := a ; W + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    ("param", "def g ( W b c : UInt64 ) : UInt64 := W + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    ("def", "def W ( a b c : UInt64 ) : UInt64 := a + b\n", "W ( rd x 0 ) ( rd x 1 ) 2"),
]
REJ = WORDS + ["fun", "structure", "where", "λ", "match", "with", "_", "'x", "'a'", "'"]
EXTRA_REJ = [  # the desugaring's words in a match (pattern names, a hole as a value)
    ("pattern `match`", "def g ( a b c : UInt64 ) : UInt64 := match a with\n  | match => b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    ("pattern `with`", "def g ( a b c : UInt64 ) : UInt64 := match a with\n  | with => b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    ("pattern `_` used as a value", "def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | _ => _ + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    # `_` (Lean's hole) as an expression
    ('`_` body of `( _ : T )`', 'def g ( _ : UInt64 ) : UInt64 := _\n', "g ( rd x 0 )"),
    ('`_` after `let _`', 'def g ( a : UInt64 ) : UInt64 := let _ := a ; _\n', "g ( rd x 0 )"),
    ('`_ + b` after `let _`', 'def g ( a b c : UInt64 ) : UInt64 := let _ := a ; _ + b\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`let _ := _`', 'def g ( a b c : UInt64 ) : UInt64 := let _ := _ ; a\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`_` in a fuel zero clause', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, _, s => _\n  | n + 1, a, s => f n (a + 1) (s + a)\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
    ('`_` in a fuel step clause', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s\n  | n + 1, _, s => f n _ (s + 1)\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
    ('`_` as the fuel', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s\n  | _ + 1, a, s => f _ a (s + 1)\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
    ('`_` after `( p , _ )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := let ( y , _ ) := p a b ; y + _\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`_` as an argument', 'def g ( a b c : UInt64 ) : UInt64 := a + b\ndef h ( a b c : UInt64 ) : UInt64 := g a _ c\n', "h ( rd x 0 ) ( rd x 1 ) 2"),
    ('`match _ with`', 'def g ( a b c : UInt64 ) : UInt64 := match _ with\n  | 3 => b\n  | _ => c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('result type `_`', 'def g ( a b c : UInt64 ) : _ := _\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    # names that Lean checks although they are no constants and no keywords (kwres_gen.py CHECKED; `main`: names/gen_names.py EXTRA), in the places POS does not have
    ('`enumToBitVec` in a pair', 'def g ( a b c : UInt64 ) : UInt64 := let ( enumToBitVec , w ) := ( a , b ) ; w\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`enumToBitVec` in an arm', 'def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | enumToBitVec => c\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`enumToBitVec` in a loop clause', 'def f : Nat → UInt64 → UInt64\n  | 0, enumToBitVec => 1\n  | n + 1, w => f n (w + 1)\n', 'f 5 ( rd x 0 )'),
    ('`enumToBitVec_le` in a pair', 'def g ( a b c : UInt64 ) : UInt64 := let ( enumToBitVec_le , w ) := ( a , b ) ; w\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`enumToBitVec_le` in an arm', 'def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | enumToBitVec_le => c\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`enumToBitVec_le` in a loop clause', 'def f : Nat → UInt64 → UInt64\n  | 0, enumToBitVec_le => 1\n  | n + 1, w => f n (w + 1)\n', 'f 5 ( rd x 0 )'),
    ('`eq_iff_enumToBitVec_eq` in a pair', 'def g ( a b c : UInt64 ) : UInt64 := let ( eq_iff_enumToBitVec_eq , w ) := ( a , b ) ; w\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`eq_iff_enumToBitVec_eq` in an arm', 'def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | eq_iff_enumToBitVec_eq => c\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`eq_iff_enumToBitVec_eq` in a loop clause', 'def f : Nat → UInt64 → UInt64\n  | 0, eq_iff_enumToBitVec_eq => 1\n  | n + 1, w => f n (w + 1)\n', 'f 5 ( rd x 0 )'),
    ('`_hyg` in a pair', 'def g ( a b c : UInt64 ) : UInt64 := let ( _hyg , w ) := ( a , b ) ; w\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`_hyg` in an arm', 'def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | _hyg => c\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`_hyg` in a loop clause', 'def f : Nat → UInt64 → UInt64\n  | 0, _hyg => 1\n  | n + 1, w => f n (w + 1)\n', 'f 5 ( rd x 0 )'),
    ('`_unsafe_rec`, used', 'def _unsafe_rec ( a : UInt64 ) : UInt64 := a\ndef g ( a b c : UInt64 ) : UInt64 := _unsafe_rec a\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`rec` after `have`', 'def g ( a b c : UInt64 ) : UInt64 := have rec := a ; b\n', 'g ( rd x 0 ) ( rd x 1 ) 2'),
    ('`given` alone in a group', 'def g ( given : UInt64 ) : UInt64 := 1\n', 'g ( rd x 0 )'),
    ('`main`', 'def main ( a : UInt64 ) : UInt64 := a + 1\n', 'main ( rd x 0 )'),
    ('`main` not used', 'def main ( a : UInt64 ) : UInt64 := a + 1\n', 'rd x 0'),
    ('`main` without arguments', 'def main : UInt64 := 5\n', 'main'),
    ('`main` with `fun`', 'def main : UInt64 → UInt64 := fun a => a\n', 'main ( rd x 0 )'),
    ('`main` with equations', 'def main : UInt64 → UInt64\n  | 3 => 1\n  | a => a\n', 'main ( rd x 0 )'),
    ('`@[inline] main`', '@[inline] def main ( a : UInt64 ) : UInt64 := a + 1\n', 'main ( rd x 0 )'),
    ('`main`, a loop (valid Lean)', 'def main : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => main n (a + 1)\n', 'main 5 ( rd x 0 )'),
    ('`private main` (valid Lean)', 'private def main ( a : UInt64 ) : UInt64 := a + 1\n', 'main ( rd x 0 )'),
]
ACC = ["main1", "Main", "record", "hyg", "_hyg1", "root", "this", "true", "false", "fun_prop", "fun1", "doit", "inx", "only", "at1", "with_", "match1", "x_"]
# def names the def-name check (NameSpec, keep_round1_strictgaps) rejects: `export` aliases of Lean's root.  At root
# `def true : UInt64 := 3` with `let k := true ; k` is rejected by Lean (ambiguous); this probe runs Lean in a namespace
ALIAS = ["true", "false"]
EXTRA_ACC = [
    ("a local called `main`", "def g ( a b c : UInt64 ) : UInt64 := let main := a ; main + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"), ("a parameter called `main`", "def g ( main b c : UInt64 ) : UInt64 := main + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),  # the desugaring's words where Lean reads them: unchanged
    ("match with a `_` arm", "def g ( a b c : UInt64 ) : UInt64 := match a with\n  | 3 => b\n  | _ => a + b\n", "g ( rd x 0 ) ( rd x 1 ) 2"),
    # `_` as a binder (DsSpec.holes)
    ('`let _`', 'def g ( a b c : UInt64 ) : UInt64 := let _ := a ; b + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`let _` twice', 'def g ( a b c : UInt64 ) : UInt64 := let _ := a ; let _ := b ; c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`( _ : T )`', 'def g ( _ : UInt64 ) ( b c : UInt64 ) : UInt64 := b + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`( a _ c : T )`', 'def g ( a _ c : UInt64 ) : UInt64 := a + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`( _ _ c : T )`', 'def g ( _ _ c : UInt64 ) : UInt64 := c + 1\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`( _ : List UInt8 )`', 'def g ( _ : List UInt8 ) ( b : UInt64 ) : UInt64 := b\n', "g x ( rd x 1 )"),
    ('`let ( y , _ )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := let ( y , _ ) := p a b ; y + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`let ( _ , y )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := let ( _ , y ) := p a b ; y + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`let ( _ , _ )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := let ( _ , _ ) := p a b ; a + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('arm `( y , _ )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := match p a b with\n  | ( y , _ ) => y + c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('arm `( _ , _ )`', 'def p ( a b : UInt64 ) : UInt64 × UInt64 := ( a + 1 , b )\ndef g ( a b c : UInt64 ) : UInt64 := match p a b with\n  | ( _ , _ ) => c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('`let _` before a match', 'def g ( a b c : UInt64 ) : UInt64 := let _ := a ; match b with\n  | 3 => a\n  | _ => c\n', "g ( rd x 0 ) ( rd x 1 ) 2"),
    ('fuel zero clause `_`', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, _, s => s\n  | n + 1, a, s => f n (a + 1) (s + a)\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
    ('fuel step clause `_`', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s\n  | n + 1, _, s => f n s (s + 1)\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
    ('fuel pattern `_ + 1`', 'def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s\n  | _ + 1, a, s => a + 1\n', "f 5 ( rd x 0 ) ( rd x 1 )"),
]
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
open(f"{T}/inp", "wb").write(INP)


def lean_run(a):
    i, src = a
    open(f"{T}/p{i}.lean", "w").write(src)
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True, cwd=R)
    return out.stdout + out.stderr


def nano(i, src):
    n = {}
    for tag, q, b, c in TARGETS:
        code = RC.compiled(q + [f"{D}/{b}", f"{D}/{c}"], src.encode())
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        r = RC.output(q + [f"{D}/{b}", f"{T}/c{i}.{tag}"], INP)
        n[tag] = "[" + ",".join(str(v) for v in r) + "]"
    assert len({n[t[0]] is None for t in TARGETS}) == 1, f"the compilers disagree on {src!r}: {n}"
    return n


P = []  # (name, must reject, Lean text, nano text)
for w in REJ:
    for pos, text, call in POS:
        P.append((f"reject {pos} {w}", True, text.replace("W", w), text.replace("W", w) + M(call.replace("W", w))))
for name, text, call in EXTRA_REJ:
    P.append((f"reject {name}", True, text, text + M(call)))
for w in ACC:
    for pos, text, call in POS:
        t = text.replace("W", w) + M(call.replace("W", w))
        P.append((f"accept {pos} {w}", None if pos == "def" and w in ALIAS else False, pre + f"\nnamespace P\n{t}\n#eval (m {list(INP)}).map (·.toNat)\nend P\n", t))
for name, text, call in EXTRA_ACC:
    t = text + M(call)
    P.append((f"accept {name}", False, pre + f"\nnamespace P\n{t}\n#eval (m {list(INP)}).map (·.toNat)\nend P\n", t))
with Pool(2) as pool:
    louts = pool.map(lean_run, list(enumerate(p[2] for p in P)))
fails = narrow = 0
for i, ((name, rej, _, nsrc), lout) in enumerate(zip(P, louts)):
    L = "REJ" if "error" in lout else "ok"
    n = nano(i, nsrc)
    N = "REJ" if n["rv"] is None else "ok"
    flag = ""
    if L == "REJ" and N == "ok": flag = "  <== GAP"; fails += 1
    elif rej and L == "ok": flag = "  (narrow: Lean accepts)"; narrow += 1
    elif rej is None and N == "REJ": flag = "  (narrow: def-name check, an alias of Lean's root)"; narrow += 1
    elif not rej and N == "REJ": flag = "  <== must stay a name"; fails += 1
    elif not rej:
        lv = re.findall(r"\[[0-9, ]*\]", lout)
        lv = lv[-1].replace(" ", "") if lv else None
        if not all(n[t[0]] == lv for t in TARGETS): flag = f"  <== MEANING lean={lv} nano={n}"; fails += 1
    print(f"lean={L:3} nano={N:3} :: {name}{flag}")
print(f"kw_probe: {len(P)} probes ({len(REJ)} words x {len(POS)} positions + {len(EXTRA_REJ)} rejected, "
      f"{len(ACC)} x {len(POS)} + {len(EXTRA_ACC)} accepted) on {' '.join(t[0] for t in TARGETS)}, {fails} FAIL, {narrow} narrow")
sys.exit(1 if fails else 0)
